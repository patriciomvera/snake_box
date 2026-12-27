import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s29355 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375461) (lf 90117) (lf 90117)) (node (lf 14966579351) (lf 83569997955096) (lf 14966579351) (lf 14966579351)) (node (lf 15235375299) (lf 1103466580496564236) (lf 15235375299) (lf 15235375299)) (node (lf 123709890961617) (lf 7969876222341210996748) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 106507) (lf 85771235573788) (lf 106507) (lf 106507)) (node (lf 11879637129) (lf 7084360466799689891884) (lf 11879637129) (lf 11879637129)) (node (lf 981897982156300426) (lf 1103500668712976446) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 15906676941) (lf 891813891624452122) (lf 15906676941) (lf 15906676941))) (node (node (lf 14027202705) (lf 1080963975187660854) (lf 14027202705) (lf 14027202705)) (node (lf 62126769446957) (lf 8412724202890844700724) (lf 62126769446957) (lf 62126769446957)) (node (lf 123709085573325) (lf 7231817306008113594376) (lf 123709085573325) (lf 123709085573325)) (node (lf 136905775325369) (lf 7969786166841337839658) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 48930482233367) (lf 1035953267681312868) (lf 48930482233367) (lf 48930482233367)) (node (lf 12953526455) (lf 8486457149184428113996) (lf 12953526455) (lf 12953526455)) (node (lf 66526426865689) (lf 7674728314962298044424) (lf 66526426865689) (lf 66526426865689)) (lf 3260711))) (node (node (node (lf 1204359) (lf 3424627) (lf 1204359) (lf 1204359)) (node (lf 2886000675) (lf 7822194192156302082076) (lf 2886000675) (lf 2886000675)) (node (lf 954875284410613892) (lf 1103489670777962516) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1035953273856082082) (lf 882786895388737556) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 95118293082253) (lf 94561892663307) (lf 95118293082253) (lf 95118293082253)) (node (lf 58827831861283) (lf 8412580083304722071596) (lf 58827831861283) (lf 58827831861283)) (node (lf 121509793849541) (lf 5682227753418909384712) (lf 121509793849541) (lf 121509793849541)) (node (lf 1080995317645164718) (lf 936842186350477344) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1220629) (lf 126450682773515) (lf 1220629) (lf 1220629)) (node (lf 132503030833297) (lf 9150449851752004452406) (lf 132503030833297) (lf 132503030833297)) (node (lf 5839151171) (lf 6272631650169745866760) (lf 5839151171) (lf 5839151171)) (node (lf 3162371) (lf 909831590682116158) (lf 3162371) (lf 3162371))) (node (node (lf 972878684850667668) (lf 1117024658043895920) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 9150449853405433594008) (lf 8486529211176512684116) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 52232909840411) (lf 5682263784414951669772) (lf 52232909840411) (lf 52232909840411)) (lf 3506491))) (node (node (node (lf 2483134469) (lf 116557292929035) (lf 2483134469) (lf 2483134469)) (node (lf 12148056227) (lf 1008892084880883740) (lf 12148056227) (lf 12148056227)) (node (lf 5973270597) (lf 134704670638112) (lf 5973270597) (lf 5973270597)) (node (lf 61029808136231) (lf 7969930269934786052116) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 647215) (lf 1116987274916986924) (lf 647215) (lf 647215)) (node (lf 97318390292621) (lf 819754095341912116) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854107422429315212) (lf 5682263782215928414216) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811059) (lf 999907975236206624) (lf 811059) (lf 811059))) (node (node (lf 99516071190661) (lf 1026932874287022156) (lf 99516071190661) (lf 99516071190661)) (node (lf 819754100241744018) (lf 1116998268757737530) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 121510599237781) (lf 7674593206973476683784) (lf 121510599237781) (lf 121510599237781)) (node (lf 3260685) (lf 7969903271426765963326) (lf 3260685) (lf 3260685))) (node (node (lf 981871590655615114) (lf 8412490000317058220056) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 35738356244535) (lf 9150612001129799385178) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832853197) (lf 7305586270103599759372) (lf 14832853197) (lf 14832853197)) (lf 3342667))) (node (node (node (lf 73735) (lf 954846692946640920) (lf 73735) (lf 73735)) (node (lf 56628540137507) (lf 9150539909450900865052) (lf 56628540137507) (lf 56628540137507)) (node (lf 5973352457) (lf 1103478677137915946) (lf 5973352457) (lf 5973352457)) (node (lf 8121098343) (lf 7453367393773962166294) (lf 8121098343) (lf 8121098343))) (node (node (lf 7600842271574581133446) (lf 98963160465415) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4228243499) (lf 8855301945472603127860) (lf 4228243499) (lf 4228243499)) (node (lf 16040730831) (lf 6272568599774962565128) (lf 16040730831) (lf 16040730831)) (node (lf 2007253) (lf 8781415882289246978086) (lf 2007253) (lf 2007253))) (node (node (lf 84023517438318590189256710) (lf 125353654517846) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015777091735) (lf 9150503900445091135552) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777753) (lf 7453277314084833198088) (lf 1777753) (lf 1777753)) (lf 3326231)) (node (node (lf 120956816359564) (lf 8486367048604578218008) (lf 120956816359564) (lf 120956816359564)) (node (lf 106115624272048) (lf 1103463281693196296) (lf 106115624272048) (lf 106115624272048)) (node (lf 123710025195679) (lf 7305649320498383061004) (lf 123710025195679) (lf 123710025195679)) (lf 3424599)))) (node (node (node (node (lf 286731) (lf 3441003) (lf 286731) (lf 286731)) (node (lf 53328528777241) (lf 8486511163792654336024) (lf 53328528777241) (lf 53328528777241)) (node (lf 5704884293) (lf 1103478675124649996) (lf 5704884293) (lf 5704884293)) (node (lf 123709958062288) (lf 8191246158425383026700) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 1155211) (lf 85770967367708) (lf 1155211) (lf 1155211)) (node (lf 12416491657) (lf 8486313016404165951532) (lf 12416491657) (lf 12416491657)) (node (lf 44535388921925) (lf 1103500669115629636) (lf 44535388921925) (lf 44535388921925)) (node (lf 1957999) (lf 7305793443383040573466) (lf 1957999) (lf 1957999))) (node (node (lf 1812111379) (lf 105562444922938) (lf 1812111379) (lf 1812111379)) (node (lf 11216124835161333678096) (lf 9150593965840568942644) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 123709085556881) (lf 765686706262507528) (lf 123709085556881) (lf 123709085556881)) (node (lf 1121531563521802424) (lf 972878685991010346) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 48929945329673) (lf 1080989264223535204) (lf 48929945329673) (lf 48929945329673)) (node (lf 16711622839) (lf 9150593979034708475980) (lf 16711622839) (lf 16711622839)) (node (lf 8120901657) (lf 7453376393276635529224) (lf 8120901657) (lf 8120901657)) (lf 3195179))) (node (node (node (lf 1335435) (lf 3375481) (lf 1335435) (lf 1335435)) (node (lf 15235063971) (lf 774704904928591900) (lf 15235063971) (lf 15235063971)) (node (lf 1026937276964839556) (lf 1103489670912180246) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 130307497681093) (lf 828753600833699860) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 112711552966797) (lf 954857688331354156) (lf 112711552966797) (lf 112711552966797)) (node (lf 96218878664867) (lf 9150449846254446313516) (lf 96218878664867) (lf 96218878664867)) (node (lf 130305886871693) (lf 6272523563778688778248) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856716849) (lf 107764488110112) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 46732801187861) (lf 136348502523962) (lf 46732801187861) (lf 46732801187861)) (node (lf 132504104607889) (lf 9150566945342316298294) (lf 132504104607889) (lf 132504104607889)) (node (lf 14295916691) (lf 7305649318299359805448) (lf 14295916691) (lf 14295916691)) (node (lf 3293443) (lf 972885284000301124) (lf 3293443) (lf 3293443))) (node (node (lf 1269787) (lf 7084252369413516525592) (lf 1269787) (lf 1269787)) (node (lf 11584834533905444192282) (lf 1117009263874359380) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1558297154224209946) (lf 6272559594774731063308) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3277119))) (node (node (node (lf 4630814725) (lf 136348770959367) (lf 4630814725) (lf 4630814725)) (node (lf 125906229436579) (lf 7822284264148849655836) (lf 125906229436579) (lf 125906229436579)) (node (lf 663623) (lf 134702523777060) (lf 663623) (lf 663623)) (node (lf 135805726941383) (lf 882787994900365334) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1302673) (lf 864790088797028363) (lf 1302673) (lf 1302673)) (node (lf 130303739076749) (lf 981883680853540916) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465223) (lf 828743704423596040) (lf 5436465223) (lf 5436465223)) (node (lf 2007267) (lf 7305676355290286866468) (lf 2007267) (lf 2007267))) (node (node (lf 117108525670533) (lf 1080976068271767563) (lf 117108525670533) (lf 117108525670533)) (node (lf 1098979476296319140) (lf 119852807929914) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9003002018649834406036) (lf 6494019600652427411464) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3244303) (lf 7969930296323065118788) (lf 3244303) (lf 3244303))) (node (node (lf 18143888236565) (lf 8043591147639215128600) (lf 18143888236565) (lf 18143888236565)) (node (lf 11732412989545260630046) (lf 9150621011627589025888) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15101304989) (lf 7231817308207136849932) (lf 15101304989) (lf 15101304989)) (lf 3490125))) (node (node (node (lf 1122439) (lf 981868287690473483) (lf 1122439) (lf 1122439)) (node (lf 10847144912193109417990) (lf 8412724189696705167388) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 58829979623499) (lf 1103500667370799146) (lf 58829979623499) (lf 58829979623499)) (node (lf 925797) (lf 7453376400973216923670) (lf 925797) (lf 925797))) (node (node (lf 3288473613) (lf 1080962874132037643) (lf 3288473613) (lf 3288473613)) (node (lf 7449600047) (lf 8043735278220454035508) (lf 7449600047) (lf 7449600047)) (node (lf 14966972615) (lf 7231799291609604079624) (lf 14966972615) (lf 14966972615)) (node (lf 8121147447) (lf 891813892429758502) (lf 8121147447) (lf 8121147447))) (node (node (lf 100615985504407) (lf 131950455947350) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015642841239) (lf 1116998268757917760) (lf 105015642841239) (lf 105015642841239)) (node (lf 48934106603545) (lf 891813890416492552) (lf 48934106603545) (lf 48934106603545)) (lf 3277083)) (node (node (lf 4228128799) (lf 918817892639277080) (lf 4228128799) (lf 4228128799)) (node (lf 1597507) (lf 1103473177297993736) (lf 1597507) (lf 1597507)) (node (lf 14967070879) (lf 7305658327697637818380) (lf 14967070879) (lf 14967070879)) (lf 3440987)))) (node (node (node (node (lf 548899) (lf 3211631) (lf 548899) (lf 548899)) (node (lf 53330676293657) (lf 9150611964845915668504) (lf 53330676293657) (lf 53330676293657)) (node (lf 117111747289283) (lf 1103496267310956556) (lf 117111747289283) (lf 117111747289283)) (node (lf 7181475939) (lf 7969669061156398088212) (lf 7181475939) (lf 7181475939))) (node (node (lf 1155085) (lf 1008892087498440732) (lf 1155085) (lf 1155085)) (node (lf 96768164659336) (lf 864785690750566444) (lf 96768164659336) (lf 96768164659336)) (node (lf 1495239061920104516) (lf 1103496271203270726) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 13503521126143666798638) (lf 882795691481792544) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 12013707411) (lf 5771837451) (lf 12013707411) (lf 12013707411)) (node (lf 12953460911) (lf 9150611980239078457396) (lf 12953460911) (lf 12953460911)) (node (lf 1008921229322190992) (lf 882780298318970888) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16376496348) (lf 891813893100847152) (lf 16376496348) (lf 16376496348))) (node (node (lf 119307280507017) (lf 126453166194790) (lf 119307280507017) (lf 119307280507017)) (node (lf 136902151184565) (lf 1117004865827848268) (lf 136902151184565) (lf 136902151184565)) (node (lf 136904298930329) (lf 8781541966586139164680) (lf 136904298930329) (lf 136904298930329)) (lf 3211569))) (node (node (node (lf 1597603) (lf 3506553) (lf 1597603) (lf 1597603)) (node (lf 12013887651) (lf 8043591149838238384156) (lf 12013887651) (lf 12013887651)) (node (lf 6912925767) (lf 134700509429786) (lf 6912925767) (lf 6912925767)) (node (lf 1099004218327990436) (lf 7305793440084505690132) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 7527046286980976582794) (lf 1026915279751708683) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 94569476931722) (lf 8412724198492798189612) (lf 94569476931722) (lf 94569476931722)) (node (lf 121510062301325) (lf 7231754255613330292744) (lf 121510062301325) (lf 121510062301325)) (node (lf 132507191877809) (lf 122058139484192) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 99516071190675) (lf 1026926277217255488) (lf 99516071190675) (lf 99516071190675)) (node (lf 3959857203) (lf 1116992771199942710) (lf 3959857203) (lf 3959857203)) (node (lf 1744981) (lf 8781388844198808289288) (lf 1744981) (lf 1744981)) (node (lf 3178761) (lf 999907981276201030) (lf 3178761) (lf 3178761))) (node (node (lf 85232590831888008332066826) (lf 702645111867277336) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 483357) (lf 1117015860944044118) (lf 483357) (lf 483357)) (node (lf 120410684874907) (lf 7231790286609372577804) (lf 120410684874907) (lf 120410684874907)) (lf 3211591))) (node (node (node (lf 13221568645) (lf 702645114081869848) (lf 13221568645) (lf 13221568645)) (node (lf 12148056197) (lf 8855301932278463594524) (lf 12148056197) (lf 12148056197)) (node (lf 581641) (lf 1103500666968145956) (lf 581641) (lf 581641)) (node (lf 1108016365720846534) (lf 828753600967917590) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1433739) (lf 98961818288139) (lf 1433739) (lf 1433739)) (node (lf 1062944631225090188) (lf 98963160514612) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6375989323) (lf 7453151213295266594824) (lf 6375989323) (lf 6375989323)) (node (lf 2023635) (lf 7453277329477995986980) (lf 2023635) (lf 2023635))) (node (node (lf 7822122132367603810436) (lf 1008922873824018516) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1499191) (lf 1117015860944044090) (lf 1499191) (lf 1499191)) (node (lf 52232775721031) (lf 7305676339897124077576) (lf 52232775721031) (lf 52232775721031)) (lf 3178773)) (node (node (lf 2214830101) (lf 9150395792063801491480) (lf 2214830101) (lf 2214830101)) (node (lf 12953575583) (lf 9150621013826612281444) (lf 12953575583) (lf 12953575583)) (node (lf 1826911) (lf 101164465258508) (lf 1826911) (lf 1826911)) (lf 3342673))) (node (node (node (lf 1122313) (lf 1035911486239457304) (lf 1122313) (lf 1122313)) (node (lf 15503581351) (lf 8486529180390187106332) (lf 15503581351) (lf 15503581351)) (node (lf 99740291233317385855918090) (lf 1103500667773452336) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 61030076604459) (lf 7969930271034297679894) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 3288604689) (lf 1116991672963498036) (lf 3288604689) (lf 3288604689)) (node (lf 16040468655) (lf 8855392017465150701620) (lf 16040468655) (lf 16040468655)) (node (lf 6510223439) (lf 7969669054559328321544) (lf 6510223439) (lf 6510223439)) (node (lf 2040055) (lf 999900283486847014) (lf 2040055) (lf 2040055))) (node (node (lf 819738705199775878) (lf 1035947767908483083) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 9076653869361651925158) (lf 8855446067257749012544) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120901719) (lf 999900281473581064) (lf 8120901719) (lf 8120901719)) (lf 3211553)) (node (node (lf 6375596059) (lf 8265096191712208519192) (lf 6375596059) (lf 6375596059)) (node (lf 13356277955) (lf 1103489669972656136) (lf 13356277955) (lf 13356277955)) (node (lf 53332689952801) (lf 7305703363693911605260) (lf 53332689952801) (lf 53332689952801)) (lf 3211615)))) (node (node (node (node (lf 1204357) (lf 3408241) (lf 1204357) (lf 1204357)) (node (lf 87046201075363972919787536) (lf 9150666008041444212760) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 117111747289221) (lf 1103475377126588436) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369789635) (lf 7674539170375017906196) (lf 15369789635) (lf 15369789635))) (node (node (lf 80999653353768227677749252) (lf 1116978478555529244) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1400875) (lf 94565114003500) (lf 1400875) (lf 1400875)) (node (lf 114912724082885) (lf 1103512764549021776) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175194319) (lf 882796790993436704) (lf 16175194319) (lf 16175194319))) (node (node (lf 14161207443) (lf 123151745237003) (lf 14161207443) (lf 14161207443)) (node (lf 11879686289) (lf 1080962874132480052) (lf 11879686289) (lf 11879686289)) (node (lf 1728595) (lf 972852292208558088) (lf 1728595) (lf 1728595)) (node (lf 16510730462) (lf 7674728336952530599984) (lf 16510730462) (lf 16510730462))) (node (node (lf 119309428007061) (lf 1117019159478976523) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953526425) (lf 1026937269984608340) (lf 12953526425) (lf 12953526425)) (node (lf 136354006204568) (lf 7969930263337716285448) (lf 136354006204568) (lf 136354006204568)) (lf 3522869))) (node (node (node (lf 1409359877) (lf 3416479) (lf 1409359877) (lf 1409359877)) (node (lf 55528894341157) (lf 8855247889082935050268) (lf 55528894341157) (lf 55528894341157)) (node (lf 126457193447558) (lf 134701180551200) (lf 126457193447558) (lf 126457193447558)) (node (lf 6913024039) (lf 7969885233938512265236) (lf 6913024039) (lf 6913024039))) (node (node (lf 647185) (lf 94565113888779) (lf 647185) (lf 647185)) (node (lf 26941055131661) (lf 8855464070661142249516) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854109071898132676) (lf 7969624018563054534664) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1085498367919390896) (lf 999906875724562464) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 117110136283283) (lf 1035933476740448320) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148170915) (lf 1008911876090232890) (lf 12148170915) (lf 12148170915)) (node (lf 1531272257522401300) (lf 7010510420318724866056) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3293449) (lf 972891881070067792) (lf 3293449) (lf 3293449))) (node (node (lf 120407060603027) (lf 774702702684110872) (lf 120407060603027) (lf 120407060603027)) (node (lf 434221) (lf 1117019159478976598) (lf 434221) (lf 434221)) (node (lf 990912328639266970) (lf 7969660049559096819724) (lf 990912328639266970) (lf 990912328639266970)) (lf 3342663))) (node (node (node (lf 11074183301) (lf 819738704125280280) (lf 11074183301) (lf 11074183301)) (node (lf 125905692565637) (lf 8265096193911231774748) (lf 125905692565637) (lf 125905692565637)) (node (lf 729157) (lf 1103490771497566246) (lf 729157) (lf 729157)) (node (lf 1108016365720617126) (lf 936849887629803542) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1695879) (lf 1026919680415924276) (lf 1695879) (lf 1695879)) (node (lf 3288719399) (lf 8043645206227906461748) (lf 3288719399) (lf 3288719399)) (node (lf 7449862223) (lf 8781316786604770230280) (lf 7449862223) (lf 7449862223)) (node (lf 1728691) (lf 7674737337554715590692) (lf 1728691) (lf 1728691))) (node (node (lf 7822230220957885309060) (lf 1117009264881107028) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11437512780695877238806) (lf 1080990361923141690) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232641372183) (lf 828759097586614280) (lf 52232641372183) (lf 52232641372183)) (lf 3211543)) (node (node (lf 86321998758028) (lf 1116976278525132824) (lf 86321998758028) (lf 86321998758028)) (node (lf 1581121) (lf 1080990361923174502) (lf 1581121) (lf 1581121)) (node (lf 12913153249393756454942) (lf 909804095509102604) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3473749))) (node (node (node (lf 10268778629) (lf 774704907143184412) (lf 10268778629) (lf 10268778629)) (node (lf 11879637157) (lf 9150620974244193681436) (lf 11879637157) (lf 11879637157)) (node (lf 120410282221763) (lf 134704134553680) (lf 120410282221763) (lf 120410282221763)) (node (lf 1630361895557480490) (lf 891797393312579610) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 11879456909) (lf 1026920779927552054) (lf 11879456909) (lf 11879456909)) (node (lf 12819226791) (lf 1116991671688151092) (lf 12819226791) (lf 12819226791)) (node (lf 62128917192781) (lf 6272586614173472079880) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023607) (lf 7969885243834116915238) (lf 2023607) (lf 2023607))) (node (node (lf 18143619768341) (lf 1035951066443415563) (lf 18143619768341) (lf 18143619768341)) (node (lf 9076653868811560468630) (lf 8855473088855513284672) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769429) (lf 7453340364479616499720) (lf 66526963769429) (lf 66526963769429)) (lf 3195173)) (node (node (lf 10671579287) (lf 9150539907251877609496) (lf 10671579287) (lf 10671579287)) (node (lf 13624729795) (lf 1103500665089097736) (lf 13624729795) (lf 13624729795)) (node (lf 1585320401054597152) (lf 972878683977744396) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3408225))))) (node (node (node (node (node (lf 155653) (lf 3424613) (lf 155653) (lf 155653)) (node (lf 14966841503) (lf 1116976278525362200) (lf 14966841503) (lf 14966841503)) (node (lf 8338874188302428700867) (lf 134699569905676) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1013431976714764496) (lf 7453376395475658784780) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 221195) (lf 864776899690758172) (lf 221195) (lf 221195)) (node (lf 12416508041) (lf 7822230229749414133804) (lf 12416508041) (lf 12416508041)) (node (lf 981896882577490058) (lf 1103490773510832196) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 15906676909) (lf 909828290133966874) (lf 15906676909) (lf 15906676909))) (node (node (lf 936845489248239752) (lf 1080963975456096310) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 62125695672337) (lf 8486511179185817124916) (lf 62125695672337) (lf 62125695672337)) (node (lf 132505178595533) (lf 7305604282303086018568) (lf 132505178595533) (lf 132505178595533)) (node (lf 136905708437720) (lf 891813892698193962) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 48929945346057) (lf 1035953265466703883) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115288719513) (lf 9150539935839179931724) (lf 106115288719513) (lf 106115288719513)) (node (lf 8120967257) (lf 7969876220142187741192) (lf 8120967257) (lf 8120967257)) (lf 3309863))) (node (node (node (lf 1335431) (lf 3473779) (lf 1335431) (lf 1335431)) (node (lf 11208532131) (lf 8264916049926136627228) (lf 11208532131) (lf 11208532131)) (node (lf 1026932878448541828) (lf 1103490770289606676) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1876069) (lf 891794094777696276) (lf 1876069) (lf 1876069))) (node (node (lf 112710479126669) (lf 94567328596012) (lf 112710479126669) (lf 112710479126669)) (node (lf 90067113590792198824411146) (lf 8486367059599694495788) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130305886871749) (lf 630578716770140168) (lf 130305886871749) (lf 130305886871749)) (node (lf 1974385) (lf 882802288551657504) (lf 1974385) (lf 1974385))) (node (node (lf 29139004497941) (lf 126453166161978) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953460881) (lf 9150503894947532996662) (lf 12953460881) (lf 12953460881)) (node (lf 5839151123) (lf 6493992579054663139336) (lf 5839151123) (lf 5839151123)) (node (lf 3195139) (lf 972881985465417790) (lf 3195139) (lf 3195139))) (node (node (lf 7969822186296669536392) (lf 1117024658312331376) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4228341803) (lf 9150611997831264501844) (lf 4228341803) (lf 4228341803)) (node (lf 50033349713947) (lf 666609712812425228) (lf 50033349713947) (lf 50033349713947)) (lf 3522875))) (node (node (node (lf 4630618117) (lf 123154362793995) (lf 4630618117) (lf 4630618117)) (node (lf 15369281699) (lf 1026906483658801180) (lf 15369281699) (lf 15369281699)) (node (lf 581701) (lf 134705073340448) (lf 581701) (lf 581701)) (node (lf 131407143526599) (lf 8191291198819703324692) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 81605370723245044590002182) (lf 819754091852234763) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 95119232770189) (lf 9150404814656219037748) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898083468) (lf 666607513789169672) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 679987) (lf 828753601907441700) (lf 679987) (lf 679987))) (node (node (lf 117108257235077) (lf 1026932871938015243) (lf 117108257235077) (lf 117108257235077)) (node (lf 1387137825643986964) (lf 1117004865827602490) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 119311307415701) (lf 7969741112153366380552) (lf 119311307415701) (lf 119311307415701)) (node (lf 3293453) (lf 7674737355146901635140) (lf 3293453) (lf 3293453))) (node (node (lf 981870491076804746) (lf 8486276976612030644248) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 35738356211759) (lf 8855473103149164445786) (lf 35738356211759) (lf 35738356211759)) (node (lf 14832853149) (lf 6125012663782550487052) (lf 14832853149) (lf 14832853149)) (lf 3391821))) (node (node (node (lf 188423) (lf 954846693215076376) (lf 188423) (lf 188423)) (node (lf 56628540203047) (lf 1116978477548617756) (lf 56628540203047) (lf 56628540203047)) (node (lf 663561) (lf 134702523826218) (lf 663561) (lf 663561)) (node (lf 925799) (lf 7674728322658879438870) (lf 925799) (lf 925799))) (node (node (lf 1187857) (lf 98965107064884) (lf 1187857) (lf 1187857)) (node (lf 7449468971) (lf 9150449850652492824628) (lf 7449468971) (lf 7449468971)) (node (lf 13893198023) (lf 6493929528659879837704) (lf 13893198023) (lf 13893198023)) (node (lf 2007221) (lf 828759099599880230) (lf 2007221) (lf 2007221))) (node (node (lf 84023517546408279848181766) (lf 126452897726550) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 101717107859607) (lf 954868679890862144) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287348821) (lf 7674638242969750470664) (lf 53332287348821) (lf 53332287348821)) (lf 3162395)) (node (node (lf 1302559) (lf 8855301930079440338968) (lf 1302559) (lf 1302559)) (node (lf 12953567416) (lf 1103464381204840456) (lf 12953567416) (lf 12953567416)) (node (lf 15101321423) (lf 7453223273088327909388) (lf 15101321423) (lf 15101321423)) (lf 3490135)))) (node (node (node (node (lf 548875) (lf 3457387) (lf 548875) (lf 548875)) (node (lf 35736342732817) (lf 8855446045267516456984) (lf 35736342732817) (lf 35736342732817)) (node (lf 6778626117) (lf 134702523580428) (lf 6778626117) (lf 6778626117)) (node (lf 123709823844560) (lf 675621310113693716) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 1269899) (lf 85767678558219) (lf 1269899) (lf 1269899)) (node (lf 12416589961) (lf 810742498040643628) (lf 12416589961) (lf 12416589961)) (node (lf 44535388921869) (lf 1103503967650562116) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856929895) (lf 7969876230037792391194) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1812127763) (lf 112159514787898) (lf 1812127763) (lf 1812127763)) (node (lf 11879702701) (lf 8486529193584326639668) (lf 11879702701) (lf 11879702701)) (node (lf 132505178579089) (lf 792708304429383688) (lf 132505178579089) (lf 132505178579089)) (node (lf 2007277) (lf 8781541985277836836906) (lf 2007277) (lf 2007277))) (node (node (lf 48930482233353) (lf 1117018060974129252) (lf 48930482233353) (lf 48930482233353)) (node (lf 136901614297241) (lf 8486529206778466173004) (lf 136901614297241) (lf 136901614297241)) (node (lf 136904298930389) (lf 7674737322161552801800) (lf 136904298930389) (lf 136904298930389)) (lf 3260715))) (node (node (node (lf 1597579) (lf 3408249) (lf 1597579) (lf 1597579)) (node (lf 11476983971) (lf 9150359765465805717532) (lf 11476983971) (lf 11476983971)) (node (lf 1630279) (lf 1103490770423824406) (lf 1630279) (lf 1630279)) (node (lf 125909316706469) (lf 891813891221798932) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 6346382602072256233604) (lf 94567328825388) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 783720904639398026) (lf 9150503889449974857772) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 121510062301381) (lf 6493884492663606050824) (lf 121510062301381) (lf 121510062301381)) (node (lf 7583965233) (lf 108863999754272) (lf 7583965233) (lf 7583965233))) (node (node (lf 83417800140907063963435012) (lf 136347495383051) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8855301943827497320592) (lf 9150593966940080570422) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14698569923) (lf 7453223270889304653832) (lf 14698569923) (lf 14698569923)) (node (lf 3318163) (lf 909835988728627270) (lf 3318163) (lf 3318163))) (node (node (lf 50031738724379) (lf 7822122132363240767512) (lf 50031738724379) (lf 50031738724379)) (node (lf 532539) (lf 9150666041026793046100) (lf 532539) (lf 532539)) (node (lf 1558295504352788506) (lf 6493920523659648335884) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3309887))) (node (node (node (lf 9463472261) (lf 702645106632753159) (lf 9463472261) (lf 9463472261)) (node (lf 12148121765) (lf 8412580074508629049372) (lf 12148121765) (lf 12148121765)) (node (lf 5436399625) (lf 1103489671851704356) (lf 5436399625) (lf 5436399625)) (node (lf 135805726941351) (lf 891795194289324054) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1433745) (lf 918833285130780683) (lf 1433745) (lf 1433745)) (node (lf 792728653582860428) (lf 1008905279020417076) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6376005711) (lf 7010429355525432049672) (lf 6376005711) (lf 6376005711)) (node (lf 2007251) (lf 7453250307880231714852) (lf 2007251) (lf 2007251))) (node (node (lf 117110136348821) (lf 1117004867103031372) (lf 117110136348821) (lf 117110136348821)) (node (lf 1098979476296319124) (lf 136347495612474) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9002984002601856041108) (lf 828755799051681800) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3260687) (lf 8781623064364780814404) (lf 3260687) (lf 3260687))) (node (node (lf 18143888236557) (lf 8486313005409049673752) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691372719) (lf 1117015860944126048) (lf 106115691372719) (lf 106115691372719)) (node (lf 14832804045) (lf 7305604284502109274124) (lf 14832804045) (lf 14832804045)) (lf 3539277))) (node (node (node (lf 1237127) (lf 1008889888475185176) (lf 1237127) (lf 1237127)) (node (lf 88859811120685952352403462) (lf 8486511165991677591580) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979639883) (lf 1103489672657010736) (lf 58829979639883) (lf 58829979639883)) (node (lf 991333) (lf 7674737329858134196246) (lf 991333) (lf 991333))) (node (node (lf 5435957261) (lf 1080962875944468532) (lf 5435957261) (lf 5435957261)) (node (lf 11879702699) (lf 8265096207105371308084) (lf 11879702699) (lf 11879702699)) (node (lf 16040714439) (lf 7305586267904576503816) (lf 16040714439) (lf 16040714439)) (node (lf 7986798679) (lf 909828290939273254) (lf 7986798679) (lf 7986798679))) (node (node (lf 100615985488019) (lf 136348502523990) (lf 100615985488019) (lf 100615985488019)) (node (lf 100617327796375) (lf 9150566950839874437184) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288983) (lf 909828288926007304) (lf 6510288983) (lf 6510288983)) (lf 3293467)) (node (node (lf 6375612447) (lf 8486421091800106762264) (lf 6375612447) (lf 6375612447)) (node (lf 4765294659) (lf 1103475376321282056) (lf 4765294659) (lf 4765294659)) (node (lf 1008928926708908190) (lf 828755799320117260) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3473755)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 53330676293649) (lf 1035911484293300248) (lf 53330676293649) (lf 53330676293649)) (node (lf 125907840311491) (lf 1103503963892465676) (lf 125907840311491) (lf 125907840311491)) (node (lf 7181492323) (lf 828747003763834900) (lf 7181492323) (lf 7181492323))) (node (node (lf 42334217707533) (lf 1026906486007955484) (lf 42334217707533) (lf 42334217707533)) (node (lf 101166211170440) (lf 1008900880973905964) (lf 101166211170440) (lf 101166211170440)) (node (lf 1495239061920104460) (lf 1103500669249847366) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 13503521126143398363182) (lf 891802890870751264) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 14161191059) (lf 9328836666) (lf 14161191059) (lf 14161191059)) (node (lf 16174686383) (lf 1035926877456089140) (lf 16174686383) (lf 16174686383)) (node (lf 1080978823360118928) (lf 891787497707929608) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 16577847519) (lf 972878686393663536) (lf 16577847519) (lf 16577847519))) (node (node (lf 119309428007063) (lf 1080990363466727526) (lf 119309428007063) (lf 119309428007063)) (node (lf 12416622745) (lf 9150666036628746534988) (lf 12416622745) (lf 12416622745)) (node (lf 136354476007636) (lf 7674755336560062316552) (lf 136354476007636) (lf 136354476007636)) (lf 3244337))) (node (node (node (lf 7158066364012550996100) (lf 3539321) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15235113123) (lf 8412526031313100505116) (lf 15235113123) (lf 15235113123)) (node (lf 98531217821735768159698950) (lf 134702523695130) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9003074083391570215076) (lf 7969876226739257507860) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 7527046286980775231620) (lf 1026915282369413164) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 95668988559498) (lf 8486511174787770613804) (lf 95668988559498) (lf 95668988559498)) (node (lf 130306155323533) (lf 7305541231908302716936) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057660081) (lf 891820483057057824) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 117108257235091) (lf 1026926277485690944) (lf 117108257235091) (lf 117108257235091)) (node (lf 3557187619) (lf 9150666024534118629430) (lf 3557187619) (lf 3557187619)) (node (lf 48933972254741) (lf 6272640657369000624136) (lf 48933972254741) (lf 48933972254741)) (node (lf 3211529) (lf 1071965575314260038) (lf 3211529) (lf 3211529))) (node (node (lf 85232590957989897477251082) (lf 8855139800492854706200) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 532533) (lf 1117018059967332438) (lf 532533) (lf 532533)) (node (lf 999920078253867210) (lf 7305577262904345001996) (lf 999920078253867210) (lf 999920078253867210)) (lf 3227975))) (node (node (node (lf 10000375941) (lf 774702708119928856) (lf 10000375941) (lf 10000375941)) (node (lf 15369412773) (lf 9150449837458353291292) (lf 15369412773) (lf 15369412773)) (node (lf 5973352517) (lf 1103503965503078436) (lf 5973352517) (lf 5973352517)) (node (lf 1108016365720846502) (lf 7305658333195195957270) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1695883) (lf 981883680853491723) (lf 1695883) (lf 1695883)) (node (lf 1062946280693858444) (lf 1080962874132086836) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7449731147) (lf 7674512142180183867400) (lf 7449731147) (lf 7449731147)) (node (lf 2023603) (lf 7969786163542802956324) (lf 2023603) (lf 2023603))) (node (node (lf 7822230220957885309074) (lf 1026937272333533268) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 30239992635415) (lf 1035953265466703930) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232775720983) (lf 7453250292487068925960) (lf 52232775720983) (lf 52232775720983)) (lf 3195157)) (node (node (lf 86322065875085) (lf 864774695634288664) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819292335) (lf 1080989262411546724) (lf 12819292335) (lf 12819292335)) (node (lf 53332690034775) (lf 855760899175350284) (lf 53332690034775) (lf 53332690034775)) (lf 3375445))) (node (node (node (lf 1677795333) (lf 1035911486507892760) (lf 1677795333) (lf 1677795333)) (node (lf 15503646887) (lf 8855464061865049227292) (lf 15503646887) (lf 15503646887)) (node (lf 99740291233317385788735498) (lf 1103503966308384816) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1630363545429098570) (lf 101165404782618) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 5436088337) (lf 100064886734902) (lf 5436088337) (lf 5436088337)) (node (lf 11745452199) (lf 9150539922645040398388) (lf 11745452199) (lf 11745452199)) (node (lf 7583965263) (lf 8781325793804024987656) (lf 7583965263) (lf 7583965263)) (node (lf 16712130791) (lf 1071957877524906022) (lf 16712130791) (lf 16712130791))) (node (node (lf 819742003801809030) (lf 1117012563684425818) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 9076653869361651925142) (lf 8486529200181396406336) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973401625) (lf 1071957875511640072) (lf 5973401625) (lf 5973401625)) (lf 3244321)) (node (node (lf 4228112407) (lf 8486457120597125791768) (lf 4228112407) (lf 4228112407)) (node (lf 13624713411) (lf 1103490769484300296) (lf 13624713411) (lf 13624713411)) (node (lf 53332287299617) (lf 7969786150348663422988) (lf 53332287299617) (lf 53332287299617)) (lf 3277151)))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 1335429) (lf 1335429)) (node (lf 1335331) (lf 6641602571436743295004) (lf 1335331) (lf 1335331)) (node (lf 125907840311429) (lf 1103478675661520916) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369789603) (lf 7969687075554907602964) (lf 15369789603) (lf 15369789603))) (node (node (lf 81000833945388945089052676) (lf 810742494416699403) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 32438747504683) (lf 1080958476085575724) (lf 32438747504683) (lf 32438747504683)) (node (lf 121510062301387) (lf 1103503968992739416) (lf 121510062301387) (lf 121510062301387)) (node (lf 16175194287) (lf 891803990382395424) (lf 16175194287) (lf 16175194287))) (node (node (lf 12013756563) (lf 123154631229498) (lf 12013756563) (lf 12013756563)) (node (lf 16174686381) (lf 1116991671688314932) (lf 16174686381) (lf 16174686381)) (node (lf 5839167571) (lf 999873890375434248) (lf 5839167571) (lf 5839167571)) (node (lf 16510730430) (lf 7969876242132420296752) (lf 16510730430) (lf 16510730430))) (node (node (lf 119309428007049) (lf 1117019160754192486) (lf 119309428007049) (lf 119309428007049)) (node (lf 16711688377) (lf 1117009263874195540) (lf 16711688377) (lf 16711688377)) (node (lf 136354476007576) (lf 8191291192222633558024) (lf 136354476007576) (lf 136354476007576)) (lf 3408183))) (node (node (node (lf 2483101701) (lf 3383707) (lf 2483101701) (lf 2483101701)) (node (lf 10773132750418740527108) (lf 9150395794262824747036) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 126457663250566) (lf 16443179040) (lf 126457663250566) (lf 126457663250566)) (node (lf 7449927751) (lf 8191246162823429537812) (lf 7449927751) (lf 7449927751))) (node (node (lf 253963) (lf 1080958476085461003) (lf 253963) (lf 253963)) (node (lf 24741897609229) (lf 9150611975841031946284) (lf 24741897609229) (lf 24741897609229)) (node (lf 8117504253868195217548) (lf 8190984947447971807240) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507124760752) (lf 909835981346619424) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 86321931657349) (lf 1080969472745799744) (lf 86321931657349) (lf 86321931657349)) (node (lf 12148170899) (lf 1026926274868150330) (lf 12148170899) (lf 12148170899)) (node (lf 119311307530437) (lf 7231871349203642138632) (lf 119311307530437) (lf 119311307530437)) (node (lf 3178765) (lf 999917876880851032) (lf 3178765) (lf 3178765))) (node (node (lf 120407194820755) (lf 7084324427007554584600) (lf 120407194820755) (lf 120407194820755)) (node (lf 434205) (lf 136347495776342) (lf 434205) (lf 434205)) (node (lf 999919527894007962) (lf 8191020978444014092300) (lf 999919527894007962) (lf 999919527894007962)) (lf 3162443))) (node (node (node (lf 13221666949) (lf 83572212318232) (lf 13221666949) (lf 13221666949)) (node (lf 125906229436549) (lf 8486457122796149047324) (lf 125906229436549) (lf 125906229436549)) (node (lf 5973254153) (lf 1103496269055787046) (lf 5973254153) (lf 5973254153)) (node (lf 7584145509) (lf 972878684648833046) (lf 7584145509) (lf 7584145509))) (node (node (lf 1433759) (lf 1035926879402246196) (lf 1433759) (lf 1433759)) (node (lf 4228259887) (lf 8265006135112823734324) (lf 4228259887) (lf 4228259887)) (node (lf 14027448523) (lf 5682272789415183171592) (lf 14027448523) (lf 14027448523)) (node (lf 1108019663920054450) (lf 8191246171619522560036) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 47832447000599) (lf 1117009265149542484) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015777091763) (lf 1117019159478976570) (lf 105015777091763) (lf 105015777091763)) (node (lf 65426780905495) (lf 7010555456314998652936) (lf 65426780905495) (lf 65426780905495)) (lf 3227927)) (node (node (lf 120956816408724) (lf 7822284261949826400280) (lf 120956816408724) (lf 120956816408724)) (node (lf 35738356162593) (lf 9150666050922397696102) (lf 35738356162593) (lf 35738356162593)) (node (lf 12913148743045081579550) (lf 936825693675978764) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3490133))) (node (node (node (lf 10268844169) (lf 810733698323546123) (lf 10268844169) (lf 10268844169)) (node (lf 12416508069) (lf 1116978477548781596) (lf 12416508069) (lf 12416508069)) (node (lf 120410416439491) (lf 134704671424600) (lf 120410416439491) (lf 120410416439491)) (node (lf 16175177957) (lf 936833390257373210) (lf 16175177957) (lf 16175177957))) (node (node (lf 14026940557) (lf 1035927978913873974) (lf 14026940557) (lf 14026940557)) (node (lf 16040452263) (lf 981883681927544884) (lf 16040452263) (lf 16040452263)) (node (lf 7584096337) (lf 6493947543058389352456) (lf 7584096337) (lf 7584096337)) (node (lf 16577781943) (lf 7969930279830390702118) (lf 16577781943) (lf 16577781943))) (node (node (lf 13745439023113) (lf 1080987064931844192) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288719541) (lf 9150620994035402981440) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332287332377) (lf 7674701293364533772296) (lf 53332287332377) (lf 53332287332377)) (lf 3162407)) (node (node (lf 12819095707) (lf 981868287690981400) (lf 12819095707) (lf 12819095707)) (node (lf 14161600707) (lf 1103503963624030216) (lf 14161600707) (lf 14161600707)) (node (lf 123710025212121) (lf 7305766414088694906892) (lf 123710025212121) (lf 123710025212121)) (lf 3440993))))) (node (node (node (node (node (lf 286725) (lf 3309929) (lf 286725) (lf 286725)) (node (lf 18143888220177) (lf 8486484142194890063896) (lf 18143888220177) (lf 18143888220177)) (node (lf 1613893) (lf 1103472078054785036) (lf 1613893) (lf 1613893)) (node (lf 123709958095064) (lf 7674737324360576057356) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 352267) (lf 954848888546885643) (lf 352267) (lf 352267)) (node (lf 12416589989) (lf 8264952087519248678956) (lf 12416589989) (lf 12416589989)) (node (lf 981897982089117834) (lf 1103492972534120516) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15906480301) (lf 936849887898239002) (lf 15906480301) (lf 15906480301))) (node (node (lf 1204243) (lf 1116992772475125814) (lf 1204243) (lf 1204243)) (node (lf 11215908654132681342992) (lf 1008905279691817012) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 132506252353743) (lf 7674539163777948139528) (lf 132506252353743) (lf 132506252353743)) (node (lf 136905708437688) (lf 909828291207708714) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 18143619751945) (lf 1080989263955099748) (lf 18143619751945) (lf 18143619751945)) (node (lf 136902151184567) (lf 1035940071327055948) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510288921) (lf 8191237149027105013768) (lf 6510288921) (lf 6510288921)) (lf 3326247))) (node (node (node (lf 1597575) (lf 3506547) (lf 1597575) (lf 1597575)) (node (lf 11476967587) (lf 8412490002516081475612) (lf 11476967587) (lf 11476967587)) (node (lf 1026937276495052932) (lf 1103500665894404116) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 6778560549) (lf 936830091722489876) (lf 6778560549) (lf 6778560549))) (node (node (lf 95118293049477) (lf 864785695783780396) (lf 95118293049477) (lf 95118293049477)) (node (lf 90068884478223274941366282) (lf 864785693569187884) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 112713566560397) (lf 6051162634893771505672) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584211025) (lf 891809487940616224) (lf 7584211025) (lf 7584211025))) (node (node (lf 46731190542357) (lf 7114014731) (lf 46731190542357) (lf 46731190542357)) (node (lf 16174817457) (lf 9150539923744552026166) (lf 16174817457) (lf 16174817457)) (node (lf 14698586323) (lf 7010501413119470108680) (lf 14698586323) (lf 14698586323)) (node (lf 3227907) (lf 891820490707484740) (lf 3227907) (lf 3227907))) (node (node (lf 972878684850667656) (lf 6346382606463792283672) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 34638576050203) (lf 8855473099850629562452) (lf 34638576050203) (lf 34638576050203)) (node (lf 1558297154224275530) (lf 6051198665889813790732) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3211583))) (node (node (node (lf 2483200005) (lf 126452897726475) (lf 2483200005) (lf 2483200005)) (node (lf 99517413499043) (lf 85769020981276) (lf 99517413499043) (lf 99517413499043)) (node (lf 4765294601) (lf 1103475378200330276) (lf 4765294601) (lf 4765294601)) (node (lf 131407143526567) (lf 828747003898052630) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1187979) (lf 98959939239947) (lf 1187979) (lf 1187979)) (node (lf 97318390243469) (lf 864790088797077556) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 6124985639985762959368) (lf 1695823) (lf 1695823)) (node (lf 1666396739890462770) (lf 6494019616045590200356) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 117110136316053) (lf 1035940071326973963) (lf 117110136316053) (lf 117110136316053)) (node (lf 101716973740181) (lf 1008922871206674490) (lf 101716973740181) (lf 101716973740181)) (node (lf 121510330671253) (lf 8191102041038283653128) (lf 121510330671253) (lf 121510330671253)) (node (lf 3162383) (lf 7969885260326791331908) (lf 3162383) (lf 3162383))) (node (node (lf 981871590588432522) (lf 810731499703140376) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 96111964126363120197550110) (lf 9150666044325327929434) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101305045) (lf 828747003226963980) (lf 15101305045) (lf 15101305045)) (lf 3440973))) (node (node (node (lf 319495) (lf 83571944112152) (lf 319495) (lf 319495)) (node (lf 10846928735012479320070) (lf 8486484144393913319452) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 729097) (lf 1103489672254357546) (lf 729097) (lf 729097)) (node (lf 991335) (lf 7969876227838769135638) (lf 991335) (lf 991335))) (node (node (lf 1140957193) (lf 98963160465419) (lf 1140957193) (lf 1140957193)) (node (lf 4228243495) (lf 918833287144243252) (lf 4228243495) (lf 4228243495)) (node (lf 14966972619) (lf 828744803935240200) (lf 14966972619) (lf 14966972619)) (node (lf 2023543) (lf 855785095410728998) (lf 2023543) (lf 2023543))) (node (node (lf 84023517546408279781031942) (lf 126450683002891) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802102669463) (lf 8265096213702441074752) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973401685) (lf 8781442887394336833544) (lf 5973401685) (lf 5973401685)) (lf 3195163)) (node (node (lf 2214846491) (lf 9150449835259330035736) (lf 2214846491) (lf 2214846491)) (node (lf 12953567408) (lf 134699301470216) (lf 12953567408) (lf 12953567408)) (node (lf 15101321375) (lf 7969732107153134878732) (lf 15101321375) (lf 15101321375)) (lf 3359067)))) (node (node (node (node (lf 286739) (lf 3506539) (lf 286739) (lf 286739)) (node (lf 53328528777233) (lf 9150593950447406153752) (lf 53328528777233) (lf 53328528777233)) (node (lf 6778691653) (lf 1103489670241091596) (lf 6778691653) (lf 6778691653)) (node (lf 1859683) (lf 828744804740546580) (lf 1859683) (lf 1859683))) (node (node (lf 1400971) (lf 981870489734168604) (lf 1400971) (lf 1400971)) (node (lf 828759099600830600) (lf 8855247897879028072492) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 42336231399437) (lf 1103512763743715396) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856929839) (lf 7674737332057157451802) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10134659219) (lf 116553870163979) (lf 10134659219) (lf 10134659219)) (node (lf 106114751783085) (lf 1026919678201331764) (lf 106114751783085) (lf 106114751783085)) (node (lf 132506252353681) (lf 101164196823048) (lf 132506252353681) (lf 132506252353681)) (node (lf 2007261) (lf 7969903260431649685546) (lf 2007261) (lf 2007261))) (node (node (lf 84122774184073) (lf 1117018061242564708) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953526453) (lf 9150611993433217990732) (lf 12953526453) (lf 12953526453)) (node (lf 123709622493337) (lf 7969885227341442498568) (lf 123709622493337) (lf 123709622493337)) (lf 3309867))) (node (node (node (lf 1335443) (lf 3424633) (lf 1335443) (lf 1335443)) (node (lf 12013854883) (lf 810733698726395932) (lf 12013854883) (lf 12013854883)) (node (lf 5839052867) (lf 1103500666028621846) (lf 5839052867) (lf 5839052867)) (node (lf 1099008066820260036) (lf 936849887495585812) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 7526974222789667537028) (lf 981879286095626284) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 783720904639398026) (lf 9150539918246993887276) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 130306155323589) (lf 828739306377019400) (lf 130306155323589) (lf 130306155323589)) (node (lf 1657386792661942320) (lf 114361557975072) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 83418980732527781374738436) (lf 136348770959418) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1466419) (lf 9150611981338590085174) (lf 1466419) (lf 1466419)) (node (lf 14698569875) (lf 7674584199774221926408) (lf 14698569875) (lf 14698569875)) (node (lf 3350935) (lf 936857586492899398) (lf 3350935) (lf 3350935))) (node (node (lf 50031738740763) (lf 8412417942723020161048) (lf 50031738740763) (lf 50031738740763)) (node (lf 483381) (lf 1035947767908483158) (lf 483381) (lf 483381)) (node (lf 12765570287405265141786) (lf 828743704692031500) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3350935))) (node (node (node (lf 10000343173) (lf 702645113813434392) (lf 10000343173) (lf 10000343173)) (node (lf 11611185285) (lf 8486367050803601473564) (lf 11611185285) (lf 11611185285)) (node (lf 729159) (lf 1103490771363348516) (lf 729159) (lf 729159)) (node (lf 131407143297191) (lf 936831191234117654) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1695889) (lf 954862082686615563) (lf 1695889) (lf 1695889)) (node (lf 1062946280693907620) (lf 1026919677798334516) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 7449747535) (lf 7231790284410349322248) (lf 7449747535) (lf 7449747535)) (node (lf 2007219) (lf 7969759141945038684196) (lf 2007219) (lf 2007219))) (node (node (lf 117110136283269) (lf 116557292945492) (lf 117110136283269) (lf 117110136283269)) (node (lf 1098977826827436180) (lf 1117012562409111610) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9003002017000365523092) (lf 7010528434717234380808) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3293455) (lf 7969930297422576746566) (lf 3293455) (lf 3293455))) (node (node (lf 15944730714125) (lf 810731502924365848) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953575607) (lf 9150666047623862812768) (lf 12953575607) (lf 12953575607)) (node (lf 14832803997) (lf 7674539165976971395084) (lf 14832803997) (lf 14832803997)) (lf 3178833))) (node (node (node (lf 1368199) (lf 1026904286984699928) (lf 1368199) (lf 1368199)) (node (lf 15503515811) (lf 8855446047466539712540) (lf 15503515811) (lf 15503515811)) (node (lf 99739700883462732043010058) (lf 1103490772168654896) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 991345) (lf 7969885235038023893014) (lf 991345) (lf 991345))) (node (node (lf 2214731785) (lf 1116991672695062580) (lf 2214731785) (lf 2214731785)) (node (lf 11879702695) (lf 8486457135990288580660) (lf 11879702695) (lf 11879702695)) (node (lf 16040845519) (lf 7453160220494521352200) (lf 16040845519) (lf 16040845519)) (node (lf 7986798647) (lf 936849888703545382) (lf 7986798647) (lf 7986798647))) (node (node (lf 6715326495144419672198) (lf 136348770959446) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015642742935) (lf 8412724209487914467392) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526963769431) (lf 936849886690279432) (lf 66526963769431) (lf 66526963769431)) (lf 3326235)) (node (node (lf 2080595991) (lf 954846689658306584) (lf 2080595991) (lf 2080595991)) (node (lf 5033730115) (lf 1103478674856214536) (lf 5033730115) (lf 5033730115)) (node (lf 1843297) (lf 7305676342096147333132) (lf 1843297) (lf 1843297)) (lf 3490139)))) (node (node (node (node (lf 1106053) (lf 3309935) (lf 1106053) (lf 1106053)) (node (lf 87045020344130017658339344) (lf 8855473066865280729112) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 125908377182403) (lf 134700106776596) (lf 125908377182403) (lf 125908377182403)) (node (lf 7181459491) (lf 7010456383720266088468) (lf 7181459491) (lf 7181459491))) (node (node (lf 42333143932933) (lf 1035913685262712860) (lf 42333143932933) (lf 42333143932933)) (node (lf 101166882275464) (lf 1026915279751823404) (lf 101166882275464) (lf 101166882275464)) (node (lf 1495237412451287052) (lf 1103503967784779846) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16175194343) (lf 936838887815544864) (lf 16175194343) (lf 16175194343))) (node (node (lf 10403111059) (lf 119852807700491) (lf 10403111059) (lf 10403111059)) (node (lf 132504104607919) (lf 8855473082258443518004) (lf 132504104607919) (lf 132504104607919)) (node (lf 1080987069898670224) (lf 909801896485847048) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16577847487) (lf 999900284157935664) (lf 16577847487) (lf 16577847487))) (node (node (lf 101715094446217) (lf 1080990361923141643) (lf 101715094446217) (lf 101715094446217)) (node (lf 16711622837) (lf 981901273039814740) (lf 16711622837) (lf 16711622837)) (node (lf 123159866671256) (lf 7969903241739952013320) (lf 123159866671256) (lf 123159866671256)) (lf 3260721))) (node (node (node (lf 1089541) (lf 3187075) (lf 1089541) (lf 1089541)) (node (lf 8338730055520019054755) (lf 8486313007608072929308) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 113263053914246) (lf 1103489671180615706) (lf 113263053914246) (lf 113263053914246)) (node (lf 1099008066820014244) (lf 7453376399873705295892) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 253969) (lf 1035922479140667403) (lf 253969) (lf 253969)) (node (lf 1417261) (lf 9150593961442522431532) (lf 1417261) (lf 1417261)) (node (lf 121509793800333) (lf 7453115184498247565320) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507124990160) (lf 936856480001851424) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 99516339626131) (lf 1035933476472012864) (lf 99516339626131) (lf 99516339626131)) (node (lf 3959873587) (lf 954868679756480570) (lf 3959873587) (lf 3959873587)) (node (lf 1531272257522516036) (lf 6494001586253917896712) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3227913) (lf 936859785516154954) (lf 3227913) (lf 3227913))) (node (node (lf 85232590957989897410068490) (lf 9150287705672744402968) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 532525) (lf 126450951569494) (lf 532525) (lf 532525)) (node (lf 999920078253867162) (lf 7453151215494289850380) (lf 999920078253867162) (lf 999920078253867162)) (lf 3260743))) (node (node (node (lf 11074117765) (lf 810731504870522904) (lf 11074117765) (lf 11074117765)) (node (lf 15369281669) (lf 9150503880653881835548) (lf 15369281669) (lf 15369281669)) (node (lf 663621) (lf 134702523793446) (lf 663621) (lf 663621)) (node (lf 1071983720075411622) (lf 882806692101259286) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1302663) (lf 1008905281637974068) (lf 1302663) (lf 1302663)) (node (lf 1433647) (lf 1116991671687921716) (lf 1433647) (lf 1433647)) (node (lf 6375989319) (lf 7969660047360073564168) (lf 6375989319) (lf 6375989319)) (node (lf 1859795) (lf 7305793448880598712356) (lf 1859795) (lf 1859795))) (node (node (lf 7822230218758660702340) (lf 1035944471588290644) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 34638307581975) (lf 1080989262411497530) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106488855) (lf 7674611221371986198536) (lf 48934106488855) (lf 48934106488855)) (lf 3227925)) (node (node (lf 121506572230797) (lf 1026904284635545624) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819292319) (lf 1117018059967381604) (lf 12819292319) (lf 12819292319)) (node (lf 52232909938767) (lf 882782497342226444) (lf 52232909938767) (lf 52232909938767)) (lf 3391829))) (node (node (node (lf 9739988966106397196292) (lf 1080947482513244184) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127005875298467) (lf 9150611967044938924060) (lf 127005875298467) (lf 127005875298467)) (node (lf 113813212455107) (lf 134703329247300) (lf 113813212455107) (lf 113813212455107)) (node (lf 1630363545429098538) (lf 855768595756744730) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 5436219409) (lf 864791193073483830) (lf 5436219409) (lf 5436219409)) (node (lf 12819226795) (lf 98963160743988) (lf 12819226795) (lf 12819226795)) (node (lf 6510223437) (lf 693629111553441800) (lf 6510223437) (lf 6510223437)) (node (lf 16712130743) (lf 7305793449980110340134) (lf 16712130743) (lf 16712130743))) (node (node (lf 819742003734659206) (lf 1026943869403299936) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076626847213796245654) (lf 8855464081656258527296) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426882073) (lf 7231979435594699227144) (lf 66526426882073) (lf 66526426882073)) (lf 3277089)) (node (node (lf 6375596055) (lf 954846691000483864) (lf 6375596055) (lf 6375596055)) (node (lf 14161584323) (lf 1103492968507588616) (lf 14161584323) (lf 14161584323)) (node (lf 1585320401457315920) (lf 882806691430170636) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3318163)))) (node (node (node (node (lf 1597573) (lf 3359091) (lf 1597573) (lf 1597573)) (node (lf 2617548835) (lf 774704901707366428) (lf 2617548835) (lf 2617548835)) (node (lf 125908377182341) (lf 134702523645972) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007363) (lf 101165002129428) (lf 15504007363) (lf 15504007363))) (node (node (lf 81000834017446539126980612) (lf 810742500255236140) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 58827831877675) (lf 1116987273641410604) (lf 58827831877675) (lf 58827831877675)) (node (lf 130306155323595) (lf 5460866824533992112136) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040911055) (lf 936839987327189024) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161240211) (lf 125351036928011) (lf 14161240211) (lf 14161240211)) (node (lf 106114751766673) (lf 9150666023434607001652) (lf 106114751766673) (lf 106114751766673)) (node (lf 6107603027) (lf 1071931485487104008) (lf 6107603027) (lf 6107603027)) (node (lf 16510599358) (lf 7674737344151785357360) (lf 16510599358) (lf 16510599358))) (node (node (lf 828746454143238280) (lf 131948912394251) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 136902151184537) (lf 9150566961834990714964) (lf 136902151184537) (lf 136902151184537)) (node (lf 1117015867454554264) (lf 8191327221019652587528) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3424567))) (node (node (node (lf 4630585349) (lf 105562176487435) (lf 4630585349) (lf 4630585349)) (node (lf 10773348923200854310916) (lf 9150404801462079504412) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1035941177349128326) (lf 134703328296992) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449927719) (lf 7674755343157132083220) (lf 7449927719) (lf 7449927719))) (node (node (lf 385031) (lf 1080958477897957420) (lf 385031) (lf 385031)) (node (lf 26941055082509) (lf 8855473077860397006892) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707800064226900869260) (lf 8781280757807751200776) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132506990543024) (lf 936857579513495584) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 99516339658901) (lf 1116998270033264704) (lf 99516339658901) (lf 99516339658901)) (node (lf 12282388643) (lf 105560230330426) (lf 12282388643) (lf 12282388643)) (node (lf 117112149942421) (lf 7305658325498614562824) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195149) (lf 1071975470918910040) (lf 3195149) (lf 3195149))) (node (node (lf 711654513434574986) (lf 7822194189957278826520) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 368669) (lf 1117024657037197398) (lf 368669) (lf 368669)) (node (lf 15101305051) (lf 8781316788803793485836) (lf 15101305051) (lf 15101305051)) (lf 3195211))) (node (node (node (lf 13221798021) (lf 864774700399067160) (lf 13221798021) (lf 13221798021)) (node (lf 8412526040113556504708) (lf 954848890023739420) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 565257) (lf 1103500667102363686) (lf 565257) (lf 565257)) (node (lf 8121016421) (lf 999900282413105174) (lf 8121016421) (lf 8121016421))) (node (node (lf 1695903) (lf 1035926877187244043) (lf 1695903) (lf 1695903)) (node (lf 7449485359) (lf 8412580087702768582708) (lf 7449485359) (lf 7449485359)) (node (lf 14027448519) (lf 675614713043927048) (lf 14027448519) (lf 14027448519)) (node (lf 2040053) (lf 7674755351953225105444) (lf 2040053) (lf 2040053))) (node (node (lf 47832446984211) (lf 119855827861590) (lf 47832446984211) (lf 47832446984211)) (node (lf 101717107957911) (lf 136347495776314) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511432038939215151174) (lf 7231916385199915925512) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3277079)) (node (node (lf 120956816408716) (lf 864774697110732824) (lf 120956816408716) (lf 120956816408716)) (node (lf 106115691389105) (lf 1117024657037197418) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025195727) (lf 972854491231813644) (lf 123710025195727) (lf 123710025195727)) (lf 3359063))) (node (node (node (lf 684626317392527492) (lf 810733704162213916) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11208532105) (lf 9150666010240467468316) (lf 11208532105) (lf 11208532105)) (node (lf 8043708269824413548682) (lf 1103489673596534846) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175177933) (lf 972862187813208090) (lf 16175177933) (lf 16175177933))) (node (node (lf 11879456905) (lf 1035927976698888203) (lf 11879456905) (lf 11879456905)) (node (lf 16040583343) (lf 8855419039062914973748) (lf 16040583343) (lf 16040583343)) (node (lf 6510223377) (lf 828747002958528520) (lf 6510223377) (lf 6510223377)) (node (lf 2039929) (lf 828759099868315690) (lf 2039929) (lf 2039929))) (node (node (lf 48929945346069) (lf 1117015861950873696) (lf 48929945346069) (lf 48929945346069)) (node (lf 12416639157) (lf 1116998268758081600) (lf 12416639157) (lf 12416639157)) (node (lf 8120901717) (lf 7305793433487435923464) (lf 8120901717) (lf 8120901717)) (lf 3211559)) (node (node (lf 14966579355) (lf 1008889885857857560) (lf 14966579355) (lf 14966579355)) (node (lf 15235342531) (lf 1103512759717183496) (lf 15235342531) (lf 15235342531)) (node (lf 123710025212113) (lf 7305793435686459179020) (lf 123710025212113) (lf 123710025212113)) (lf 3490145))))) (node (node (node (node (node (lf 155659) (lf 3391851) (lf 155659) (lf 155659)) (node (lf 35736342732825) (lf 8412724187497681911832) (lf 35736342732825) (lf 35736342732825)) (node (lf 5167947843) (lf 1103475376589717516) (lf 5167947843) (lf 5167947843)) (node (lf 123709958095056) (lf 7969885229540465754124) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 614411) (lf 954848892238331932) (lf 614411) (lf 614411)) (node (lf 11879620745) (lf 8412526040109193527340) (lf 11879620745) (lf 11879620745)) (node (lf 1679437) (lf 1103496271069052996) (lf 1679437) (lf 1679437)) (node (lf 1080994217999302828) (lf 972878684917268506) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1543675923) (lf 105557411708939) (lf 1543675923) (lf 1543675923)) (node (lf 11216124826914795126800) (lf 8855446060660679245876) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 132506252353741) (lf 747672307484590088) (lf 132506252353741) (lf 132506252353741)) (node (lf 1121531563521802424) (lf 936849888971980842) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 48930482233365) (lf 1080989262411497483) (lf 48930482233365) (lf 48930482233365)) (node (lf 12416639129) (lf 1117004865827684428) (lf 12416639129) (lf 12416639129)) (node (lf 66526963769369) (lf 8781532959386884407304) (lf 66526963769369) (lf 66526963769369)) (lf 3162411))) (node (node (node (lf 1204363) (lf 3252619) (lf 1204363) (lf 1204363)) (node (lf 12013838499) (lf 8486276978811053899804) (lf 12013838499) (lf 12013838499)) (node (lf 8412670172895966150788) (lf 134702523662358) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1603336999258325028) (lf 972858889278324756) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 112711552835717) (lf 918828887084204043) (lf 112711552835717) (lf 112711552835717)) (node (lf 90068884532267569981440010) (lf 8855301941074556616748) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121509793849485) (lf 6124949611188743929864) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584210993) (lf 936845484885409824) (lf 7584210993) (lf 7584210993))) (node (node (lf 46732801155093) (lf 131950724382778) (lf 46732801155093) (lf 46732801155093)) (node (lf 16174686353) (lf 1116992771199778870) (lf 16174686353) (lf 16174686353)) (node (lf 14295916739) (lf 7231862342004387381256) (lf 14295916739) (lf 14295916739)) (node (lf 3260675) (lf 936856486981271620) (lf 3260675) (lf 3260675))) (node (node (lf 972878684850651272) (lf 6641530511643681980440) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 32439015923739) (lf 9150621005030519259220) (lf 32439015923739) (lf 32439015923739)) (node (lf 1558297154224275482) (lf 6124985642184786214924) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3244351))) (node (node (node (lf 4630683653) (lf 131950455947275) (lf 4630683653) (lf 4630683653)) (node (lf 125905692565667) (lf 1116978477548388380) (lf 125905692565667) (lf 125905692565667)) (node (lf 5973352519) (lf 1103478676735262756) (lf 5973352519) (lf 5973352519)) (node (lf 127008828350631) (lf 101165136347158) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1187975) (lf 98965375107124) (lf 1187975) (lf 1187975)) (node (lf 130304007577741) (lf 954862082686664756) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465227) (lf 6272559592575707807752) (lf 5436465227) (lf 5436465227)) (node (lf 2023669) (lf 828755800930730020) (lf 2023669) (lf 2023669))) (node (node (lf 99516339626117) (lf 1080976069815566412) (lf 99516339626117) (lf 99516339626117)) (node (lf 101716973625493) (lf 1117009263874179130) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002018649834406084) (lf 8781397851398063046664) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3211535) (lf 8191246189211708604484) (lf 3211535) (lf 3211535))) (node (node (lf 1286173) (lf 7084360455804573614104) (lf 1286173) (lf 1286173)) (node (lf 11732417495893667069982) (lf 9150612004428334268512) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15101305037) (lf 7010456379322219577356) (lf 15101305037) (lf 15101305037)) (lf 3457357))) (node (node (node (lf 581639) (lf 83568655269899) (lf 581639) (lf 581639)) (node (lf 10847144907794593103878) (lf 9150566931048665137180) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1663051) (lf 1103490771766001706) (lf 1663051) (lf 1663051)) (node (lf 8121098341) (lf 8191237156723686408214) (lf 8121098341) (lf 8121098341))) (node (node (lf 2214731789) (lf 98965375500340) (lf 2214731789) (lf 2214731789)) (node (lf 7449468967) (lf 9150503893848021368884) (lf 7449468967) (lf 7449468967)) (node (lf 16040714443) (lf 7010438362724686807048) (lf 16040714443) (lf 16040714443)) (node (lf 8121147479) (lf 882806693175001126) (lf 8121147479) (lf 8121147479))) (node (node (lf 100615582834835) (lf 126453166162006) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015642841255) (lf 9150539929242110165056) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526426882133) (lf 882806691161735176) (lf 66526426882133) (lf 66526426882133)) (lf 3244315)) (node (node (lf 2214846487) (lf 7822338305145354944536) (lf 2214846487) (lf 2214846487)) (node (lf 12953518256) (lf 1103472077786349576) (lf 12953518256) (lf 12953518256)) (node (lf 14967070927) (lf 828753600296828940) (lf 14967070927) (lf 14967070927)) (lf 3391835)))) (node (node (node (node (lf 548883) (lf 3539307) (lf 548883) (lf 548883)) (node (lf 53330676293661) (lf 8855464059666025971736) (lf 53330676293661) (lf 53330676293661)) (node (lf 55531042086981) (lf 1103490769752735756) (lf 55531042086981) (lf 55531042086981)) (node (lf 6913040483) (lf 7674521155976508391444) (lf 6913040483) (lf 6913040483))) (node (node (lf 1663115) (lf 981870486713761803) (lf 1663115) (lf 1663115)) (node (lf 101166882275492) (lf 9150395803058917769260) (lf 101166882275492) (lf 101166882275492)) (node (lf 44535388872717) (lf 1103492972668338246) (lf 44535388872717) (lf 44535388872717)) (node (lf 110620845065368920025317422) (lf 7969885237237047148570) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10403094675) (lf 116557561364538) (lf 10403094675) (lf 10403094675)) (node (lf 132503030849709) (lf 8855464075059188760628) (lf 132503030849709) (lf 132503030849709)) (node (lf 1080987069898670284) (lf 855758700152094728) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1941725) (lf 882806693846089776) (lf 1941725) (lf 1941725))) (node (node (lf 101715094462601) (lf 126450951569419) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115288703129) (lf 8855473095452583051340) (lf 106115288703129) (lf 106115288703129)) (node (lf 136903762026649) (lf 8191246156226359771144) (lf 136903762026649) (lf 136903762026649)) (lf 3178801))) (node (node (node (lf 1597587) (lf 3449251) (lf 1597587) (lf 1597587)) (node (lf 15235080355) (lf 7084360458003596869660) (lf 15235080355) (lf 15235080355)) (node (lf 5839118407) (lf 1103503964563554326) (lf 5839118407) (lf 5839118407)) (node (lf 1099008066820260004) (lf 972878684514615316) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 7527046280383705464964) (lf 1008900883859898412) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 95669055742090) (lf 1116987273641639980) (lf 95669055742090) (lf 95669055742090)) (node (lf 114912724033677) (lf 7010393326728413020168) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507192107217) (lf 118759604551712) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 86321931657363) (lf 105562176667712) (lf 86321931657363) (lf 86321931657363)) (node (lf 3691421747) (lf 8855473083357955145782) (lf 3691421747) (lf 3691421747)) (node (lf 981901281160872082) (lf 7969732104954111623176) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3514795) (lf 972886383511928902) (lf 3514795) (lf 3514795))) (node (node (lf 85231410240267290920763402) (lf 8486204919017992585240) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 483373) (lf 1117012562409111638) (lf 483373) (lf 483373)) (node (lf 122610245001371) (lf 7010429357724455305228) (lf 122610245001371) (lf 122610245001371)) (lf 3547567))) (node (node (node (lf 11074084997) (lf 702645106632753163) (lf 11074084997) (lf 11074084997)) (node (lf 15369347237) (lf 864776897476165660) (lf 15369347237) (lf 15369347237)) (node (lf 5973270537) (lf 1103496268921569316) (lf 5973270537) (lf 5973270537)) (node (lf 135805189808295) (lf 972859988789952534) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1302667) (lf 954862086377865268) (lf 1302667) (lf 1302667)) (node (lf 1062946280693907596) (lf 1035926877187293236) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5302214727) (lf 7305577260705321746440) (lf 5302214727) (lf 5302214727)) (node (lf 2023651) (lf 7305703376888051138596) (lf 2023651) (lf 2023651))) (node (node (lf 6641530511650192507012) (lf 116554004594699) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1098979476296204436) (lf 1026943867054456890) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 9003002018649834291348) (lf 7231889363602151653384) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3326223) (lf 8191327255104513048646) (lf 3326223) (lf 3326223))) (node (node (lf 18143888187405) (lf 8855247886883911794712) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953575599) (lf 8855473108646722584676) (lf 12953575599) (lf 12953575599)) (node (lf 14832738461) (lf 7969687071156861091852) (lf 14832738461) (lf 14832738461)) (lf 3244369))) (node (node (node (lf 1630343) (lf 1026904287253135384) (lf 1630343) (lf 1630343)) (node (lf 12282355879) (lf 9150593952646429409308) (lf 12282355879) (lf 12282355879)) (node (lf 99740291179273090748661770) (lf 1103496269726875696) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1621361844068073572) (lf 8191246163922941165590) (lf 1621361844068073572) (lf 1621361844068073572))) (node (node (lf 3288473609) (lf 1116991671687872523) (lf 3288473609) (lf 3288473609)) (node (lf 12819243183) (lf 954862084163272756) (lf 12819243183) (lf 12819243183)) (node (lf 1712209) (lf 7674521149379438624776) (lf 1712209) (lf 1712209)) (node (lf 7986667575) (lf 972878685722574886) (lf 7986667575) (lf 7986667575))) (node (node (lf 711652314142883974) (lf 1008926172358901850) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 7010591510958326464662) (lf 8486511185782886891584) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287348761) (lf 972878683709308936) (lf 53332287348761) (lf 53332287348761)) (lf 3178785)) (node (node (lf 4228112411) (lf 8043735262827291246616) (lf 4228112411) (lf 4228112411)) (node (lf 5033746499) (lf 134702523547656) (lf 5033746499) (lf 5033746499)) (node (lf 53332690018337) (lf 7969759128750899150860) (lf 53332690018337) (lf 53332690018337)) (lf 3539291)))) (node (node (node (node (lf 1138821) (lf 3342703) (lf 1138821) (lf 1138821)) (node (lf 87046200935750735069642768) (lf 9150620972045170425880) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 125908377247941) (lf 1103472078591655956) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504023779) (lf 7305604288900155785236) (lf 15504023779) (lf 15504023779))) (node (node (lf 42334217805837) (lf 1035913683047514123) (lf 42334217805837) (lf 42334217805837)) (node (lf 101166882259080) (lf 1035922479140782124) (lf 101166882259080) (lf 101166882259080)) (node (lf 1495239061920055308) (lf 1103512763877933126) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 132507192058031) (lf 101166210138144) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12013723795) (lf 119856096297018) (lf 12013723795) (lf 12013723795)) (node (lf 12953460909) (lf 9150620987438333214772) (lf 12953460909) (lf 12953460909)) (node (lf 1080987069898653840) (lf 936823494652723208) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 16040845503) (lf 7305793455477668479024) (lf 16040845503) (lf 16040845503))) (node (node (lf 119307280490633) (lf 1117019160485757030) (lf 119307280490633) (lf 119307280490633)) (node (lf 136901614280857) (lf 1008922871206690900) (lf 136901614280857) (lf 136901614280857)) (node (lf 1117015867454554264) (lf 8191264170624869285896) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3309873))) (node (node (node (lf 872488965) (lf 3219847) (lf 872488965) (lf 872488965)) (node (lf 1351717) (lf 810733701947621404) (lf 1351717) (lf 1351717)) (node (lf 1035941177349128326) (lf 1103490770692259866) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1892455) (lf 7674737328758622568468) (lf 1892455) (lf 1892455))) (node (node (lf 385041) (lf 1035922481624170540) (lf 385041) (lf 385041)) (node (lf 26941055131685) (lf 8486529189186280128556) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886822541) (lf 7674476113383164837896) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507124990128) (lf 972885277557686304) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 117108525670547) (lf 1035933474257109003) (lf 117108525670547) (lf 117108525670547)) (node (lf 12282405043) (lf 981890277923356730) (lf 12282405043) (lf 12282405043)) (node (lf 1531272257522515988) (lf 828753600028393480) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3260681) (lf 972888582535184458) (lf 3260681) (lf 3260681))) (node (node (lf 120407194837147) (lf 6641602569237720039448) (lf 120407194837147) (lf 120407194837147)) (node (lf 532509) (lf 1080990361923141718) (lf 532509) (lf 532509)) (node (lf 999920078253801626) (lf 7674512144379207122956) (lf 999920078253801626) (lf 999920078253801626)) (lf 3293511))) (node (node (node (lf 13221601413) (lf 810731505138958360) (lf 13221601413) (lf 13221601413)) (node (lf 125906229502117) (lf 8043735265026314502172) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436383241) (lf 1103489671985922086) (lf 5436383241) (lf 5436383241)) (node (lf 1108012517094375590) (lf 891813891356016662) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1433735) (lf 1026919677798285323) (lf 1433735) (lf 1433735)) (node (lf 3288719403) (lf 7822284277342989189172) (lf 3288719403) (lf 3288719403)) (node (lf 7449731143) (lf 8191020976244990836744) (lf 7449731143) (lf 7449731143)) (node (lf 1859763) (lf 7674728330355460833316) (lf 1859763) (lf 1859763))) (node (node (lf 7822230220957683957892) (lf 1035944469373550603) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11437512784544503578646) (lf 1117018059967332410) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 47834326425623) (lf 8781415865796572561416) (lf 47834326425623) (lf 47834326425623)) (lf 3162391)) (node (node (lf 121506572181645) (lf 1035911484024504344) (lf 121506572181645) (lf 121506572181645)) (node (lf 864796144030826654) (lf 9150666049822886068324) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 105784551419033653416149022) (lf 891789696731185164) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3424597))) (node (node (node (lf 9731907717) (lf 1116976279532273688) (lf 9731907717) (lf 9731907717)) (node (lf 8486322024707295297670) (lf 8855473069064303984668) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410416455883) (lf 134703463465030) (lf 120410416455883) (lf 120410416455883)) (node (lf 1630363545428901930) (lf 882790193923620890) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 9731940489) (lf 1008906381149601846) (lf 9731940489) (lf 9731940489)) (node (lf 16040452267) (lf 1080962874132316212) (lf 16040452267) (lf 16040452267)) (node (lf 7583965261) (lf 6125012661583527231496) (lf 7583965261) (lf 7583965261)) (node (lf 2023655) (lf 7969876236634862157862) (lf 2023655) (lf 2023655))) (node (node (lf 1253401) (lf 1035951068658057312) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651826838) (lf 9150611986836148224064) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510288981) (lf 7305766411889671651336) (lf 6510288981) (lf 6510288981)) (lf 3326241)) (node (node (lf 6375858207) (lf 8855392002071987912728) (lf 6375858207) (lf 6375858207)) (node (lf 15235326147) (lf 1103496267042521096) (lf 15235326147) (lf 15235326147)) (node (lf 1585320401457315872) (lf 891813890684928012) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3342687)))) (node (node (node (node (lf 1138823) (lf 3391859) (lf 1138823) (lf 1138823)) (node (lf 2885984291) (lf 7084324429206577840156) (lf 2885984291) (lf 2885984291)) (node (lf 1026937276964839618) (lf 1103486372243030036) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15504007331) (lf 855765297221861396) (lf 15504007331) (lf 15504007331))) (node (node (lf 81000834017453136398098442) (lf 819749699509993516) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 58827831894059) (lf 8265006130714777223212) (lf 58827831894059) (lf 58827831894059)) (node (lf 114912724082829) (lf 5534653800828964536328) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040911023) (lf 882798990016725024) (lf 16040911023) (lf 16040911023))) (node (node (lf 7748434236364146507923) (lf 125353654517818) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132504104607917) (lf 1116992771199549494) (lf 132504104607917) (lf 132504104607917)) (node (lf 6107619411) (lf 6125057697579801018376) (lf 6107619411) (lf 6107619411)) (node (lf 15973728446) (lf 891817192172601406) (lf 15973728446) (lf 15973728446))) (node (node (lf 972861642219094152) (lf 136348770959466) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 16711622809) (lf 9150593983432754987092) (lf 16711622809) (lf 16711622809)) (node (lf 1794139) (lf 5534689831825006821388) (lf 1794139) (lf 1794139)) (lf 3506487))) (node (node (node (lf 1409392645) (lf 112159246352395) (lf 1409392645) (lf 1409392645)) (node (lf 11611185315) (lf 864776894657544220) (lf 11611185315) (lf 11611185315)) (node (lf 5436399685) (lf 134703462531104) (lf 5436399685) (lf 5436399685)) (node (lf 6912794663) (lf 7969903248337021779988) (lf 6912794663) (lf 6912794663))) (node (node (lf 647199) (lf 1116987274648551468) (lf 647199) (lf 647199)) (node (lf 97318390292645) (lf 9150666019036560490540) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898132620) (lf 5534689829625983565832) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974931) (lf 972886377069330464) (lf 974931) (lf 974931))) (node (node (lf 117108525703317) (lf 954875280248963148) (lf 117108525703317) (lf 117108525703317)) (node (lf 12282388627) (lf 1080969471201902650) (lf 12282388627) (lf 12282388627)) (node (lf 121510599237829) (lf 7453232278088559411208) (lf 121510599237829) (lf 121510599237829)) (node (lf 3244301) (lf 7305793463174249873470) (lf 3244301) (lf 3244301))) (node (node (lf 8043492070650799079562) (lf 8264916047727113371672) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1564735) (lf 9150593986731289870426) (lf 1564735) (lf 1564735)) (node (lf 14832853205) (lf 675616912067182604) (lf 14832853205) (lf 14832853205)) (lf 3260747))) (node (node (node (lf 1105927) (lf 918817895927611416) (lf 1105927) (lf 1105927)) (node (lf 30239724199971) (lf 8855392004271011168284) (lf 30239724199971) (lf 30239724199971)) (node (lf 729169) (lf 1103512761730449446) (lf 729169) (lf 729169)) (node (lf 843877) (lf 7305793441184017317910) (lf 843877) (lf 843877))) (node (node (lf 1695919) (lf 1035926879670681652) (lf 1695919) (lf 1695919)) (node (lf 3154468903) (lf 864790091615698996) (lf 3154468903) (lf 3154468903)) (node (lf 14966989007) (lf 6124994647185017716744) (lf 14966989007) (lf 14966989007)) (node (lf 2007269) (lf 828755801064947750) (lf 2007269) (lf 2007269))) (node (node (lf 84022336846697872777953286) (lf 123154362794070) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015777091751) (lf 1117024657037197370) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511432038939215151126) (lf 7305703361494888349704) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3293463)) (node (node (lf 990878240020267148) (lf 8412580072309605793816) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115624272048) (lf 1103458883646619656) (lf 106115624272048) (lf 106115624272048)) (node (lf 15101321435) (lf 999876089398689804) (lf 15101321435) (lf 15101321435)) (lf 3408215))) (node (node (node (lf 1138699) (lf 85765799510027) (lf 1138699) (lf 1138699)) (node (lf 12416589991) (lf 810742494819418156) (lf 12416589991) (lf 12416589991)) (node (lf 927853687049044106) (lf 1103490773108179006) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16175177901) (lf 828753601236353050) (lf 16175177901) (lf 16175177901))) (node (node (lf 14026940553) (lf 1035927979182309430) (lf 14026940553) (lf 14026940553)) (node (lf 1450033) (lf 9150566944242804670516) (lf 1450033) (lf 1450033)) (node (lf 101553901350691461298487312) (lf 7010456377123196321800) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 206716307161176) (lf 7305703380186586021930) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 18143619768329) (lf 1117015860944044043) (lf 18143619768329) (lf 18143619768329)) (node (lf 101717107974297) (lf 9150666030031676768320) (lf 101717107974297) (lf 101717107974297)) (node (lf 5973385241) (lf 7453367386077380771848) (lf 5973385241) (lf 5973385241)) (lf 3227943)) (node (node (lf 12819095703) (lf 1035911484024733720) (lf 12819095703) (lf 12819095703)) (node (lf 14161633475) (lf 1103463281961631756) (lf 14161633475) (lf 14161633475)) (node (lf 123710025179345) (lf 7674728317161321299980) (lf 123710025179345) (lf 123710025179345)) (lf 3514795))))))
set_option maxRecDepth 524288 in
private def p29355 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ac0ba40ad811202b2055c089015502c604480b082df01ac0b7462d8dbe18b231ac6df0c6918c636f86308c671b7c319454f8dc2153a2a5c6e10a95151e37085468a9b1b842a6434b8dc60d2a1a7c6e3069d0d2637183488e0f1b743834f5b81163d6a0dfc08b037d06f604581bc8387022c0e1443980de10e221dc06f087541ee37987029f2b0fe47ca4f5580da3d5283cc2fd206141de3b982148f0f1e1c15250758d021c42839c177204140e681c8074a077020c08481c9035d4086086817180d605c2804c0ef204105ce03581729fb70b6c07883db06091e2680487888f531a1425c478b809601a47ed4437804200bc21b476981061da22eac5d50f520f2221ec06f08791da60da82a70f161da23d5c7f50f551e0e81d87828f831eb43e04ffd8e761d8e41a87629fc73f8c14e8ffc8bef004c2fb8782a0e3041c0bc815ea0df00bc00c84249ed302347b44f7380a23dca133c06504cd1d2e1d78a3e80fb01a403e40c38e96030a836c06506aa400a835c10109ba0382834c10120cf137c0705019a0320272832c31301c1418e042902693eb27d410c504f87de413a801d0030185418616f8fe2a0bf040482e47b18f621ef641b87bca0bb023417580e08903023c240432186420382802c0c3200a0582242c08f0909416e03682ed01c1416611d83b30609415e1aa8ff0a0ab0d548135053806e02723a7c74f01854146030817f02c1413e3388472a09b0f0410a4a5d82fe29723a2c74501853f9e7f382668f531ea4061481f9072207c362504980c24122825c7350f25412601d8074a08f05fc07682d91fe141160308fdca01f0f6c1844ff180c2403c3fa878304ca00340028ff0a01f018439c875f201d400e80182688f531d2c40987a89feb004c0618ff50e451e363fa878ca087043481f42bf844a0afa820c0df0a2940fe035820102dd1ee63d687b8a07b1eac81dc7f50ed5406680c80c28e8f1d1c0614ff7874a030c7fb81ae936302344d842bf811a0afc1585039a056085281bc7350e7d0a8e1d282a2a06b147c2e985a6a06702141514f9d87562b4252ec06101da079c10a815f13eb1d6c3b9478b90261e2a3a1c78d0fea1d0a396c72d0fa126c611582f305651ca639489cd15de049451b47298e52048c0938a5c8e5327d409489b08bef1fd439445178a2e17da3f3c8390fcd20b6417882c8e9b1d3406147d590721f523c3c7871f3a0c123a9c753106e1cca818c4e101c1405607b9014a05f01ac0ff836102d940b6110864104d51dfe413877ea0571dcc39ac8270e6940860329020a05305fc10a502780c6030c8028164a04b2d641d68b14a0471e248048306a04300e403a473d906e1cf27efcfdf060d404e04280650442404c152877d203f20dc3c45003a0061dfa80ec0652025406e0f281cb0186026c80cc745106a1cea80bc0e9057a0c1a80ac089009602aa513ca27146a08e4538472d81861cb43a747498e92030a3d9c8270f65404e1108266a0230fbc2ac8432a01f01d4001815ea01b0264182900b8e7a402641b8790a00f023c26d80e08f2f1e5c061475b904e1d6a802c75b2007209c3a447978e963e5c0af472b8e561e5a3abc8350ead4006031803b01da05fc7eec07501863f743984fff90261da27fecf9f06093fee0f6815e8ef720d43bd4765906e1d927fcc08d05ea08941594ff78eca3fd641b87469fe71dbc10b41c1811607023aec75d10261e027f8c15f00ea3fbe3ab88350e613fb63b88feb906e1d4a7f2c08d1fc93e4e0478f929fd31cac3c148079072201a7f3c78301861cac3a64fe585ea0aba7f1c22104c93f861828fdf81861e3c7eec8350e893f6e07b807c9fb3094c7d241c581160712117c6950e3508b6116822f0db53f5e37887058dba0e6c382472f8a6e1f6c37f872f10613f463718fd09fab1bd436e83850e093f4e37584310ab93f4619b834a9f9f2a841d58a949f9b1b7438247038dba1c0a7e5c22700653f263eb85369f8f17d43ea88390ff13f162e0871086af056c1ab482190421b123ebc82f0fad3f0e378871a8f431fb43ff87a09f831f4c3f2c83b0fc93efe2ae8fbd8fa61f7641d87dc9f770f9418ac329062a03827dcc02d005e18827dbc5cf014607727dac6ef0ade056c2af4fb385e60ab27d8c6cf0d92162c3814517905a20bc3fd450f8a1e033428b4faf8dbe18b438785469f5b15947d5c51b0a693ea600c802f08413e9e17a82ac9f030fe47c04fa58dc60e341a44fa39f4636642248d8c9f47117c2268d8a9f430c1c7cfc77b1f3b20d43c74f9b819203342f54f9989d208042f5443580de10d23dac7b51f2f204c3ae422981a603640194227844e08a436d4f9580de138c21a4f9389ca12127c8c6b50d7a0bc47c7c4ed01c13e362e384be8e131bcc3844f8b898e13fa7c4c5c709853e1e34287109f0b1b7437887069f07137c28a4f81811e138c23e4f7f8bfa1c427bec6e304a618d27b8c08f07e63dc27bdc4dd1ef301bc1f884369eef137428a4f7580d2137421b4f7380d203fc03e4f718932136c23e4f6f89ba10d27b6c25b049200ca2c3c6e90b0e1bfa7b5c5cf0e213da617b82ae855708ac1554f678d963d963428f638b8e1c427b0c4690b553d7e3268f549ebb04740ed4f5b823a06fa7acc6e90dfd3d5e293852900653d5611582f304ed3d4e2e9851f0b493d4627b84fb1711) (ReplayFast.packedGroup 6 0x44348918718a21b15b44bc85df221a16cc23b89950d420bf438e91238d8e1bc48918998a21b15b44bc85df0da21c7438c82fd221a11dc350510d8ada25e42ef86d10e3a1c6417e86890a32444c4ab8087010a263c350867709c2202430187d70ac214d4202910d0971444e4ca91130de219b44cc51238e221a043338982a23f13dc24951138ada25e42ef85250b661c7438c82fd09ce1a82490c083010e16ac28f89648d87020c04385bd0b8a1b0a3f7c39907cd1b0e4b8910912ad15b688991210ada020c04380850fde203c40687a30f921fb449089710b5216ac2e886c30e3a0efc1d44921810e02042e0911f12891fbe4c7856d0106021c04286770cf21a2436087190e3617441df912312e216a43f787a307530ea449051238b86225c1d88920a2431c4437188dd075a248288fc4f5092544763e387eaa227444c4ca88fd8cfe23f288dc2250559444e8899118a223021c0409110a23344644c1868311f944664c79115810e02148855113810e020440687c92226443634288fd916a0ebc490456d91fa259437889990ada1b94043808112421bfc41587bb100e44341d791151329445e18b83e0a22b22d43429113928a444627c849291fb259437889990ada1b943638083222225c481a88fd0fd1444649087110b860ec444b48fd905a1bfa3d0c083010e021438c871b0ba2177c1df83cd12e2259447e89210a3e0cd41d487a10b59443e26f850d01c1443604380850cf6260c4c7910b8c2219e2884c51d0b551ede03287b70f663fa43a4800904cd3ede2e78fb701c2441e04481dca20b015c05643c9874a0f22412c481090a0fcc7c447b580c6156441287b502c9440e0e78098878b0b6c1ed874d0f560f12880c5c903c137668808d1501ca3762880c0ed01ce32d287fc5bd0b8e06fc00c80aca1fb012c05650fb85e21ac487cc4e10d4143de34284c0a15f02648578216a1eb046c0de50f387b607a481c50f183e60d540af50ef837a070408e85b2854b0adc10f82a48bef17dc13350dd82e243747b750ed83fe05ba875c6010e2143a635885148c93167c2f546438c86192436d50e78c6e10ea872c5cb21c71b8438850e18b9a1c4286fc6f90e3143761ae836507fb0ff41fd86da9fef02141708ff6a1b70fdc21050d9870e0f5a835c2c720d5435e3ff87e90b49435634c8718a1a714742d250d18ba6085a867c337069143361f88f6ea1970f741eb4ff38eae3fca847c2df0442021403287490efe423a864c4b10e21431e3598710a18b039401b8074a187080c1eb50c18cfa1c4285fc3a503de06ba85ec2ef040641a27c7c2031f1d42ee07e807ca17305440ac8111069142de0868174a0f307fc0359078a16b05bc859c02f086942c610b809b215f1cf43b84f8f85fa3e3a856c4e9087542ae3aa873ea05740ac10b50a987e2429e2748434a0371d543ad901a891f123c04d50a5884a1a047c650a382c23e5c00950a189ba144284fc3f1086942761f88420a13700c421150998dba1c427d0c2d90c7a1a9c7d08266a12f15640b250958e8a3fca849c02d04b9424609a82410065420e84183d6a11f09941a883d6a11b07fc0b9508b85921c42844c5cb0e21421e113825ca10b013c03e508385fa1c62840c4dd087941c606f83d6a0d712cc057502389d60382152c2d720460a92829c7e30d89414608581e50e7e1d043ad877502be08541a883d907ad413e39a8074a08f03ec25780aea05b0fc42124787810a0adc10f8786a03704b42b2816087ef0fdc1fa86daa0330554809c5cd03b940460748041057a4032807c17f1ff50dde1d6812a86df0dbc36983769fc701947f1478785ae1e1a806c0812019400e04090189fcf01947f3500180ca400a41dc0e7203520e6026807c906f079c80042a3810a0a8a41ac2db201d20be043904e904f019c816482589a24042411c1e720e12086037906a9037079c828481783ce411a40ac08120a5204e16f901280eb018403a41af810606ba132c06504c90276040809c854b021415241b1810606c20dac08303690266040809888df021c237443380ce10ca0d9c083036509ae032826a84d30194134416580c605920b0c06302c1058e031816282bf018c0af446d810e11b2238c08708e1026e040809a813f020404f480389f21242153c085054d11ce04384728fff20bc41047e1905e1f823cec82f0f391f0e41788028f7720e43e14725904e1c923aac8270ea91d1641a87448e4320d439047af906a1eea3d1c7af0f451e663d787988ffb1ffc3fe47ed8ffe1fb23f1c7ff0fc51f6e3ff87da8f931ffc3e4480b9036202a3e3c81b0f8d1c9e41d87268f5b1eb440b47f78f5a1fda3e8c7ad0fa11fd63fa8814900b1fd440247f390261fca3bac8130ee91c8e41b87228ef320dc3bc46c5904a1b1240ec8230d891c9e40e86c480271c9c00947258e4a004a391c72300251c863908012a07303b40309038a0ff01840f280ef030a00e40e49038a0fb0bd4159506180ca41827fdc10b00c63fea81dc1e520753ece0468fb29f4f02347d347098dba1c227b7c06f1edd3dde07f8f7688fb023c23e40b3811202ca057c089015d18be36f862e869b1b8c1a64f5f80da3d7a23fc08f08fd120e047848284ef01b413b42b3811a0aca156c08d05590abe04682ae8557023415542b1811a0ac22a4c6e10a9105b6035816c82eb)) (q (ReplayFast.packedGroup 6 0xb7c135519780b6108a155c2ed05820aaa409c1d302b10c0e043867104423f9c13388130f0a0c0c3d6868ea32b1b8c7c351938a12181a8c8c1dd2202043c0e2518f89ce100423f518d879a0e041f1518b80d601a40cf51898d2a461e37b8718a30b1724303518386fe3f428c0c6f9079a1c728bfc1dd03b6014c057517b867604e41a64fb78d16184c3394e7580ae02ca722cd371dce1114774491b803e246c3cc89270686093c48f86670cb624b470a89229237007c044808d1ce9245e487801e92270224046868304ae0b42487c089011a0c5c485c24b05952206125834e9067163c383401f906639144969179124e0d0c47986e91146007c37f8667123e0ef41dc8881118e45ac45a891b029615e4487401f91460ef4440916b123620c43fe89270b06007c48b8912803f45ac48d80d301a2033c00f808b0bea13e47db890aa2f30c941a183e6922f17442e99167122d429604780890056005c85284ba906720cc7229176845f1bdc1174deb857a37aa783c29d1e0d45c60908536a2cf023c04585c30b6d39161a18e1f8de23f3270ac6f31f9920ce1d788329c27171c70a48a98d8a1f6c29a48878cf61c4243cc2530dae3e92419c89f10f222a44438832915f387470981cb1b5922b62de9178910f1ba48b588af0af21bfc41587d5110d21e644f834322ca459c8b88863115a022c4298e1f10f206ac72288ab82b622aa70fc0890116077c0a58e1ea2e3459c044808b076221e409f81dea2cf1734419c3b110f10d0e1cd916722fe0d0c419838d1c3f0eb444e4e158cfa45ea443c089011607740ec85c30242221c45648338f3219b41c683ad11d5161e12782ca868745fc451839b22ce23cc1a1858711011e66044808d063e387a2c3c38d1c290d0e8b59171123608dc8c08121068e231c19783430f3220cc2c3839910b54606044808b03b145fe1d7838d0772231a8bec4d30d261fd43a6517b811e022428384bea2f3023c04585df0b6d45ce36b834c919f11a42d2457b8af6221e28e853690c7023c04585bf22e5215e44388cf10ae04a443148cf824a048c467488790a221f4093888686af1bbc1ab5167a2ce24b28bbc3af118145d62348678a03302240138017011640640ec5167871a459a8b9c5250b7145c6044808d01160b448b1c70f03b939d618b82ca9c3f19fc1674dd384960b426e3cdc722c6387c0e68dd29b8f371c73a516f850e0f9a8b6c515097d45ae044808b0b9207728b4c3ab1279459e1d688f0a2cb009c06781749b9b073c0e48dcc8d5b0bfc3564e158776231a6e3ce15039e371a8b1c1c9039636ba6eec1cd1bb9458602b80ae846308c411986da8f63133c1f784330f6211ca8afc065043a1c828aec4d307de1904219515b821640128acc08709a21d120fbc2e503ee1d222f9c0e901e2328a2f7c5ef0be6366a8abc0f9058202ba8aac1fb0379128e2e384a30e21454e275843aa2a32dcc1da8ab68c4f18443134941881210344a0514f8fae20228a6c0370916026a8a5c5a108d91d0e15c8742a29301640aa474381321d0c81951479ffe1d0404d514585de0f5a8a1d04f0e7d450604682f501c144fe083810b1b4144f6679867119d940160319004a2770174019478985ae0c143c49032a27307e408a8174a233138c88c513783f60bd41eb51358bea1fe43ea84430a7144ce16380f9015d255e2e78956a263144c303512f87c644bc1f351138b8a444a897d0bd0c1544b628d85630a6d44ae2c88f84a25317243025127862e0f9a892c39b1f09448e1258348a24305141c7834aa23f17143884159821e06f20a9c1590032054a88cc3f90879444e305860507ce42f41f144298cf61af220fc41f003a10a2886c4a508513f2607d80ae93331b5c319498f8b7e14942a449838a4a15324bcc6df0e2125c612b834c92af02a40f04945871e0d3a49bc3250d6d237619283de916b094c1a748978dc61c42397c5670e5d21163fc85f4901f186c01947a390621bfa3d0c083010e442428e8fc90fd11b0e19283e68d7f1b7c83a46778ff21fec3ea882d0a6e1afc37f45ad8c361864019456d8a4a16ca1d4c6d10b650c86190912107521fac405911886430c841d487eb0f8e15b44bc808701021c3c2e485c70b8a225c4a28957092a101420789830ada25e41db83bd077624dc45a88dd0f42095c367863286430ea43f5880b0d12263c04380850ced0c3e18783208753020c04387a30a320ea42d5897087530ea42b689790b5a1e8c36887190d321b0c422807f0a56203c2db847f11fb141c303480f8da21c6438e81fb13291e8e0418087101e255c884897111fa225c1d4856d12f216b4361884500fe16d40db89950e321b1c3d149958d361a6407089658a1a181a490c69b01c123f63d186e307762372407c6e10f470ea42b689790d8623f438846c182960d32352c13f0a9116b604180870ba2177c4b889650a3e16b21d4c9950ada25e436180870102021449089710bbe44344a283a90b661b4438c8689131e19dc40687c9223d0ea688689452226255c2b689790bbe26540438085131e0ea434484e70cee1a8440482fd105a1c7437286f112ca26642b386fe8753020c04380850e321c7c37286f1077e25944cc85670d4a1e8c37f882b100e19e436083a88f97094c1a446a5810e020404287cb101e124c3528676a21b15b44bc85df132a) (ReplayFast.packedGroup 6 0x172c292854d082e01a40368cc500de333c3a989358c7e26044cb4353913217b40ae865904c201bc03483531b1635a447d920f1b1922662f68e5686a7057444c83528a831a24037806d0c7619544388211126e24d21a9c2610cb20d4c89a921102ba01a469791f30b3a150490288fb21c5361e2218d869a5f03640638069004236645fc8d2f0a2223ec1a39089229144d6908865904c2057406c80c700da01a40cc8d991a86145428884430c7e360c3a98997226a260420b8954a42301a432c8d6f02ba110c8ff8d6686a719641a9520d8c2e18ba1a9c35311f603640638511046e01b4034829302ba4834907c1990b3a1b8476049818cca19ac4c0520d80d24834388844d17f1483601080150b96173c903920b804200540aa815124131b8c7b5435384c20574034920906a63662904c06904c235b40ae91f3240b110c6c0483b810620ea82bc7bd0ef923b617290569133160c2bb858512b221dc0a2813f11da0eec44c4e5581b2031c0378f4d0ea6145232cc6591caa09848e0c0d9018e01bc228846508ba47046498f45240a3d328e0c15d00de47cc0cc8c831e8647042ce52078726055a32cc4510cb1481628888fb237d196613080d9018e01bc71b8c230a2223ec22e91bf1c61195632c86cf0ca939560378e5508a238aa72bc15d06a539560ae806b240a05dc2c28e57088a481c2ce85431caa05fc75452079cb605fc757520582ba01bc0358069240a069443b858308a23cba902c15d00de480e2c98543240311742288f24a157431c14a426182ba01bc034844904c235a423091d71e5e42ac71591ff8a86164a855c26100d201ac090819d215547f609685310b2542ae224806900de09846b4846123fa3cba73cc0372286026a6e5c4b70e21251e0e790aa908f211c73c81cd1bad211e0e781c91b95098623182608d2305fc75945218dbe1c44340867b128d13f6037806b1c9605ec711426182ba09841a9c5830ad625aa130c4fb09ea1124034806f1b1e211c0368d3d00d633ac27884fd02ba036406a805f004a36348ff81770332333c689810703ce480c2c985eb0b3e14942df854d24021e5c3a487470e9e0d4c1aa87bd0f5a35dc38b8d910d221a4c3098261235e1484392846d007e362465984a508fd4806036806f00d2480469e520380d201bc0358ceb03ce041c0368d3d200a480617382e51b221c5c6bb484780d201bc5f98087010620fc4238d891a0619f42d791e8a3ff01bc22480691b1a47f60ae859aa3f714942f551f9843a46b28fbc15d0b2547d601280150cfa19ec21151f38332150c2ce47538dee1d4a8f8c1990b3547be06c802511e947b61f7846ca3d71904349515b83da456a8f4c0d500423dac0df43778a3a14d43e987e50b4e07241bb903aa3cf16fc38848bf917e23b411c898aa3cb32846618c9d03963302650cca11946073467a4ca1839e072465050ab813642ac09648f58cfa11fa46dc06f00d211246b4485980de01a42248cce90ab0e2446d415d9fae21540ae86f11f9a118c42e885923c6056c1c488f4a3c701bc0358069089233aa42ec06f00d2112468948559c3e0e7c7eb885d072a21528f0c67b0c59477e28d8fd2a3bb0c7c1f351db8b82225a8ecc06f23b2112c22b8e30a3b301bc0348ccf087e3332723c06b00d2391a8ebc44b08ae3c928eac6830e2139b6037806b089639b40bf8ebe84c7412439882630e89474e1cf8f84a3a315dc2b2895ea39f473c2b9858512bd473e435856b10c94736378870282bb1bc40ae87029c8f38747238cc900d601a40bc8ce49c8f01ac70e80691a19387670e817f030a383270ece1d02f6391a8e5c26b0eba059244acf6b11294726677817919a53f1606c80c70a2223ec7e251c191f63b062a087109277114476049318a22422447dc0d9018e145433e851091ef0e540aa48db8dea3f320aec6f1236e387c1ca87052392236c0ae8e1f07121bc438288f511ee084437880d9018e01bc035806912be056c6778ceb0a2a10c43a9897691ef1bc470f87050712236c47a815d11ee24d4037806b00d224bc0ad91c091ef1bc438291b30ea624c4334893a91eb23dc10888f491b7057406386f11c3e0e2406c806f00da01a46838d171a2618fc46d88fb0ea6145246dc6f11c3e1c140ae80691a3601bc689806d1a0e18fc0358cdd072a0d5468787170cb2236a0aed1b702ba16528e4c85d10ab0ecc42a51c782fe061470748db926a0ecc46d415da36e031c3788e1f0e0a0e2436e80d902ba145428891c58cfa422242cc95f042224ba3a9c06f00da1a5432c415d8a6201bc035845108ba39ac75e8f4301da05fc2a1886b10ba21644328e37041e057401c812d0ea601d28e1d1b3084947062188ceaa37f12ac38851bd90e246cc43651bb8b861c427e3cfc70a69395e037806b00d2395c6b4817f1d5546e6438843110c92666341825713320d228dbc6f1236b0e7c7e651b380de01b48d8c6170cad46be37590531fa546b616c8fe6a357046c08881daa34707e47fec19102dd123e07581f1039a16842478ffd234546a610e91a785ce099a2a5c01d004a00ac0188f570a954696275843ca34704240e681b08ed71be438d4743874a0ae43b581af000600343a1476b8ed63ffc3c687410546001404c51a18b4206d23a1c2d70e85467e0f6810b02c9467603181f50e99466e20086daa333))) (q (q (ReplayFast.packedGroup 6 0x1bc01280150e1e14fc21085c70956170425091e90bde15147968f2b1d0216844b785f11d5517be034870f004a005429f842112ea17048f484a10956171c6b68d6b19fa16844b785f11a1915163878025002a0e5c29f842112ea17048f484a109560d4c035844b1cb23cd474285590b4225721cbc0d9018e009400a8e550a8a0e5c2f785f9095610842e285108bf301bc03485f91ad2116c79245f9889e11046b345ef872e151472a806f00d238bc6b78f2f0d22111479443979caa009401080150bde171c2e485c508420e5c2fc8157072605421cbc021002a19dc0ab8151072e25644a6857d12d519de03780690cee333c22d8e308cef113c2208ccc8bdf151472a80d9018e01ac0348511095617bc2fc819f239d17e6037806919aa38e42228e328bdf3954387854501b2031c288870d1f8a47a425885cf0b9612ac24384ef06a601ac0348021002a482c0ab8177072e0e3c44c85ef0bf2156467884451cc917e64af894d111225ac4978677041e17e244cd1d112b225322f7c06f00d2363475f8e071d1e03b444c45459caa0d4c2e8806f004a008400a8951126e18248eb85ef23f63d3475f84571cda17c47a2886b0a8a10842e79206a3f701bc03591d108b611847a18e6b0a8a154c4a651f381de0b643a290050e62000c03a51f192ea1c4249bc06f126e47c471c84611c6d47c62278e418896390249bc06f00d224dc667495180de25448f8844f08963ce28f8cf2f08c23cb28ebc06f00d211447d14e559caa0d4a7a7c45d08ca3d1272ac06f1e9e25d472a90e388a2324c22d8c829e9f1744388860511f619622f7c5d100de01ac0348d131b1a17bc675855312bd196632c845121c5196603780691f450d4e32c845106a523561108fe686a70d4c32c806f1c7623541a986591e9e01bc2fe91d7192611748e08f44a03b0b7c80e51d788ca19628e0c711226b036406384ad23ea144a4acc5710aca25627a7c06f08ca3d3a871c06f1c7519661a9806f00d219647d14d9d8b8e10824a8c06f00d235a46b784471ad9196646a83530cb20364063806f00d236742898951089a11645f990e31af91e463bc8790a1c747d47bf4951818e036428985fd00d22fe40378d8d0e2247d44a85089802a3f24793c67f0e2136761a9806f00d236747938f4792a23632798c77f04cd3c9e6ce806f00d23ae622684591af9399e1eb8d769cab01bc0348bf917e611045f84d9d91aa0d4c32c84ad1efe25d601280150dc21b7c2124691804a0054255854508411966034806f1b1e11346ce435391aa19640378069004a00541a986910bfe35c46c78199088625d24a0c543128125d67338d848d2319641a989750d21254e76d87109283482c2a18eda927f250449f840b12a525d60348025002a11242218d811cf235b2348c3530cb201bc0348025002a362c6b4819908aa399c6be435388ba235432c835300de009400a8e550bfe17ec34881990b1a25d42128edb12f11a4646a83530cb239542ff806f004a00543488e6712eb475c79346918cb223541a98e550bfe3ae42fd869112ea150c037846308a23d0a4bac0ed00de01ac010801502aa05443718347038e1c4476d8f310896397c4ba8ed49e6303b40358e631dae25d60f389749db7009400a84250d02108275cc06f004a005475c8e791d5a112c7554eb99d66112c75a4e55804a005472a8eb91db6399e2a184251cce108276dc1991d6139e62a1842508420664733c68124153956348806f00d6008400a80ed08a23d1c7988e6f0a8606640f3815502a20d1c0e389751db51afe0128015084a1afc2104975a0564122348c025004200540bb86910a86109421081510dbe1a047b5469180de01ac4ba844b0d22397a4bac9751cc605fc75a49758bfe399c0bf8eb891ab196446a89751caa057403491ff23e2395e2218d669cab0574037844b2382480a4bac8d508a20d4c0ae897d21c60364063806f00d21d4c28a8fa292a3110c6c148d586a605744be806f00d225d446a89510afa47dc6c6845d1e8923564ba865900de235423191c12401235632c88d502ba01bc03491f11ad1235603780691caa23546c64e5592ea036406a80c700de23547a78f4508ae3d3428885cb23f6151a4bac35302ba25f432c8e791caa25d4277815d12fa01bc03489510afa164c72b4e5586a605744be908912a215f42c9815d12fa3954871c66512ed42261a9865902ba25f473c8975882e19ac4ba48d586a605744be86590b1221ac09f814511220eec46a4e7981b2031c0378069004a005428884210a8639e422f8e3b1b1539e606c80c70a22009400a84210a8601bc0348e579b1a38ee23184651e99196603780690cb2333c71d84631c6d14e63ea85389c7719641a9806900de333c71d80d9018e119471c85ff02ba25f428a8d2f8cca1d4c4bb465988a2196244cc1cb1cf119660348cd70cb222640ae91cf0b36335244cc06900d632fc6618997113233524cbc1810aaa219249bccd5088e334a32cc069198601a466b806b033e196444cc5ff113119660348cd706a6036406a815d1086257c2f58593086214942df89770a9a196444cc85919a519660358069197e079c0368cc501b2031c02f85150a221a8c34a8499095e33646688c9d05ce039c8be435381b2035406380690bda098432c815d11320d4c6698cd719aa145428885930bd6) (ReplayFast.packedGroup 6 0x13ce0378c3709b10d4e0378069060601ac5f98ceb020e0d4c42f8d8d1a2605e40f381610eb61dcc27988431b16180449880e712d124c630085ed00d201bc0358ceb03ce05e45f98217039e25a2421c5ed00d201bc0358ceb03ce041c0bc81610eb61dcc5f980d5018e00540798217038e073c0e48cb31a0602b405590ff1f0d13ce034806f00d633ac18183531a26079c083817902c21d6c3b9875f0e561d644988d8b01e6098410b81c7039e13cc65942618be20982279c0f300d201bc0358ceb03ce041c0bc81610ebe1cac7cb806d1a7a031c02f80150156255c6a88951058213ec2798d5f10860b64061495781e601a4037806b19d6079c083817902c21d6c3b9806d1a7a0354010808505be40142788217037a0724681493180d201bc68980d9018e144428a86a31262255c01f8047196612bc6be4957890e1cf4034806f00d633ac083806d1a7a017c4308cb3095e35f424f89511b1235441f6890092a3031c00a80ab056a01b403780691a7a0b046af82d901e20c1a430c1cf10c124c6243873d00d201bc0358ceb1a26041c0368d3d0242035c02f8023038e255c43a8cb3095e127c6be8d89008e0fb448082ad1aa1240604282210e4521d601f886181ce026a42fc06900de01ac675817d0ac20484290c19f10c90d4e034806f0a42362c1a9845f1b191cb601f81cd02591afe3aa8766891f009400a85c51b390d4e034806f060601ac675835302f2344a1a9c48f0a420d4c35f85c50b1601a403785211b162fcc388872d10be13dc43a91f523de35f42448d888e5b21dc33e866d10e91afe034806f17e621842e389531c55123e034806f0a42362c1a9830301b203540638025004200542c685910d7e17ec2de85c70b92363c0df842108fa02b46818d7d1b1232cc023848e8d7f01a40378d6906a61484396860700da01bc0348d3d00d633ac01280151c56108449886650cda264c1c3865512021c5c35f472d80d201bc5f9872d126f171c8604871839e42c2396c025002a1084715452186a617b4034806f00d633ac5f983030242036401280151a2605e40f3872d0c0221c42c685910a42141c21090891afa32cc02381cf01ce085c3b8847f0e7a3624246809a8a4303640638513090e24c4335866d0a422612498c06f00d22fcc4d0866920ea262a438c06900de35a443888770e02162c430850710ea198c33491bc90c321840378069004a005442f8421081235f2438c6650cda21c43a988748e5b01a4037806b19d636340cf85530ae215946c7887710c217f438186d10a91150601f84a181ce251a1cbc62d0daa15321a9c06900de0c0c6b4806b19d60e5c6c684a101b2031c28888fb06a6164c2e58bf30e210d4e1cf8352894301a403783031ad20d4c1cf806900de362c68985410be2128235fc3551aed15060ae8261094325f43368d2f12f50e5e2a9856b0ae205744be435380d201bc0358ceb239e36342cd815d06a6362c68981790be221aa1a9c06f00d2473c6c6859517e60364063893086070364063806f00d20d4c1cb84a10d7e0c0c72a851111f624dc4a885410e5a333a2a0c8fb01b2031c28a806f00da01ac03484d50886333469d8ce9033207d42ac863f1a2239946ae86b10caa361c2a089769ccb18fc16c80f10f6e10cc005801123591cb60cc872c926f1afc250806f00d224da72ac4a10d7e38aa718c06f00d2344468b843f1a2538ae037806912c725744b18d7c9acf10fc6a0496f9aba10fc6b143038d7e1284037806906062564689496388aa362a4acc06908863442181c6bf094201bc0348303126f395c6b44303926e1afc250839706a601bc034895112b2258c6be806f00d211546c5830312d332cc26cce070e210c0e034806f08aa362c0f580e700861c4406b806f00d2008c4b486b30cfe1abc8f78d5f055a36446c482d91aa2136431e830292d3036406b80c700de01a402f80230a26121c342849d055a36246a884d105be400c15c82bb1abe0a146944963872e128435f895906a624dc2e8806f00da25bc3038d670b16253431f855912c625ac32a866d0d5e25a2703c0d9018e12cc84485129acf128435f80691ace110c6664d67872e008400a819902aa0e542cc4cfd81b2031c289867b127d256601080150c0217142e48959033205424b7c3970d7e2544388495f80d601a4674843f19dd2576224920492b301a48ec8cd292a301a401080150dc61b845f0819902a9253603580691283110c67449378d7e1284037806d00d234f42218d3a8d7f117435f492f86aa205a47bc17f205601d244cc73100e9027615e809c8d7f1144250806f0d7e21662318f428d7f01bc25084511e4a0e5c71880d9018e1afc28888fb00de0664641872d9d82482a35fc06f0942114479283971c6206640358e5f00420054759817f0d7e21dc2c588f68d7f1994336866b10e221d443686918cf619de30b862c8a8b156443244a1872e1514250845100d2009400a84210a8614fc4ba88592382334a250c4a1072e19dc0cc89408cef19dc2a2845100d225d46699135237d19de22485448bdf1cb427f454580de01a42a285ef0bf338dc2318cce8bdf12841cb8025002a39e22a2c3970a8a18042f7454581b2031c28884ab0bdd12864ba84a1238215122f7d13523e115161cb806f00d215142a18cc91c56112c71645458d7e12864ba839706a6)) (q (ReplayFast.packedGroup 6 0x32aa26cc1e7020e01b403480f110e2329c4a38cba81af079c03680691a7635746c282d901e2156426a900480470d4c247888d042a20f445f81770606041c06b806d00d2017c01184d91a2a34fc6bf8d6103ce0fac02380f105b210bc39e8723120208746a98d2b055a0ad41619103196921060f380f1200913661a9848f111a085441e88bf02ee0c0c06c80c700d21364420851111f6130438685cf0b82172c8f48ca112a205742ac888892a3164c247484182ee01a430085ff0b1a21040f381f51a352106420871107de133c4a88487088601b4034805f1a7634444ab8cb092a301b40348cfd1a7634446ae8d850ab23992420c0690e161b7c5f884c1127d1366267810700da01a442085ff09b22fec5f28be917da251e0fa855901e20b64802484181b2031c28888fb096201a44a38710907f1b8436e8592907b20f40438069107e12c424f84b317ea1c4241fc0d9018e01a4288883f0b1a1364420840917e120f60408069088632c2217c759085e1d1a10ac353111a254403488bf12de0b6446d8e3101e2079c0bb8303020e017c4bd821504c208644b48399107908564a882d91c6203c40f38177020e03540348021130a43c43ad8773042a071c0e481bd1a0926160348e3102ee35ec1cc81e7020e017c41e896912fa08524bdc069111a22fc1a9896f11b638c41ed83d912a20b6407881e702ee0c0c06a802112f610fc1308d75130a085c0e381c9037a34024c2c1e7020e01a402f877312d21d6c04280831046353c680898186a244da4bdce3107b601a44bd8d7a92fb01a401081c703924554682497b87b2035c06a90d892ef041c3a2875123f925a63b9876f0eb61d14217c42f02c122fe446848f11b60d4c45f8e2a92a301b40348d671a7522fe034894712621ac4036806f0caa1acc1cf831b050a0e4c31a80690886260445f8d269263036406385130a2a24c43008f86928f110c5f8493181ae031c1cc832a912703640638025002a14442c6842090b325d4449437790c2251c26783ef0e7e1cec3aa875b0ec61ebc42f837708d9213629786da891f22342474521839e07246e7448f8606123c1a9817d0aaa048403580690a41123e1818353024201ac0348931033e123c2178864891f24c40348303024201ac0cf8d1917f201b46a1835301b2031c02f848f0886360c42c88931b2a32e41f78957039e121c42691010a21123e0348303024201ac0cf8d1906a6366421f82611b0621ac247860a926301a418181791a31236e18181211c8e01a4446893111b635b2498c069111a0d4c72b8069111a01b45f780d9018e25442558931215614524abc03f0102041c0f3886101ce1cfc39d875b0e4a1d1412f815e92a303640638511126301a4035888d19ca0d4c1818121033a34344cb88651ade15642ff8d70912744d406c80c7095e14442478710911b11441a947e3804a005425a87e290bf07d42ac816090b3009400a84991ee2263c210465983ea057a27ec45d10b113ce142862e880f1174641435386a60c0c03784f31d561964752840709fa01bc61f80d9018e11942318ebf1d7a136428844fd80de217a203c06f00d6392c083806d1d36048427e803900be009400a8dd70102039444688930e7e026c24382851d26412410e87330e463fac203812d1d6623de2988420912701bc6eb80e5024213f44a8488d80de071c4468846912307cc476488d804203540de4659860601bc279835301aa008432c81c7111a06f4423488d86060d4c279806f0cb2071c09084fd00da3a6c80487390e560b6407780c7002a02ac15a83b70609217e231845d1d7a12bc759465980de01ac7258107024213f40368e9b20121ccc7f5873d01de00e4096853108c63af432c845d1d6519660378025002a108424384af0136375a279c85f09e509862f6826089e722342798353060601bc796806b00de39ac0f38107030a03b401c865900ea23dc39985ed1fd604b42988595073e164a446c4f3060603540378021038e072442f81bd1d19217e23183528fc714fc21047a38dce15743f187a29087098444845fd83ce03b447b44f39086079c035806f03d639bc615835306060614034812110be3dfc2ff85fd09e6067c70381e11099217e035806f030a03b401c80d9018e1444243845d1cbe01d425787331b821cf4430484386a60c0c0c280ed0072036406a80c700de0084421851111f6121c42f888d11261c442e785c1095606fc423845d1261254601c904e9263035c06a806f00d637f472f8e8910c2041c828873f1e7e1d6c8784893824201bc03586df0e1a25d46158c83181e078408381cf128e1034449488d81b2031c47d851100de12bc25887110dc21b74641845b0b26324a42fc0d9018e14441a9806f060601b442f8de9095e117477a485f80d601bc0368e53020e316406c80c70a22121c47d818501da00e40e78861128e1cfc3a085310eb6406c3ba881b1df2085c2c9815d0ba61c447e285cf1119210e1a98303030a03b401c885f1085136630084d890bf413c3b948438bda0d4c181818501da085c279c0d5038e0084037830306a613cc42381bf0b7a073c421913508ba37f2421c06f181e1c42279c1c9038e01bc06a80c70042005405685c7095e13cc0df884319061362421c0c7002a02b424f85c700de116c42186cb192617fc2d94843818e005405685c709b1) (ReplayFast.packedGroup 6 0x22560f891a0912700fc88142a385c20a8a41ac0f1106920be267882e904f0b8c4134861807e2182419c39d1065223608a91a28be703bc2f94889871a22d243bc0fb20d52056072881490eb04f48c1480d87e61532249c493101a21b2438c4ed05ee0382406c3b9101a21d4043808110ee22ec33d8871116121de43a808701021a0c33f8871130d20364ce867f11711f261df83e48d5b13e42fa467987660eb4483449390da124c1d689248b531c7c1f286890d59124e1d683b909261a0c4504493875a21d40438081010a21dc33c880d0f921fb4888849309de16a448c870f0c0d16a61d68083010e17442d489190bbe245243bc611123921d643a86830d0221da43ac87512861a141dc88b090eb19a443a88890cfa0ee445d488990ea21de1dc88a690eb19fc342894890db021c040886d11d219f433d88e51196235c438d115101a1f24205849490db19a446b868311360ebc462486b8de61c12432c3cd0ed5217636b865690b305fc476484382e642dc0d3483d81f602c2411c2b71fb5204611091988fc70eb41d589c68ec301640ab475187760ef454745218a42377473e47218b8a1522380c1010c1117de33486630cda2f422a2cfa308a238ea26cc1910f15128610e82e504c9123e07b90fc885f14942da43778c3e00ca1a9c22b1f650c0e86f83d684c31724793415d844609da06cc057015501ae2b4856f0aea2e7a012c05100f9008e32091a6802b0d4c011801508a201ac034844d19e10056035806900460d4c00a845119b900561a9845106ee008c1a9830302420364063806b00d2009400a8261193e073c217851102ba33bc21088430a7e0782217c303004601ac0348261193e073c1bb8353024210b44218cef11f610bc2558940885f01a40358be30e2110b62e781e084c301a4011806b06a60984034806b10b225021bbc35308a20ddc035806900460d4c5f190eb226a25321bbc06b00d2008c4468261a3c633ba0aec06b12be11142258e6280470d4c228802281ab172c2a6402386060d4c06a802302f22562011c023091e0d4c130815d0b35098606a8023091e0d4c034895d10ca17fc2ac84431b09097e34086df1ec5035e28e853481ab0354011848f11b60d4c181825f01ae05ec0348261226a345a130c17b04c214fc8f8426192ea009400a842508423b6c13091b30e021662130c06d00d2098431f8d0684c32554092889481af008c247835301ae09842c5815c84c3236c24780d70e02008c1a98025002a098212fc023091e097c2f6859b04be17b4181817900460d4c0aec54502b9097e18181790046123c46d8353004a0054435825f0e02162c130d1c32371097e181817901af008c24788770b32035c01184170cd621b206bc02306a6009400a842323721bdc8d940d588920d4a060c1d1042d017e01f8870808b1df4133402386a60c0c46d848f111a008c06b844902ee041c034805f004a005412f8425084614c42c6858f090e0304130842d1b26345c04383ef01aa02dc0788d63050a34b431f8045043a17da06ac1e707de133c043810700d203546b182851a5a18fc022821d22be3f9c3a882e5025a25f46bd40d583ce0fbc267808701b20354034805f05b2210421785590f7a0ddc6cd442d82ee097c0128015084a16342c780c104c2108c243810701b20354034805f10b232d46518087099e0fbc26c81e7195603c416c8841085e15643de8cbb06ef1924236426180da01a46a08859194d030600a80250846121c2128531020e01b4034803f0182128468340c1807e024400a80250846121c06c80c700d2017c0608d171a2a145426786a304c20ddc68585f30ec207d40f681f31a3633d468787e30e2e20448f58d1c86ef01bc03686b10caa24d2130c2d905ce342c3588d1c84bf05dc083806d00d2017c012801504c2020401f83771b26350468b84cf07de079c0e780e70182121c21085310b1a163c09689770ea21d5c390825f10450dde1308975080a05dc44984870956105c216803f0ac2041c0368069107a341c69f80e706ed20f6048806900be03046858d150be60b64267876103ea346c2ff91f68fc7008439e809b038e45523b0c05f018200fc0488081020e01a40108797085e0d5439e8d0f0136071c8aa8ca0818300fc040810703ce039c060886084c305dc08380d901aa01b4034805f04c221644498cb51946329c2438087099e0fbc0f384d9195603c416c8841085e15643de8cbb08da1c8e2ff864889b3224c2558975085b431c498426182ee041c03680691b26350468b8cb7099e0fbc0f3826102c21d843dc863f086509862ac82610fc625d42c6895284c31f8c4ba80c7002a05742c9841723aa02ba06bc0d9004a11fc247802301ae22340bb8303020e0d4c036806900be121c252872309b209846a08d1703ce073c073887501831cfc39e875b085e0584060842d12ad0986181803f111a05dc075885d03ce098443844d9911a0d4c03484d88e4701a404084d9889232da10ac1e1037d035e24c88928047223424781770606041c1a980d9018e01b4034805f117e085441e802312b2079c06b8511090e127c2218d3b1aba32c416c80f1039e21d439e842e81af05dc41e8959020e17b42ff858d01ae0fac02384d9127e1b7c67e90ea89b3079c0348487093e136405c84d510e232ea26cc06d00d2017c26c8d3512ae)))) (q (q (q (ReplayFast.packedGroup 6 0x52c8bd4d719de235c478a8e5d102e3ac28bdd17b069a0ce4019458182960d3a2bac5750b0146662e68f57006604dc2a45191827a0d3a8c1c6d906e13cfe2bb8f3ea2e3016c2108155066e0fda8b6c71704020dba8afc5c92131044608881130db543de2e790f6a2ab170c2d9510b89ea442a8a7c0a103b944d607080a111b5447629685b4a21710242bb8f4896c7093c16849dd8b921c424edc0a1063a0b3a2c0d11d16cd15d62ba85670aea16044ee46678a5611fa2bacb630aea276a2bfd10b0afe199a23ac4751f1944765b4856913c9209625f8475904a11d47c951158ae22bd24f6c57d0b1227b25cac57d0ae22e52888c49d0e21442e5cd857313f1199e2b28a028cbb19743338b148bdf1aa42f7510387e210e287fc295210a0a3a5edc65f17b543f61c686c2a1bf056c72d50dda1560d22832c40f20c9359e28d86ef02b6359c2af81a90fbe076c3ea91709cc3056c73050d98b92265438c50b78a3a147c5cd45098a12140407050b18b9a1522752c6d50a4e362a1bbc61d06ed187e30f8ea4a15f10442a648dd87022372855c24104a200ca852c0910929424e1cc86c2a1231a548c486b7217a1ad2844c7af0e7541d61dc8af2a0d70ee455750658dde22a26b3c6ef1acd200640086269acf056c6b350518dde0cbc3624d679ace169a827d11d09213e8e3778fa28fff0cbc37787fea057016484950238ac628b280dc5cf1ab940361dc8abc95c32b841dc8aa6a0130bdc7e150039f8613b44924ff782b61bbc28f85d3206a359e6b3855e9fdb13942f54fc580de408a297c0310a5d32e62348490954b2a9465c49c1842227026c2c51f0ba6361481a48018fca20027e0c3fd08793ece27b84909f5b014c0aa46eb8dd63e8e28d88a89f3b03742884f4f9ace3d4a7a2c4e509013d0e129863093fb15942bf89fc9e7f15ac2c289ec9e57051c12d834c9e4f16547c24f2587361b0a77ac51f0ba63ed276dc6d31f993b06272847e9d7f10247d6457b824e15ea752c26d0cad3a3e30b86309d1b19ec31a4e898a3a11a42bb840909ea14d424887c70fb13a1600d8031084139f602882909cf3095431a4cf5882618ca677ccf519dd39b65b383b315e539ae7358b090aee2bca735c5830afa2baa732c089011e0314069916c973f2e7c2bb85831cc901ae5cf85770b0627e40358b9a973f2e7c2be8e6a973f2e5c2b88b9e9cd715945d84e658ad62e6a422d0350ba62112731c4811cbf13942738ca09caf184c34586749cab19b43318b169ca719b458c4e478b1215c44fe4d2d811602240ef4a018b9a34b42a349e9940211a44f44e3b88d23672261c4c3098138c617582ac9c5713b438d4e07825a3fb410b48878dbe221a6f4c4171bbb0fcc23f4dcf84f63f326cec5d3108a3d4a6cdc13f03c1365637d82730c2e194a6c9c6d10a761c0a6c6c2751b17195c3298d8789d610d22d5c1a90b551006200862c9b0b1fa43f08fb49aff0fcc2414d758aba359e3f087e897a719b43358bd29ac7014c0554aa587662a926aec67d2131353e34486b69a5f0ecc5b94cef99de2b8a393c727151134b62a6813f0b35145e28b86fe9a571d4451d4d278c36090c3174d1b80ba01642a649758cf625d2687c67b0d6934061dc8aac997332e45454c9f8a3a2fee28d8bae945f28bc1d983bb193d28be5fd8a2e99fb103c4ac4cf587660ee45544cef876a2a3a674c6c70d921942393c3bd14691bb619786ed0e4d333619386bc901f18d4317841b101d32ee37d8374966f185c37d8b3694670ecc5194cb9876a2b7a658c3250d71328e193906499431bc438c4c9f8772287a517ca1b076a28ba61bc3b914550ffe1ff919a97f70edc5fd4aa587722a92615c6d10b692fee1de8a8097a301540564b3784e6195a59ac31b13bd2b6e1dd8a6095af123c169495589b62552564c4db08fd2b1e18d86bc947f2f1c2b18bb2945b103c7d54a0787f2138c23f49df849e0b3243fc3bb075a21fa4d0c87b07622312442c3bb1109267609487a0932f0eb45234969841e081c503495f92d2257a261c48509b6130a406c08f0066053c406493f927e292a4c9c38106dd262e16182c1051921163f3884492a70eb44a94987805e00740aa498587562b224a4cacb07562b6a4a3c947075a25224bec3ad166d25ee405910a92ef0ecc5bb497588020fcc316423384660894317496f83f204540df496987760ecc529495f94760edc571494192be250249ad14f0a6d23ee47d893492030c5c480495f87760ecc528495d8de243524acc51d22123f0429a495780ba1092397c51b0e5d255627386b892a70ecc5a04843908606924a8cf9d15bd253618e82d292930ecc59a4947958e0eac56b4907881a3eb2474c90711d1250e18b82d28e5f04a4373872e928328e41db8ae084b3106c12c86329203093c16948e59202239249fc20913bd24d651b83b715bd24c617b86b6924b1bc438e491d821e055a48cc39f0b29241e1dd83ad148924061d983bb075a28fa47dc3b30776293a472c8e5076e0eac51648e995a20ec451b48e5945e0ec456248db8b9246423a1c2db0e85235e07390ae9197094484848bf8326437245dc1ef1fed22e6074900c80bf039c02f41f780ca07da3dac1f50f690f2617083c8916b03fc41c472d82121cb204ec041013922c60328900914f11444ae48a188a23d3a44dc5c72149) (ReplayFast.packedGroup 6 0x109c234886312e535f62078d7ca54f16dc6c78972a54b266c067802710aa23fc6b4839f10e605b4675815b12cd203e340880ea5471b4c1a452a1a232420425f529f806200bc1a048098d0218b23ffc24b232119ce28f84690ffe2024339447788ee17742d949798d0625e281bc24b0599205681b8814a53b112c626529b879a45e232ec65d161619845875299893e03ec26d8512a52f0b6413352958e7a2182949c4af083d4a462579104a51f1b7c36e86e3162204a453a528d8e161ada51fc6dd0dc22e7a2bbc6e30dba1b8473586df0aee08e451f8ba28b070eb42c1528b80a240b2944c6df0dc240b2943c6df0dba1b845d18669175525b65308127147525ae34d86b68d2f048436e86e10dc64a1c57c8b9b0252298c36e896b0dbe2ecc4b685610e1a1b2436386e1173e197c33486050c1649c45dc8bbd03fa443c13886970ca54a1e2be86df0dc219ac5cc40a181420b4a870c6e121c14a160888032a5070c8c1f3528186e20dd40ff91bf02dd49fe1e69116a137006c84d527d81de412293dc24f0d060b4a93cc24f0d0618ba93bc06101de0b5c061501187b60b6c808504ba09641228f3c6e123cd381e08381e71c0d49be2de85c9037d47d602591f49f7f01547e44e739f56146c7df48cf8a3e233a6e2d26f1ce6371282cc77d0efe1de43c99058a4eb1a0431a4113821e044c2da52738b9a1532867c37d219d49c638681daa4df073c6e24dc3839e07246e14f1f9e3e18fc77251838da2460a73bc6a109da1c72713c2f70565388e1d28b469c37137421d4c31a4261c72601c58b0e0530066018c31039e3002601c1cd0392300a6e4cdc9039a07246ea4dc99b92073c73b4dd19ba236ca70bcdb91c36072c7134dd19c46072c70b4dc59ba207246e24e73839a39ca936c98d118208e4478526b8dc2447a934c02d029d026601b8098a4cf042c0b04ddd89323772932c111029d363e6c785a11b1140e61ec9038a097412c18252638202144a915c5050a1a48aa930c0c901ba144a6eec4db1bb9496600c9258a4bf0eb454d525d840205ca3c4c21f056e1e2292dc2df00891e1e6d58da50f0e36a292cc02f0845495e018802f06820fda4fac1e713ea057a535c1791b59293653589af042229328f1c11523c549560268154a4a7006403e48b1801600447f3404591620112928c5bd0bbe16d2927c145069d493634a86509db70e541298edb0691492e1bf9249879a0f8a923c5c32131175e2eb81b10eca1fc2921c25324854916435839b1faa3d54147524386f6433a920c31f07c948fe02e8dee9bc70a6415d8de2813f0fbc2678067010e07b43a787470f82407c39e846d206606ac04f401387da0124009506781fe01a41019066a47b04240f281b0a12f07d484b523b81fe17fc78a442f8b7e10ba291c1070a46157a352c5cd0d49145e2bc8516a4730e640d252379dd248d62ac8ef0a46719fc18f86b6a46302b4169522184620aca1e4c1ef079145f60bc9230a1ef02a487b4e798cf639e212cc68504b10276074809c9127039c44941b98b8606e2123c683048d0e2e37a838b2441098e03282629fc7021c8be479780c61e5a1e2c1e9078912f614f8fe2897712f438784baa463079c75b515b8106456a186c31d061a0382907c5bd241d48be02d90daa45b1bc438c82fd124948ae90983e4a4531bdc34f871aa44f43ec38f52258cf6488e848822ea4431644383521f80b6108290ec33b0695486e2f28606a43319ec31752178b1a1c82490c699124148561f1921387a20f3c07052118b1a1812907c5df0c0d482e2708718a40f38bc6b7817b1cb5481616982d1061a0aca4a6c0a1129946b600a91aca407005401952018112023c2604f4791423d1a8ffc37304f60de28fecf3b0ab23cba8fdc16706e9441e0459106883719ec20d8e78a3ef1bec1398d8aa3eb03dc05751f38c32105431651f18c6a18bc30c8420a3df0ecc49e51eb8cf6107473c51e98dae1b3c1b951c38cca24e26cdc5cd1b351cce3b28732a0ff192c36d4f018332065c14a4efd80f60a5272ec41d1cb93b4e29285290389091e30d82470c5d08ce11982b29da307840ee810f22913b3602d81549d97096c8e14a7f875629fa763c4150a4e15326f1cde31da20ae47654deb9dfa37ac7634df39e123c4c15c8df89bdf023c83f4de59bca3c046f982bb1da537966f282b7057a37ba6f2cde505723b3288ec6d11b1506e60dc911c92eb25d423f4f9d81923e728f1c1f902dd476602e862c8563089415850ed83f6071283fc3f30065160e2c1857d1689120e241861907e618ca708c3b9075a2a4a678ccf11c4e33540bf8e109d6f041c0b04e4f863e0b4a678cd1919e206147274d1982f205ec68c4e8b9d6e360c78d8e3320fe3a2a85fc37521da0dc285bc5071f9140f608490bf207a0f222dcc55922b508a62e1852d037208a476085b88453170c8aa85b508fe06e41144bfba16e2fec5ce51d7836e16d28eac9550901468635e91a10d6d470e7b691a32385474637d919b0db5473e1768652a38704d41a551c187e2468a723c5831c8d46fe1ba91bd82321b6a8dcc44908c635a28d9c62f0dae0d228d6c62f0dae186430d834d234f04d401951a386720cec0194e5d882a39728cdc33d2335411e02b90468aef2ad42bb8aaca3431384288519b867e00ca78ac4df0a213ac603291f29cbb)) (q (ReplayFast.packedGroup 6 0x161c1a188c1133e24b414e85f3013e09ec1c445f38112023414185f2908f0a7c4cd899f01a6034404686a113461a2c4238f0a8b0f0a7c03f80d301a202342c38fd5064a0c5c4cf899b125a1a844d188c1053a1a2c6ab8f0b0502211e31f8ee08b0f0a7c03f8045011a21544cf899b0b0e0c6c460892d053a211c140828b0541211e0468d510c76355c87d84491aa9161e06880c5011202342c3832a85433b7c31f8f02853f01fc59b804480ff011403f829f0c2e0a8493c801e8543185c06880cf07ae49e406880c5045e0caa14fc07f008a0344044808d005209dc14f8847109222ac4398285114e0a8446f88eb0576227c4518853114923ae694863f1a3d237e6a8863f1a65229e455808d124623fc49c8991116e0a741e08d4c90e7011403f829f01a200a413b8e1f133634dc31f8d689093007c423c0450e871a0c044808d16c50a7e044808d053e161e3418b62853f0a1c14580d1018a007c195867b0c5e1b3c7e680d1019e0f5c0148277120a24f4496899b07823c7a03fc045053e01fa180c8471ba10a86659863f194d0a7e044927b1155027e044808d012b252c04a8ca5056e32aa04ac2b90576348a03fc045011e022403f808d0116161c1808743109224144cf893d22ca24b443983c119fe35346578d791ab6339c14f829d054203a426783ef03da042c04f80c31fea11a47ff80950361214e43983c10c7e34e23a1c04506021d0c2c3885312111d0e0228301004e00a445386f1239a387c7e188df0c2e195c13d8edb06821d0a46fcfc301a60344350867b011202341da82cf1145237633d86b6914f0114180885290e702340458d511afa340a42bc6170de6195c6e7920c90a73f0c4928e1f239a1bc406980d1018a009c0148edb236e0d043a1827b23621a8433d86bd0bfe214c3158511004e005c046808b2402172c2e7815510ae331c66083a51995214e33d86df0db618b429d85948e871b7c068802b002e00a414882770c8a483474786db0d0214ec210430190e60c022c3c089011a161c00f43018602214a1a1c089011a161a180c3430e8501160228301114d22ae06880cf1155229e439898d0cd2229c4d148ab803e0f5a453d17910a7214c49e485d8da62172439d1b710df031400b807c90b736943128db08fe3066c03e4301808a1fc442a83011346216c46e893c90b72154429c3ab125917ce13e8dea86031fc442a892d131a1be4044808d0cb6266c2f9899f05160a241be8381059649b449e88c1053a0c0476247f190aa24b41e69168808b1fc4022885310aa4aaa429c85513351fc6022885301a200a413b808f011a1fc44378d3f10b6351c31d899090df033c013863f133623fc43781751c3e023c046839f10e626440ad913d19c121be31f89668fe31fc431f899b0c7e387c1cd839512720ecc46f47f181a200a413b80cf004e1fc44cd88ff12ce05d466f815b236e21ca3f8c027019e034401482770fe205d466f47f181a200a413b808f1a7e133c0448ca7011633dc0468d3300ce034c067807f021607b43f88d450e2e34e417083a510de15546a188a70bd6167c0da8fff018603a40758d3521f63502453c5ff1a82341c07581cb117521be32f89608fe3022c67b81ed011e34fc1f784cf0056005c2ac85a10bb61fc43de846d0886121c2118d3a90b734cc3388d468f67072c10b4389811a352a022c8530dee21bc4558045071217cc8f78743a22e007a2f9c2730cae1b5c1b84389a3de0d0e1c08342808b249470f91cd045e1bdc067802707120e7c0b68637011e01fc046808b0be609fc1428743008a33e46a98d4d195234cc69081ef099e08741728fe6808b023c044808b0f6632bc6bc8cff19ce34e469283ef02160b7c110804100891ece04583a519ee336c1aa88f90cd2240a3a1c91f0cd2249a2f9c0cf004e05b431b8067011e01fc04585f311d61d0c6ad8d6119f6338c17081ef074a133c1f7874910b623cc3d9815b08651d0e2f988eb0056005c2248743180617fc21288a68e87034c0628089011614546bd8cb71a0a345c0f781cb0e8523ae062808d089235542ff8f82915708bc4558e1f072a236433488ea915722ac4c6486f90de387c4cf808f011a352c6b5895b0ce235ca4adc86f1c3e256c4c6486f90de25cc1c283428be7022465e85f3195532f607480e71a1532a6044808d1952039c684497381a2033c1c483d690df26344cf886f12b71a54455c669134521be044808d0caa09ec13f82cb118221bc4558671129732a469082bd1a9122ae65e8d65057a34c2437c08f0112023465a8de31aa5214e047808d011636246a88d0310de214c4c6894b1a7a267c3388d910e2e363c4b988630b8222ac4ad494b9abe252c38b8d3c9afb0e946bb4d5f8116340c04792a69a7b022c681808d1aa235dc1d2892c929702346a8808f1b123644338899e9157252c9548d7c90a71bcc7e6808d1aa20224435839f072a0e2469e827f04f622ac6af82cb1a520adc4294d3d8c6e022c681808d1aa203440678017005234f4110901d0efa407c9528d2904ba0ad473352a5811a3544110808b1a06022465980d1019e0aec733c2a31ccd22ae067802707120e7c0b68ceb011a3544044827f04f6357c1658d29056e22ac44f486fa54a4aac32f8e1f019e009c1cf838910de05b447c8ceb02b62582955c65f13194aa601580171296) (ReplayFast.packedGroup 6 0x342c6d387f105b2286a3f8cda102c636dc2658d23193a1de41838db301ba03248ad8553086a36e46d6801d0fe1339e22b8ce693eb266c4fa49d382ee10d400e807c93370f6c50d485b9a16369c0b18db70ef2216c0f182e520d9216e1838db301ba021c6da83f908691de60798da28943037421d430782c608f62248db682c7058c6d58d2313a632720b1cd23193a342c6d380dd01920c1c28a92610bda171c11e81630ef236bc6d68289031e36946cf835509411de61018dad033618120b1c1771b4603c46858da705b2078c06e80c90f021dd44cd82191b720f6c6d68daf031e080c6cf8dbb0aa6058a11ec0c91a16369c16c8d23193a036c7b9807d210a216c00d801d006a369410e8d3304ce1df43bc823d056a0adc1568da89a6718dc31f8d32860f348c64e8967060d34ce7ba8db2860f1a8c17f8d23193a342c1478d3310b60c1a699cf73033636e422690cd1b650c1e6858da71b4a087417f828f1a4632746d180f105b203246d883070092110c22c8da91b6636e40cd807d003600747ba863704ce1df43bf87790f2608f441a82b51f4e36ba698c0ed1b45216642c8da29a5b1c3c35e4d2581e2368a685cd231a1533e616e8cf89a47037422e8db108a2348684f8db29a3f439c6d94c5989ae134c62c4d0b8f223272684c17f1b45341667d8daa9a0732746d783db05b603b44968da520960adc6d48f5f197933fe8248da499f709fc6d64cf98d4e0c2267bc45d1b61339e84f8db099c713742318db699c307fc0ba4cdb85b60ba46d58dbd0202138482d4973898e0fb42374791850636b2183c22105be36c46d2885b00920adc1838791047909ae22e843d07e236c2006c1f300c60d544b98749204e1dfc006826a92e7001c00491ca81eb1aa407a82d505f20bd46d38da912e6369480e8f9f060d332e16a82ed05de369c6d7822106aa331e135875d233d3306042864d1b66019c07180cd0192032c0628cc1193a03fc6538db71b4636ac26486ab05ae0adc7ef8aa9088e36e2660c64d197b11446d94cb7822e46f2657c17702fe05b46cf4caba19636b211dcdad04f636920b1c0690efa1e0480f87791f2e058c0b08355000644fc6d68daf01160a240fd91411b4a03846d482ef047636aa654c9671b49329e03480fd01c132960e381bc921307a416d874488c324242308c97832636b2484c1911211317e16c82df1b56417c6d4490998be24246db4c5f8992131c62cc9331b65118664e8db9121211846db49099b722ffc4848c9d034e0d941ae844f1b662d8e1fe8f6e966f0fe47b74ac587ee44ea554c1e303ce07946cf8da1032204540b74a839b3e28d60c88db8932313544c88dba944300341324a1b9b56274e1458dac860f0adc18349bd86c636b21b9c4431b6105a60b48372936f0d7c6d648d5810a23524d1cda9113344dc6d0477b84d240043bd8001113125ce2258972933f36e44cdc19b1b59264626784c91b6a36dc0479066931b1a9c31e8989010a00246d48fa105ea0ad4157498985b201947f38fdf0436088415a8fa71b5125ce64e8967851236b24b0cda112b707946d1494b9b7607ac6d1493d9f2a36ca49cc4c712673e546da492d84f636b2493c1ff124705cc48fcdad031e064c64e844f1b71243e0118db29213063c6d643eb8c820fac26b84328477087c15b823b075a40ca482c2c5208d240e070892121aa137c35c4901864e1af407f829691ff2aa41d58a9c91f319fc18d903691e723041d783b5158922be6e288ae91e3060c0c4818b1c1523ae076902891bf0b2c51748d991b2237c51081271435237e0918125150523664de89a5025226da463c5c323ad23061d983b9075a2a423f1c7e313a60ecc4e248bd8bc6435245bc0570dbe1b8488648b380b6055a452c1ed1f2e3ffc3ba816121a206c244fc89f0c7a18fc64b489f98be18ec62c4873840207f408f485380ae4a223ccc44908c62fca3a1d29f0db517ce4d78a5b024e28d20d7c10b0e7e1cec3a0875b0ec61dd47fd904d035d0d0e0188424808b1d0c42980450c2e1a5437b85f30ca1011602286650e86214c1a1879910e60ed445b4873a38601123ccc74322f2214c3a18799248621ca429c0450cd6214a3e5c14b0f95214e42988d9113e0ecc499489f90a623643a18799077222ca429c91f0e86227c1d788b28e872304452874310a622f23e5c5cd1a590dfe1bf83370f952306022866b0cda2622453c6d50da249321a1c31b0685159e28d85670a6d2296336804491470df47e8489f8112023433f8dd2913b02240468dd28a43148470b48838112022c809487d8d062402439c873113a0ebc4634873875a0ee44514853875e249a428c31b04b921260478089097e480427784051f8d01162f98044908f0c6c35b45f381a600ac21a43898d0a3daa022c04510aa0e22022c0450be6161c49645f3808a245c1d5893d0b0f0e5470f44fd872a38521c4c045019f24b4067890f22d1033e8bb892c808b011406788f1075a24b2067d1b72032033a150c6130a3e1bb214fc45109f90a762288e4a819f005c013814f0112022c06784510601033e00b8027029e214443e80cf0766220a067c0cf004e3f541cd816d1c39027e87586bc80ff1a04732404580fe2154022858706860a7c03f808d133e266c460809f125a0a7446f88470cf61af4150838705123dcc31a409f808a))) (q (q (ReplayFast.packedGroup 6 0x58c85e81011b5e416c1aa8da6886f00bc21c4265a16613a46dd80b91b3e13140fa84dd1b6e1de4082823b09c636d4043879702ee033400c807d040b118c64e41198eba204208accfb1b4d030e3b3877f04420d5413240b9805e08146de81190f2a02e41028dbd05f6369c17b8da9044208ec061863f04cd030e05c82051b7a0bec6d38065022a368417e8daf05ee36a41d282f11b56349406180df010608ec082802f0efa1dfc3b288bb0e91046605c82051b7a0bec6d382f71b5208841788dab1a4a0bf46d780df022a368408c811704762ffc31b86431b66331c3c18266840b02e41028dab05d60bb46d48da70ed21df421b8637203910de3b4877d017208146d582ed1b4e0bac6d48221121e02e406f84368ed304546d080b9040a36ac1778daf05d636a41d282ed1b4e088406180df04760414017901f0eca0a9c0da86710f1908163b48db3040a369c05c80df005e09c421e4769840a369c3b48c9d00c204546d080b905f236bc69280c3010608ec26b874d0e5622541ed8da2912b349467c4769822a368405c82051b4e0be46d782f31b520e946d78da307b634943c4827d1b490a8e692864123f232a2102c02f18be349406181151b42020c11d80b901be00bc0b184351b66190480083511245030e08a8960817300bc06180b9086a36ca05cc2051b7a009c01081630186038407180b91b5e26f46d381151b4208ec32084d712b6020c8008351124d0816013802102c6030c07080e3017236bc4de8da700ca04546d08083023208ec017802d0e2e36ec0f88cc11b6a13448ac874d0f1e3fa41598da911aa418431b83510d420f5c35183d9062a0c246d540c3937a369c102899f1b52088426280b91b5e019408a8da10106046411d810502c60a8c6d984e909c613ac6dd85bb1b6a36f40f885a10ce21d3c3b4908f0f82030c44483ad15f50a8e44a8db700320a8a44ac205133e36a426280cd017236bc4de8da7022a368411d802709ba41e426f8db31b7a36ec32081f111a908164de811502321de43f98db709be136c2dd820508e734c464e42059b421de46db84db1b6a137c6dd85a109ba36f40ec86551b4603c46d58da70ef236dc26e8db30c8229941028287140a002c6d242a3819a112c2238c9d146a01f2061c4c5005e0064239847107da121c2118db0817304546d08105005a02e40618fff054613b427388951b750a8e0618fff01721fcc08a8da1137a369c08c8117005a2ffc15186370c8636cc2ec8cc783de08ec082802f074a235445dc1b5099e1e362cf8781890a36d2151c02f01721fcc08a8da1010608ec0f789bd1b4e0194013802102c603843c0874d0f1a041401682b31b52088445d83bd054522566da8895074a1762660c48508fe17042da47818f0236ec26a8795a34a36ca3c0d1a51b6613246db8781099e36d23c0c6a10a163b02061c0b90fe604546d081ef137a369c03280830232045c11d8bff01861e0426484c71b6636d432191188f0300bc08b8119017204546d081ef010608ec4de8da700ca1fcc06180270042058c2628cc11b761e543c0802d1b6e41a46d18dab07b60c2435186a10c6e40742ec4cc197fe13546d9864323491fce010802702c6038c3bc80e109c236da05cc1151b4207bc0828021004e00b40b18dbd1982038c3bc80e11b6e137426f84db1b6636ec6da85a101721efc41785d9856636a205cc7791b6e137c6dd84db1b6a168405c8fff0fe606c42ec820d1b4533066de8cc7137a369c0178cc10c8210e46d94cc78c6e36f4660c1151b4207bc4de8da7047600b41598da911aa00bc62fc4cd09ae36dc7b78db2937b26f408c8117005a2ffc13b8aa91b66191e323864f0db52aa63c882de950736dc07f82df88a2327211dc2df047636f416e8d04847708ec27084eb1b6e0c9e2248db284770b7c16a8021004e00b40b180e1056636a416b8dab064e330411d4327864e1a824fac64520fd274e2258db285bf369c16f8da905aa267e01682b285cf0b9c6de816309c2317a4cdc1e71b4524ce17385590c82331a42dc4cd09ae134c6db8db31b6a023c41047a79b46079c1a880e3018a36ac0b1807102fe040c6d6835f1b5e336c1ed83c70f4e1cd413d8cfe801f368c275800f0c6e10f41f8885a801f0b64078821d04ce3fa40078dbb09964674278c0871265003e854885a8017369c10e8db300461e043c28fe91f2e1ee4005800f1b7615442ac8a82801f13c46db899f088e36ca005c4d705ce19040328da30866002c007899b1b7613c46db8779088e1d345548db8933705dc42f8d9f032211346dc47f185e240c2278ca1b0fe2137c07f84f11b7217fc28a923b0cfa0bfc35b47f180d2137c07f8163008a13c46dc85ff12421452278c4f1089a36ca278d0a707e236c427884551b6d13c685383f11b62058c1fc84f108b236e2278c4e90bfe48ec2f58f770cfa170426043079fd220420b1c1e31a16369c0b18db70ef2348c64e8da30fe236ec100820303fa367c6d78da1227e0b941aa8083060e1e5c27889f4860f348c64e83071b66037406489d28fe3348c64e81631b6e03243f8817700fa014442dc4551b611fc60b18db71a4632746d185f109961de46858da700ca078c3f88d9f03fe07e46d78da105ca020c0618775133608623f8c1631b6e132c1838db301ba1fc40fd8daf21ce216a3f8cd23193a) (ReplayFast.packedGroup 6 0x3c6db89671b4a0dcc7b987910015046607f804500d2058c31f863b1b4e36f417d9030801f1da40048163001e367c7fe806588be36e2007c3271b46079c16c80650d56349427889390e9a1cac41a8daf1b5a26341448dbd001e369207acf7b1b61030e0e28da0817307ac8ac40b582021fc2008c0150021008e4768da6802301140b1801105e241a2008cda3193a36ac00684c502c603840088da70e2e1e9c64e817f1a050046497823c801b0bec17e8da7125e36ba004c02f001236cc0088da1001a131426a84cf05da36ea006c119018606d46d380091b6602e46cf823b023a008c1328dbd0c8200346d782ef05ea36ac6d480f5203a36dc3c287b922ba0fac6da8f711b61008e06f80c3036a369c0118dbb001236cc05c8d9f020a02d43bc8d251b6e36ac32182f105d605946de8da90ebe19041834265818606d46d380b91b3e08ec08282fd05ee36bc6d481f306aa418a08ec0c3036a369c0118dbb0022368405c8d9f047604142d78db5010e04741328dbd05fa36bc0f9905484cb04740088da1004636ec2d78db50b3e030c0da8da7001236cc05c8d9f0476190400687b11b5e19c417a8da8823b037c06180231b7602e46cf8105016a1de46928db71b56190c17882eb02ca36f46d487590f7a0472061c1b51b4e008c6dd80091b6602e46cf81630aaa36e413287791a4a030c6db8dab01be17fc32182f105d617ac6de8da90c82204482b811c84cb02e46cf899b078a06d46d3826506a20c246d780091b6618fc0da8da70022368405c8d9f00c608ec01688d51fce36a410e8fa7226e369415f82b507b23f846d54265801236cc0da82651b4d0c260048db30172367c0da8da706aa099613283090c7e08ec0da90011b4d0f160118dbb0022368401780871b6a0a8e27282a284cb008c6dd80111b4200bc06f8265010e0bb66da82a38b5e1212132c1b51b4e02e46cf806304761d243bf82651b7a0bdc8308da884cb00246d9823b0c8209a20dac0231b7604641798da905f636f4042823b05da36ac69280b91b3e018c17c8daf03e61d3c3e0811d0e8a1dbc3a687ab0e921d6c06f810502c6368c1ed81b5200a206c5358283193906d60f985eb0bda08640ad83c6823b00446d080091b66167c2d7882f1b6904661e280231b7600246d98021004e058c6db84df04c9030e010802702c6038c3bc80e109be36da011c023023a369a011c1b51b5600246d982a31b7a190408c80b91b3e058c061869306a2008a08cc0091b6602e46cf810505d60bbc6d48daf06aa046484b42a3836a36ac17883090546368a184c02d010a1762151c1b51b560bc43f980b91b3e07d40048db30ab208ec082900502fe29ac1458c9c836b3494061c0b91b3e07d40048db30ab208ec31f87b7116210ca008c0c3002236f408e8da70172367c0f68083001236cc11d81050042009c0b182f10fe606d40708ca7020232746d18db702fe13242dc87971b760d5411ec7171b5d06d60088dbd001206d46d940c3802236f40048db3018606d6270823c818736ac69280b91b3e07b411d808300c606d43a787f7023a369c06183551b5e00446de87171b7600246d980b91b3e15640f6802f0bb6167c2d08780836b02e46cf811d1b4e030c1aa8daf002236f40048db309aa0a8a061cdab018604746d380091b6602e46cf81b51b5e0c244c88c9d102e368a184cdab036a36bc69280111b7a02e46cf81ed010600246d9823b020a409c2ac82a38e2e36ea0dac0c31a4a04746d3802d036a0c242ec41b5801236cc05c8d9f0042009c0b184c5099203846db80ff193a24bc6d140c39a4a00446de811d1b4e02e46cf81ed001236cc11d8105005e037c17e82f71b5e36a41aa83a5018622ec1844011823a369c05c8d9f03da00246d9823b0c82135c00881b51b5634943c683550f0636ba0dac01101be00246d9811d1b4e190405c8d9f03da04140b182eb05de36a46d7822119960e941aa89330aaa209c3c68dbb1b721df43bc87651b6e1c8c0da4011801236cc08e8da70c8202e46cf81630ece004469286931b56008e1aa8cab1b5d00460048db309ae04746d386410172367c0f6808300c608ec3a6874f1fd21ee43c687951b560a8c0118c9d00220014219815b1fb91e5605c8d9f023a369c6d680091b66135c0f6823b0106018c3a68fe90c820a148d48da48f1b00246d984d70172367c0f6823b010604746d3864120011d9e0048db309ae04746d386410172367c0f6808304760d448008693801236cc05c8d9f020a0084013816301c61de40708db709be136c6dd87b51b6910de26f85ff0bd50f160048326861302e46cf808300c60e941e28da284cb2a0c070411d80122aa46d940098172367c031823b17fe10dc31b87670012369c3268dbd023a368404181ed04ca1d343fa8cfb1b561a9c3494265886e00246d382710042009c0b180e30ef2038426e8db6823b046c08e8646801302e46cf802f001207d48538dba801302e46cf826506aa36bc11d84370c6e1d9c3c1835102c636b400490cb1b55002600484eb2165002611d8d250ece10dc31b88d51b5202e46cf826506aa36bc1a883091312002404183d911310c266de802f0d523dbc6db40099a4a262418480091e621e4a3c1c2ef05ea36ac6d48d2511a91da63c88da68ecf00bc26284348ebb36bc8a08da88c8702e46cf8021004e)) (q (ReplayFast.packedGroup 6 0x65c45a41b5840608ba0d6c5cb1ab90626189896a830719fc18f86bc82eb468c1a6416da2e618c20b2c41901a9058e12590ce82bf1a14169411d805e00740a74115822a04940938a38822b297c0918af081eb03d452b812315d103d609281271461031e0fe8fec8187481c0618e0d03123392061c18302fa332205fc08105ae0ae47ef40bb8cfe1a14289406d88d2413c467406582023e0a011c4230023015c0f0400f8d8e1c42006c3af1595002e36b86cf06e10026341824f2419001e0fd81d8800b0bc4358832a800300046d38cfb001632746d5800519790006000800d018e0b9c0da400580020b6c6d782d71b520b746de82d91b4e26dc7af40018002002c004800d020600146da8007127900160078d9f0016134c26880048013000405f800f1b3e003407180cb001632740b1810110b636dc6d18dbd099600240bf8dbb1b4e1c5c4768dae8013001c6d984cb099a36ec6de864d2159001e0078d9f0016132426b84d51b6e00160fb8dbc8003003c6cf800b193a34240078d9f133600046d38005001a038c0058c9d00c23f7401a803d007600246d84005810a26c46d44001801e367c0058c9d1a12003c6cf800d01c6002c64e80111b56001c1ec80010e6e1ce43ba872b1b460c140f383bd11d5000600680e30016327403a806500020012003c007001e367c011899b00090196007899b1b3d00160088dab001e367c00680e3019a002c64e80610e923f74758877f000a099c2188d1e8047003c6cf800d01c6002c64e8085010602ec6d48da113023fc2008c007001e367c00680e3001632746d181e71fe236b41a883dd0022021404189a28023003c6cf800d1b46079c0808db701c603340058c9d00c23f7401e8db108963482003c00f1b3e0034071800b193a36bc0f98da302fe008c682800d01c6002c64e8061001e367c6d781f300221d243ad87450ede1cc400380cd00da36c40618da706aa4004032863708963de46d940c3800e003c6cf8daf03e6002c64e8061001a038c00887450e6201b46d880c3006a00ec004cda50446003406380c500163274004803307e232f2061c007001e367c6d781f300163274030800d01c600440048163022a3f72036c00b193a00f400680e3001632740048163022a01d2008cdaf1b46002c64e80831b4200040078d9f0012058c0bf8ca521e5001e0078d9f1b5e07cc00680e3018e002c64e800906a200446d3806d010a021c0038da91b6a08ac0618db1247e36946d1817f02be3fbc82440c3801a002c64e80c31b56040422b8db6818701b40418da1000e0d440078d9f0016327400481631b460f6c6528a5c80db0d440078d9f03e60034071800b193a01843a287490ede1d6c08e8065801e367c0f9800d0016327400481631b6e04046d18dab201e0f6c6d08ca511d500460078d9f1b5e07cc00680e30016216464e400f801e36cc0048163123e05ba007c00902c605bc64b800902c605d40b7846102ee0d4400680e3019a002c64e8bff00ca36dc0808da3034e36ac1b1836106ca0d746d38daf1f820b640f486370ef500360b28db3001a003c274894a801f00446db81651b66002c6738c9c801b00446db800b193a003422b8db0801b05946d983f102ca36cc21a80111b6e00340b28db3001e01b46d38d2509d6138c6de8db50d52021c21c863702da26246d74011801a05946d9806f001e01b46d382d900163274692816309ba004402280e105ee36a406188d50c6e117407a40c3802205946d9806f09ba058c02280e105fa0812008c1651b6608ec0088db51b7a05946d984dd02c601bc11e8205228236a4338806d1b4e0884006800f05b2002480e877d0f0a407c3de87ad054e1a3c3518513090e11c42cf81ad018508f60088db5010e05946d984dd001a01bc007806d1b4e0b646928163047a23540b6875c847b05946d9823b8c6e386a0b6c00d001e01b46d382d90016327469280610012058c7f39001000a0d441aa8fdd02da367a102cdaf03d2368a008c165127900361028d9f02ca36cc037800f001632740b18c591b7a00446dd84cb09a236dc6da9007001a368a008cc591b7a08146cf81651b66002c8548db108aa00446db42058012058c0b7846102e907de0088dba80db01b40dac11d1b6d01b603682f31b520bec6de800f1a4a002c64e86a7125a369415286711b6a377467b406d836a04746db806d02c6137402280e0823b002c102400f801e36aa08cc4990a2504566578da2801f0454007804502c618f431f8dbd1b660bc47e2400f80163274007806f1979003e0078dbd008a002c0b1811d19f6369c32a811920ba03846d4847305de021480e8daf0efe002c64e845d1b6242a462c81f71b7506d60b28db282db05dc0b6416580160b7a08ec00b193a046465e800b04d6327208cc00b193a11446718db2801f01140058c9d02c602d41788db701c213ac4e9400b9436259c08c8dbd008a01a40078db701fe058c00584dd01c236943b486a705aa34946d1863d043a099c7d0877f056e1e4c6d4883505ea36ba08cc04500d2003c6db80ff02c6002c26e80e11a4a0bfc6d1800905f60bdc17e8da71b5236bc1ed89671b4a0a3c3c38789097a0d441aa8d9f031e05b2005c00f1b6e03fc0228da300d2058c6d98119001636f427080e105f60bdc17e8da71b5236bc80e877f0f26208c654400b9b66) (ReplayFast.packedGroup 6 0xef454948bb867244821cbc681082e172c1cb454f8b9a153a451c6e1022214f402c4021805e008445188cb219d22d645a81cd0396389245ac0010392376a458c48f202a171c3d4489997a62f543348bdc90b701441f8885b00f92256212842110e31a04906485b819a10d23d2c46919f90f267ab854c836707bc1e483a50f4a1d940d948598a5a14ac0194085810a021c78648318ec222cc319482f896a44123c9c3b1075a28ea2bcc0c90196177c181871e86ab0d547ed82db0af21e4a399c75d0e6600e2416c08d10e120a60fd90f4904f032c06f9130904b2e042068b8a8e4740fc391925c9047032406e851480d301a402692849037177c8c34817822a26cc09489ce90230ebc51547ff83b207842e190ec807300e4076818500e91fde08085148feb03b40728dd686f70f341bd83e28fe71b64293852921561b02261c0a90d0a130a3f8c3d324511f562b5851f0ba646ba3dcc40d1151027604e900b202d1ede12787b586363a34214874d05a506060c08cbe8f67123c16547b1805e00740ab424d847e093401947ad9f5222ca323c22d0c8e09cc1a040f581ea27bc09489c882471eb44b6812502462bca3d6c9f9136a04a44e847ab8a0e1af23d3cb7507562d523cac1fb05bd0b9617282e11dbd1e4650589e3041e26ca3c6d18f0b651b3636986cd0db2488208bc11719c11e261d68afe8f0f1b848e247858a3e35d4467406d8ba613d4036414381ba037c069919b07ad04ce0998143006517660f285d88f07021493b4229805a08a2354c6d50d5115fe2bf822e8f03133c8f6477f891225ca11ec6c90479134e08084d28447171c111477b832e20e23bcc2b511e5001608080048ed3172c85744778b7a11da3b3c3930ffd1d7e1c0927e8ebb072491e47538cfe393a3a7c5c7232515b62df856c8e9b03ec948474b9f5245c2395c5c913291c8e19f91be8e0f16348894229803208a2373c1ef20791aa6295911c8aff1d4c848417d82fa3462265c4cb0afd1a963418b348beb0fc41fd854c8bb73e5486684be818f16bc063405980b23f2a2ecc0e70f6507b60f692668af31d6c3bf8a2121e1026615c80988abf015c1f984a50845046626d8118847b1b3c36b823c8293052409b83768a2f462417f822e8127024c4a844e38cfe4382135c5cf110d024e1358b1b0126176458c426b9ca6024e271924111d2138c33f831f11c6239c2af8afb0b861c4436586c7012617448aa895518621c644a689db044a389a049c09309c619fc9238b1b04d62bbc0e38af507b2145c58245678bce43522afcaf50bb6024c2718b050ba6157c2fa84ef0305157e57a851f01262c142e985db09c61fec41687e1079a2b047da89cd23ba3d641ce8b1a8a471bcc906827b2361145e28d86e70af21bfc28b882b105220c43ea87dd0ffa159c7d5855f0a4617d402381e702f204ac079875520ed176e049856b1609024e2ed8b1b0d4a0e6c04988fa8d4b1a942ed8fcd1635024e57a80930bbe2bec35285c90bb62c6c2e88855239a46dc6018ac10ac227346b38aee8d4b176c3788b1a8d270cd41ab468f8b9244ba325c58d0d49190e13782730d4119067ca87a88bef09cc4c945f38de6185c9068dcf1b151766331886b1625169e2e286068127024c58c85a70be617142e485c70b7a180457286410bb213dc2fb464181262c642c8866d163517de57d8a3715de27340a981251c8638f471285a1040e386456f896f2302383c560815b15e917ce0498b190bb62c6c9168ca10c0e13843508669161a21ac0048aa48bb7024c72945a78b4e18122ecc5bd0b8e024c58c8e6309022c6c1b186611625024e56883ab15be024c7928b1a8b4f17244744093812646243328b1289e31714908430f8b8e23f2049c5e50bb6239c28288e301260c3c28684f112421ada049c8e70bb6238c88782d50a0e2b942fb8aef081217cc2ff850d09de176458d85d10d46238454585df12422bec57a851f01ae1b9c3ec87d31ce61f1c3f287dd0862125c24885a70abe2c4c04981ed244a3f8c20f8f4a8bef1b842788f7f0bb517ce2ec91151635176e27886b509e2238c47385e5199a24822ecc4f111c6239c9118af5239a162c577851b0bfe15842e88b131fa61f7c3ea8ebf15ca17646878907161917662fd85ff09e2238c47386bd0bbe179449080f9104916e62e385070c1513c633f84e395160ebc56844d78d060c5c4ef434380ba0d0c12e44d389c243a2074c21d00830af4074804120b1133687785b6899715c44f644c59e7e27f44f88573172d12f62e5854688e7016c2a18fa902a911c61e688c088c33a5c728817f1a6d10ce17c82768443088492d43fd86921b4c38343eba3ea06721eec3ad15390f1e139864b13ea08b41a043c5963a0eb45af437383ce085a1b2c86b10aa0bfc32a43638dee178c34e871886270c4c193ca1f07562872189c3b50e950c261de83b1153901be03791c0860f06f40e181fd0b650c161fe843485ff0be486142f7805a00c4742880f08490bce1a3914885db17cc17681250252272a176c9f302462bb2173c6f70e390b7e841871c857f136c23e42a789a2452a152c1dd00a6076a135c67f23cd099e12b917a84cb014c056423d87fa10e2102c5f7040a19ac3328bce840b17dc1028bd68477178446342238d8e3e1a102c6230bee2f6a0fbc04301ce072c8a381b083d3))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd841b6899a95bb2634286842895a70e1c210921f00a206723b5c3d30d361daa54ec41515392b3e20b8808872f19b4567416d84a605b202cc5cd0d020e5c93a813700b1192e3258a00959f199458a4a8995120ebc5674a9787720eb454b4ad195a22a3654683af15a52b461dc925e959b19b43329024958b19b4332900d16292b0612a824324052aa69068d2704aa480a0b6c0450c6205b430c861b02712a9636b86cf0b5a04341bc497b8c2e1bec0228e8f083a10546c6897a953b185c20e897a8bc316f42f042678272099a549c133242d17862f0860680b347cc36f80450c5a1b54367805894b719942be8a5a941311442248cd286eb094c86741a382ce0dd413e8111034527fe5268207041e28224f9cbd1059d272e15682eb019646824d7c0450c6a18bc20e85ac8e5f19944d789f313961cbc4ff4a83808a2a0a548c6df008a16b44c091e0951735bc71781851d5d2a0e90185ad0826478253bc5ad08f6059c13e81a48a17142c28180e094e712ac4434a6b9f7204424dec6f907aa26f241ece1b107a37da532c66516e5286e1d78b3a804319943358a1b004234bc585816322a1297e2de87108703006405740218702008252ec0310559295e37085250db525ee370892912f50dc61b8818f06f1290e1e980e086270c4c1db83bd07622a42520c70b0d7904e60a6813894730fc46c3496581c249bc4b24a378cfa1eac07c84748e031c042868d2d0c09016602c854c946b017473e4a1b94360082512c66b1599286e13986fb10eb1a548c487238ca6195430e90a687030e0436145f7840603822eec38104e61bec1e691810bee002c39140218cd600821e5c3bb14ed04e609c9202804319b45aa802114350c461e5831107bd11ee19f91fa80431bf4102866d0042289223bc5dd0b6611dc8c2847b1591008637d8875066e0114010837d04e642fa512ca25161d28ce5198a4a94630ef455b4a2d876e0eec56e4a25875a2d52510cb0b143b0eec5384a1b876229ca505c1791c0d1eae33e87aa93fb19f490449f98fe615224fac5c723291a3e8b5868f2251077e2e781de93e300ec2fe49ef8bd224940fd842e93db06ac7fb49e39cee1c6a019c1450065277e38782d293b70c2c18c80e093a7032c17d807d052126de4db871c939f0f34455896a939b1794350871e939343b40e289bd8bca1c724dbc56d21d926d6423912907ca178c2f283cf12951d0e3a1847e9367495c211400785be001c38e49a3852642ec147499f8c9a0a424cdc293051e014485d4995a53e0c124c9d18501c2264607d91009147032c28940b181f202c200ac01511450f2600a83c8905b00544164859802a216202cc01500b11fce00a87f2849b00541264133802a04ca0a1c0150285052600a81488d1f0054347498d802a328a133c01504cd05d600a817485ef005417b4377802a0dda4c4c0151f75260e00a90069303005456240b5802a02d2481c015120525ee00a91d08b5b00542d64973802a30c24b6c01524490c3600a830c92d700549094921802a24824b3c0151bdd258600a8eca92b700548cc4955802a468a4a8c0151cb9142600a8508929b00548cd494b802a44d2407c015101d203600a880c928b00548a0472b802a1caa49ec015221d24e600a8f8e9267005485e4315802a0c52497c0151f2124b600a8f6c81c300540704929802a3d5a47dc67f0afd199e2ef92510cce16da359c0150b86177c456918511f61c44359922a87530ea448748fb802a22b42ef86cb0d8e08ec86c48478b7a23ea2d5c0150dee0d8c61842f58566389c17a871a83bf02a487b81df08ce16aa3d2c68501520b4228ec67f108d0e9e30884690a3a103c3d28a2d11521f641d3897a924f005437c876b217a1c62491c3911c3d14be18b838d07cd00b6016852e923f005494192149233246470f491b8b7e162c47d490f8bbe1c6247ec01521b90f7e1cc83de91f7177c30248f38cfa3e22476c015028e469a475ccb702dd23a612b86832365239e1c783e291c71b7c87547c98f920d5a360c14b0d821b6493948e182961b0436c854891ab05fc0bc8be0919716fc4c148c79806162c368872091771a8438c48338d064382408c24b0d81153e0a5854e8f8b02a40af470783d6085a301c14b24e61b641a544978cfe225a1f5c5c50c05025e2928f5a806744844a28707067600cc00a90aa80670e6444091210db21da41f584970b1e00cc04b83991102448436c876907d600cc1d783b10cd62892383c145071e3f4448b4497828a0e3c4a283e7050e069a11bc2f50d99025e1d88810806705141c78fd1123600cc383858d231500ce89086d310660cec36c8145128a0e3c019854d24e603542df81c31102094c12880b3046e2d5c5a18a47153a102c04b8dc9000108de0a2894504a60e3c44091210db200cc939866b046d00ce1c78145110205144a2805d071e3f4448d9121067622ec0199203028a448436c8769082a0fac11bca95077a290a019c145128a017420288c7071e3f4448d91210da620cc11b833b0db222ec3358a9d125200cc3b483eb1686291c27a8097092e1f143e1862716b90fae0a2838f1fa217340ed81e122720faa463c38f028a3f4448d91210da620cc4a2833b117600545a888c700ba00cc20a88ca918f0e3c89086d310662d444638999119719ac5a748c7828a448436c92731482) (ReplayFast.packedGroup 6 0x3f6420a833902710a7e336802115a1059e129924e81670084336866b01661e9c010866d0cd62d54010866d0cd6059a059c021016509d62268d7684df03ec16741a3853e258a08fd1b91ada114479640bf8f160a5a010c0c3004101ee33f86b680f3011403d4021808a25b405f90fd0cd60084335807880df047c004806e82d727240db85df05bd01be037816b02a319b40a883ab076a2a6a0a8caa7075e2cfa037c06f0346047c137825302a109ce34091da82a31bf41c691910b321a3a037c11f034609bc1298fa5071a0cec7478617008a0d241a792a300b6054403788e707ce194419187170b5509be0d1816b023e0e34129920d0d02143c74786fd008a0d241a7805b00de21742c9854505020f9a121c25310e1080692b842083e7054c00041a382d619b4568416b823e05a6022896c823f19ac336811f0f4e19b4335811f16aa02cc0b3c52f075a2c3a08fc11f0dee002c022857f0d2a08bc8c4870b0cfa1c8c20f82f90a2e080c00586fd008a0c9435d893d09be419c2c990fd1e8e0c1494f8f6e816719b43358ab90cd619b4059411f8cd615c42be8b988187011447d40bf8cd63f3c33583b5143502ce1d78b54804300845434079875a0ee454a4021875e2892005c0b300161be40108045017e1a0c004824f24f218d44d786d50dae105c06181670b8a26f403c8085106607041e983610466047c188854306320dc20b3c02100160dd405f800901860e5c12786830c6a10748f982470ebe02cc37e80450b36256c57440c3849e1a0c27187b4817f02fc01080c306ea2b1205fc00b0042059c121804504aa24a41ba80b30df21bf430b82731b2a47dc05f8a9d159e3ebc8d8802f0e1e0f242cd8f95023a05a438b8607136e3efc8b141698042185c37c80b30dbe002c37e81670486011412a8929153a3ebc2cd8273236210ac2ee856101860dd438e85d10bbe23043368af715fa147c3d1416781860084005837512f62b32099c66516b1030e010800b06ea02cc37e80450cf647ac1b691f31a4e166c8c6895b145d02fe30b804523e618b46c58275153902ce010837f00161bf402280bf049e0954121892901661054325918d145d02ce12a824312521be436f8ac1129a04cc54980b2817f008400586fd017e25ec1bf8acc817f1be436f80450cf647ac0b4836d23e6349c4a68a91125204cc059c1670db647fc08f862b07aa232c50081c0801700841ba800a810b1b542ef878d121d01e637c871d0e36278c178826f13a6006451a903f15bd002e546800b00420db4566400b951a2b340108a8d001601e412a824f0dfa01ac2cb86f90dbe0114351867b0ed6249c88d869902d602141ea871712422634071842908763f2407f80b306b6030a059cf3b1e263cbc7848eaf1bf213540f58067017d021602280210df2002c03c8255151a093c3b5911b0cf6249c34c816b12ea021413d80b3050a10a438e828908763e742f581a30b86221a0d1c6fd00d6165c37c80210dbe08041ae80c3a1b63d1a059c6df22922a9408840858df21c7437e859700d60214010816b0cf6249c34c8255049e1b7c1a88045034610ec05981c71e123c8c7178f371e5e0b8437384cf1d0e478c0fe836f1cb6248413e810703e6038c061879681671bf4035859701661cbc7178a8b11b20a1c6f941a3a292044408691e882d719ec49386990ed6090c12a86f903462a0c1ea833f02d647fa052c0a523e10c463d98aec84d72b5c14842018dfa01ac2cb8cf10e5d01e65468acd0042011433d89270d3201e41ea8921131a10a407f8aec80f3008433d921904021be438e86d71a4e3a3437e800b00d6165c54686df00f247c43a58fa900a2015c81f837904d609fc16989ca84d7008433d921904021b5c37c837904fe0b2c6f28cf10cca270a100c6f90e3a249c022890123d2080449040798df21c74010867b124e1a6490c86d70daa349c3b5841b150601e443981a3808a263457740798042002c1358152801700840d1807904be0db41278a8d072e002c7d48471151a00841b689bd070e1be438e89e306d6177c137831123ea07141b7818d032207644c088af14b526060ec83b30a422b92005ca8d034600841b6807904be0e5c12a824f08e2002a1b8caf501c1002e1c386f9008a1c744f1836b0bbe42b47a2826f06e2002c8c1840312990db64de86f9008a1dac45e807b95ba038203cc02102d2068c54686f900f60e5c30c807904de278c1b689810c521b7c7b18ad2930300840b48a8d0df201ec03c826f13c60f3431a868311810dae37c89e30e3609bc178829483472a3401086fd0b26068c56641a58826202203cc387008a11ec14980790b5901ee1c386f90dbe49e431786310d0246340d28293051e01ec19582f107a61c6a0d2c6f904de278c1b6836707ee2b4a0d1c3870df201140b4825514ee05a433d89271a4e0e1c37c86df008a47840d18981034a0dac1ea916d0e39068e19f81a286d71a640228921131a3bf20d2c27d06d606920b4c67b124e1a643b583870df2011490c89010dae03841ea8168951b00841ba8045004225b48c6800915c20084004804512da0ecc5464ae18cda2b82546c66d15192bd62f1860495e3185c8d883f11b15249e02286b5124e1ada577c50b08512bb614b835f05212b7e31886d715bd2ba61d983bb15cb19b45284adf8df20de413789e286c3)) (q (ReplayFast.packedGroup 6 0x248c0ba837106f6245a0bac599040a094c44490b9003a016c026843908e23ca20acc5bd0ccd01961c683e707c6165426281591f0a0f441e681731d5e396c0328a0317620824531406582ea13ec79c876b00ca13748fe4175941a056c59541599f0a28645de837b07c2437c599401f82b2007c1c783e711ce0bbc92583d106d60a1c1a486d3122e0db465385e30c1243ec38c401f82b2239c1c7924b04e605d41f3831d06c2095c7f2801f04be0f441c580b50612291c52a8a2b09ee3c1a1c5d1870bf625e400f836c86c305d413983610cc62ee21b0c1750ac209cc18e825f24960d8428d838b147a291c53c8a550dde0cd430983fd881222a21c5c66307622d6a1b0c663174d0c7618e866914e90c7633483b116ad09ce0ba877884af0c7412b4175871e0f9c1c5859107fa0a1c1b541598a5e1e142c98b9f071e0d8479c817514de2d445e68f5107c619a40ac8bc71d0e09cc0d58bbe82eb13ec0ba436186c21daa0bad24b0b262e7c1c78a7d16662ef45d58b5f07c6146c377833502b23a1c0d58bc50f1a2f5c0ba82731e721e5e27a8b928f1b18443dc4785871e164c5cf820502ea3ce43c28bc90cc62f323c2c4fb0ef105d61c7850f0ed605d406f84db09c20abc79b8f3d0ce23c223bcca7d07622d7a3b5c7f707cd14be1c78e1e84af0e3c4cc89790d06095c0ba8e85105e48120e5c1cb1d0111c66b784451e5d0ef61de847087230e447c243bd8a5e0ef23b4c9bd0df216f42ef890f099a139c23f86670e9700bc0de472f8f8a1e9417592208e4f166c4c74093875a024a328c2fb0e3505d60ba891304ae26641a481410ca11c862c98eee84b3023404482d082eb095c342834d02ea1b5c67a417584ae244c1a681750dae096237fc97d15b108de3698e27046e1c6a374c10904411a6670986988dcf17244bc46c18b92221a068c0c501a20caa122c24502e91a66340830f0a0e177c2f28a37125d19462098954827304e41a5464b84122a7a2eec20709c5045640b811513ed175e48986830c5e1b5c79591ac8b13184c376424984a60922271ca51042229b2133c9130d0647cc1238635083a099a17bc3bb0125059e0b38969127e2db209cc6d9027102660728098805300a417b41a5834a203a124c4e3049101be369806e84931f2c12441518f9605422bec50711e50da62e688e0834b18640d2411786d2045a2b8c5270ed103a616c80e8873f0e7c0d041ef821622920d7c1ef035d15260f885d685ef006c17b453981e22422009c087002502864b080a08a530eac4e24167949626b41088a6880670e340b3803287c3408490e8170877b0f841de83af14890f8654c83b1145102fe1c68881029a0c5c1f089b1017d145e441814b0fe642c2271c7cb12a111c659e83b1149d10a633f926a814f1a14125888122460ce421390b9014e106e169841b05a1109e3d287c508370c2c15943e1a246092c146878b00fa242c06586cc80df1b6403792508797389c32a43c987ee016c21340bf849602fc48542518a2a12ea114c25100b60d3a0b2c7cb045104e619c813902ca25521cbc38d0db214a429388fc86ff1c3c36d81111eb909260a586c124e6096c1244379871a1a3a1bac5df23090dc61c6836c86df05c481085290e410db61b1891e86d70e4c473884303fe48e21b0c4df09c2461a1aec5d30f090cfe91383e486470c5c3f7431389be482a135c31b0cfe23e47aa824b04d50b865168a32847f006c11f923084830c9414b829502ba0be41f04159905207ec0ac834a8453052c4fc413384fe1aea02cc0a104a2090402c40a186920d3c0a3895480b323b44aa834a804323043bc8a7f1501002e01080a10dfa081402c800b008a19b43328b2f02661a0c12388e924f23df41c986d70c32101450a89710b123d640908139105614e45d24133814200843368665157a0ebc09940a180420164114804501420b8433d8253235a486436b8f2a85c319ac010866500b208a455b83af16a508a6005867f11f2092c18d8f5505a60a4414783930f15028601080a100b2094c90c86d71fb20c4a050c6650cd60282052c38d062502865188a7080b30284010866b0cca01641cb8b0b014a173444340a58cd6199458583230cca1c9a02cc6650cda19ac0508021001602945e78b2f17b21ba41708059171e0d7419f8683049e47cc31a89af080a08a45e184690dfe0ecc4158b790f76429443e435d8ae22eda19fc66d0cca00848064059882e0162170c0210cca19b41e580a58142008405286650cd61734443833e814b0b8401080a4810b16f404242cf93e60b32050c2e1004219ac336866501422f3c58a8ba50d06093c93c857d0c6a1834202800b165e0cbc3748ba51152146c5db40a18cca19ac170802101420b3c2e48887161619fc3358021008a0c6c35e850d0a0a0ecc532896b07c90b3e052867f0cca19ac3db8b0a814b19fc3db86650cd62872050c2e10cfe19943358021059e0284585831b049e1f1405282d2814319fc1ae86df07120c6c12780a123410d76332866b00420cfe1d68b52859f008416782e1064719fc3db431188122092042c6cf01090b860108665152e2a22167c6650cd6288214fc26f23410926124892882a317340a58ec711c21524294892c81671a14872406f8bbe20a438e402181660024037802102a101be059806f053e05b6022816d1112) (ReplayFast.packedGroup 6 0x3e8c5b4414796963e8c58f41358a2e0fac207806b193e14d47de8248819f052c1d880a506fa0e4c005801f0f6a092c0048811069a051c09a80cf06ee0a341b84249843209ac1d58b4b169a2d4477a8b1e82970ec4052837d0dee007c2e482490016052c12583b106fa17244bc801f014a0d8c37b8393069a204409a816b0cce1994129826b96422d845b48b4116d62df42ba8b670dde0e9a129c01f00160e4c10c801f00160e4c052837d07621b8c2e4814b12f2092c408834d0dee04d41e485c906c61bdc0b586670b9225e4332836309021bdc0ba866d07562d2c5a38b4d16862c7c234840f1cc1052e00f80a506fa0ec42e486f70296092619d834502d6076a0a5c3b1003e02941be826b0dc62774343824904a63a3c30b86f707260d341bf814b07ed0a3637b9189045e1a5417f865284d71bdc8c4822f0d2a0bfc39142378bbe16f4333879505cd02962c383b1014a002c00f89fd0f6a092c1f18685113a006c1de91ad0719058e208829081fb058c3da40a584d6029400f860302c6092c89188810ece0c2436c86d3067203f411b8433051a0e44163830b13c60f5c0fd91628ca348b435046038f6a029470f4371883e143c035859d06e1175e0b183b486130c2489143959e4e0e5224bcb9b08622e9a128c25117250e5620f8b9f0b26143c1b8426b814a387c1d840a5814a09ac1a383950016007c3d385d70c060c6c24b46038cca0ef43f987b28297052c3db426b8f4e092c1a6826b061319fc47c81890d9909ae1ca87a7049602942eb820484cf0e4c1ca84708453471c8e440a5814a09ac1ca8205014a08a41a2824b0dc61a0c93c82671efa1b3c9174229814a09ac125837d07260e54005834d0dae0ce419d927902e208a403786030e4e0c22135c37d04d508a61ca80a50496002c1be8393069a1b5c93c83390da6007c328838d0451180e11b86028ca30bd4301843305220c2c4f183d701ba179445d443384ee10cc32847f7860211448f247b38f662dfa1c6c6650cb60e3224bc4970cfe075c16947f38756196c5ad47cb9ed23f9438d47bb87ae278a3dbc599108d0ec6005801f0761033e00580ce8f6b007c3d147b396ee196c5bd47a7803e0e543d1c00b07690c2603583090b2e33c23c6c1c103f607f438e43f787ee21323c2c2790d6d1de6015842524011dae2838592840f08441038a228cdb2df41d58b5c8ccb2d5c1d58b76879726c41e5460385161eca1dbc23b01c10ec61db83ab0762294a1dbca47076e2d022c2c1cf0bf9153e26e92628a8b276c148452f948e0eac529451796ce0eac5a344fba1d617fc24e85b286e30dc41c58f4888e3166c28b43b5876a23fa213d1531c361ad2209c56514c10e3e842828708250c461c5838f0cca0c42209c50d0d7910460288f73199a01f21f5c3eb1685100e8b388590b69069668681a51d510ed61d783b516810fae1d58b6087c7092c21343e18da21b3c20143bd96fe0eac5af439785e20caa1c8c2d103ae225a1c7c6650cd62e821c6cb5b07562dea1c5c38b174610242068b8c8717102c2068b8286d30da4556436186c20e2a1bcc67111310da61d78b4686c319b43358a0e843327941d589d8834b111475540fd8dc608643c580fd019606921a7c0db01920caa1a4c9ff13c10c265088a170cb62862114c309045109462078baa845329f45de8a1916662d7c5e689ed17890866842807d009a0d3a0d2d221059505b655d8669157d0596044808f018a034c1284151883e068a09ed0eb0a1d04e68f2844f060102861b0846508b2117c6c040339e8e228475c401f803e0e34019916f069d007e1c68033003e04f40a3928300f901fe3ff83e48067248c03f801f0dc60e34019916b0b920f9c0b685990296180c0f0822913ba0d2489940338b2600cc2cd407f872243f400f837902a2173c1c6868f0272104c03f80a082730de40d2805d003e05441c681650f96052c09c41a5803e05442e790fd071a1a3c1a78135043201fc0d2421986f20e34114801f06d205440b2c42507e21514256920882a30de400f816502a243f41c6868f045208620b2c38f02ca107a1bcc01f06f2007c2a7816d09960d8400f854f02da132c87e838d0ed613747a3436186c2115422e8d98871f17342e7841e82db04f40b6433f92d60cfa1b5c36b1a6d0e2e50c86691421007e87e800b003d0c76723831c803f0f6400f83bc86f70dec31e863f1e650dee774863b1de50dc67a88b931756442c5e6436b9dd2112c77643619e92118c6c1434b80b610920b6c38f02da0f8a10ecf111e1e11146ac42198842143c1f8854482db0d2c08b819c817f03b410c401f803e248c1c680be829b09ec6c540bf843a00cc05f814d0b8a225c94183e3139e14040b68686829b17140199283029a225c05f811f1f2a0dac1b084bb0d0e21e47a1436b806602fc1f8843501a613a41f5854306922224343414da10a01f40a6834e86c3171404483970a9a053494180aa8693150c09cc41102710876019821d063b0c742c2856b14050c76506857317610c265e68585143108761c680330b36087479783091ade3ddc79c845510b63ca2184c46308ba3ce48668f28843b114422484431ade3ce47b98f2881d30874074929684e71a048724257895a4392032d0ad22a6328200fc01f00ca15841c884ca80cb0e340324175a11a497438e406580ca))) (q (q (ReplayFast.packedGroup 6 0x27ea25ed0c71dc50dee12b880f2142150c28884e11f0a19541bd84a180161e9212bc4a10e5e3ba412b84bc902f0af412944bd98aa12f436886d916c51e460c68f728e5f1284369c44d1ddd17560f68e7e8943150c773846183d20f8e22e8d36874f11047744037806e3a5a0b9d18d02e50cde62a8710829f12d46e5403782ee203c01b8d37029e39440bc8336829f05dc8f1814e866f20e4714414f806e34dc0bb880f029e0cda19ec80f066f494c81f8ef11c52203c0128ee7008e39fc0e4878b1bce039c3978eeb1dce3e540c5c4431dd1053e01b8d3702ee203c41c403782ee01c40c284611c52043401b814f02e205bc1f184a0829f01c40c58eef030a38a4230817700b2043403887271c8900de038818b1dde1e4477881851c5211840768177029e379c19e8337021a1c9c773803700e2391422b8f951dda3dbc8f18eeb023a39fc0e3872e867b01c40c28e2920e611820d9c05902a9053e038818b1dde1e440c28e2908c203b403081770da640840fc8e7f03fe3b9406d805301123bc40f5810d06a20cf419b894d029e05540e383a70a86205c76f82e5074a06cc5a485a11dd60fe472241b3874a020c2ea81b2902f262c15646d38dae1b4c62a817711d6118240ac6ab1dd91e4674b87911a6d203e3e28eed019a203c22a909f1dcd20460e78ff322f9203e3e28eed08923ba23f9c1e503ce39fc4468e508fe3064472847c581fe040414a479182ee11840c290431c51138e3788ca121861c6a20dc6df0d06093c93a82470e2212d420d434989c61e42104c20906911ed62b291de8f672514416871a8f4f03fc28a46678cce33521e0c00b16fa2cc41e08b5c8f4b2d6c1d68059162d09361918943130e09323cbc0ed212911f6273918f08fa4784018801d10a11de651e8129164915ce2b98fd28b6b177c2e386cb0d8e16d4487871d03f60bf4284920e8ecf3dcc0d0875180ae02247b984af0e9a411c097813f083e16b493c474b8e820ee4449472f87da1234153908901351c9e2a18ecc8df72c1c32d8b008823104458846ef8a761092375c01b24d11b5636a84510892345a36acebd08c6344a366c00b075d1a1e2d085488903120454744c1898234aa0a6c6170de60532336c39b23b9199e7208e388cb30d8c4de87f101c10e861ad83a08bbb041c32c440195923774200438383c207740879254841305dc526838304122dba271c4e3041217745b84149829249ca332d1a521021ad230ec61d0886117468946519f2a386c88184b88c8f265421a45819f7e0b247bf449b819603241eb422789761ea40ed80aa830f00b41134181893644420beccf111e206040be818719b90606478818119850c161828b630b010bfe7e182ff1941187675984511a210ffe1ff8ac88c070bbc7e145699c4a345c0bd8e4c860347942b4844b060117be6fb8cad088a37d22edc4e11941175e55089c1156111c636884708b0f3ba426a8ef08b0313a430345758ca232822b4c8b51cf622d46e68e188a33093416542998532395a23dc47b12a62b5228bc431049113f615d8efe89db0fc456044c392ce12fa1f1c6fb07c513063a88c3689032ab40948a2a826f04dc0f0447b87560eb4571447785b222e20d5c1ab15fd11c636a86d92501104658e865b162d103e2b286ea87bb1e4c56a83bb148d0ebe1ee8a8f075e2b521eec3b907b9100e7ca85db09810fae7a8879717990f8e65d810d217d08c64de86f904610f5600b877887931b4423b43c789d213ac38f4309862e45ac4da42c7a1163b420e2c2c7061207121dec0ff0a2508fe11f8e26876f1aec28685050763273c1f2400d9c2200321d3c5c308050e5602c86468727022c4b2439180b20f1a1c6c059210d0e0e1ec89fe81eb071c07a41f783ca07da1c0c74b15910df60ee81e1021e43b21bbc6a11cee139c27686d122a90dc6615871886b345ac2e48477076d0d361d68b44868b0b742f7433ba53e0ffa19cc6cf08f616b209dc71921f24612008c13b00210cb60bd8e4a86130e0446d42c78b9245fa146c38307cd09ae36f8a5e84cf0164010400d801a2a1209ac79b0269094e40a90c4849701644724249881239ca122c02d0459090e2e090c0846b1b6c11a8928846f0f5452142318bfe14241e9871c8283138426f871e826304c40a0920284332d445a38563169505163778144829708c417a4147879e48a20a2d0531de904d62a9835881fb040428840cf87a206f2053c0db01ba0f444e640a58b9e130a02cc0a509fa03f405286f7014e051c067800b003e1b8c09a83b10b86441c02c861d0a560a343da824b00121d9c3978394826b052c0a2801f0016033c44083b4814f029c005801f07621d9c1da40a78016007c2eb814b028e033c052800b003e0ed400480a7026a19920a5c14708e20ec20a3c0fd028e27d43da4147803e0294067800b0f6a092c8918009065a0ec40a387670b02199413582190cda0eac3088b4b168e2d0c58f851b0ad241920a3c3630dee08da067c0a50016007c37183930dee0ec406782430b9e051c332910708e201ac28b87b504961a1405487c50f4a1cbc20d827f053219b428c86d5003600c412286530c22048434489350ce9051e00f800b019e0ec437189dd0d0a0ed2067c3b106fa0e4c052800b003e052c067832d04ce01ac28b83eb0f6a0024332866d081e18440a383ab1642) (ReplayFast.packedGroup 6 0x79c01f805f1416121c47b408f811e3bb407585ed0be23bc427280c71cfe13d404dc063000638a401f8037101e026c41d81af05aa17dc772412b8992018c075803f0102122c1f7809b0a821cfc39d87550eb61c943d7812b22fa0ccc23785570ab618544544437874e3a5c4078025032239440f38eed000638a401b90a91de23e542f88eeb0916017a1d3ceed08aa3b9a1bdd0ad09d206d42f542bf88923bb214dc49903623a5a0fbc0031c52073c01f84ef006e394408381e703da07dc3aa812d0a620a6c243886100be1cec2f685630f5e3bbc2c988450f023ba470a8e1a853739440f681e7000638a401b829b1dce123402f85ed03e10a6e72880031ee643340d08ee9247648d20f8c80f03e107de0f680031c52073c0738037101e1cfc3b9886106e6121c2f681f1a1423c5491b41ed800638a408381cf007e00dc8be87591f2e3fac3a5812a80cf121c2338499093e0afc7738de70e7e1d0439e808101ce1d543ad877503da39fc59b806683db039c0018e29039e07942b084ef006e04242ec81f70e5a14c46ce81ed1ca206442ca406780ce07f42d7843680cf3ba403380031c5200dc4078ef10b0e07ac0e987471d6e0b5472881f9130506c677484db101e31540d8829b1a6e48ec28985111de207c46f3804b015e0984247429b800638a403880ed039a1cdc3ba829b038e073c6f3874d1c890a6e26d880f0a22079601b85ed0bfe085c0f58ef0839b000c01c8e2883633ba40018e291cfe04240e481e5039a0dec3b8876503620a6c722437b9dd2073469b80ed000638a473f81e50392136c01b880f042e17b428841cd9cfe136c001880f247614447788601039a379c02581db01590afe0018e29090e127c4308de68537167c7b84265966e3ba20f8c5ed1d2e020426a8067000638a401b880f03d6039c0e79095042e0b543b989830eb607e472885591d6d07360018e29007e020426a80670bda00dc08481f1039a3a5c07385d911ae42543b882b505aa1d940d8903b0b3e0a6c15f8a5d1dbd074e2ac816123c639420c6ce51020e217a0b0c5510ab21fc4777405380a60fc48818363086904be0b08eec821b121c245842100ae379a029ceed1dce014c1bd81e31dce17b477680031c5200dc7ca8eeb09123a5c02f8de71162172490d405380a63b9c7768e9706f6000c7ca810d1ca222340c8833c821b3b9c7768eeb0912131c04380f30bda000c7148037101e018c0f3805f1bce022445881c706e642543b8877705aa1ef43e880e10efe13fc275868d1de5042e0c890b480a73b9c77684531ddd000e001810b021a3ba409780530c1213a4859410b800600bc0868f6f1dd1000e0868ee902163b9c0298eef000604bc229845b1dda34dc026805902ae17142a385271edd042e0858ee9021b014c369410b80a63bbc866805b88be3bb2029c12f0216014c0868ee700b6150c1f8902d243e171c340840282c3118c69b4053901e04bc0018c551ac60994342805321d63bb2029c12f101e000c13285c71ac6042c27780530a861902029c4ef025e203c00182650b8e358c085864102c2014c08583f1112a440a0b0c12f101e000c13285c71ac63154845410b9dd2203c3bd804388a234da001c003025e172430580431dce1cbc001c0431dce0f8c0018de703a639fc02981c7025e203c62a81e91dde058426e807d031a394408580af04c2144a085c10b0bda315424f84b31dd63dfc77885a10aa613442a4416183d23bbc02183a71dcd010e0018de71d2e074c73f81e500a6071c0978043219a05843a88d3682c33ba42f6803718aa03b410b87730eea1cd40b08ec324fa113c7718eef032f21dc8754161a08e12bc62a8905058616047718edf0b0e1e0a021c12f0b92203c4128d37032e182a001c12f00863b9c0018161000634dc0218ee7036743342764161a30a42a41b5400380063bb409780431dce203c0cb8eef012217240ee8161088e3ba20b0c05b0b5a04fc03e4003825e010c77381b3101e065c77781c70bda00dc3c88f731ca204fc74b83730ee61d6c0018ee907e216b441485d48007010c77387911ca2071c01b812f0bda06cc74b83730ee21cf43b9875b0ede079c0318f73027e203c0cb868f1dde02042e4855502c2000c46b809b056a121c90f841f07e6221c7758513099e037c270874506560dbe77982dd1dc5010e02181b381ce3a5a021c0431dde0436407877b07c5010e202812f0b9231542b080431ca2116c69b810d031a0dbc23885468087010c0e381b30e82110404d8ee9090e12345038eea8367071c09785ed006e1dd41b98e96821b0434026818d0365095e22e8ee6825f203c12b877b1a6e04bc773846108ae3bb2230c12f1dce118412b44c5890e4282097c12f04af095c7778b9f23a61312097c80f032e34dc09784ed88a23ba20cbc197004904be02d825718aa40b409784ed2206185c08886f3173e1c82276c059116504be02283f1101e13b409788391a6e10d426e882588c63bb2276c25700b640b41f8920309da00a22d6c05b205a022c08785ad07e2108434088250b9e074c55492a0904b016c81683f108421a0402c883084af095c77688251057117c77748298aa6429c77847a989761ea480a48258a863b9c12b872f9dda203c3bd837b88ae34da12bc80f04ae0dec77390a10e5e07a4722472f9dd21104777465593d2)) (q (ReplayFast.packedGroup 6 0x38a402184d1016e379c045c08b101e315404d40b787da1234430908908d9026e7b7801d09ba025c86484dd012e42844ee80ac812f12cc05d8fc880a7014c02d8eeb01d63b9c1f68043000638a473f85a10eba1db43e08409054d014e0018e2901d63b9c023804300b63bac01b80531cfe04240e485a1016e04b2029c0bd01d63b9c02181eb00b63bac0018e29006e315402985ed01aa379c04b80ed01e234dc771804b032d025e01b80031c52016c775804303d603ac77380530bda03546f380bd012e394426c809a81ab123402f409b817a18042f6801301d6016c775804309a207ac2e88087006e34dc0308797038e25bc2d98e450a563dba04bc0bd00a618042f68013000638a40758ee7008e016c775804309a207ac0438037020e282c80281c70ab23ba47b7802f07f60c1a029c80f00a6145426e808b9dd2019e075806680a703ac773805b1dd6000c714803718aa014c06e81f91f3a3944083809b1bce12c404580f10979022e0018e29020e004c02d8eeb008613440f585d1010e00dc80285591dd2462421d4053811603ac773813d012e035408283e300a6379c35180bd0026016c775804309a207ac043848f09b240542858e51056a0c2c0318fdf1dc50416078820b041a3b8c1928b6481ab04f4075809714b2035407882131dc60c9452440d5806e03ac04b89ab017a04ac009805b1dd63b9c1f680031c52011c02184d103d6021c40787490e8e1d543de812d020a041c0df8e510b3e064423684c51c89014e05e801301d63b9c02d8eeb008613440f58087000638a407381cf091a04ac02940979dce016c77580031c5200dc40788cb012e06fc06a8019020a02b4097413d81d6000c0b0813d1da649ca0b0c013000638a40758ee7008e016c775804309a207ac04380371a6e03b4822413d835202f40758ee700b63bac01b813d09c2140c0b08de7091a07dc0c889e682c314748fa413d817a203c288901b0b2502f607581af1dcd02de35f875c802703ac77380430ba2016c77580031c52203c16a8013017a34dc09e8ee909ba3dbc21d802b07f6038405b8eef0362152c384853303f239fc2dd85a1172a2e7205bc0bd1a6e004c407813d1dd23dbc00e807d05aa137401580e100b63bac62a8191016e39fc0fb81fb1bce3b9416d82e91dc63bcc0cb84d2816f02f469b80430026203c09e8ee91ede007403e81911ca202dc02d8eeb01d63b9c1f680031c5200dc0e485a103de1d743df8763054e1dbc24381e503e104f6021800303a615640b08332817b03ac12b401381d63b9c1f1813d1ca206cc77182d501d63b9c0018e29002604140848e7f011607e44108ee902de1104044c1911ddd004e09e8e5103663b8c1438ec3017a02dc0758ee7008607ac02d8eeb000638a401b880f03163b7c17282e3043e3b94779801320f2134c3ba808b011217b46e18216831704f472881b31dc60b540758ee7011a073477982e91dca07fc410818a839b016c775804309a2000c71480b509a607e42f68e7f03921a1a0d9c80f05b60b5c16e8ee51dbe3bcc0469078827b02f416a805b1dd603ac77383ed000638a4023804303d6021c01b810722fa428c09e8d3703da379c0d98ee305ae3b7c14782c3056106ce10d82871d86087c76f82c1055904f67cb8737039903ae0d98e51000638a402180eb22fa1d6c3b982bf006e04f405b83730bda203c0f68de7095e411c2878511063613841b7413d808606cc72880eb000638a4083805b1dd613440f58087006e3154802884101ce03b47718de71a6e012c25790470ece21dc18d813c81d7156407541b3866e06cc69b433781d63dcc0c886d2857f000c71481c7039e1d346f341b1800638a4777853300b63bac01b8e510342041c3c5812f8136379a021c0431dde3bc40d8812f1dcd06c602181af88b23bba097d0a9089a3ba204dc48d0a81014e94a874680873bc40298ee900860afa047c8350a721e3a021cef100a63ba4021806788863b9a021cef109be17fc40785110a2a19f4243805b1dd6014c77484cf0ac2000c7148037095612bc6f380e7039e218439f87550eb6010c01287f30322017c72881f722fa155c04d88490e5900fe0018e29039e00fa029c80f0006023c02990ad1c2a019c274843507f600744078003011e42a42c9859b119649cc7cc80ad033a10dc6f34067a15a13a421a880f0006023c2b8805300cd023e27485ff0a22145421a90ad06f617042fa80679c2a164a02dcf9500b6379c74b80031c52073c01f81af011e06c40338e44825700dc0318061109639440c88d3680b704ac097805b1dd90cce19e8e5080b706bc773843f00b50a6e247826123e904be74b808f101e315426d81b107f23e0494c812f214109962cf8484835f000c71481af1bce099401f81cf1d2d09960478f95053506be02b880f094a02b48b083f3084220cc2af412b8952129c19b408f82563bb40478eee825f23d452f412b9dde3774773844104c903ae8668ee8807f04bc07580031c5200fc0838e511dda203c063908481d70a4c0018e29007e041c72883a71dda266c063c1911055023e223805b9f2a3ba201fc03f00b63bba01fceed01d6000c714803f006e023c69b80c71dd6450c8a640c7811e3e541b5408f8ac20e9c2028eed01d6000c7148037101e01440128e970322394421b8ee9099204ac77583f3011e) (ReplayFast.packedGroup 6 0xd407940b7804e19ec05686df01e23e1203ac0c1009e01e434c805908e618142e485c502a500d634c80c1015a013c7d88fa9006a21540b84035820a03040568fb10d321b7c36787030c32487c30b823d0c36009c03c867b006a01d42288cd7197e156405b863f0c76331405f8cd8816f2ed45d68469170901d6667846321d638da01ac5ed0cf61a6403c8027009e02b430d8617018218ac11e86cf0c323ec490f86df0dae436c01a8057020a01647d486fd0c4601d405b80e51a2603b60bc8cea81cb061419640b788a204142f686230cf61a6403c8027009e02b437e861b0c2e03043158fb1047a186490f8fa90dbe1b5c36790db006a015c02c8075016e18fc31d80e502f2341c05f8d1c81cb33cc66f80bf85f6215413b40b7815a1b3c02c80c11f621a6436f86d721b6015c30c921f0c2e013c88082ec80eb195403a80b70862284c502846913d502de6598d1319d634a40e781e711ae0ad415d80b71aa101d604386a301ca01d422880ed021627c40e381cf01ea1ca4704846b017d042e2c28de0817f079c228803913e220dc3988737038e1fdc0e787570eea06fc0fd8dfb0bba0f0c05f40ed9b82073c01c87351cde1dcc383407581ca24ec14e808709a215640fa8e93208a01d416a87310e721d5c40285dd0cde0d4413182771d3503963fa80ed01ca377c2ac8dbe820b02b43678fcd01823ec434c86df0dae436c02b80351f52186490f8617047a35fc027802700f217b4082902f12490416082810b08a23aec71a81cf1c05042e2288ebb0bfa39a2082cdd91a2a365c6688d89196a33b40f581790ab22042060c0ad0cf61b7c31686cf0e0643ac33d8691084e009c0d140ad8d32002c03c80c1230a02b434c80590cf6030435a86bd0216013c03c91850016181c2e2812302a6009c082410b8cf6120c6bf847c820b38f42318cd081831b0400580c10d3202b602c80ad020a0bdc23483bb15cd04161dd8afe818319ec34c84010016016402781050246132c06041058cf61b7c88f40c182a6166471f40ad94f6299c2348a54809f013c056867b0d9e03cc027858d0d3219ec05686cf0c5e18b47d480c10016164412783b48183009c33d86df003e27743b0819d064a0f7c1468ce0815b013c05680c10cf603ce36f84f3013d030636f804f0d3219ec2c680ad004e18b4060842107e203c6875811e81d71c7408b86da815b013c34c86df0dae163405690db0c2e08f402780270cf61b7c87581a281cf0cbc20740ad9cf219ec36f89dd004e02b41cc861724920902056c04f0b221a6400580570c32163490f8027015a06744b788af0a5d02b634c800b00ae1864027858d243e006430b823d0c1a19ec2c8802701ce1ad434480ad070e03cc0e1830081cf013c33d88e2809f19ec02780c100f20074367860500321714013869901ce3a3490f819f034e0e1c670871c81cf095402740c1a3b218ba056c01d002e006c12d813122e618ba027c67b009e18b434c80790c0a171421083f100561c042e480ad0c121004013805923a6424c3d6819f034e25bc27983870d6e002c344907901820f040b487a50c2603cc09c85208183371c0608a7b14ce29542348f40809f01e430286990b8a19ec8f880270c32185c31586650065009e03c86990cf61b7c07380270c5e3a3436b86cf00a213c486d40278cf60a1c35e850d1a4e093c05b869923ea039c144912b0d6e475436080eb004e06844b788af001625bc0228a7b14ce295483c84691d063c1479083a5148d009e027867b050e1af402c80e7051244ac03c80eb0c0a1714360824f0d321adc344827d0ec21ec43d6891d004e1a448f086650c1a0ce400587a501e603c400140f394f6298c51d8a6714aa19cc51e40f18c7e20f40e58eaa81d719ec14388e30d79039e03c86990cf60e3c3178e8d0c3201447b985a7084101e633d85e30bca062403c40c78a1a2482060c46504e902f61cf817d134e0ecc4d440b7855a38c4498409b824607ca04bc78b10720762045c1dd054a03ec04b40898e32071403fc6d106b1019e3c5838280c714a44e340318062007412e405b8cba1042029c6f30cee48347e6852300ba4272021c059069a2baa01fc15d05f61e1201bc5df121e0bf438e401387ce01fc1ce815480073a5c0018e29006e203c02181eb00263bb401f80f30be2379c0298ee700c6121c88281c7042e1dcc3ad805b1dd202240c6405b80263bb401f8de700a63b9c4078063090e441402b80af00b63bac1f8810d1066108a031c013007e379c776806700c601847288d37018e1e2a033c04300263bb42f880f300b63bac26881eb010e000c714803700ce074484a406780a63b9c0338e51011228e477982dd01363b8a044c013007e379c7768ee906d6111c044878a80cf004c0218eed0be203cc0f580031c5200dc0338ee301363bcc045875b0ee60302045c0031c52041c0298ee7008600dc045409b802600fc6f380531dce015c62a82e31dbe053c8ab4067800638a408380531dce010c0098eed0be203cc02d8eeb09a207ac0438037068a3bcc03384ff0f9e1d6c045c85f14723ba2033c0131029014e00984551dd9004e05e801301d63b9c02181eb00b63bac0018e29006e014c04d808b1bce039c246886101aa1cfc39d85d30eb602e4033917d00c23ba47288d3709ba07e4085409b80b63bac0758ee70006)))) (q (q (q (ReplayFast.packedGroup 6 0x4b602c86dd025a21b48dd89a0825b016424986dd237621fa095c059128d047e1148568823b06ac56a4119983a1c4208bc0cb2081044e20f842500ae057a03cc063075a01e2086c4ad0a1d042e02c86fd0b0639aa082c08100dd03d66c280bf0b460512079c2f10c0503ae07589a51376083c4df40eb840e192c50f40e59c9234440bd8e2081c719fc56340bd9cbe11fa03cc05900f2275406780bd00ea1f8a03cc0790cbe275a03cc05900f2033e00589d880a7185c02940c787ea1bba060c0071391029e0058b1c8133193c1ca4089848e147471386a4810b091c341841b001e41f49204081875a004a037c00d00162c22006c94900de2c1c336800c80df00340378b0101022c24004866116050206006806f1602252403ac31709ae093c922406f8cd62c2431186a312921bec4358b0280a71bcc5788630806f10f4881861923c1004e0098fd7167201641d98aca8027002c5a8400f863e0a7c0c14007801600dc02c80070026257a003c053001e1bdc4568375108e004c2ef806f00ea08c424f800680eb003c029881b0d3e177c1738363115a05640fd899280df003c2ef881b0d3e22b417385bd0b6e07ec02983631325014e02985bd0bbe003c17386f7002601bc3ca85b680df003c90780530dee01bc36586d903020ffa037c00f0bbe0b9c37b80130f2a4942029c00f1036177c4238363231222b432c920f00a601bc0cc86430f8901be01b87b680a7177c007881b0d3e26f4456920f0a121da40e380850cb203ec07f884700a6038c1a8803700b20b9c37b863700261b84292858d0ada150c52b80eb24423e541d08367034a203c10e85ef1ae20b6404081eb04d240043be84d50e7a35a404c8f02806f003c1b185df10361a7c01b88ad241e14240ac80850b7a1b7417386f70026387c03781b902d60d6c1af83050cad01be0078e1f006e1b7445686f710361a7c9078509010a0d8c2ef815901c203ec02982e7002601bc3b486db226e0164354827b11bd014e080920e806f003c36e85df05ce46242de85e103f649840c085b6801f22b42ef920f019e003c01b86f1124a48b402986af0d62143448181fb0111014e01b85df241e033c2ba4037801e483c067803701b61a842de8037241e033c2ef830f011206dc0dd80e50d8e01d201bc00f241e22b4063800f241e16f406785df014e00dc36885b300a6032c3504037a41e033c01b40a7a41e033c367803680a744c408c88090409003e2ef8013121e1b442de85b30d9e483c06788ad01ea06e42bc800f004e44c408c8479093a014a007c5df0e3e029c07a81b90ffe177c38f8013121e1b4492881fb060616f42d986c7241e033c24f9299001e03cc14d80c081eb177c38f8013121e1b4492881fb060606f401780f38b7a177c36885b30d8e483c067884709f6003c47a8826819f177c2de84db09c20ea2053d20f108e177c2de80a7061e140401b86d10d8e13ea01bc0370d42243a053c0a70b7a177c089920f019e243c27080e502b1033e90788470bbe16f436885b300b2033c56440e58bbe1c7401b890f03f60e4c35040cf823a16343d840a7908e483c0f480130bbe16f405386d10d8e16cc11d84db09f6003c23f80cf0af203040138512819f483c2de85df0da216cc26d823b115a1c5439588a306ed030602c80130bbe1c7c2bc830305de0be405d80310521029e907890f09c200dc2ef871d0b7a044c05381fb072604ea053d20f121e138401b85df027602262ef830f02b101fe1dd8af880a72b043194013811203042ef85bd241e004c03f83710e3e0f444e7874f00a501fe009920f0112177c2de807f01921d3c029815880ff01fc04480c1076101fe90785df115a1ac408080b50b56029a009d20f0bbe004c1f2871d0e3e0bc4080807e80271acc2ef801f0026328440d800b0f4a033c1d68e551639033e3318b5e8027033c42388ad079e02242ef83d11326483c06089cf02020f9c0cc801f0e9e02148c0871500261edc0868a56802716f490780c10112273c07d81dd019e16c400f85df0e9e021408081b923021b7448d80130db6006c1a040cfa41e030404489cf108e22b41e785df07a2264c08083e7033215b41cd8598811303042ef85bd01be033406e920f09b614042708089099903062ef85bd01ca030406785b301e6136c90740f3818222b407a80f2818316f44bc86b301821bc437b8204818316f42ef810b0b6622b48c280e5036e03041e79181020a264c409801f0a1202140dc87430e161b84126410da53e11fa085c309115a177c8c280e5036e03041e79181020a264c18683e70332204c00f86b3037216f436586d10a4a191c163815502760b2c00d83ca820b16f41e4831281eb16f42da8f8681e716f42ef80e5019e16cc23f802f037a03242f085ab067d033e368852d019e1c72072c5df0b7a49442db83710a563d9c273847e81830f940a0830c817f3d3c77a40b7875a02da05ec063077226e205bc05900c502b692b919680f321ac3f14063801627447eb806280eb177c282815900a607ec38f86af0e21014e1c090ee809f10c45dd403f9ee6421431a40278cf609ac013403590aa00fa013c67b015a1a64013907b0b16014a013c0ad0cf60304027802700f21a642138075118e3ea402c80350c0a1c0438185c9105e1bd40b880b703861fda05bd125017900d633d8427016e) (ReplayFast.packedGroup 6 0x1dec32b8c571842078461e863f039e289a09ac6e1005238c2094c0910e1a1b7c36486c70dba1b843858129083e41bc201813508a200a40af828100a2195c4b38205001612fc3d286b1113d057e5f582bb17cd04a6048870d0e1604a40af8403088604d20afc6df0dba1b840aec00b071504d662682bb18cd04a662582bb18c9039e2288c7681cb039422e80e681cb03945f881851841034622a8c74816b0d3c06886c90d8e040405a91cf0655048636f86dd0409047e2318c8681cf2f8c46a8be48153002426b82990f49029650485f8811f0a24317407f8b8e0f5202dc05913ba28ba021c0430de2002c37b80a50409010e02d804300fe141c33e8cb10e260c3a03fc6f90016029403f86f10dee1e940b7808f0716197c59680e7176501fe378800b0dee1e9405280590151016e00580a50de21bdc02c807f0d46016c00589770016196c3d2407f80861b1c03f8f65023d01fe378800b0dee1e94052805900fe02a632f8b1080ff010c37c800b0de2001c37b87a5014a05bc5fd808f0dca047c03f8bdd17ae2ccc5de8bc51726094419784690ce602a440f90d70c7a04d203fc6f10df2002c05286f70f4a01fc32f8b2c80ff010c36382610de2002c37b87a5014a05bc047832f0716103c03f8a62823f1bc43d140b7801633ba052c043004e023c00380590de21be437b87a517f602945ee80a716662ef430986ed0fa602dc75f8b92816f097c02140a58de21bdc33187a4811f1bc4005836900161bc402c8af30086023c3738ada811f010c00380590de21be437b86e500161e945fd8af317362c945d1860f065e207c362881d0f361fb4405808f1cda2ea4579832f173a0c8c11180871706047c1ab8e231ec1023e378800b06d1010e0058042809f197c3d240438086013c37886c700b202dc33f91bb07b9013e0b086f10dee1e9402c8169075a0f1432d8b5680871bc4052804317622e6c5d78b871d122eea021c0a50de21bdc3d2815f0df21b940218b2516562ca459185d30a2d010e37886f70f4a197c02180a50de2057c0278b9d17061bc437b86e5092e0d745d4404f8de21bdc3d2804f1782198c5e2867b011d013e37881610086174c19780a50dee1e940af86e50faa184c5c8804f0491010e0b080a50de22fec37b87a502be1b940218b890242184c5e54121865e0ff2052c6f102c21bdc3d2815f0df21b940ae816f0242029432f8bc682432fec5cd8b27175e0cbc37686c511521f4c3f684050a6e04840948a6303be41aa052c6f10dee1e940ae816f02c21be40b580a506622c7a052c6f10dee1e940ae816f02d61be45928b290ba62fec0b0815f00b21b9440f86c51152435c3ef87db080a119c2ae912d08561de41f080a5075d05be307861317a905ae0b0832f02ba1bc45fd86f70f4a41443ed87d5173a241c5e0415d8d02023e378859317f6058437b87a502be1be4367866302d648648f08189084e023c202815d0a6a1f4c3ed87dd02de05c45938589177505c62188fd31df2174c31c9051165105be5d88b2b177e0a845e5416b97ba2f345998bbd178a184c19787d482d31b3c93c80b682c3016437883af0de20164579815f0de21bdc3d280590d9e49e4588860f15f2146c37c8ac30dca2b5419a87b882bf1bc45cf4159848a10ca089c59b0a1e0fac18e8f3881130164100403f9c561c7201bc957022500d601a8325011100d6013867b0d7a00d407f803f234246d43678a7323c100d601a867b0d7a1adc27090cd0d2200da01ac67b10ae00d41cd8088806b0a5401a8296811302241334155847e0b3a08fcba90f4a184c5c18ba922ea2e72076c11f0daa118c22480ed199d023e02c8af3049e3402006c00d011d053e0068538828b178c3d9407f80b201fa09dce1504fe04ea0a0c1b5231104f60fd81fd124904ee3788874805b488401682b28273144478a895c82671bc43818fcd23121a542ff81330e4504c602c8984825f2d3402c8788825b016437f4127819603344a5412585720af4764411d823a0aec15e8c60823b311415c8c46820b064c6c3802f117e033e37086dd0b3102fe1798347205502de3788059075d02a602c80a901ae1f4c3f290d30ba21f643e3849109de02dc8c2810501ae1f643e38803078902de05b80a981522f1205bc959016e0eec4cb40b7823a28ea054c0a90f8e3eca054c7d9193e14d2043c0b7019d0216059815301523b42041c4b722c607840878726801b002c0064081804e0212031c1530dc24992006c00d00b219e446483ab11890036006812f003e0204006812f224a007c2c885610106021c436806310f6426409285bd0f42234a043d125003e16442b086dd0926297c043884f133a21a2043c1270f420eec4474083801a04bc892858b003e221446640818926457a006c00d025a04bc02c91250ac2020c040813b010e219c28f85d3206a1fa43f08fd30261021e05f8493010e04e47a991250b2a43841dd888a82731fa43f083ad10d60c84488851f0ba615ca05fc083010e018c468851f0ba640d405f87e911861f841c2857302710206040813b91a60eb448a4081a24a163c1ce8081075a04f2040c0810fd21f84468813b119904f604087e90fc22434488813b8ba61ed409cce1506410206041808722123d4c4a7400d92fe0164040800c826321ac190412f80b204ba096c059025a04be47783ad1255)) (q (ReplayFast.packedGroup 6 0x2902042cc83190e112c5f84029810a001414886df0dc202ac05c8bf100522fdc4ab83f108922fca05cc02902d602ae014846302f600a423180f90dbe1b8420f8029010a316c055870d0e160fc4429895725423044627863701d1027637086df083e1c34385809c815700a40028c6f08c62fb2050c6df0dba1b849478ba2813b214c2014085810a0482017c6df0dba1b8c0178b7681234a746274085800a02145f6802908c631ba042c0290122021435386ab1932193401480f8810b024401486df0dc205bc22884631922321c816864d083e214c02e8c99090e30440428c4e812300a436f86e117ee1aac0b7844917e22fcc20f8853205a19342438bdf00ba2ff45f3808585ba0272014c0850052001414880a1016a02ac2578090816b116422e8bf881572fc42328c88814300a400286df05220214370841f0066137428980fb01231c2c00282d30dbe1b74050408580520014148808502d21b7c36e84dd000a1c2c048851301f60b4c050c353001601c40b640918dbe1b74102864d09ba1b1c04880fb0a2a17fc38c40918e1a1c2c20140858dbe1b8420f84af090e00a400286dd052e0a441028271008a033c0bb8199219a057c2c985ed0a12078c042805f17ca114461f4085984611445f04071800a04746048c05056e301a024c00518da31fc61f9011181d00ee36e86e10326166201cc6e1021615da017c23915c500a6017805d251200a413d86dd0d8e1b2432b86df040900be0b4802f09ba00a400286df0dba11741028459007209ec31b8bf917d204145f1803b1e022f845f2810703ce012428a850f01f6002c2169287081a4a3a024c04702ee1b7c37185ed1b0e3e541f4803117ea088406a8beb05862f7a01dc0290e1a1b7c36e86e10dc60d8407282f3017e054c042810f229e144a017c02917e200bc01cc6df0d921b1c36e820504f6194a017c6df0dba1194644827b020a30a4017836102fe30f2017c00518d6315c16c84651912018407781771e0222446108c3d18fa00e438b873119163e5405c8c84805300a45f78c7500ba4a24073402988ba2fba002c70d0dbe1c2c3718045007601c41788091005213ac6c3909f000a2fc40b788210d624984201802f05260b14018402f8dba1b8401d8005005201c4275909f17e211645fc85990e1a1c2c0b786b105e201144109261080604040488be91b0e0fa48a98637050a06641cc810517ce2f841cb8be300920b04083822117d5001603880291b0e0fa400e802f09d6427c8a986371f2a024438686c70dc21c2c37182870516028400286b109a60ef487b840302ae0b04003878d18ea000c6318c491866046402486e881430a2c63c807100520a2c275909f01a100a6048807100761b7c36486c70dba195c102831b0d6202845f98c91050e04d401440a180e21b7c36e82050d6200ec224812917ed024601d809080e300ec0388091850209fc5f7407180e21b7c36e870b0122109c102409180e2028436f86dd040a227c18d87a50cd62ada038c6c90d8e194c674870b00761c3436f86dd0dc20a0413c8bfd17ce002c0388403083e0e2c5f84071801600ec7ca8bf50dbe1b7442982ab17e22fac312867117a900ee22e80b50e163e5438680710806214c25c8f6f005e1b2c04890f705820c1c162803b0dc20074371815707d2194431b817118ca308461a864d0212088462b4091816a1c2c7ca870d00e2100c42984b91ede024436f86e3006202aa0b8c0b50e1a1c2c038840310a63e5464284b901221b7c36e8c8d02e209e415580ab18ca0c6c1bc4171816a1c3438580710ca21b24363865280e31b7c370841f016a01c40b8854f08c605ee0b78c8682e31b74371831b064a02da08fcc75095e302a05ac0b10dbe1b8420f848701421b74231846508a2324c6488599095e05dc1298c0e816301c40b440a18dbe1b2436386e10dc60ad40508031050e255c13c8d8b087205a2050c2b5023e028405881711ede433470d801d01562f7c5f886dd0dc211645fc85930b3242dc05a839917dd02ae0b88f6f003a386c866803b08ba1b8436e8465007a164c2ff817b02ee04046068c3d191602ac85b81eb038e40e405a417b8dba1b842658599007b1174644403b807a00ec62541718162057c823816982d2101c5f94169888611445f8415f981e11445ef40b18502001436386c90cae1b7c36e82050d62227c250400585160a0402286c90d8e386c329800506da134a050c0b1014204a61458c78814302c408f8129056a02845fb80f988a23242058c11f02520ad409a8799014303e4386870b1f2a214c25c80af0162007485386dd0dc246142c980a0826b1c3438591f5026a3e5442984b8826b0a2c2248c7682531c3436f86e10e16304422a8c0d083e100c25f8c0f07e6112c212805117bd047e0948091056a1c3436f86e10e16057c09a80290806107c0b4816f023e2fc20b7c45d02d711545fb41698dbe1b84386870b01220ad4094815f026a00a4201841f0dba0a2c0b0c15d18e900a638686df0dc21c2c648845508c6320c0148bf2826b1b7c36486c70dba1b840b081351906117422c8bf319260a042c98657040a15f4188416185d629747b7415f88a2024438686df0dc21c2c221844902be321c5fb8029883e41bc01480510985057e22684430856024438686df0d921b1c3718101026a2fc46258c890502) (ReplayFast.packedGroup 6 0xae3c5882f0345005e00b80d30bc602ea00bc58b0b22041c00b802b10de10d403f8421034617fc28986b1194101fe342841b00fd041e07980e10bca02ee91680470d0a25e408380e10176486a083cca109c213ac08381098516387a083c58b02a1000600089df0de20b2c08381090c0a162c9168007005904262f28144820f47342c580070002032c16586f1005904162248f16800300048e6410381c225148044001800217ec65086010b92171c24785c5020a107c0d1899f00c900068e685910b161e2c08180070de204cc42a800082074734055858b0b221e2c082841f01ee040c0d1836300c9041600386f110aa0024000c0010521040e3c5841f0203068c07cc6f100b2215406a40f78bfe03ec2ed8512800300040ac405b8002016a044c001011103c6000833a81df0004121402d800200b2074c00114d5039e00089b2815b000405640e58002061a06ac0010c8d0346000814a819f000411a40bf80020fda04fc001013d02e6000837e816b00041c640b180023d8a057c00104c102ae0008f868133000404c4069800201a2050c001126d027600083908137000492b40918002436a042c001022101c600089dc80c30004875405f800208b2025c00109450126000908a808f0004388403d80021b6a01dc01b003a188201cc00101e100c651785c9070500be0008d1b0719001600083888007000c002812c80073f5c001400d882a10744a64005876604c2001c00b025d000600280030002003436f86c90d8e1b7410282830ca5000e001802f089a31da017c003013a116463a40038002003436f86c90d8e1b740018005040a194c1418c7a800b0004002928c8007000c0008ce9000a1c2c35b81208007000c00686dd0dc220fc8548f950bfe16640cd870b0e1a12e436f86dd0dc20582001c0010d8e1c62000c003001a00f40cd8195000230942268459184602746104001807a000c1cc86e1025600f4001800d005e1c2c002800107320e1c14182cd056a06540c7819b02ee002c36e86e301ca31046388c2d18ba0d54640913724e2257a017c289001900060068003007a06540cd800b000a1b7c36e86e1000200bc55d8aad081a00e40728c8902da00c452040398e1a305c6128c21007200c4305402f801a000c01e81950e1a000480a81db07320e1c00580050076305c60d8c15005e0adc1ed8c19226e307a01dc00d000600f40ca870d000240540ed8399070e012c07b80af0336002c36e86e10dc600ec017804701ca41d2023c00518e2011c15b913718d100ee628803b0d2e16e42b2928680030034001803d032a066c005870d0dba1b840f0804900e2000402f8c39180a31440e784130d2d017e0068003007a065438681e1001602840cd80490dba1b843718239070e0e645798a3b15c6300489b80e5008d00060028c1718360af400040498dba1b843718aad090230942b28aae807b002c001800d000a1c3436f86dd0dc21c2c37182890f16019c1698123007a026c60b8c1b057a0a0c024816302d90126385800505a61b7c36e8c17183630840008625057a2aea023c005190231c41ed8c40807b003437086e3032a054a018c6df0dc24a4a001c0030dba1b840188c77089a0342018c0030dba1b8404e8c7508b20342001c00d0dbe1b840018c7908aa112463a928b18ed000e37086df0e161c3400680ff09c200f428983d5090e17b436486c70dba08140018c75023e01447b9928902ee31dc32b844d05f631ec07081e903c6046402f8c3a80071b7401e86df040a18dc00680ff09c2144c002870d0e161b8c221845918ee31ec32681e900060a3c87f81190322011c7b78403184e0fa401882c3020e0884631403d8dbe1b7437080ab0a0e107c0b040298c7e1282006c00d08ca00342b08029016a2fc2014c0b9001a00a436f86dd0dc2107c2838b9e801b00340248bf8801b003401e845d009242a46444049801a00a4002883f0bfe290201ec6df0dc200f420f8168807b003436e86e1007a438c0308457088a01246484061a1c61b8400686dd010a01262ff8592807b121c00680050dbe1b7437086e308a2324c636803d0bfe12bc2ce8c0f02ee094c15a82bd0686313201ec6e10dba164c01480050e161ae437086df0e1a0f540068c3f007a323c1f988b70696255c0818c0f1846024449c81cf009100f60068c3f0bda324401480050e161ae463680ef090e018435184c71f161f340a7871718fd003601486df0dba1b8405c80bf001a00f4871841f0a0e2e7c2288c92807b003405f80b108ca00f2058d0cd017100ee51f8c50801b1b8436f800d0dba02e4014876b083d003605c80cf01aa02fc014800d107e1b8436f86dd0a0e0572006c6dd0dc21dac36e86e10b2602c400684d1140e3212006cc3d016200ec614817f0a0a14340028c6b00c21a8c36e80e7191a01140068c7d05fa03840fd8c35166e32142d087331842066404340e7800a1c2c6a740d5819e02fc06a8c2f01ce00ec64d40e788ca02fa06ac00518e61b7c370845108ba3254645885307e2107c6218c1312ae121c0bf80d481cb159434b40d5902e314a067c0bf017200a436e86e1019e2e7c01480b9017e033c36e86e101a3164c63d40cf8dbe1b84283841f08ba31d205fc70d0dba1b8405f80b90dc200a436e85930a0e1b7c20f815d17e102fe5fc8605173d02e601480ab800a))) (q (q (ReplayFast.packedGroup 6 0xbd428c90ed012e1e1c09c804a80db003c017849b004e019400381a3006706b409c402f9fae003a016c00f0de21c0c00786f101de00cc2b3800700e600b47e188ab005e1aec09c8705093500be18a9144805b009c00786f100f6149402480ef00da15b438b80730d36159c43180350b7e2624070858f006600bc032800700b22634016404980be10ca016c29123ea03fc03b80e7005a01242eb865f13862a8c1088ab280f7003c003891880e7003c00389ef123101b6378805901e202f2019c0ef01c6001c33f8033001e1bc42b3813901fa09ba019c00f0de2159c4d887cb05ea089401989250bd2038c046810301fe1512019c0ef001e1bc406887cb05ea0aa404682250066138c38b9137093619fc29580bd0b6e170c18d815480671bc42b3896b0ea603ec0c1400f80b2003a015c331065e022a007c121001e1b32013c073045e01b494d802b0282051c1e6869511ba009c37b9189000e424c35d84df20ce021c02c80d502e6166c01980ad02f901ce435806d8d2a00ac03d8266808f3b246f082b91d9d00ae0a09189008e00ac2f3898c8057011c0a0898d004e46240398f450cfe1c3c1178047126625b42e886f7000e016427488a7064a04ec00180670056002c205846900fe3a2403684f502120404041802f04723b7203fc06f013e036411c880080e715fc023c0270d2a001c06280d30a221ad406980c5045e016433f89cf0041009e013831b00b20c9401040278cfa1a5435b40078142000402c800701d6009c1dc80f6804f000402c800f015e042a003c04700860004013800b000e000c24380670c2211a408880730e3217442d287e90fd61f0c3eb87c7101645d40ae865f092a32e431384a108be0aec06180d7014501ce000802700e6002a023c001004e002c02380738d2a197c250404780020164935867f016e49ac33f8047117a1c6c4e78329076d011e01380010dee128432f800a806f0eb4048401f80b20482007c67f001e00c418f818324661eac2868154801f003c18f808107b219fc05980870b3a01ac00f81c7000a011c0ae841f006e075c0ea878b1d1500de18f8f1b0d860f6415a87531c020a2413d8d831dee01cc23b401f803e02cc361800f00d6167418f80810cfe04340a9804700fe38cc20f84b5006e0fc425587530512199a03fc01f0016103405283bb00fd003e214800f01670e648ee400fa482003c05987530f160c7c148822b20f902ce9208ff9001f19fc059800e81b3041446780d8805703ac1d980e48017002c01541138016044a054c00b01510486005847a823f002c260411d80160f7208cc00b0431045600583ea8223002c5fd410f80161e4a086c00b0245042e005895e8213002c5cd410780162d2a082c00b176104060058af881ef002c55540eb80162b9a072c00b16c103660058b88818f002c52a40bf801629f205dc00b15a902c60058ac2814b002c57940a380162ab204fc00b1569024e0058b428123002c5af408b80162c7a044c00b168d020e0058aae80ff002c53040678016019a038c0f108fd019e5ae805901250186292800280bb0d0401e405b9196000a02bc149007901562d98002809f10bc001404b805a03ac02440318dce0c5c1f29127073645ac005802b000e0f441e7812701c20d8c027402b96ae0eb402c8b10802f0434023400180aa005c000802b034500068e685910f16162c00086f100b21c14018402d8096115408284490059012e02584431e323b5c15e8dfe8097381478e82bd1db101260248ebd08863ad2024c45508923aca00bd1cd0096162c00b86f100ae215404440178092012c8e680590b2211cc2c58fa9002e0762025d1cd00b601542c585910002001c3788061019603cc033807121520364012804b1f1a1a0403f8fc305f6017203fd06f0de201641e987170136109400d8341017e0d9401d404b809601c60338061239a162c02a805b0bf6178c2c8800701961bc43c680711f2a121400e807d034501c602c81530f52089c00e84350345019e8e6858b00aa016c2fd85e30b2201640388067020101c68e6805b0bf6164402c8083016101868e6858b00aa226c02d85fb0bc617942c8800700b2038402480a300c2020c23a4061814612ec21689871f25016e7eb805a80bb28d414880c70169016e02a800100b24614517405580aa47342c585910bfe3284378805902a613842ff860100b6043c045806080b701640a9871d000e3eb41be4055a39a17fc650804900aa1abc0384055a39a17fc378800119420124270805500b6440425980f680ab45ac4c8897280930004378805900731c14517402d9daa0af46fe4017800e04f493782148003473400080170512387a00bc001049e162c02c85910002005c30080491da2005c2ff8ca1005a1ac433f809e805b005c2ff803900b200b201ccca109c215d2016c86b1282016433482e0802f005c015c06506c603e200bc58b0b22000402c80170b92012476840178002162c00b82c90092015416282c30b8e17ec16780cd02a21bc42c58001006a068c01c809104f621742ba40178002001c378858b01ca005c0d1841f00ba41bc2e386850985005e127800180020c648e680010b22042400b85fb1942001c2c585c90c021bc438e802b09d622f41b180590b92054c05281150cc60bb2015c0590e1e096407986f1046e0354015802d05a1) (ReplayFast.packedGroup 6 0x185c8d88009008a18c2008c00500b220cc010400b8086037c06e802f007d001600f800b00b200c40088051000a00cc3c58067217614ec06882cb004100460058005000e0004019853f002e010c018801f02ea001402c8019001600cc2a180ed00f1002e00f80050086001c0008031002a00640d188230022002c030805b009e02743228084801700040038015000a016402180190346143c0b2861d0062002c75280570035006601b8064802b001c0008015004e1e9a00ac031000a0164021806b1d4a0344437800b00ae019c3c580690c6e001c00080190036115474e8ddb1d4e3a5400a8ea0803300c402c8043000a01ac005886f00ce1e2c0348637000e000402b80d100363a6474f8e911d46375400ad01d05ae087c020400b8dae4a7c6c5400580ba000c00285cd0086016401880ad0136008a002c0350056010c00380310016001401c8419002a02d4024829100c6012c0294015806a00ac02180070062009406580c900a5002e014801503461e2c01e4003805200540d180350086001c0008031003a002c01d8061000600b400c400b8062010c00e80010022080c005403d8086016401885cb097603c401e8265003a0a8c030805b03ba1bac02680e91019005602180070002009c08b86a100a9004e00a801280d70a0c00940698516004a033c2890025011613d8012806f1a742748036805b032c029401d808a03740164011803a004200dc01d00e1002e00d800a80cb03e4005406381e6002a02fc01d0411017600e824a80ab0074271800a805b00b40054053803a1eea027c01d05fe002a025c01d069d008600e8020808f00741a44045803a0b7a021c855001500fe801800a807b397c00540399b26002a01bcca1001500d68e6800a806741ec00540318de2002a017c01d07ad00ae2c7800a80530194005402780161bc4189401fa36e002a000c00100150026004800a803b3f5c00540139c3e002a008c2df007e41c4324400f801600d4287400b80b21b3402c800b0156173c08e400b80b21b3400983ad003e0c8c043800f001600a42f6859700d6010c3af8175000e016401380b102b6143c738400f80b200bc009400b80260164017801f0016003c2e690e1027e366c00e805b002244cc3f7401d801e002c01480070b9a04fc0ed81a90bda0112007c059021e004a005c01300b2043c0098059001e007440c879b0016021c00983ad005215bc00f85ed0026001c02c80a7004e1ab42e8918101620cd41ab83bf0b5100760058029003e1734043856f0026001c02c8807006201841d680a70d5a1744033805523020072005d0e1010e1fec3ce87f9100e007c0098059075a1b34341800b00ce1844015867507461d7c019402b80b2001c053801f00261a240158865077e00ce34980b080631f9c01485d3119e019a015c6890d16012c38d402980b2048402c8029005600c4037402b875a004e014801f007a016405d80070122019c00980390056128401987d90646021c0238089106600da023c57b0cb6011c4bc800a8057019c0498039020e001c048801309f2013c02f87fd00a602242e6800b0c22016405d875f064600ac045808701ea15bc03086ad0ba2017202fc05901761e7c18b875f064600ac04587c9010d014e005861100b202ec811851b0fb641443af808a809f041c00989791066011c08c8e3a8067202c33480330015011608a8044807f00fc324404b8dee1282013c06f004e029a022c56b108900de0058669006d00f602c8001006300c408e403980b20472017c3ad020100a602c86cc802b21bc20e878b082a349c00a92030b9a04da00ac0250512107404786cf21761e2c06582330596016401c400d802a003401740158f16173400681e110de105420e853d002a01a402f89a2801b49e401280cb10de10743c58f73082e0a0c144808f0e1e0abc067800d007a01148b191ab018200a2022c86f051210741419279004a032c15780cf001a01b401ec0250196032438280530f7500be02c8e1f083a018c01280cd1bd203243c58f73082e019c017804b115e031c05f846909ee3cd2017c087004a0324437878b1ee6105c030803d001a43d4457804f018e02fc92e84f71c5a39640bc8eac80530094066909f0b360c74089811505063d3477d8af10051006e4929003005e036c324400980e6364c30b86f3082e105420e80091cea00f400486f315e201141a9826d2406046c30b808510d638540a6828304fe006c21a8143078d006e3fb801b064d01ce6c986170de600f403985cd0de62bc48d5809880e717343798415083a011430f895b2406150c039811b03b501ce30b86f3017217ca00dc09508a2006a038c1670cd20d2202ac03b00a901b602c811e803b007402ec6f70e32015434e80708097167c0e040038bd2000a023c5c3000500ee2df8002807300e408f403380ea02a2017c00713c500b60038574804f13e4075401d88ce3edc250401b808e006c6f682b71be1006e09284fc801f0eb40754007800e215400740198ef615342c9859503363f32003c007001e1bc43818919001e1bc47e6800f005e00b40038059003224947cd801b01c6008200dc0070065006600786f10e06003c3788035004e016400c8d930f0e039c84d92590076017200cc00f005e163c24d80270de20194016800700da0a2c43782890f1601f400d8019003a)) (q (ReplayFast.packedGroup 1 0xac021803100b2002c00280d5000e09cc00780110daa000c0098629001900460038035005600440008047008600c402c800b000a0354331805f0013) (ReplayFast.packedGroup 0 0xf8003006a00042ca400380620164021800b000a03540048001006a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29355 : (runProg 6 (evenMask 217) (s29355,get4 s29355 0) p29355).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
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
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h36 h52 h64 h80 h84 h93 h100 h107 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s29355 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3775,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z749 71),(R (R Z4872 u107 107) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1704 65),Z6038,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2491,Z7012,Z2491,Z2491⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4068 u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1002 84),Z5195,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1921 u117 117),Z6586,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u126 Z2815 126),(R Z7355 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4358,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1197,Z5397,Z1197,Z1197⟩,⟨Z2058,Z6771,Z2058,Z2058⟩,⟨Z3107,Z7639,Z3107,Z3107⟩⟩,⟨⟨Z553,Z4674,Z553,Z553⟩,⟨(R u84 Z1425 84),Z5712,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2258,Z6858,Z2258,Z2258⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3837,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z823 1),Z4927,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1760 u100 100),Z6138,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2556 u117 117),(R Z7074 u80 80),(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨Z287,(R Z4199 u93 93),Z287,Z287⟩,⟨Z1041,Z5241,Z1041,Z1041⟩,⟨Z1955,Z6715,Z1955,Z1955⟩,⟨(R Z2874 u117 117),(R Z7429 u80 80),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z440,(R Z4403 u93 93),Z440,Z440⟩,⟨Z1224,Z5441,Z1224,Z1224⟩,⟨(R u57 Z2097 57),Z6794,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3317,(R Z7735 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R Z595 u80 80),Z4722,(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1443,Z5774,Z1443,Z1443⟩,⟨Z2310,Z6885,Z2310,Z2310⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3935,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z892 84),(R Z4972 u93 93),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u36 Z1820 36),(R Z6334 u80 80),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2632,Z7163,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z316 7),Z4248,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1105,(R Z5323 u117 117),Z1105,Z1105⟩,⟨Z1975,Z6732,Z1975,Z1975⟩,⟨(R u57 Z2946 57),(R Z7471 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z480,Z4530,Z480,Z480⟩,⟨(R Z1282 u93 93),(R Z5519 u93 93),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2175,Z6813,Z2175,Z2175⟩,⟨Z3376,Z7783,Z3376,Z3376⟩⟩,⟨⟨(R Z649 u93 93),Z4778,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1554,Z5826,Z1554,Z1554⟩,⟨(R u126 Z2382 126),Z6910,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4010,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z932,Z5019,Z932,Z932⟩,⟨(R u36 Z1836 36),Z6450,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u52 Z2671 52),Z7266,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4297 u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1143 7),Z5349,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2013 71),Z6752,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7577,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z515,(R Z4600 u107 107),Z515,Z515⟩,⟨Z1373,Z5606,Z1373,Z1373⟩,⟨Z2242,Z6833,Z2242,Z2242⟩,Z3430⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z4833,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5958,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2431,Z6952,Z2431,Z2431⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3805,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z771,Z4884,Z771,Z771⟩,⟨(R u36 Z1723 36),Z6058,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R (R Z2505 u80 80) u128 128),Z7019,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4086 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1010 84),Z5203,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1925,Z6614,Z1925,Z1925⟩,⟨Z2825,Z7370,Z2825,Z2825⟩⟩,⟨⟨(R u1 Z392 1),(R Z4372 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1207 u20 20),Z5401,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2071,(R Z6781 u80 80),Z2071,Z2071⟩,⟨(R Z3121 u116 116),(R Z7648 u28 28),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z561,Z4684,Z561,Z561⟩,⟨(R u84 Z1429 84),Z5736,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u36 Z2262 36),Z6863,(R u36 Z2262 36),(R u36 Z2262 36)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3858,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z847 65),(R Z4933 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1764 u100 100),Z6202,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2592,(R Z7097 u28 28),Z2592,Z2592⟩⟩,⟨⟨Z293,Z4216,Z293,Z293⟩,⟨Z1050,Z5245,Z1050,Z1050⟩,⟨Z1960,Z6719,Z1960,Z1960⟩,⟨Z2888,(R (R Z7445 u28 28) u80 80),Z2888,Z2888⟩⟩,⟨⟨Z459,(R Z4414 u93 93),Z459,Z459⟩,⟨Z1228,Z5486,Z1228,Z1228⟩,⟨(R u121 Z2119 121),Z6799,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3325,(R Z7744 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z599,Z4738,Z599,Z599⟩,⟨(R Z1473 u61 61),(R Z5784 u117 117),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6889,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3610⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3966,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z899,Z4981,Z899,Z899⟩,⟨(R u52 (R u36 Z1824 36) 52),(R Z6362 u28 28),(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,⟨Z2656,(R Z7194 u80 80),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z320 71),Z4263,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1121,(R Z5332 u93 93),Z1121,Z1121⟩,⟨(R u7 Z1984 7),(R Z6738 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2951 121),Z7505,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z484,Z4543,Z484,Z484⟩,⟨(R Z1336 u94 94),(R (R Z5551 u93 93) u107 107),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2185,Z6818,Z2185,Z2185⟩,⟨Z3385,Z7808,Z3385,Z3385⟩⟩,⟨⟨Z653,Z4791,Z653,Z653⟩,⟨(R Z1579 u63 63),Z5845,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u126 Z2390 126),Z6924,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3677⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4019,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z942 u20 20),Z5036,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1879,Z6478,Z1879,Z1879⟩,⟨(R u52 (R u36 Z2678 36) 52),Z7272,(R u52 (R u36 Z2678 36) 52),(R u52 (R u36 Z2678 36) 52)⟩⟩,⟨⟨(R u7 Z337 7),Z4303,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1149 7),Z5374,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2021 71),Z6756,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3022 57),(R Z7590 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z525,(R Z4610 u107 107),Z525,Z525⟩,⟨Z1379,(R Z5623 u107 107),Z1379,Z1379⟩,⟨Z2246,(R Z6841 u28 28),Z2246,Z2246⟩,Z3446⟩,⟨⟨(R u7 Z713 7),(R Z4850 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1659,Z5978,Z1659,Z1659⟩,⟨(R u127 Z2443 127),Z6964,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3820,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z777,Z4892,Z777,Z777⟩,⟨Z1743,Z6082,Z1743,Z1743⟩,⟨(R u57 Z2512 57),Z7049,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z247,Z4094,Z247,Z247⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5222 u93 93),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6634,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2849 u63 63),(R Z7403 u80 80),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4387 u93 93) u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1213 84),Z5406,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2078 u100 100),(R Z6785 u80 80),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z7690 u28 28),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z581,(R Z4696 u117 117),Z581,Z581⟩,⟨Z1433,(R Z5748 u117 117),Z1433,Z1433⟩,⟨Z2287,Z6868,Z2287,Z2287⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3863,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z854 65),Z4944,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1773 36),(R Z6234 u80 80),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R Z2610 u116 116),Z7145,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨Z297,Z4231,Z297,Z297⟩,⟨(R (R Z1074 u93 93) u117 117),Z5292,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1965,Z6723,Z1965,Z1965⟩,⟨Z2914,(R (R Z7450 u28 28) u80 80),Z2914,Z2914⟩⟩,⟨⟨Z469,Z4446,Z469,Z469⟩,⟨(R u57 Z1242 57),(R Z5504 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2136,Z6805,Z2136,Z2136⟩,⟨Z3351,(R Z7751 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z621,(R Z4747 u117 117),Z621,Z621⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5800 u107 107),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2339,Z6893,Z2339,Z2339⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3976,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z904 84),Z4988,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u52 (R u36 Z1828 36) 52),Z6386,(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,⟨(R Z2660 u116 116),(R Z7217 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4279 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1127 u94 94),(R (R Z5336 u93 93) u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1992 7),Z6742,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2956 121),Z7516,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z488,Z4562,Z488,Z488⟩,⟨Z1341,(R Z5570 u93 93),Z1341,Z1341⟩,⟨Z2194,Z6822,Z2194,Z2194⟩,Z3412⟩,⟨⟨(R u30 Z664 30),Z4797,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u127 Z1589 127),Z5855,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2401,(R (R Z6936 u28 28) u80 80),Z2401,Z2401⟩,Z3696⟩⟩,⟨⟨⟨Z141,Z4030,Z141,Z141⟩,⟨(R u84 Z950 84),Z5042,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1895,Z6518,Z1895,Z1895⟩,⟨Z2735,Z7283,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z342 7),Z4308,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1165 71),Z5379,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u36 Z2035 36),Z6760,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7594 u28 28),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R Z543 u107 107),Z4631,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1389,Z5635,Z1389,Z1389⟩,⟨(R u36 Z2250 36),(R Z6845 u28 28),(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3470⟩,⟨⟨(R u7 Z720 7),Z4861,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1689 65),Z5998,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2463,Z6985,Z2463,Z2463⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3827,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z783,Z4901,Z783,Z783⟩,⟨Z1756,Z6122,Z1756,Z1756⟩,⟨(R u121 Z2541 121),Z7063,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z268,Z4114,Z268,Z268⟩,⟨Z1023,(R (R Z5231 u93 93) u117 117),Z1023,Z1023⟩,⟨Z1951,Z6686,Z1951,Z1951⟩,⟨(R u127 Z2859 127),(R Z7415 u80 80),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4395 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1220 84),(R Z5412 u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2083,(R Z6789 u80 80),Z2083,Z2083⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7707,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨Z588,Z4703,Z588,Z588⟩,⟨(R u84 Z1437 84),(R Z5755 u107 107),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R Z2292 u100 100) u107 107),Z6874,(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3875,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z882,Z4949,Z882,Z882⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z6294 u80 80),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u52 Z2617 52),Z7154,(R u52 Z2617 52),(R u52 Z2617 52)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4239 u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1079,Z5300,Z1079,Z1079⟩,⟨Z1971,Z6727,Z1971,Z1971⟩,⟨(R Z2928 u128 128),(R Z7465 u80 80),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z476,Z4452,Z476,Z476⟩,⟨(R u121 Z1270 121),(R Z5514 u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6809,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3357,(R Z7759 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z632,(R Z4770 u93 93),Z632,Z632⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5809 u107 107),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R Z2346 u125 125),Z6897,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3990,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z909,Z5014,Z909,Z909⟩,⟨(R u52 (R u36 Z1832 36) 52),Z6422,(R u52 (R u36 Z1832 36) 52),(R u52 (R u36 Z1832 36) 52)⟩,⟨(R Z2664 u116 116),(R Z7252 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z329 71),Z4292,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1135 7),Z5344,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1997 7),Z6747,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2963 121),Z7547,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z492,Z4582,Z492,Z492⟩,⟨(R Z1365 u28 28),(R Z5578 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2207,(R Z6829 u28 28),Z2207,Z2207⟩,Z3424⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z4824 u93 93),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1606,(R Z5863 u117 117),Z1606,Z1606⟩,⟨(R Z2425 u63 63),(R Z6940 u80 80),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3712⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4056,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z997 84),Z5049,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1902,(R Z6550 u28 28),Z1902,Z1902⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7300 u80 80),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z363 71),Z4348,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1172 71),(R Z5388 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2044,Z6767,Z2044,Z2044⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7614,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z547,Z4655,Z547,Z547⟩,⟨Z1393,Z5644,Z1393,Z1393⟩,⟨Z2254,Z6850,Z2254,Z2254⟩,Z3489⟩,⟨⟨(R u71 Z742 71),Z4866,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1698 65),Z6014,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6997 u28 28),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3778,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z751 71),(R Z4874 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1706,(R Z6042 u80 80),Z1706,Z1706⟩,⟨(R Z2501 u128 128),Z7016,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4072,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1004 84),Z5198,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1922 u117 117),Z6602,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u126 Z2816 126),(R Z7356 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z386 u80 80),Z4360,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1198,Z5398,Z1198,Z1198⟩,⟨Z2059,Z6772,Z2059,Z2059⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z7645 u28 28),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z555,Z4675,Z555,Z555⟩,⟨Z1426,Z5715,Z1426,Z1426⟩,⟨(R u36 Z2259 36),Z6859,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3839,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z840 65),Z4930,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1761 u100 100),Z6142,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2560,(R Z7075 u80 80),Z2560,Z2560⟩⟩,⟨⟨Z288,(R Z4200 u93 93),Z288,Z288⟩,⟨Z1044,Z5242,Z1044,Z1044⟩,⟨Z1956,(R Z6716 u80 80),Z1956,Z1956⟩,⟨Z2878,(R Z7436 u80 80),Z2878,Z2878⟩⟩,⟨⟨Z452,(R Z4404 u93 93),Z452,Z452⟩,⟨(R u84 Z1225 84),Z5462,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u57 Z2099 57),Z6795,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3319,(R Z7737 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z596,Z4724,Z596,Z596⟩,⟨(R u30 Z1449 30),Z5777,(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2313,(R Z6886 u80 80),Z2313,Z2313⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3947,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z894 84),(R Z4973 u93 93),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u52 (R u36 Z1821 36) 52),(R Z6338 u80 80),(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,⟨Z2651,Z7164,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z317 7),Z4255,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1108,Z5325,Z1108,Z1108⟩,⟨Z1976,(R Z6733 u80 80),Z1976,Z1976⟩,⟨(R u57 Z2947 57),(R Z7491 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z481,Z4531,Z481,Z481⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5540 u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2177,Z6814,Z2177,Z2177⟩,⟨Z3378,Z7798,Z3378,Z3378⟩⟩,⟨⟨(R Z650 u93 93),Z4779,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1558,Z5829,Z1558,Z1558⟩,⟨(R u126 Z2384 126),Z6919,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3672⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4012,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z935,(R Z5027 u107 107),Z935,Z935⟩,⟨(R u52 (R u36 Z1837 36) 52),(R Z6454 u28 28),(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,⟨(R u52 (R u36 Z2672 36) 52),Z7267,(R u52 (R u36 Z2672 36) 52),(R u52 (R u36 Z2672 36) 52)⟩⟩,⟨⟨Z334,(R Z4298 u117 117),Z334,Z334⟩,⟨(R u7 Z1145 7),Z5350,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2016 71),Z6753,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7578 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z518,(R Z4602 u107 107),Z518,Z518⟩,⟨Z1375,(R Z5608 u107 107),Z1375,Z1375⟩,⟨Z2243,Z6834,Z2243,Z2243⟩,Z3441⟩,⟨⟨Z705,Z4835,Z705,Z705⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z5962,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R u127 Z2435 127),Z6953,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3806,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z772,Z4886,Z772,Z772⟩,⟨(R u36 Z1724 36),(R Z6062 u28 28),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R (R Z2506 u80 80) u128 128),(R Z7038 u80 80),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4087 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1013 84),(R Z5204 u117 117),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1928,Z6618,Z1928,Z1928⟩,⟨Z2826,Z7373,Z2826,Z2826⟩⟩,⟨⟨(R u1 Z398 1),(R Z4380 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1209 84),Z5403,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2072,(R Z6782 u80 80),Z2072,Z2072⟩,⟨(R u126 Z3204 126),Z7672,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z564,Z4686,Z564,Z564⟩,⟨Z1430,Z5738,Z1430,Z1430⟩,⟨Z2280,Z6864,Z2280,Z2280⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3859,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z849 65),Z4935,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1765,Z6206,Z1765,Z1765⟩,⟨Z2596,(R Z7130 u28 28),Z2596,Z2596⟩⟩,⟨⟨Z294,(R Z4220 u107 107),Z294,Z294⟩,⟨(R Z1070 u93 93),Z5266,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1961,Z6720,Z1961,Z1961⟩,⟨(R u52 Z2897 52),(R (R Z7446 u28 28) u80 80),(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨Z461,(R Z4415 u93 93),Z461,Z461⟩,⟨Z1232,Z5492,Z1232,Z1232⟩,⟨(R u121 Z2126 121),Z6800,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3326,(R Z7748 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z609,Z4741,Z609,Z609⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5786,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6890,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3973,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z901 84),Z4985,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u36 Z1825 36),Z6370,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2657,(R Z7195 u80 80),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z321 71),Z4271,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1123 u94 94),(R Z5333 u93 93),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1986 7),Z6739,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2952 121),Z7506,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z485,Z4548,Z485,Z485⟩,⟨(R Z1337 u94 94),(R (R Z5557 u93 93) u107 107),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2186,(R Z6819 u28 28),Z2186,Z2186⟩,⟨Z3386,Z7814,Z3386,Z3386⟩⟩,⟨⟨Z654,Z4794,Z654,Z654⟩,⟨Z1584,(R Z5848 u117 117),Z1584,Z1584⟩,⟨(R u126 Z2391 126),Z6925,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3679⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4022,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z943,Z5037,Z943,Z943⟩,⟨Z1885,Z6502,Z1885,Z1885⟩,⟨(R u52 (R u36 Z2680 36) 52),Z7273,(R u52 (R u36 Z2680 36) 52),(R u52 (R u36 Z2680 36) 52)⟩⟩,⟨⟨(R u7 Z338 7),Z4304,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1158 71),Z5375,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2022 71),Z6757,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3032 57),(R Z7591 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z531,(R Z4614 u107 107),Z531,Z531⟩,⟨Z1381,Z5630,Z1381,Z1381⟩,⟨(R u36 Z2247 36),(R Z6842 u28 28),(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3447⟩,⟨⟨(R u7 Z714 7),Z4854,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1663 1),Z5982,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2449 u107 107),(R Z6972 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3823,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z778,(R Z4894 u117 117),Z778,Z778⟩,⟨Z1744,Z6090,Z1744,Z1744⟩,⟨(R u57 Z2518 57),(R Z7058 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z263,Z4098,Z263,Z263⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5228 u93 93),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6638,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2850 u63 63),(R Z7404 u80 80),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4388 u93 93) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1215 84),(R Z5408 u117 117),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2079 u100 100),(R Z6786 u80 80),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u127 Z3254 127),(R Z7693 u28 28),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z582,Z4698,Z582,Z582⟩,⟨(R u84 Z1434 84),Z5750,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R Z2289 u100 100) u107 107),Z6869,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3864,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z856 65),Z4946,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1791,(R Z6254 u28 28),Z1791,Z1791⟩,⟨Z2611,Z7148,Z2611,Z2611⟩⟩,⟨⟨Z298,Z4232,Z298,Z298⟩,⟨(R (R Z1075 u93 93) u117 117),Z5293,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1966,Z6724,Z1966,Z1966⟩,⟨Z2920,(R Z7461 u80 80),Z2920,Z2920⟩⟩,⟨⟨Z470,Z4448,Z470,Z470⟩,⟨(R u57 Z1244 57),Z5506,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2151,Z6806,Z2151,Z2151⟩,⟨Z3352,(R Z7753 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z623,Z4748,Z623,Z623⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5805 u107 107),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R Z2342 u125 125),Z6894,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3984,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z905 84),Z4989,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u36 Z1829 36),Z6390,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R Z2661 u116 116),Z7220,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z326 71),Z4283,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1128 u94 94),(R Z5337 u93 93),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1993 7),Z6743,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2957 121),Z7518,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z489,Z4566,Z489,Z489⟩,⟨Z1355,(R Z5572 u93 93),Z1355,Z1355⟩,⟨Z2196,Z6823,Z2196,Z2196⟩,Z3413⟩,⟨⟨Z683,(R Z4813 u93 93),Z683,Z683⟩,⟨(R u127 Z1597 127),(R Z5857 u117 117),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2402,(R Z6937 u80 80),Z2402,Z2402⟩,Z3707⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4032,(R u36 Z156 36),(R u36 Z156 36)⟩,⟨(R u84 Z952 84),Z5044,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1897,Z6522,Z1897,Z1897⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z7297 u28 28) u80 80),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4316 u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1167 71),Z5380,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u36 Z2036 36),Z6763,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u121 Z3046 121),(R Z7596 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z544 u107 107),Z4644,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1390,Z5638,Z1390,Z1390⟩,⟨(R u36 Z2251 36),(R Z6847 u28 28),(R u36 Z2251 36),(R u36 Z2251 36)⟩,Z3471⟩,⟨⟨(R u7 Z722 7),Z4863,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1692 65),Z6002,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2472,Z6988,Z2472,Z2472⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z811,Z4921,Z811,Z811⟩,⟨Z1757,Z6126,Z1757,Z1757⟩,⟨(R u121 Z2542 121),Z7064,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z269,Z4191,Z269,Z269⟩,⟨Z1025,(R Z5232 u93 93),Z1025,Z1025⟩,⟨Z1952,Z6690,Z1952,Z1952⟩,⟨(R u127 Z2860 127),(R Z7416 u80 80),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4396 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1221 84),(R Z5413 u117 117),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u57 Z2086 57),(R Z6790 u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7708,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z592,Z4704,Z592,Z592⟩,⟨(R u84 Z1438 84),(R Z5759 u107 107),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2293 u100 100) u107 107),Z6875,(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3881,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z885 u20 20),Z4950,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R Z6310 u28 28) u80 80),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u52 Z2619 52),Z7155,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨(R u7 Z308 7),Z4243,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1082,Z5301,Z1082,Z1082⟩,⟨Z1972,Z6728,Z1972,Z1972⟩,⟨(R (R Z2929 u116 116) u128 128),(R Z7468 u80 80),(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨Z477,Z4458,Z477,Z477⟩,⟨(R u121 Z1271 121),(R Z5515 u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2164,Z6810,Z2164,Z2164⟩,⟨Z3372,(R Z7763 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z638,Z4771,Z638,Z638⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z5812 u107 107) u117 117),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R Z2347 u125 125),Z6898,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3996 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z910,Z5016,Z910,Z910⟩,⟨(R u36 Z1833 36),Z6430,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u52 Z2667 52),(R Z7253 u28 28),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u71 Z330 71),Z4294,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1137 7),Z5345,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2007 71),Z6748,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7549,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z503,Z4584,Z503,Z503⟩,⟨Z1368,(R Z5579 u93 93),Z1368,Z1368⟩,⟨Z2209,Z6830,Z2209,Z2209⟩,Z3425⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z4828,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1614,Z5866,Z1614,Z1614⟩,⟨(R Z2427 u63 63),(R Z6941 u80 80),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3713⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4059,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z998 84),(R Z5052 u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1908,(R Z6554 u28 28),Z1908,Z1908⟩,⟨(R u126 Z2809 126),(R Z7302 u80 80),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4350,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1174 71),(R Z5393 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u36 Z2047 36),Z6768,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u121 Z3059 121),Z7623,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z548,Z4662,Z548,Z548⟩,⟨Z1421,Z5645,Z1421,Z1421⟩,⟨Z2255,Z6851,Z2255,Z2255⟩,Z3498⟩,⟨⟨(R u71 Z745 71),(R Z4868 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1700 65),Z6018,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2481,Z7002,Z2481,Z2481⟩,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3799,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z769,Z4878,Z769,Z769⟩,⟨Z1712,Z6046,Z1712,Z1712⟩,⟨(R (R Z2503 u80 80) u128 128),Z7017,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4083,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1007 84),Z5201,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1923 u117 117),Z6606,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 Z2818 126),(R Z7357 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z387,Z4364,Z387,Z387⟩,⟨(R Z1203 u20 20),(R Z5399 u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2064,Z6774,Z2064,Z2064⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7646 u28 28),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z557,Z4682,Z557,Z557⟩,⟨Z1427,(R Z5720 u107 107),Z1427,Z1427⟩,⟨(R u36 Z2260 36),Z6860,(R u36 Z2260 36),(R u36 Z2260 36)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3840,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z843 65),Z4931,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1762 u100 100),Z6154,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u52 Z2576 52),(R Z7077 u80 80),(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨Z290,Z4204,Z290,Z290⟩,⟨Z1046,(R Z5243 u117 117),Z1046,Z1046⟩,⟨Z1957,Z6717,Z1957,Z1957⟩,⟨(R u52 Z2884 52),(R Z7437 u80 80),(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨Z453,(R (R Z4407 u93 93) u117 117),Z453,Z453⟩,⟨(R u84 Z1226 84),Z5471,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u121 Z2115 121),Z6797,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3321,(R Z7741 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R Z597 u80 80),Z4734,(R Z597 u80 80),(R Z597 u80 80)⟩,⟨Z1461,Z5780,Z1461,Z1461⟩,⟨(R (R Z2316 u46 46) u61 61),Z6887,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3608⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3955,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z895,(R (R Z4975 u93 93) u117 117),Z895,Z895⟩,⟨(R u36 Z1822 36),Z6354,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2652,(R Z7178 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z318 71),(R Z4259 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1114,(R Z5327 u93 93),Z1114,Z1114⟩,⟨Z1977,Z6735,Z1977,Z1977⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7501,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z482,Z4535,Z482,Z482⟩,⟨Z1317,(R Z5544 u93 93),Z1317,Z1317⟩,⟨Z2180,Z6815,Z2180,Z2180⟩,⟨Z3382,Z7799,Z3382,Z3382⟩⟩,⟨⟨(R Z651 u93 93),(R Z4785 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1574,Z5835,Z1574,Z1574⟩,⟨(R u126 Z2386 126),(R Z6922 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3674⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4014 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z938 u20 20),Z5031,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u52 (R u36 Z1838 36) 52),Z6462,(R u52 (R u36 Z1838 36) 52),(R u52 (R u36 Z1838 36) 52)⟩,⟨(R u52 (R u36 Z2674 36) 52),Z7268,(R u52 (R u36 Z2674 36) 52),(R u52 (R u36 Z2674 36) 52)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4299 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1146 7),(R Z5369 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2018 71),(R Z6754 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3018,(R Z7588 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z519,(R Z4603 u107 107),Z519,Z519⟩,⟨Z1377,Z5610,Z1377,Z1377⟩,⟨(R u36 Z2244 36),Z6838,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3443⟩,⟨⟨(R u7 Z707 7),Z4836,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5970 u80 80),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u127 Z2437 127),Z6955,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3808,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z773,Z4887,Z773,Z773⟩,⟨(R u36 Z1726 36),Z6070,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2507,(R Z7043 u28 28),Z2507,Z2507⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4090,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1017 84),Z5205,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1931,Z6626,Z1931,Z1931⟩,⟨Z2829,Z7378,Z2829,Z2829⟩⟩,⟨⟨(R u65 Z415 65),(R Z4383 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1210,(R Z5404 u117 117),Z1210,Z1210⟩,⟨Z2076,(R (R Z6783 u28 28) u80 80),Z2076,Z2076⟩,⟨(R u126 Z3205 126),Z7674,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z574,Z4688,Z574,Z574⟩,⟨(R u84 Z1431 84),Z5741,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2281,Z6865,Z2281,Z2281⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3860,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z851 65),(R Z4938 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1767 36),Z6218,(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨(R Z2607 u116 116),(R Z7132 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨Z295,Z4224,Z295,Z295⟩,⟨(R Z1072 u117 117),Z5275,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1962,(R Z6721 u28 28),Z1962,Z1962⟩,⟨(R (R Z2902 u54 54) u64 64),(R (R Z7448 u28 28) u80 80),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z462,(R Z4416 u93 93),Z462,Z462⟩,⟨Z1235,Z5497,Z1235,Z1235⟩,⟨(R u121 Z2128 121),Z6801,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3328,(R Z7749 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z615,Z4745,Z615,Z615⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5791 u107 107),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R Z2321 u61 61),(R Z6891 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3974,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z902 84),Z4986,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u52 (R u36 Z1826 36) 52),Z6374,(R u52 (R u36 Z1826 36) 52),(R u52 (R u36 Z1826 36) 52)⟩,⟨Z2658,(R Z7197 u80 80),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z322 71),Z4275,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1124 u94 94),(R Z5334 u93 93),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1987 7),Z6740,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2953 121),Z7508,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z486,(R Z4554 u107 107),Z486,Z486⟩,⟨(R Z1339 u94 94),(R Z5564 u93 93),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2187,Z6820,Z2187,Z2187⟩,⟨Z3388,Z7823,Z3388,Z3388⟩⟩,⟨⟨Z657,(R Z4795 u117 117),Z657,Z657⟩,⟨(R u127 Z1586 127),Z5850,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u126 Z2393 126),Z6927,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4026,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z947 84),Z5039,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1893,Z6506,Z1893,Z1893⟩,⟨(R u52 (R u36 Z2683 36) 52),Z7274,(R u52 (R u36 Z2683 36) 52),(R u52 (R u36 Z2683 36) 52)⟩⟩,⟨⟨(R u7 Z339 7),Z4306,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1161 71),Z5377,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2023 71),Z6758,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3033 57),(R Z7592 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z540,(R Z4616 u107 107),Z540,Z540⟩,⟨Z1384,Z5632,Z1384,Z1384⟩,⟨Z2248,(R Z6843 u28 28),Z2248,Z2248⟩,Z3449⟩,⟨⟨(R u7 Z716 7),(R Z4859 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1666 1),Z5986,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2454,Z6975,Z2454,Z2454⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3824,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z779,Z4895,Z779,Z779⟩,⟨Z1746,(R Z6110 u80 80),Z1746,Z1746⟩,⟨(R u57 Z2525 57),Z7059,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨Z265,Z4102,Z265,Z265⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5229 u93 93),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6642,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u127 Z2856 127),(R Z7406 u80 80),(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4391 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1217,Z5409,Z1217,Z1217⟩,⟨(R Z2081 u100 100),(R Z6787 u80 80),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u127 Z3255 127),(R Z7694 u28 28),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z586,Z4699,Z586,Z586⟩,⟨(R u84 Z1435 84),(R Z5753 u107 107),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2290 u100 100) u107 107),Z6870,(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,Z3548⟩⟩,⟨⟨⟨Z35,Z3866,Z35,Z35⟩,⟨Z859,Z4947,Z859,Z859⟩,⟨(R (R Z1813 u100 100) u107 107),Z6262,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R Z2612 u116 116),Z7152,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u7 Z304 7),Z4235,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1076,Z5296,Z1076,Z1076⟩,⟨Z1968,Z6725,Z1968,Z1968⟩,⟨(R (R Z2925 u116 116) u128 128),(R Z7463 u80 80),(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨Z472,Z4450,Z472,Z472⟩,⟨(R u57 Z1248 57),(R Z5511 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6807,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3353,(R Z7754 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z625,Z4749,Z625,Z625⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5807 u107 107) u117 117),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R Z2344 u125 125),Z6895,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3986,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z906 84),Z5010,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u52 (R u36 Z1830 36) 52),(R Z6410 u28 28),(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,⟨(R Z2662 u116 116),(R Z7249 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z327 71),Z4286,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1129,(R Z5338 u93 93),Z1129,Z1129⟩,⟨(R u7 Z1995 7),Z6744,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2961 121),Z7539,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z490,Z4570,Z490,Z490⟩,⟨Z1358,(R Z5574 u93 93),Z1358,Z1358⟩,⟨Z2198,Z6824,Z2198,Z2198⟩,Z3415⟩,⟨⟨Z687,(R Z4820 u93 93),Z687,Z687⟩,⟨(R u127 Z1598 127),(R Z5858 u117 117),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2412,(R Z6938 u80 80),Z2412,Z2412⟩,Z3708⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4038,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z958,Z5045,Z958,Z958⟩,⟨Z1898,(R Z6538 u28 28),Z1898,Z1898⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7298 u80 80),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z344 7),Z4318,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1169 71),(R (R Z5386 u107 107) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u36 Z2041 36),(R Z6764 u80 80),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u121 Z3048 121),Z7605,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z545 u107 107),Z4650,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1391,Z5640,Z1391,Z1391⟩,⟨Z2252,Z6848,Z2252,Z2252⟩,Z3472⟩,⟨⟨(R u7 Z723 7),(R Z4864 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1694 65),Z6006,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6993 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3833,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z814 1),(R Z4923 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1758,(R Z6130 u28 28),Z1758,Z1758⟩,⟨(R u121 Z2547 121),(R (R Z7072 u28 28) u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z270,Z4192,Z270,Z270⟩,⟨Z1032,(R Z5233 u93 93),Z1032,Z1032⟩,⟨Z1953,Z6713,Z1953,Z1953⟩,⟨(R u127 Z2868 127),(R Z7418 u80 80),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4399 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1222,Z5415,Z1222,Z1222⟩,⟨(R u57 Z2089 57),(R Z6792 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7713,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z593 u80 80),(R Z4711 u117 117),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1439,Z5766,Z1439,Z1439⟩,⟨(R Z2294 u100 100),Z6878,(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3923,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z887 u20 20),Z4964,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1817 u107 107),(R Z6318 u80 80),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u52 Z2620 52),Z7158,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R u7 Z312 7),Z4244,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1088,Z5304,Z1088,Z1088⟩,⟨Z1973,Z6730,Z1973,Z1973⟩,⟨(R (R Z2930 u116 116) u128 128),(R Z7469 u80 80),(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨Z478,Z4464,Z478,Z478⟩,⟨(R u121 Z1276 121),(R (R Z5517 u93 93) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2171,Z6811,Z2171,Z2171⟩,⟨Z3373,(R Z7765 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R Z646 u93 93),Z4774,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5814 u107 107),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u126 Z2377 126),Z6900,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3998,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z915,(R Z5017 u117 117),Z915,Z915⟩,⟨(R u52 (R u36 Z1834 36) 52),Z6434,(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,⟨(R u52 Z2668 52),(R Z7254 u28 28),(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u71 Z331 71),Z4295,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1139 7),Z5346,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2010 71),(R Z6749 u80 80),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7552,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z509,(R Z4590 u107 107),Z509,Z509⟩,⟨Z1370,(R (R Z5582 u93 93) u117 117),Z1370,Z1370⟩,⟨Z2210,Z6831,Z2210,Z2210⟩,Z3427⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z4829 u107 107),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1637,(R Z5869 u117 117),Z1637,Z1637⟩,⟨Z2429,(R Z6942 u80 80),Z2429,Z2429⟩,Z3716⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4060,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u84 Z999 84),Z5054,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1919,Z6570,Z1919,Z1919⟩,⟨(R u126 Z2812 126),(R Z7303 u80 80),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4351,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1175 71),Z5394,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u36 Z2048 36),(R Z6769 u28 28),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z3071,(R Z7633 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z550,Z4666,Z550,Z550⟩,⟨(R u84 Z1422 84),(R Z5648 u117 117),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u36 Z2256 36),Z6856,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3500⟩,⟨⟨(R u71 Z746 71),(R Z4869 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1701 65),Z6026,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2482,Z7009,Z2482,Z2482⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3803,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z770,Z4883,Z770,Z770⟩,⟨(R u36 Z1713 36),Z6054,(R u36 Z1713 36),(R u36 Z1713 36)⟩,⟨(R (R Z2504 u80 80) u128 128),Z7018,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4084,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1008 84),Z5202,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1924,Z6610,Z1924,Z1924⟩,⟨(R Z2821 u117 117),(R Z7358 u28 28),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4371 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1205 u20 20),Z5400,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2070,(R Z6780 u80 80),Z2070,Z2070⟩,⟨(R Z3120 u128 128),(R Z7647 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z559,Z4683,Z559,Z559⟩,⟨(R u84 Z1428 84),(R Z5723 u107 107),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2261,Z6862,Z2261,Z2261⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3854,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z845 65),Z4932,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1763,(R Z6194 u28 28),Z1763,Z1763⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7078 u80 80),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z292,Z4211,Z292,Z292⟩,⟨Z1049,Z5244,Z1049,Z1049⟩,⟨Z1959,Z6718,Z1959,Z1959⟩,⟨(R u52 Z2885 52),(R Z7439 u80 80),(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨Z456,(R Z4412 u93 93),Z456,Z456⟩,⟨(R u84 Z1227 84),(R Z5479 u107 107),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u121 Z2117 121),Z6798,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3323,(R Z7743 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R Z598 u80 80),Z4735,(R Z598 u80 80),(R Z598 u80 80)⟩,⟨Z1464,Z5781,Z1464,Z1464⟩,⟨(R (R Z2318 u46 46) u61 61),Z6888,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3609⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3963,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z897,(R Z4977 u93 93),Z897,Z897⟩,⟨(R u36 Z1823 36),Z6358,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2655,(R (R Z7192 u28 28) u80 80),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z319 71),(R Z4260 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1118,(R Z5330 u93 93),Z1118,Z1118⟩,⟨(R u7 Z1981 7),Z6736,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2949 121),(R Z7502 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z483,Z4542,Z483,Z483⟩,⟨Z1328,(R Z5549 u93 93),Z1328,Z1328⟩,⟨Z2183,Z6817,Z2183,Z2183⟩,⟨Z3384,Z7800,Z3384,Z3384⟩⟩,⟨⟨Z652,Z4786,Z652,Z652⟩,⟨(R Z1578 u63 63),Z5841,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u126 Z2388 126),Z6923,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3675⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4015 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z940 u20 20),Z5034,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1871,Z6466,Z1871,Z1871⟩,⟨(R u52 Z2677 52),Z7269,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4300 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1148 7),Z5371,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2019 71),Z6755,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3021 57),(R Z7589 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z522,(R Z4604 u107 107),Z522,Z522⟩,⟨Z1378,Z5615,Z1378,Z1378⟩,⟨Z2245,(R Z6840 u28 28),Z2245,Z2245⟩,Z3445⟩,⟨⟨(R u7 Z710 7),Z4849,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z5974,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R u127 Z2441 127),(R Z6961 u28 28),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3809,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z774,Z4891,Z774,Z774⟩,⟨Z1729,Z6074,Z1729,Z1729⟩,⟨(R u57 Z2509 57),Z7048,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4091,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5206,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1937,Z6630,Z1937,Z1937⟩,⟨Z2848,Z7379,Z2848,Z2848⟩⟩,⟨⟨(R u65 Z418 65),(R Z4384 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1212,Z5405,Z1212,Z1212⟩,⟨(R Z2077 u100 100),(R Z6784 u80 80),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u126 Z3207 126),(R Z7689 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z580,(R Z4695 u117 117),Z580,Z580⟩,⟨Z1432,Z5744,Z1432,Z1432⟩,⟨Z2284,Z6866,Z2284,Z2284⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3861,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z853 65),Z4939,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1770 36),Z6222,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R Z2608 u116 116),(R Z7133 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨Z296,Z4228,Z296,Z296⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5283 u107 107),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1963,Z6722,Z1963,Z1963⟩,⟨Z2907,(R (R Z7449 u28 28) u80 80),Z2907,Z2907⟩⟩,⟨⟨Z467,(R Z4434 u107 107),Z467,Z467⟩,⟨(R u57 Z1239 57),Z5500,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2131 u107 107),Z6802,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3337,(R Z7750 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z620,Z4746,Z620,Z620⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5794 u107 107),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2336,Z6892,Z2336,Z2336⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3975,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z903 84),(R Z4987 u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u36 Z1827 36),Z6382,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2659,(R Z7198 u80 80),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z324 71),Z4276,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1126 u94 94),(R Z5335 u93 93),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1990 7),Z6741,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2955 121),Z7515,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z487,(R Z4555 u107 107),Z487,Z487⟩,⟨(R Z1340 u94 94),(R Z5566 u93 93),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2188,Z6821,Z2188,Z2188⟩,⟨Z3390,Z7827,Z3390,Z3390⟩⟩,⟨⟨Z663,Z4796,Z663,Z663⟩,⟨(R u127 Z1588 127),Z5854,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u126 Z2394 126),Z6928,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3691⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4028,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z948 84),Z5040,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1894,Z6514,Z1894,Z1894⟩,⟨(R u52 (R Z2688 u20 20) 52),Z7275,(R u52 (R Z2688 u20 20) 52),(R u52 (R Z2688 u20 20) 52)⟩⟩,⟨⟨(R u7 Z340 7),Z4307,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1163 71),(R Z5378 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2030,Z6759,Z2030,Z2030⟩,⟨(R u57 Z3034 57),(R Z7593 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z541 u107 107),Z4622,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1388,Z5633,Z1388,Z1388⟩,⟨Z2249,(R Z6844 u28 28),Z2249,Z2249⟩,Z3469⟩,⟨⟨(R u7 Z719 7),Z4860,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1672 1),(R Z5990 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2461,Z6978,Z2461,Z2461⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3825,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z780,Z4896,Z780,Z780⟩,⟨Z1755,Z6114,Z1755,Z1755⟩,⟨(R u121 Z2535 121),Z7061,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z267,Z4103,Z267,Z267⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5230 u93 93),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6650,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2858,(R (R Z7413 u28 28) u80 80),Z2858,Z2858⟩⟩,⟨⟨(R u65 Z427 65),(R Z4392 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1219 84),Z5410,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2082 u100 100),(R Z6788 u80 80),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u127 Z3257 127),Z7705,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z587,Z4702,Z587,Z587⟩,⟨Z1436,(R Z5754 u107 107),Z1436,Z1436⟩,⟨(R Z2291 u107 107),Z6871,(R Z2291 u107 107),(R Z2291 u107 107)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3868,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z864,(R Z4948 u117 117),Z864,Z864⟩,⟨(R Z1814 u100 100),Z6266,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2613,Z7153,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z305 7),Z4236,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1077,Z5298,Z1077,Z1077⟩,⟨Z1969,Z6726,Z1969,Z1969⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z7464 u80 80),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z473,Z4451,Z473,Z473⟩,⟨(R u121 Z1265 121),(R Z5513 u93 93),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6808 u28 28),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3355,(R Z7755 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z629,Z4768,Z629,Z629⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5808 u107 107),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R Z2345 u125 125),Z6896,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3988,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z908,Z5013,Z908,Z908⟩,⟨(R u36 Z1831 36),Z6418,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R Z2663 u116 116),(R Z7250 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z328 71),Z4291,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1132 7),Z5342,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1996 7),Z6745,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2962 121),Z7541,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z491,Z4571,Z491,Z491⟩,⟨(R Z1364 u28 28),(R Z5575 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2204,Z6828,Z2204,Z2204⟩,Z3422⟩,⟨⟨Z696,(R Z4821 u93 93),Z696,Z696⟩,⟨(R Z1600 u93 93),Z5860,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2423,(R Z6939 u80 80),Z2423,Z2423⟩,Z3710⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4042,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z969,Z5048,Z969,Z969⟩,⟨Z1899,(R Z6542 u28 28),Z1899,Z1899⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7299 u80 80),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z361 71),Z4342,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1171 71),(R Z5387 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u36 Z2042 36),Z6766,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7608,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z546,Z4654,Z546,Z546⟩,⟨Z1392,Z5641,Z1392,Z1392⟩,⟨(R u36 Z2253 36),Z6849,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3475⟩,⟨⟨(R u7 Z725 7),Z4865,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1695 65),Z6010,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6994 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3835,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u1 Z817 1),Z4924,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1759 u100 100),Z6134,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u121 Z2548 121),(R Z7073 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z271,Z4196,Z271,Z271⟩,⟨Z1038,Z5240,Z1038,Z1038⟩,⟨Z1954,Z6714,Z1954,Z1954⟩,⟨(R u127 Z2869 127),(R Z7426 u80 80),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z436,(R Z4400 u93 93),Z436,Z436⟩,⟨Z1223,(R Z5429 u93 93),Z1223,Z1223⟩,⟨(R u57 Z2095 57),Z6793,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z7734 u28 28),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z594 u80 80),(R Z4716 u117 117),(R Z594 u80 80),(R Z594 u80 80)⟩,⟨(R u84 Z1440 84),Z5772,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2295,Z6884,Z2295,Z2295⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3931,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z891 84),(R Z4966 u93 93),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u36 Z1819 36),(R Z6322 u80 80),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u52 Z2623 52),Z7159,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u7 Z315 7),Z4246,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1103,Z5310,Z1103,Z1103⟩,⟨Z1974,Z6731,Z1974,Z1974⟩,⟨(R u57 Z2940 57),(R Z7470 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z479,Z4514,Z479,Z479⟩,⟨(R u121 Z1277 121),(R Z5518 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2173,Z6812,Z2173,Z2173⟩,⟨Z3375,Z7769,Z3375,Z3375⟩⟩,⟨⟨Z647,Z4777,Z647,Z647⟩,⟨Z1553,Z5821,Z1553,Z1553⟩,⟨(R u126 Z2380 126),(R Z6902 u80 80),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3666⟩⟩,⟨⟨⟨Z88,Z4006,Z88,Z88⟩,⟨Z928,Z5018,Z928,Z928⟩,⟨(R u52 (R u36 Z1835 36) 52),Z6446,(R u52 (R u36 Z1835 36) 52),(R u52 (R u36 Z1835 36) 52)⟩,⟨(R u52 (R u36 Z2669 36) 52),Z7265,(R u52 (R u36 Z2669 36) 52),(R u52 (R u36 Z2669 36) 52)⟩⟩,⟨⟨(R u71 Z332 71),Z4296,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1141 7),(R Z5348 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2012 71),Z6751,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7568 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z514,(R Z4594 u107 107),Z514,Z514⟩,⟨Z1372,(R Z5584 u93 93),Z1372,Z1372⟩,⟨Z2212,Z6832,Z2212,Z2212⟩,Z3428⟩,⟨⟨(R Z703 u94 94),Z4832,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1653 u80 80) u94 94),Z5954,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u127 Z2430 127),(R Z6943 u80 80),(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3718⟩⟩,⟨⟨⟨Z194,(R Z4067 u93 93),Z194,Z194⟩,⟨(R u84 Z1001 84),(R Z5194 u93 93),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1920 u117 117),Z6574,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 Z2813 126),(R Z7322 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z367 71),Z4352,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1182,Z5395,Z1182,Z1182⟩,⟨Z2054,Z6770,Z2054,Z2054⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7636,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z551,Z4667,Z551,Z551⟩,⟨Z1423,Z5650,Z1423,Z1423⟩,⟨(R u36 Z2257 36),Z6857,(R u36 Z2257 36),(R u36 Z2257 36)⟩,Z3501⟩,⟨⟨(R u71 Z748 71),(R Z4871 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1703 65),Z6030,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2485,Z7011,Z2485,Z2485⟩,Z3763⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29355 ok29355)
