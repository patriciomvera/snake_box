import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s16257 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 1026930673720262728) (lf 1138821) (lf 1138821)) (lf 106115288703129) (lf 15504007335) (lf 98966247964724)) (node (node (lf 14161191059) (lf 1117015861346893920) (lf 14161191059) (lf 14161191059)) (lf 117111478853765) (lf 8121147447) (lf 8265006121918684200988)) (node (node (lf 15235113123) (lf 828743704423890964) (lf 15235113123) (lf 15235113123)) (lf 62127843418185) (lf 3359035) (lf 1008905280094470196)) (node (node (lf 12819243183) (lf 738671705165398036) (lf 12819243183) (lf 12819243183)) (lf 122610245066907) (lf 819749699509993516) (lf 954875276826345530))) (node (node (node (lf 11074117765) (lf 9150611993433217990732) (lf 11074117765) (lf 11074117765)) (lf 12685058221) (lf 136354878750920) (lf 954868684320047168)) (node (node (lf 117110136348821) (lf 8456634474) (lf 117110136348821) (lf 117110136348821)) (lf 1035945575462789314) (lf 2056411) (lf 85770363551772)) (node (node (lf 8412526040113556504708) (lf 114360350474320) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 14430150867) (lf 3490133) (lf 100062672142390)) (node (node (lf 1466419) (lf 130854232637496) (lf 1466419) (lf 1466419)) (lf 14832738461) (lf 868410) (lf 136347898544186))) (node (node (node (lf 42334217805837) (lf 1035944470044786772) (lf 42334217805837) (lf 42334217805837)) (lf 105015575691422) (lf 131407076245678) (lf 1026937273474383956)) (node (node (lf 155037179543579) (lf 138001461084222) (lf 155037179543579) (lf 155037179543579)) (lf 120410416455883) (lf 991345) (lf 900814491930394668)) (node (node (lf 1351817) (lf 81373255860236) (lf 1351817) (lf 1351817)) (lf 1098999269653364932) (lf 3359079) (lf 918834387998048310)) (node (node (lf 1387139475112755220) (lf 855777398829334570) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 1008928926440472734) (lf 119856096591962) (lf 963875881829974080))) (node (node (node (lf 1695889) (lf 117656200757334) (lf 1695889) (lf 1695889)) (lf 15235326147) (lf 2023603) (lf 1117015863091724384)) (node (node (lf 990895282651873428) (lf 16845832248) (lf 990895282651873428) (lf 990895282651873428)) (lf 121509793800333) (lf 3522845) (lf 819754095744565300)) (node (node (lf 24741897609229) (lf 738667310608580620) (lf 24741897609229) (lf 24741897609229)) (lf 48934106603593) (lf 3449251) (lf 100064014712886)) (node (node (lf 1107989974287311014) (lf 936856480538820676) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 15369789603) (lf 900805697582202908) (lf 105560633327680)))) (node (node (node (node (lf 1204363) (lf 1035937872975020104) (lf 1204363) (lf 1204363)) (lf 136901614280857) (lf 127008828350631) (lf 963870386016665654)) (node (node (lf 1220629) (lf 125351842627684) (lf 1220629) (lf 1220629)) (lf 8412670172896167502018) (lf 7986798679) (lf 900805695837372444)) (node (node (lf 11611185315) (lf 11006967844) (lf 11611185315) (lf 11611185315)) (lf 123709085573321) (lf 3506491) (lf 1026919679543509044)) (node (node (lf 12819226791) (lf 1071938082556870676) (lf 12819226791) (lf 12819226791)) (lf 9224371956933029609626) (lf 94567329038380) (lf 117656200593466))) (node (node (node (lf 13221798021) (lf 1117004866230616140) (lf 13221798021) (lf 13221798021)) (lf 1564735) (lf 15906676941) (lf 918844285347528776)) (node (node (lf 7822230220957885309074) (lf 2056328) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 1477229061658452036) (lf 2007277) (lf 819749694074175532)) (node (node (lf 1035927981531652258) (lf 936849886690279480) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 14698602707) (lf 3359067) (lf 7379562420672666271798)) (node (node (lf 12282405043) (lf 738675003700281370) (lf 12282405043) (lf 12282405043)) (lf 69825498701911) (lf 1116998270033264704) (lf 900825486107148352))) (node (node (node (lf 95118293082253) (lf 116556689129556) (lf 95118293082253) (lf 95118293082253)) (lf 35737953509409) (lf 974899) (lf 116558434123860)) (node (node (lf 981871590655615114) (lf 138002669043792) (lf 981871590655615114) (lf 981871590655615114)) (lf 927853687049044106) (lf 925761) (lf 9150548925446248644652)) (node (node (lf 828759099600830600) (lf 8781316788803793485836) (lf 828759099600830600) (lf 828759099600830600)) (lf 1098999269653250196) (lf 3391851) (lf 963870384271835190)) (node (node (lf 9002857885867424759956) (lf 8781505956480817807402) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 53332689952801) (lf 125353654616164) (lf 981890279399964736))) (node (node (node (lf 1433759) (lf 1008926170815397978) (lf 1433759) (lf 1433759)) (lf 15235375299) (lf 1859795) (lf 1117018062114979940)) (node (node (lf 12819095707) (lf 16846274670) (lf 12819095707) (lf 12819095707)) (lf 8707854109071898083468) (lf 3293473) (lf 864790092018352180)) (node (node (lf 1351104630041640972) (lf 891813890684813324) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 66526426882121) (lf 3416479) (lf 900825483422728250)) (node (node (lf 66524279136309) (lf 122059079008344) (lf 66524279136309) (lf 66524279136309)) (lf 1876069) (lf 1116978479696379932) (lf 105561572900928)))) (node (node (node (node (lf 1597587) (lf 1117002666804641864) (lf 1597587) (lf 1597587)) (lf 16711622809) (lf 16711999717) (lf 100065759707190)) (node (node (lf 117108525670547) (lf 1117018060370149476) (lf 117108525670547) (lf 117108525670547)) (lf 8412670172896167501956) (lf 16712130743) (lf 981870489130188828)) (node (node (lf 11611185285) (lf 91269800984602) (lf 11611185285) (lf 11611185285)) (lf 1008921229322191048) (lf 3457353) (lf 98964503085108)) (node (node (lf 167130062790700) (lf 108861583982612) (lf 167130062790700) (lf 167130062790700)) (lf 14832853205) (lf 1116991672963498036) (lf 1117015860944044090))) (node (node (node (lf 10268844169) (lf 9150566961834990714964) (lf 10268844169) (lf 10268844169)) (lf 69823216705591) (lf 62129856929895) (lf 1026930676404617288)) (node (node (lf 101165338624136) (lf 16443031688) (lf 101165338624136) (lf 101165338624136)) (lf 13490512069) (lf 1810621) (lf 819749698637578284)) (node (node (lf 1450151) (lf 104462732165182) (lf 1450151) (lf 1450151)) (lf 14698569875) (lf 3539291) (lf 8486367065097252634678)) (node (node (lf 12282388627) (lf 738675007189975066) (lf 12282388627) (lf 12282388627)) (lf 123710025195727) (lf 1117009265149542484) (lf 7896161332227578953792))) (node (node (node (lf 6346382602072256233604) (lf 981902374027870294) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 869299194305118384) (lf 1666396739890462770) (lf 117657945636950)) (node (node (lf 18143888236565) (lf 16845471756) (lf 18143888236565) (lf 18143888236565)) (lf 42336231399437) (lf 3178765) (lf 1035922479409578028)) (node (node (lf 783720904639398026) (lf 6272586616372495335436) (lf 783720904639398026) (lf 783720904639398026)) (lf 135804653068487) (lf 3359091) (lf 1008906380545622070)) (node (node (lf 1499191) (lf 8781587028970692018232) (lf 1499191) (lf 1499191)) (lf 123709958095056) (lf 136348770959466) (lf 8486511185782886891584))) (node (node (node (lf 9731940489) (lf 1117012562812010586) (lf 9731940489) (lf 9731940489)) (lf 55531042054213) (lf 2040053) (lf 126454038773862)) (node (node (lf 158336117375009) (lf 138000521805872) (lf 158336117375009) (lf 158336117375009)) (lf 16040730831) (lf 3178801) (lf 900818889976905780)) (node (node (lf 6936768500368374268044) (lf 8781532961585907662860) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 66526963769417) (lf 10201686122) (lf 1008911876090232890)) (node (lf 12416639157) (lf 1603336999258325028) (lf 954857689203769388) (lf 918844283602698312)))) (node (node (node (node (lf 10000343173) (lf 9150539935839179931724) (lf 10000343173) (lf 10000343173)) (lf 1414162721943142426) (lf 16711983305) (lf 125354526933050)) (node (node (lf 99516071190661) (lf 1117019159479058534) (lf 99516071190661) (lf 99516071190661)) (lf 127008023044291) (lf 2039929) (lf 1026906484464451612)) (node (node (lf 15369281669) (lf 84671522865178) (lf 15369281669) (lf 15369281669)) (lf 1728595) (lf 3375445) (lf 900819985864540214)) (node (node (lf 12953460911) (lf 122056126218266) (lf 12953460911) (lf 12953460911)) (lf 15101305037) (lf 100064887128118) (lf 7517061178))) (node (node (node (lf 1269899) (lf 1026937270790029396) (lf 1269899) (lf 1269899)) (lf 105565935550638) (lf 16040902862) (lf 954875281389813836)) (node (node (lf 12349284488) (lf 134701986676784) (lf 12349284488) (lf 12349284488)) (lf 13490495625) (lf 1040505) (lf 864785693971841068)) (node (node (lf 12416589989) (lf 13288669272) (lf 12416589989) (lf 12416589989)) (lf 1531270608053633044) (lf 3391845) (lf 900819988549009462)) (node (node (lf 29140480991253) (lf 1071965573300994074) (lf 29140480991253) (lf 29140480991253)) (lf 1008928926708973774) (lf 1008926172627337306) (lf 9150539929242110165056))) (node (node (node (lf 7527046286980775231620) (lf 1026938370301657174) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 106115490054320) (lf 2007219) (lf 1117012564556841050)) (node (node (lf 1279039888305635348) (lf 16845668388) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 121510062301381) (lf 3277083) (lf 94566456573996)) (node (node (lf 95668988559498) (lf 765688905285763084) (lf 95668988559498) (lf 95668988559498)) (lf 135254360342726) (lf 3539315) (lf 1035927977370370102)) (node (node (lf 855785096552530086) (lf 936857586895552574) (lf 855785096552530086) (lf 855785096552530086)) (lf 7181475939) (lf 16644030584) (lf 1008911878103760960))) (node (node (node (lf 14026940553) (lf 1035951067114553440) (lf 14026940553) (lf 14026940553)) (lf 125907840311491) (lf 2023543) (lf 136349643423864)) (node (node (lf 15235063971) (lf 1130534360702631992) (lf 15235063971) (lf 15235063971)) (lf 16040714439) (lf 3424565) (lf 954862085505450036)) (node (node (lf 8707709974640019669132) (lf 6789095454835348815892) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1794139) (lf 85771235967004) (lf 105560632983610)) (node (lf 12416639129) (lf 9003074083391570215076) (lf 94568201568300) (lf 963880278936961096))))) (node (node (node (node (node (lf 1204357) (lf 9150611991234194735176) (lf 1204357) (lf 1204357)) (lf 136902151184565) (lf 16040911015) (lf 1116991673835913268)) (node (node (lf 12013756563) (lf 1035953265735155812) (lf 12013756563) (lf 12013756563)) (lf 125908377247941) (lf 8523800679) (lf 864776897878818844)) (node (node (lf 8338730055520019054755) (lf 108861584375828) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 62128917192781) (lf 3391803) (lf 9150593965840568942644)) (node (node (lf 16040468655) (lf 765693303332274196) (lf 16040468655) (lf 16040468655)) (lf 122610245001371) (lf 105564659515436) (lf 116555346772026))) (node (node (node (lf 13221601413) (lf 1035940072937799756) (lf 13221601413) (lf 13221601413)) (lf 12685058205) (lf 61030076604459) (lf 105563317731392)) (node (node (lf 117110136283269) (lf 136347898544234) (lf 117110136283269) (lf 117110136283269)) (lf 1035945575865450695) (lf 2056429) (lf 1116978477548830748)) (node (node (lf 12282290339) (lf 11141185624) (lf 12282290339) (lf 12282290339)) (lf 14698586323) (lf 3539285) (lf 100063074795574)) (node (node (lf 3691421747) (lf 122058542137406) (lf 3691421747) (lf 3691421747)) (lf 1826911) (lf 9329049658) (lf 7822320312737077985344))) (node (node (node (lf 147337511141389) (lf 9150621005030519259220) (lf 147337511141389) (lf 147337511141389)) (lf 1581121) (lf 131407076245678) (lf 1035944472729141332)) (node (node (lf 120407194837147) (lf 16443293832) (lf 120407194837147) (lf 120407194837147)) (lf 120410282221763) (lf 991329) (lf 954857686519414828)) (node (node (lf 1515697) (lf 6051198665889813790732) (lf 1515697) (lf 1515697)) (lf 1098999269653364884) (lf 3408231) (lf 954863184077553718)) (node (node (lf 99517816152213) (lf 104464745431102) (lf 99517816152213) (lf 99517816152213)) (lf 1004422578034032798) (lf 123154631360608) (lf 8265123235300205346880))) (node (node (node (lf 1302667) (lf 1117010363386036310) (lf 1302667) (lf 1302667)) (lf 13624729795) (lf 2056419) (lf 123155503890528)) (node (node (lf 990895282651873420) (lf 16845881406) (lf 990895282651873420) (lf 990895282651873420)) (lf 8707854109071898132676) (lf 3211553) (lf 9150404814656219037748)) (node (node (lf 26941055082509) (lf 6789167508031340363788) (lf 26941055082509) (lf 26941055082509)) (lf 66526426882133) (lf 3473785) (lf 1116992771199991862)) (node (node (lf 1107989974220161190) (lf 999906875724726340) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 15504007363) (lf 1026906487148806172) (lf 1116998268758081600)))) (node (node (node (node (lf 1335435) (lf 1035937873914544200) (lf 1335435) (lf 1335435)) (lf 12953526425) (lf 131407143297191) (lf 1008906382290452534)) (node (node (lf 46732801187861) (lf 125352782151780) (lf 46732801187861) (lf 46732801187861)) (lf 7822338331541218279556) (lf 7986667575) (lf 963856089681149980)) (node (node (lf 15369281699) (lf 11812274224) (lf 15369281699) (lf 15369281699)) (lf 123709085556937) (lf 3522875) (lf 1035926877858742324)) (node (node (lf 16040452263) (lf 828753600833847316) (lf 16040452263) (lf 16040452263)) (lf 9224362949183415074970) (lf 1116987274916986924) (lf 1008926169741606970))) (node (node (node (lf 7231862348606289805445) (lf 963886876006727764) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 35738356244535) (lf 15906676909) (lf 954873082366558280)) (node (node (lf 7822230218758660702340) (lf 137999045165082) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 180325813133380) (lf 2007229) (lf 7084369473998944649260)) (node (node (lf 11208532105) (lf 101164197281848) (lf 11208532105) (lf 11208532105)) (lf 14430134467) (lf 3391835) (lf 7822284278442500816950)) (node (node (lf 12148170915) (lf 765696601867157530) (lf 12148170915) (lf 12148170915)) (lf 69825364451415) (lf 105562445430848) (lf 9150485886046581620800))) (node (node (node (lf 95118293049477) (lf 1117009263874408532) (lf 95118293049477) (lf 95118293049477)) (lf 106115691421881) (lf 811091) (lf 981902376712224854)) (node (node (lf 981870491076804746) (lf 138003608567902) (lf 981870491076804746) (lf 981870491076804746)) (lf 981896882577490058) (lf 794689) (lf 1008900882047959084)) (node (node (lf 1400875) (lf 84671790792716) (lf 1400875) (lf 1400875)) (lf 1761367) (lf 3457387) (lf 981884782781349942)) (node (node (lf 9002839869819446395028) (lf 8781505959779352690736) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 6510338081) (lf 1117018061242564708) (lf 9150566950839874437184))) (node (node (node (lf 1695903) (lf 9150593986731289870426) (lf 1695903) (lf 1695903)) (lf 1613893) (lf 1859763) (lf 125354527146084)) (node (node (lf 14966579355) (lf 137999850618906) (lf 14966579355) (lf 14966579355)) (lf 14027448523) (lf 3162411) (lf 9150449850652492824628)) (node (node (lf 97318390292621) (lf 7453313345080875483148) (lf 97318390292621) (lf 97318390292621)) (lf 53332287332425) (lf 3383707) (lf 954868679756480570)) (node (node (lf 66524816023607) (lf 130855172161624) (lf 66524816023607) (lf 66524816023607)) (lf 195719848542276) (lf 85772108546076) (lf 1116998269160849472)))) (node (node (node (node (lf 1597603) (lf 109959619412040) (lf 1597603) (lf 1597603)) (lf 34638576050203) (lf 1892581) (lf 116558433779770)) (node (node (lf 117110136283283) (lf 126451354255462) (lf 117110136283283) (lf 117110136283283)) (lf 118210990497987) (lf 16577781975) (lf 1008892085954936860)) (node (node (lf 15369347237) (lf 765696608175472666) (lf 15369347237) (lf 15369347237)) (lf 941365585509941392) (lf 3490121) (lf 1116991671688364084)) (node (node (lf 1369155863667154988) (lf 90170288537626) (lf 1369155863667154988) (lf 1369155863667154988)) (lf 14832853197) (lf 963870385144250422) (lf 123153758814266))) (node (node (node (lf 13490135177) (lf 1008922872280514644) (lf 13490135177) (lf 13490135177)) (lf 1432213955031851062) (lf 69826572574827) (lf 109961364242504)) (node (node (lf 10268868744) (lf 16845684872) (lf 10268868744) (lf 10268868744)) (lf 14027399367) (lf 1126034063100707004) (lf 864785690750566444)) (node (node (lf 12416508041) (lf 108864805601348) (lf 12416508041) (lf 12416508041)) (lf 1744981) (lf 3162463) (lf 864791191127326774)) (node (node (lf 819754100241744018) (lf 765703206453198874) (lf 819754100241744018) (lf 819754100241744018)) (lf 123710025195679) (lf 1008923973604081750) (lf 8043735284817523802176))) (node (node (node (lf 7526974222789667537028) (lf 9150566962934502342742) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 106115624304824) (lf 2023669) (lf 1117010365533585494)) (node (node (lf 18143888236557) (lf 1130534358286712852) (lf 18143888236557) (lf 18143888236557)) (lf 1495239061920104460) (lf 3195149) (lf 1035922479812231212)) (node (node (lf 783720904639398026) (lf 6789095450437302304780) (lf 783720904639398026) (lf 783720904639398026)) (lf 1108007568553951430) (lf 3391859) (lf 1026920778115612726)) (node (node (lf 105015777091763) (lf 1071957873766629432) (lf 105015777091763) (lf 105015777091763)) (lf 15101313232) (lf 9329164394) (lf 1008911876761583680))) (node (node (node (lf 11879456909) (lf 1026943867859796064) (lf 11879456909) (lf 11879456909)) (lf 55531042086981) (lf 2007269) (lf 10201579626)) (node (node (lf 1297089473536073756) (lf 1130514568553513002) (lf 1297089473536073756) (lf 1297089473536073756)) (lf 13893198023) (lf 3309873) (lf 918833288486420532)) (node (node (lf 8707709976289488486564) (lf 1071965572361469964) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 12691792317210438565960) (lf 136349643530360) (lf 1026926274868150330)) (node (lf 12953526455) (lf 195719848296484) (lf 963864888458526764) (lf 954873079682203720)))) (node (node (node (node (lf 11074084997) (lf 9150548943038434689100) (lf 11074084997) (lf 11074084997)) (lf 12953559221) (lf 2040037) (lf 10201464890)) (node (node (lf 117108257235077) (lf 126452293828710) (lf 117108257235077) (lf 117108257235077)) (lf 127008023109831) (lf 8120901689) (lf 1026906485403975708)) (node (node (lf 99517413499013) (lf 765702105733611556) (lf 99517413499013) (lf 99517413499013)) (lf 5839167571) (lf 3391829) (lf 954863182198292534)) (node (node (lf 12953460909) (lf 12349390904) (lf 12953460909) (lf 12953460909)) (lf 15101304989) (lf 100064887177270) (lf 8456585274))) (node (node (node (lf 1400971) (lf 9150611997831264501844) (lf 1400971) (lf 1400971)) (lf 105565935550622) (lf 16040902830) (lf 1008918476918358092)) (node (node (lf 101165338624136) (lf 138000521560112) (lf 101165338624136) (lf 101165338624136)) (lf 1663051) (lf 1040497) (lf 864785694911365164)) (node (node (lf 11879620745) (lf 122059079352414) (lf 11879620745) (lf 11879620745)) (lf 1531272257522401300) (lf 3457381) (lf 900819989488533558)) (node (node (lf 1387139475112869924) (lf 130855172161568) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 8265145767599913156766) (lf 119856096428122) (lf 954868682575216704))) (node (node (node (lf 1187979) (lf 1035945569556414550) (lf 1187979) (lf 1187979)) (lf 13356277955) (lf 2056439) (lf 119856969007194)) (node (node (lf 1279038238836817932) (lf 2056358) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 130306155323589) (lf 3375389) (lf 1116987273641852972)) (node (node (lf 1417261) (lf 828739301008474124) (lf 1417261) (lf 1417261)) (lf 135254830145734) (lf 3252619) (lf 1035927978309894198)) (node (node (lf 9076653869361651925158) (lf 108864402554942) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7181492323) (lf 136348771008632) (lf 1026926275673751616))) (node (node (node (lf 14027202705) (lf 1035951068054077536) (lf 14027202705) (lf 14027202705)) (lf 125908377182403) (lf 8523817079) (lf 819740901605031964)) (node (node (lf 11476983971) (lf 1130525565817438282) (lf 11476983971) (lf 11476983971)) (lf 16040845519) (lf 3473717) (lf 963869283820683316)) (node (node (lf 8707709976289488437388) (lf 7231817312605183361044) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 52232909840411) (lf 85771236016156) (lf 1116998268757737530)) (node (lf 16711622839) (lf 1612353545167495266) (lf 900818891721736244) (lf 963880279876485192))))) (node (node (node (node (node (lf 1335429) (lf 1026930674659786824) (lf 1335429) (lf 1335429)) (lf 12416622745) (lf 16577781959) (lf 98966248079412)) (node (node (lf 14161240211) (lf 1035953266137808996) (lf 14161240211) (lf 14161240211)) (lf 117111747289221) (lf 8523800663) (lf 9150449837458353291292)) (node (node (lf 1351717) (lf 81372987981844) (lf 1351717) (lf 1351717)) (lf 62128917192777) (lf 3440955) (lf 1008905281033994292)) (node (node (lf 11745452199) (lf 828743699054985236) (lf 11745452199) (lf 11745452199)) (lf 9224371956933029675210) (lf 1035922481624170540) (lf 116556688949306))) (node (node (node (lf 11074183301) (lf 1117004865827897420) (lf 11074183301) (lf 11074183301)) (lf 12684992669) (lf 1630363545429098538) (lf 1116998270905679936)) (node (node (lf 6641530511650192507012) (lf 136347898544240) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1646665) (lf 2056413) (lf 85770363600924)) (node (node (lf 12282355879) (lf 792727002032767018) (lf 12282355879) (lf 12282355879)) (lf 14295916739) (lf 3359063) (lf 1116992771199549494)) (node (node (lf 3959857203) (lf 130854635290686) (lf 3959857203) (lf 3959857203)) (lf 53332690034775) (lf 136348770959418) (lf 8043681241621995257920))) (node (node (node (lf 147339658625037) (lf 1035944470984310868) (lf 147339658625037) (lf 147339658625037)) (lf 35738356162593) (lf 62129856716849) (lf 116558434009172)) (node (node (lf 711654513434574986) (lf 138002266390602) (lf 711654513434574986) (lf 711654513434574986)) (lf 120410416439491) (lf 991297) (lf 9150539918246993887276)) (node (node (lf 1450121) (lf 6272559594774731063308) (lf 1450121) (lf 1450121)) (lf 1098995421161226388) (lf 3457383) (lf 954863185017077814)) (node (node (lf 103915996881045) (lf 13288915032) (lf 103915996881045) (lf 103915996881045)) (lf 1843297) (lf 1117015862219309152) (lf 8412697187890150195264))) (node (node (node (lf 1433739) (lf 117656200806486) (lf 1433739) (lf 1433739)) (lf 14161600707) (lf 2056403) (lf 1035953268822163556)) (node (node (lf 8117414155484147122316) (lf 2056390) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 8707854109071898132620) (lf 3244321) (lf 819754096684089396)) (node (node (lf 1351106279510458404) (lf 765688908372852748) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 53332287348809) (lf 3187075) (lf 100064014762038)) (node (node (lf 1515577) (lf 114362497564752) (lf 1515577) (lf 1515577)) (lf 15504007331) (lf 1035913686403563548) (lf 105561572851776)))) (node (node (node (node (lf 1597579) (lf 109958679838792) (lf 1597579) (lf 1597579)) (lf 16711688377) (lf 135805189808295) (lf 1026920780799967286)) (node (node (lf 151738242007061) (lf 1117018059967430756) (lf 151738242007061) (lf 151738242007061)) (lf 8412634141899923931268) (lf 16712130791) (lf 9150548916650155622428)) (node (node (lf 99517413499043) (lf 1622152) (lf 99517413499043) (lf 99517413499043)) (lf 123709085556881) (lf 3211583) (lf 1035926878798266420)) (node (node (lf 16040583343) (lf 828743701202665492) (lf 16040583343) (lf 16040583343)) (lf 9224371956382669815962) (lf 94567329153068) (lf 119855223881786))) (node (node (node (lf 10268778629) (lf 9150548947436481200212) (lf 10268778629) (lf 10268778629)) (lf 69823350956091) (lf 15906480301) (lf 963880281621315656)) (node (node (lf 7822230220957683957892) (lf 16845439008) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1477229061658452036) (lf 1941725) (lf 819749697698054188)) (node (node (lf 1368229) (lf 1071957875511640120) (lf 1368229) (lf 1368229)) (lf 14430134419) (lf 3440987) (lf 8265006136212335362102)) (node (node (lf 12148170899) (lf 828746997589868570) (lf 12148170899) (lf 12148170899)) (lf 1576329145255452758) (lf 112159515082828) (lf 900825487046672448))) (node (node (node (lf 112711552835717) (lf 116556689178708) (lf 112711552835717) (lf 112711552835717)) (lf 106115691389105) (lf 811059) (lf 1008923974476496982)) (node (node (lf 981871590588432522) (lf 134706147426414) (lf 981871590588432522) (lf 981871590588432522)) (lf 981897982089117834) (lf 3187075) (lf 1008900882987483180)) (node (node (lf 58827831877675) (lf 11141218316) (lf 58827831877675) (lf 58827831877675)) (lf 12618104422856315822162) (lf 3285391) (lf 1008906379606097974)) (node (node (lf 9002857884217955877012) (lf 7674728341350577111096) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 123709958095056) (lf 125353654730852) (lf 981890280339488832))) (node (node (node (lf 1695919) (lf 1117012562409291866) (lf 1695919) (lf 1695919)) (lf 46734412161093) (lf 1728691) (lf 126454038659174)) (node (node (lf 14966841503) (lf 1130496975293464602) (lf 14966841503) (lf 14966841503)) (lf 14027448519) (lf 3457325) (lf 864790092957876276)) (node (node (lf 97318390243469) (lf 8781478918390379118604) (lf 97318390243469) (lf 97318390243469)) (lf 66526963769429) (lf 94568201674796) (lf 963875879145439290)) (node (node (lf 66524816023605) (lf 999913472794493008) (lf 66524816023605) (lf 66524816023605)) (lf 195719848542244) (lf 810742501127651372) (lf 918844282663174216)))) (node (node (node (node (lf 873787397950750852) (lf 1117002667207360584) (lf 873787397950750852) (lf 873787397950750852)) (lf 1414164371814629418) (lf 2040039) (lf 117657945423930)) (node (node (lf 99516339658901) (lf 1117019159479009382) (lf 99516339658901) (lf 99516339658901)) (lf 118211393167559) (lf 16577781943) (lf 9150593952646429409308)) (node (node (lf 12148056197) (lf 792718205939744794) (lf 12148056197) (lf 12148056197)) (lf 1008921229322158224) (lf 3195211) (lf 98964503134260)) (node (node (lf 11879702701) (lf 93468823470106) (lf 11879702701) (lf 11879702701)) (lf 14832853149) (lf 981884783653765174) (lf 125352782102586))) (node (node (node (lf 900803498022609028) (lf 9150593983432754987092) (lf 900803498022609028) (lf 900803498022609028)) (lf 106115691372719) (lf 69826572574823) (lf 1117002668952191048)) (node (node (lf 12349284500) (lf 134701584023594) (lf 12349284500) (lf 12349284500)) (lf 14027399365) (lf 8523735103) (lf 94565114003500)) (node (node (lf 1515687) (lf 999906878543347780) (lf 1515687) (lf 1515687)) (lf 1531272257522516036) (lf 3514795) (lf 9150449851752004452406)) (node (node (lf 1482805) (lf 8191120065332397817882) (lf 1482805) (lf 1482805)) (lf 123710025162959) (lf 117657073172566) (lf 8265096213702441074752))) (node (node (node (lf 7527046280383705464964) (lf 1008923971792142422) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 106115624304816) (lf 2007267) (lf 117657945751638)) (node (node (lf 15944730714125) (lf 16845586458) (lf 15944730714125) (lf 15944730714125)) (lf 114912724082885) (lf 3260685) (lf 9150620983040286703660)) (node (node (lf 95669055742090) (lf 7231817308207136849932) (lf 95669055742090) (lf 95669055742090)) (lf 122060220809414) (lf 3473779) (lf 9150611981338590085174)) (node (node (lf 105015777091751) (lf 891820491110121534) (lf 105015777091751) (lf 105015777091751)) (lf 15101296848) (lf 136348770959472) (lf 1008911877164236864))) (node (node (node (lf 14026940557) (lf 9150612004428334268512) (lf 14026940557) (lf 14026940557)) (lf 117111478853827) (lf 2007253) (lf 136349643374704)) (node (node (lf 11476967587) (lf 1130514568956166192) (lf 11476967587) (lf 11476967587)) (lf 14966972619) (lf 3375413) (lf 954862084565925940)) (node (node (lf 8707655931444491223180) (lf 6051225691885624573972) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 12691900407449987498068) (lf 10201686142) (lf 1035933474257109050)) (node (lf 106115288719513) (lf 15369789637) (lf 1026915283241828396) (lf 9150539933640156676168)))) (node (node (node (node (lf 13221568645) (lf 9150593979034708475980) (lf 13221568645) (lf 13221568645)) (lf 12953559213) (lf 1876169) (lf 136349643374650)) (node (node (lf 117110136316053) (lf 1117019159881777254) (lf 117110136316053) (lf 117110136316053)) (lf 963883583378350274) (lf 1693419988264353848) (lf 1035913683719208988)) (node (node (lf 125906229502117) (lf 792723703497883684) (lf 125906229502117) (lf 125906229502117)) (lf 6107603027) (lf 3424597) (lf 1026920777309962294)) (node (node (lf 106114751766673) (lf 1622182) (lf 106114751766673) (lf 106114751766673)) (lf 14832804045) (lf 1116992772475125814) (lf 136347495825466))) (node (node (node (lf 1663115) (lf 1026937271729553492) (lf 1663115) (lf 1663115)) (lf 105565935485086) (lf 131407076245678) (lf 112160387498060)) (node (node (lf 1269787) (lf 134702523547704) (lf 1269787) (lf 1269787)) (lf 58829979623499) (lf 1040481) (lf 900814490990870572)) (node (node (lf 1450149) (lf 999913475613114448) (lf 1450149) (lf 1450149)) (lf 117112149942421) (lf 3506533) (lf 7822338321638029361206)) (node (node (lf 1387139475112869908) (lf 765702102512386084) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 1008928926708973726) (lf 119856096477274) (lf 8043744292016778559552))) (node (node (node (lf 1302673) (lf 9150621006130030886998) (lf 1302673) (lf 1302673)) (lf 13624713411) (lf 2023651) (lf 1035951069798908000)) (node (node (lf 846763051944411276) (lf 16845717546) (lf 846763051944411276) (lf 846763051944411276)) (lf 114912724033677) (lf 3440925) (lf 94566456623148)) (node (node (lf 26941055131685) (lf 882782497342226444) (lf 26941055131685) (lf 26941055131685)) (lf 1108007568553951430) (lf 3375481) (lf 100063075188790)) (node (node (lf 1107989974287311026) (lf 936853182003937342) (lf 1107989974287311026) (lf 1107989974287311026)) (lf 15504023779) (lf 774704908015599644) (lf 1026926276613275712))) (node (node (node (lf 10403094675) (lf 1117015860944175200) (lf 10403094675) (lf 10403094675)) (lf 117111747322053) (lf 8121147495) (lf 819740902544556060)) (node (node (lf 15235080355) (lf 1130534361910591562) (lf 15235080355) (lf 15235080355)) (lf 1712209) (lf 3506485) (lf 963869284760207412)) (node (node (lf 11879702699) (lf 891797398547021844) (lf 11879702699) (lf 11879702699)) (lf 1558297154224275482) (lf 1116978478823964700) (lf 105561572507706)) (node (lf 136901614297241) (lf 196820501061730) (lf 1026919681288339508) (lf 1008916275210747976))))) (node (node (node (node (node (lf 1597573) (lf 1035937872572366920) (lf 1597573) (lf 1597573)) (lf 16711622837) (lf 15503777959) (lf 954863186761908278)) (node (node (lf 945853788618653843) (lf 1035953267077333092) (lf 945853788618653843) (lf 945853788618653843)) (lf 125907840311429) (lf 8523800631) (lf 864776898818342940)) (node (node (lf 55528894341157) (lf 10335879194) (lf 55528894341157) (lf 55528894341157)) (lf 123709085573325) (lf 3473723) (lf 1026919678603984948)) (node (node (lf 12819226795) (lf 882786895388737556) (lf 12819226795) (lf 12819226795)) (lf 9224371956933029675162) (lf 94567328989228) (lf 117655261069370))) (node (node (node (lf 13221666949) (lf 112158642667596) (lf 13221666949) (lf 13221666949)) (lf 864795044384964764) (lf 1630361895557480490) (lf 105563317846080)) (node (node (lf 7822122132367603810436) (lf 137998105640972) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 48933703852101) (lf 2056381) (lf 1116978477951549468)) (node (node (lf 15503646887) (lf 108864000294968) (lf 15503646887) (lf 15503646887)) (lf 14295916691) (lf 3227993) (lf 100064014319670)) (node (node (lf 3959873587) (lf 1622104) (lf 3959873587) (lf 3959873587)) (lf 69825498701915) (lf 12885770304) (lf 8265042170506912530496))) (node (node (node (lf 147339658756109) (lf 116555749605460) (lf 147339658756109) (lf 147339658756109)) (lf 4362592289) (lf 974931) (lf 1117009266021957716)) (node (node (lf 8043492070650799079562) (lf 134704134160464) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 8043708269824413548682) (lf 925793) (lf 963864885774172204)) (node (node (lf 1515657) (lf 6789068428839538032652) (lf 1515657) (lf 1515657)) (lf 9003002017000365523092) (lf 3359083) (lf 963870383332311094)) (node (node (lf 9002857885867424759972) (lf 792726998811541546) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 53332690018337) (lf 123154631475296) (lf 8486484164185122619456))) (node (node (node (lf 1695883) (lf 1117010363788755030) (lf 1695883) (lf 1695883)) (lf 15235342531) (lf 2056371) (lf 125354527031396)) (node (node (lf 990895282651824268) (lf 16845979722) (lf 990895282651824268) (lf 990895282651824268)) (lf 8707854107422429315212) (lf 3277089) (lf 8265006135112823734324)) (node (node (lf 1351106279510458380) (lf 792710506137124876) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 66526963769431) (lf 3219847) (lf 1116992771602710582)) (node (node (lf 35737953558581) (lf 999913479773864016) (lf 35737953558581) (lf 35737953558581)) (lf 1035953273856082082) (lf 85772108431388) (lf 1116998268758130752)))) (node (node (node (node (lf 1335443) (lf 109959619362888) (lf 1335443) (lf 1335443)) (lf 136902151184537) (lf 9076870067985174806694) (lf 1116992773347541046)) (node (node (lf 117108257235091) (lf 125352782200932) (lf 117108257235091) (lf 117108257235091)) (lf 8412670170696942895236) (lf 16712130775) (lf 963856090620674076)) (node (node (lf 12148121765) (lf 1114200) (lf 12148121765) (lf 12148121765)) (lf 123709085524113) (lf 3547567) (lf 98963563561012)) (node (node (lf 1450033) (lf 882786896731209748) (lf 1450033) (lf 1450033)) (lf 15101305051) (lf 98965375549492) (lf 123152819290170))) (node (node (node (lf 13490004101) (lf 963886876946251860) (lf 13490004101) (lf 13490004101)) (lf 69823350956087) (lf 130307430383788) (lf 1008916277895102536)) (node (node (lf 7822230220957885309060) (lf 134701181370404) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 114912455614661) (lf 1941693) (lf 9150404810258172526636)) (node (node (lf 11879637129) (lf 108864402948158) (lf 11879637129) (lf 11879637129)) (lf 14698569923) (lf 3490139) (lf 8412580088802280210486)) (node (node (lf 12282388643) (lf 882790193923620890) (lf 12282388643) (lf 12282388643)) (lf 123710025195735) (lf 116557561593940) (lf 7822338327135587500096))) (node (node (node (lf 112711552966797) (lf 1117009264277127252) (lf 112711552966797) (lf 112711552966797)) (lf 106115557171377) (lf 679987) (lf 1035945572240769110)) (node (node (lf 1286173) (lf 138004682309742) (lf 1286173) (lf 1286173)) (lf 1679437) (lf 3318163) (lf 1026915280557473836)) (node (node (lf 163834346438699) (lf 6051225687487578062860) (lf 163834346438699) (lf 163834346438699)) (lf 122609976631495) (lf 3482023) (lf 9150593966940080570422)) (node (node (lf 9002857885867424645268) (lf 936857586492899384) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 15101313244) (lf 9329049706) (lf 8412724209487914467392))) (node (node (node (lf 927837191354318986) (lf 119855224062042) (lf 927837191354318986) (lf 927837191354318986)) (lf 55530505183301) (lf 9224480056518695862450) (lf 1117019161626607718)) (node (node (lf 53330676293661) (lf 138002265882656) (lf 53330676293661) (lf 53330676293661)) (lf 14966989007) (lf 3522861) (lf 900818889037381684)) (node (node (lf 130303739076749) (lf 8781505939988143390732) (lf 130303739076749) (lf 130303739076749)) (lf 66526426865737) (lf 10201686074) (lf 981890277923356730)) (node (node (lf 106115288719541) (lf 1071971067906162768) (lf 106115288719541) (lf 106115288719541)) (lf 1603336999258325028) (lf 900814493675225132) (lf 9150503904843137646664)))) (node (node (node (node (lf 9463472261) (lf 954875278705459276) (lf 9463472261) (lf 9463472261)) (lf 1414164371814629402) (lf 1892553) (lf 123155503644730)) (node (node (lf 117108525703317) (lf 126452293779558) (lf 117108525703317) (lf 117108525703317)) (lf 127008023060679) (lf 16577650871) (lf 1008892086894460956)) (node (node (lf 15369412773) (lf 108861987029018) (lf 15369412773) (lf 15369412773)) (lf 1008921229187940496) (lf 3391821) (lf 1116991672091082804)) (node (node (lf 106114751783085) (lf 96767358402586) (lf 106114751783085) (lf 106114751783085)) (lf 15101305045) (lf 1008906381418037302) (lf 126452293746746))) (node (node (node (lf 1155211) (lf 1008922873220038740) (lf 1155211) (lf 1155211)) (lf 106115691372703) (lf 69826438324327) (lf 109961364357192)) (node (node (lf 101165338624136) (lf 138000118906922) (lf 101165338624136) (lf 101165338624136)) (lf 114912455598217) (lf 69826438225983) (lf 94566456180780)) (node (node (lf 1368201) (lf 114362497957968) (lf 1368201) (lf 1368201)) (lf 1531272257522515988) (lf 3375461) (lf 864791192469504054)) (node (node (lf 31339638579237) (lf 8781415875692177211418) (lf 31339638579237) (lf 31339638579237)) (lf 123710025162911) (lf 117657073336406) (lf 954868681635692608))) (node (node (node (lf 7527046286980976582794) (lf 1008923972731666518) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 106115624272048) (lf 2007251) (lf 1008926173499752538)) (node (node (lf 18143888187405) (lf 2056224) (lf 18143888187405) (lf 18143888187405)) (lf 112713566560397) (lf 3227925) (lf 94565517049900)) (node (node (lf 94569476931722) (lf 738667307118886924) (lf 94569476931722) (lf 94569476931722)) (lf 135254830145746) (lf 3506547) (lf 1026920779055136822)) (node (node (lf 135802505339063) (lf 8781532989073698357310) (lf 135802505339063) (lf 135802505339063)) (lf 6913040483) (lf 9329164400) (lf 9150593972437638709312))) (node (node (node (lf 11879456905) (lf 1026943868799320160) (lf 11879456905) (lf 11879456905)) (lf 117111747289283) (lf 2007221) (lf 10201579632)) (node (node (lf 12013838499) (lf 138001058037816) (lf 12013838499) (lf 12013838499)) (lf 14966972615) (lf 3391797) (lf 9150539922645040398388)) (node (node (lf 8707709976289488486540) (lf 6272586620770541846548) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 12691900407449987481672) (lf 819740903416971292) (lf 105560230330426)) (node (lf 136902151184567) (lf 15369543845) (lf 94568201453612) (lf 954873080621727816)))) (node (node (node (node (lf 10000375941) (lf 1026932872743518284) (lf 10000375941) (lf 10000375941)) (lf 12953559197) (lf 2040009) (lf 10201579578)) (node (node (lf 117108525670533) (lf 136347495825514) (lf 117108525670533) (lf 117108525670533)) (lf 1035941177416278210) (lf 136905708437688) (lf 85769424027676)) (node (node (lf 125905692565637) (lf 107763280707652) (lf 125905692565637) (lf 125905692565637)) (lf 6107619411) (lf 3473749) (lf 1035927976698921014)) (node (node (lf 12953460881) (lf 12348751928) (lf 12953460881) (lf 12953460881)) (lf 14832803997) (lf 100064887291958) (lf 8456634426))) (node (node (node (lf 1155085) (lf 1035944469642133588) (lf 1155085) (lf 1155085)) (lf 864796144030826654) (lf 16040706222) (lf 1008922874964869204)) (node (node (lf 50031738724379) (lf 138001058431032) (lf 50031738724379) (lf 50031738724379)) (lf 181426532745291) (lf 1040449) (lf 9150485875051465343020)) (node (node (lf 1515685) (lf 122054918258776) (lf 1515685) (lf 1515685)) (lf 121510330671253) (lf 3539301) (lf 918834387058524214)) (node (node (lf 1387137825643986964) (lf 792723700276658212) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1008928926708908190) (lf 1117012563684425818) (lf 963875880890449984))) (node (node (node (lf 1433745) (lf 1035945570495938646) (lf 1433745) (lf 1433745)) (lf 14161584323) (lf 2023635) (lf 123155503775840)) (node (node (lf 990878240020267148) (lf 16845766704) (lf 990878240020267148) (lf 990878240020267148)) (lf 130306155323533) (lf 3490077) (lf 1116987274044571692)) (node (node (lf 26941055131661) (lf 7231862344203410636812) (lf 26941055131661) (lf 26941055131661)) (lf 53332287348821) (lf 3408249) (lf 1116992771199942710)) (node (node (lf 1107986675685277862) (lf 108864805208132) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 15369789635) (lf 864776900563173404) (lf 1035933475868033088))) (node (node (node (lf 12013707411) (lf 123153758945376) (lf 12013707411) (lf 12013707411)) (lf 125908377215173) (lf 8121147479) (lf 8043645193033766928412)) (node (node (lf 12013887651) (lf 693635715602530324) (lf 12013887651) (lf 12013887651)) (lf 53331750395977) (lf 3522869) (lf 981883682330198068)) (node (node (lf 11879702695) (lf 8781343814799604269076) (lf 11879702695) (lf 11879702695)) (lf 1558295504352788506) (lf 85771236130844) (lf 109959619084346)) (node (lf 12953526453) (lf 15504007367) (lf 1035926880543096884) (lf 1008916276150272072))))))
set_option maxRecDepth 524288 in
private def p16257 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x238c0a7817f094e094446d88d711be09140b5418382c6010a0bfc147115105ae0c285a711ca062c178414f82d602f4470814f025e23840c288c5116e05fc21188ce82d7236c0b58137115505fe0bf8403087505ae46d816b026e23020b5c4a702d6095446d8185030623d447788f3048a084c3be87770ace1ccc3b888fc8307236c0b584a704aa04dc0c288bb06f61ccc3b7416b91b60f2446d818302d6236c09784b48fcb0a5c1ac44b5830a233c25a88b682d7236c0bf87e511b605ac1e4c12f118105ae46d816b030704bc462416b91b6060c097816a8307236c0c28183025e0f220c5c2f903150f2645b821307911e3600e89fc8f170bdc207477188661de23b7c8cf116e22b4211821311a9159e250876f0efa129447d83a7079e1dc21bdc4a1116e22ec45688f104261e320b5c4a7094a233c47888cb115a159c45b816b01c60dec45343c9894a0f4425088f11196232445683c90f1523b603d82ed00dd23ae03d88e985de01ba470c145116523760cc806e85e323a421188dc83070bc40c1478d848a1dba2a9c3fb0aa6150a2b3c4a1042612dc3c6437b81a60dea28ac5670a2905f601d817d00dd15d62ba84b90ae5102e25082cd807a0b320c5c18b0815235612287768e670bec39947e585f610fa3cdc2ef07851cce0c5873282d705f40b54691831a10fa25ac21309690dee25084b706f61a4225ac423096a1e6a2a9c5690aa61142034c06b00d210fa3f1c4b90ef5102e20584428e67100c221416b806e05ac0aa4183830610fa0c2c03b03091b5e25c888e8da3289c03e80e68a0715a428146b589722182266c4bb0fc905b601b807302da13320c2c0fb030a0562295c5690a55146e2b4851a8b0706940de44cf834a085a0a7c14f08ce116c2678a430d6a1ccc2c180e911c208f40ef819b024e1b5c21d8a350da11cce09888ea8e43050c0ef46b5899e119c22d86d9033608e40a18a36899f050c26745a189922282267c4a704a6119c22d81dd099e168439987e50462238a2d0c46708b6077426788e3045a08ac3b044cf88ce116c3cd86b5033606543bb85a10286077426787208b431f8c11e44cf845e238a0a7c5a108ce116c2678a4311da23542c180e91476077c11e8131029d291e26088a0948b04b40ef48ed899e290c47087e381d223523afc1a50375133e26788e28b07290c0748240899f056c26785830462174c3af88ed02ae03ec475475f8ba6056c46e815702aa003c0348a268b0708a4253846708b61d7c11685830fc51d7e1148a448b071d7c0f981fb0b051d7e3af87608fc707741298732899f08a4267823104561f943f184a7028609523f1c4a704a504e609c8254899f08a4522822d148a056c233845b0fc6077425d84ce8fc729143f1875f8e66083425c875e8fc707cc0fd84b90fc52916233845b0ec207740f981fb0fca13144514a43831a06042794a35886a23a20a7c0e9094e053c0c68a34947703a4253818f09e606345214a21834e08c410b4a0185e210fa478ca0111550756478818f094e07544788a2108ce116c0ef4a21831e13cc25382590472049c510424980e20922517c07d147923c6478818d11c201ac21f48f1831e13ca280c56b0a01238611e88d983e60902468c06b0481160e3f184b90fc913ce09988da89a7159c26944f187da13ae2288a3b0a6d13360108050849300dc00b805083ab096411c414f91e204ce47484eb099a2904517813311be23440af82488267290451781d5026608e412188bb11a2057c0a744eb899a290451788dc899f1c8c356814d0eb9092646b88e10492053a266c12d0b05064626784f2829f12840c884f1099a237447284eb1416053c21188e68b07236446f8189006e291446e84a7094605cc0ae8135094e096446b88e10492160a26cc54d09b1291607d815894870904519823c9483129c251817702f600ec0c380f502b1032601c80c8947f09040c08258947b03a45134a3b8ad6154251cc241146f04c40ef4a35848228ce0f98258945f00ec5174a05807a2812518c2eb07a115262b48548945f061c0aa4a2d827a0962515ca2514531b7c25d86da944f1284066c0390199289625c84c10db9288e232845b053e0a8417b835684770bdc1e64239847601a411c4a21831a110c035823c943f11d413e839d0681285650a8500943b00c405c4a1b817e036227bc56909ed07de248847103ee127a50cc0f70029285e23a8321073e025c1a14a158ad613d22b0c31d066d14762b0851c8a5314bc29a85088a4b15ac294434d869a14642b585249427137427cc56109f127e6007801107cd1156231845513f10c5e10f84b282a3061c0a84153830a054a188c31100c20c5a508c361141f0c6c19a4a0d8006004414541c3838601fc0524a0b807a0bcc13182cc941311dc0ff821b038d281e10e84b2880b0a7c249829c81f30ffc202846e81ef03dc07c846e940b0bd41664a0385f601ba2b2c45d08d20d5a299c5650a650d6e177831486ab0d6c22f8354940323141bd88ca858f00f412e82c693ff0bb415783bd84b60a7a1dcc3bd00d60ee24fec079056e00d2163c2d505d60b1a4fdc3a1044a12ca22bc46508ae27e610f83a1096514e62b4853893ef0e6425949f588da117c0fc830f824e077a184c309061e01ba063c085018d27ce1928327002927c607d818502510aa61b282ff0551) (q (ReplayFast.packedGroup 6 0x16e61cf8340802f005c03880348b6f001c006801313e60d122dac07f000a06ac05245b380b609740138014879b0c241e645ad844a038c3bb859f80fa03322cec5fd0bc6022c32045998642125c2374597892207ec122459584e211261ec83ea888f111c2248a7a8b1b0e6c1e8458784de0faa2c2c4af04a9160625784ad01c6038400f80548af3008c02c4577898e17122b7c3d907da23cc29f454f806e00ec215811d02f1084e109856d00ca018c120856f087f164c12b42138ada15dc109843f0a9e09142c3806700ca018c2468585088609042c68437046226922a7c58114ce0194031803b0a9e15e40a682410afe08c44e0454f8ada1604530806700c600e42a78379017e0f0c4cc8595029a16d41d585d28b2b00ec01c89b28a9f15b42ca854f029a00f401c89790b751656538838f007a00e44a3454f8b020194031803b0482270221fc5770b5e019c03280630076162c2ea82410bb610fc2d685d0842716bc109854e8777086c0e342138ada298410985b3097a16da109c213043e15b403280630482094a109c34b0aee019c03280630072084c1dd82410b2a26644d1823114e202fc2bf45958b2a16e41d485c08b2b0e941d585c68b27051405c458180ca002c20a8128842715b41a5824500ce018c01e803908be0f0410945778aee165c25e859e8aef16bc2ce856d0b2a298453385770b02167c05f837900ce018c01d80390b260f0c1d589b5029a16622cac56d007a00e42ca8979871e251e1c285d788be09122d7c4b90bad0c2e18583d48b5b08c452643c98792166e29083348ae714841e44571930a25e406989468adb08342b9857114de166c105856c8b37066c10e81e5006e00ec0bb8171095a10b421581050982166c2e485cf0b5a12040d383d903fe163c3af84fb09ea12d41c583f1063209ac13983410b5d2a161f68a83896a13ea540c1a3037915c62b88a6e94cf087c53347e589261f92537c20b0add260e1cb88e68ae3082c0ff8571043e15622b8c20d0ae629bc004820b000207fc0528945029a15c24a1c98101a6250a4acc18f045209524a8c3d907d9251601d8951128a034c06a8982928b254401b803b128a03444ac4a7f8982172253ac03d00720e4453a4a7d857a109a53dc33714f306f453bc4ff0a45156601b8009000200e42ac80dc94eb0c8c1c24573841615ca2d4c5a9097e176a288c21114c1141e28885069357083c5304977896a0faa4a8c037007600e44a889ab01ae25da539c511084929c62e082310b29170e26184c10b8529be25c857e8baf13042eb4a6d82760962472c47711c929ae18a82e494d3087c1294a67806e00e41cd80e28b57131425c85aa8a9f153c2e24a6589620962531c5a50982168a530c48f04890406190834106ae0d6417b855081ff03fc080846e8aa3096c2a84a5f8132073a52ec2f90545296e00d803494b3130425c88128fcf295c52c84bb097e1f9a52cc8a509921faa52bc4c1097213143f4426786560d44133846e94ab0f641f844d989b213540224a538076061c0374a5187c612542374a4f85ee0a8a47dc2f311f529360a684331391292e0c082408a97152c12c420984120722524c39711e9152e2a583d494770f5c1f64a3788a214da278c3d709e128d61cd83ce943f027410081c894070e5c1a040af80fa0312054c0af000602a24fec323068123f6107824491f7098c14f48f587aa0f3c12c854b04a50a4622683f085130a24003829091e713fc0dd48f188d60d22477c39106460d0a1aec49706b923ae190834491cf0c841a148e5843612ca471c21b0391237e141834891b7125c1ab48d787c20f7c00a48d581420732467c0970685232e04580da9193069410c48c583360942460c31d06fd22de01b80e2915b0e4c1c248a78046014a3bbc39b01cd1dc600b8052870310b417340c78702031a3b7c08301891cce194838f075e0dea2d3c3e708dd15ae1cf84b28ad3099c132846e8acf0784145455b85da0a7a2acc0ab073e038a2abc321068115560d481c68aa30ac414f454f898e17522a6c24f0965152e0c080ed11d50636076818c8a8f029c057807f038d15161908a1e831b06345014541834a085229dc39d06850a76176829c8a6b017c02e823c8a4f004c146444188e212ca130c18d088105d61ce84b282e305d4257817084bf01d416e805483c3098412f846e83b3076423081e08a2f15a428b450f8ab6149a26bc55b09ad142e287850a89ff143c27f44ef8a1e13ba270c50f09c114be29a852e8a4314d429045138a6a144a26fc53509bd14462a7854a89db153c2a244e78a9e144225ac54f0a750e2e2b5838a893f15ac2a344518ad61502201c54d09cd0fe62ac84508793155c228438d8aaa11421c5c55108a1054e01d815282a300ec0a841c3804a070a02cc03700b1015601b8054839711dc0e541cd88ee0732164c03d05910b2e01e82ca82b300ec0ac4155807605520abc03b02ad0d0e23a8342870f12841c3438989420e221c2c4a107150dee250838480a700dc0294051806e014202bc03700ad0d2623983f8868f11d41a4434588ea0d121a0c47506810bc623a8346839311dc0e441cf88ee073a0e3c477038d0916238849e818f00e406340c580720312065c0390195084e250838c831713ec0bfc54f09d9037e21484b281bb037c25880dc82d70514454414f91ce) (ReplayFast.packedGroup 6 0x1eae24a87ab08dd1c66116871886cf0d9c5814b59914605343d041ad835606b400a47ab835e1eaa12fc02304bd1eae0d8801486db18ac1b6862e8f470e7c4f9801501220d0a3b5c49703bd193632687ab0f720dac3eb464d8f460dbc1b687a68c97192c32b83ab0c99196e32d83a50ca91cae3b582310e550e9e3e583a70fad2d5e03f808108dd2d561d0838088fb11f442f4b538c9218dc1b086548c47188c26484bf0ced188e31184bb0c4d2d3e5a786468d732d4c25f84bb0d712d4e36e84c90d752d4625d8636969f18d41b08652930b26140dd4b4d89821d925a5c3d90b0d2d2623d847f10c9120623d84810ec91f8626087e0884f052c2134b47870a0f0a42ec48310b92d1625f8716884f0aec2134b4384b60a82428c31d063621422b7c1a30add1ef618e831b0f791fbe13987ee968312ec3784b3f902612fc3d44b3d88620fea59dc6db020e1c4a59bc815097620422adcb3710e107ee0fd8a6084cf11bc1ac826707fe156a59cc4bb10c52cde25d886c966b0e6c1ea4b0d87b2041c0d18b0c966701841e14b31897e132443747c98f9a12ec3e447ef84e21fba597c31d063e20b2596c30d060e01ba306c39f068517f630685fc8b8b124c23783e387c61712595c27705e12ca6227837c964f125c0fc81de964b14945844aa1954212f4263888e8e9b12ec3a64b2394ee0ce2590cb0f09e91fb613982710fd92c7e2b98338961b0e2c29b8950879309c41e44abf957e2c3443f48cf873e233a58ec0bd01c1144e289853c919f23f422f88ce96370e7c2ab4b19874e0ea4428464b874e0ea4325456f820e15ba562c339158a112258bcac507e52c5620d8704877f0d5c1ac82f7077d2c4e07080e3003e02aa588c06107812c3e292837c86bf0d7c1b587f9135618ca586c43110f52c2e17a82c896130c741be428b800a004c1454b0784f20d22582c36d06de18ba3d1c7a30f6929ae435831d10691e8e1b887a28e9f198431a836b0c8d016e01b803d00b6019c535472d8e5a1d3a316c3db0862109209cc13904a50d9e1b383710c592c0e31783690c992c0601c803701c92b4e56982e68e9f1d3c0f387d695ff0a0c12e82c895f30e7c57c472d83d207b43964afd84ba0b2a57dc01f00a12be604b834693fb0e444fe4af785060d0257ac44d037d2bce24a83e508dd18360f4860c95e3009c146469589961a52577c49308dd2bb6014802505e1166e13885950b3614f2429c31b10a52bae2618876953302240df470395321c0a53cca7906752ba6105825895cf0f6c21b83fa95cb0ca41ae4ae384e20cea1a9c493052e0d4a010c02100b12b860d181e903752a662618a9895bf12e4424469789861a5a56ec1a3037d21d644884bd10e92ae654181be931326242628ab895b314f429f84ff0a422b640df4adb822605ca56cc44f067101d603a805295af09cc1f549898d4e12fc34247038e2e12f4381494992fe2624069894885e70bac164426384c60bcc1644ad5873a0b541758341064a0c8c1664ac9843a2b22569c2cd05d60ba211fc06b047d2b460f48752959f07cc0ec4441843a1102566cacd097e12e43e54acd8f9a13144384837906e12ec25c884a906f2134260884e906720dc25d84bd106520de42684c7106d21f643e84bf153921f63dd84c5109d1c163828acd097612e443e4acd8e0a21fc26088808e0b12f426384c311491c06566870109761c12566c4bd098e1c52565cacb0fb3130c26284b90fb12b2e56584bf09962202565c7eb097a1f5a54bcacb098a2a5a565c717097e1baa3f0c4c50fc12b260cd817a942b0cac00a4541942a1502563c339158b148429e4ac38abe13dc28d81bd108f113c19b483f908e10d441f4ac1886610dc4044abf886610dc43c4abd886610dc4204abb811617aa55cc4b90d0d2ade22984b2956b11c43f34ab3833a05ea558cab10f7612ec3db4ab1897e13244264aaf8862211254fc6f909761bd23f4c22d0f0d1f563ea84c909962a7a3eac7e9097a12ec3ea47e98fd2131c3ec4aad8f0e13243b64a1184e22842406c4c909961c02373c6e7098e1ba22d0c4cd097e16823b8c7711019133626687e095570794122428783d22a0208fc287023e0d22554c6a30116212a523ca47097612e444f4a47948e228a553caa7097613243764aa78e2a12fc3744aa58972130438a4aa3953612ec2608716954321dc25d8872953f21fc25f87d481df03bc06c4a9d89721ee254dc71509721c4a34bc4b90d2d2a6625c8704952f12e437645ad873616b24d2c4831349166623a8598943f086c50f454f8442153a063c0eb018d2a56010812082d3041c0b44a9384d6280a548c46d03bd2a3e03a8056951b03b41df4a8b804a02b2544c39706852a1e244847f090a2272403c771101610c44074771886a10cc403407180e21dc253dc323070d29c607580ae94df11bc0f085c587ca00520a9c25b053903ee07d8152887708842e24439887201b421d4a4d804601424e0c39d05e10cd618e8334936b09c41b089de811b035404649b382c6011a4d2c43507f5268e1d183ce9333041c0e0898595060fca080c497020125e610580a49237057c0b1891a924b0584492494788d211741ac48f389ee0702478c42d140d190608383f28ba710ac25945d1892207f412245c786420d622e2c42b023a23c40e345c1892e15a22ddc0ab014a))) (q (q (ReplayFast.packedGroup 6 0x18c120856c8b9f10b44fd45cd928625d22cfc957135203544c0418b831605922b6c56d0b3d16d625d85cc8b3f2314109456d83e615b22c5c5890b9e05342d144d580220cbc45684d506f50b0616083b106f516160bc807380e6014a2bfc4b90f811136260868a837711340dd456b8c0212ec30244eb89d60faa2aac4bb109d15360a282588a4f0edc1e7450f81da0f3a274c08b0d19139605981470169138e0fc80b689af2234269c4bb112110160f981da879b0ed41e644038c96196c3314219834a053410c43f788ea08942b543c5800a149a1bbc01f00b10dd61ce8af686e70c841a7c49706b105de25684b102ed0d361cf8b64867b0c8446d42af93060e5c133c027068107c6507831b0699075611881a70429060e17d8690811b060c04680d51359064e1cf82f0832307c42aa418381ae02320b0c7df0eea08c4398415185da0a8a079c7bf0fd22192078c0f101aa03444ae40f192aa035c4d740cf92f6034c4c3408d92b603444a940458b96162c08385908087033c0b08243078a03cc27184d3055e064c0c181d502c2033c0468243078a03cc27184d30326099c0218475072e0f541e782ef008a060c01388e5140e05440af80a50bba003c078891b12390546021839708ea281c4728161019e023412183c501e6138c269819304ce060c013815104160294007815682a302e412b80a5001e05420c1c39707aa01ec20183ce808b011416783730306242a021c2670086064c157819101190b6e006828c83230e5c1e784af08ea0f5417784a30322095412c833d14e20e1416d82ef0626017c0768b330482075c1ac4267872e02341e78091007e031c23a83d503260bbc10f80eb144e0644368858504b20b6c189805f01d62362127c4b9098219da0a9c4c10bed01fe25c84c10d49010e1cb83d50326054c1a58243078a033c07984e50a1e0584199804314ce15fc48784b906e9010e1cb808d079e0f540c98153075e0edc12d82ef080a090c1e280cf01e6138c269833d02c211d42cf804300fe22a41334043807e031c12d8027002a054c4ff82ef080a22a4537834f01ee16d448480b9049e010a157c397079e0f5416380cf007e0e0c06382af0bd612ec2f342af82c2057a021c183124a010a063c21f01c502360b080cf007e1ddc1578333078a090c07984e509ae02340638906855f0e5c1ea8161016600fc3bb80cf06ee240c15785e086ef260c152815302c2240a15ac397079d0a7625c84c110c903c61fb8b68818f0e5c1e780c70685033e1cb83cf01e20a944e380d701a6033c1cb829d13060d0c0a980c712f90a760678a7102c2034c483424f849e064625982db06e503c647f8191013a271c07882db095e0e5c1e782ef03260a741b982b504b10dce03d8312856b080c31a429d897218da0c9c2b5138d06460698161120e03c4257819104b223fc01380cf00fa25e20c8c9c701e20b6c1cb83cf05de01ec15a831282bf082c05c40f1938e0ad41bb839702c2034c47f83cf019e11d453888ab140e271c1778243078a0ccc48c80f109ca13a4287819106e60d2c0c9829d122a057c48980fb12210a7603d831304ee0a7448b4193915617bc0c9854d0171064e12189150982064a1bbc39702c2034c47f83cf019e29c412183c5066624641bb850f09ca03c247fc8ff1511264e02e806b062523fe0b080d701a6033c1cb83cf018e23fa4a6c679129712ec33a42b780060ada3c6c1a7042d135607580c482c30e5c0b0807907a90ade008828c82fb004c008817c836717a426085e682fb06cc0f04161872e1e341e7820b02c200e4524821f14e22dca0b0c3970f1a0f545a38a1702fa058409b894c82c30e5c12183c502c203c427184d307aa0f3c15b80d308072ddc167804482c30e5c1ea83cf05de0adc18983970f1a2d1c1ea8a1702fa252c1e783b705de090c1e282cf02c205044c9416182c2135420180f082fb0b7403841619366265c023817d02c226525a3c3970f1a0f541e7814504160bbc15b825701da2d1c19183c2968f03b41778b7705aa2d1a5bbc2ef06252dd616a83128f1b1e341ea4b73841602d25b8c25d16152dbe10588c5843a23125b6c01702912dae1d88a3106f52da6014812084d311a41c3838504d22c2a5b3c46d08c20d5a5b2c9f306812d8e11b825683df086c0f74b618436045c0f74b55865a0d62294c1f504ad07be0f7855486a314a41be434f86a20d3c07f4551880e1542474c07901da23a253dc39114f52d3e235845d03bd2ace0d2838a939703fc0ac49c9809e2d52185c3990615047e216811e91bf10a446f49c7872e0f524dfc08b0b05065e0bd8179032e0562024c049156522de01c88b6937b00dc01e82e692df0d64597835683d707ac39b81e90dd9259e4e4896f02be272a043c45f08c2021a0f6c7670fd6079c38b41eb83d607b43724965969e12e45a9485d88f621723bbc21f0eed258618e8338917703b411e40ab804e02aa23eca8708f905960a6816482c7058c4e3896702c226fa0b1c8bb02ba058c4b248bb92c2057c4de46a9845e08b435441d5917607540a743c185de0f02368c4b30da2038a5afc14d042903d607a815696bb0b2c1ef825d06912d6e0c3815896b3004c00784a1019a28f4035840b8816053a599c05d16652176543885c965f0bdc14f485396b21b7a418cb2f10a620c2581c0c3070d) (ReplayFast.packedGroup 6 0x884112850b074e05f43db43a783fa089410e84c7074e1a0c263808b0ac21464291852509c21de405f8a1b07962c221d3c4c703fa089410e83a714c207943418779017e177c4df83c7164a13d21d3c33301d607ac3ba8225044208743bd86850c9a189405f83a7161214b427c86eb03ca0b6a0fec1eb04420874373822103d620320bec68703fa123c190855712fa18840be86268d0f0c84473855712fa1884397862785622cba310c48f0c0b0c841ab43a7874e1faa285c21d082a13ee0f58aca81df25ec077888089bb239c41a43ff89921a4a1aec32106820dcc065833c85b700cc05c40eb843a07ac3ec40cb84b62cba064c32111ce0dcc047825b0681021638c877e8107032c0428011092e020c064806b01d60d740748987053d085e00082da83d70894110821d03d6085c1ff84c50112260c54b84bf109e022c35343ff87fe07ac27d822b034e085c3ba8225044213745a281e7037a13d428088950f19137626281ea87ff07ac2858217097e13143b342178a1607ac3ba8225044212c41ff86050e4e137410b83ce89bb02244c1890a842f0e8c37281a50cfa1d2c05f8a6103ca160c26e84f50a02091c10b460587fe29840f281eb0eea089411084fb0422181411586210b0613d4280878d09922442310c089130617b2298c3b711b50bb601b8170847712c4176823a8a17142c0f583ff099219da27dc1eb07fe13243cf43ff897e07ae0f584a7043a08841ff87e688232cbc4a343ff935a09ac4c180890642123c530897d03ca0ac412d8357165e10441ff81a109f606f429886ec89f7168427d84b508921f7425d87da83d707ac4cb45df817e26fc509891483d71dd41128221043a0e8c0f587c90c42177c313868709761de2343c31d017e0df429684f90d0e12e4312468794c207944df853189761ba20f5c1eb0a1707f410e87e683d71dd41d18225044208740f585110a150d4605f831d06a1142e112821d0a62262454e850b159914c610e87e28a170c7405f837d0a62142c510873483d71cdc343877d0dda1f343dd8909063a02fc1be852d09f22a040f28a6103d50d461a8878c92171b9433e808b0e89225625f88948e6b12e439a44d5941a1e2211ec06504790ffe19084d507fe242a4d6c321140526a659887cc89bb036426e84db09f2149459481bc932f12c41e749958c8e17a404586028eeb08744ca87e68dd71dd42c186ea932b26542478329075e0d5a4cac21d0fa9261e25584a70812078a4c2c1e514c12606098818502e125f624783588d6729dc0df46b18d621aca4bdc22d099d25e626184c110a917fe2ff83848107020c065408f811e026c00a46918416287226ac4750d210b0e16184d492ef0e3c5b54049843e0122069c39901a525d61ce8b2a85830e3c160495d83ea2d8a23dc49908f50abe19082ae92b70e5c1a3447d8362077a0cbc21d032d11ee23d847c92af06bc5794955804a28624a9c39907a924e6011825d05ae0a32175c2eb16e90e0e1c18a04926f117c5484933927224cc15389368a27027c04883e28553144c1544711843e21a2387c7110e1d252648c8a108a970e6c10f854b14d1251613a83409287022458e4925824e2b3a48ec48d11f91c4625d8710923703a4064491992ee147a48bc42b043a066c56d491581160362489c3ed150623fa488c86f017e1a9244ac871017e1a9a0f6c1ed113210dc44f41ed886610d444a41eb83d607b2487c89d114a10c4451490b89260d62484c7bb01161a1a483c39d0681240e1ee8aee91ff06940df48f1829206260c4812891b3086c10188d5838e23262308244915b0c844738341004e0a34455c25b06b122a6083853909ee2bd41f64891820e14e427b81bb83760fb20fec1fd14c1205e0fa82588fdb1fb43f9826f102d21a60cf82588fd3126438247b98ba21f9a3cbc72f07ce27e400280a487f30f5c24483f88f2b06944c245ff818a032c075837a8bcb1794321808b0bfd18b610083ba8a0f08ac11887ac81c3038c00f80e089b30534316408181022852097c12f159d11660fc8125046a0762212c3b507a60bb41aa4215884a141c10a4075803e01d2029c01f00a502de249812703be0764236846708b211ac1ab83590a6a0bdc076829900de1eac0c0802d016e0522229c3b30fd1034e229845b11e1030606984d901811dce11081ad03991d3e14289c08a4f12c429340b7804a006c05b472f8022001c052471f895e09421d2c3a510c91c764348b1910dd077622f846d03b9174e23985d282d3087c06240d5834a041c10c814d02d203540df46bb86420dd235bca430479088e11188d483ab05340ea4571817a232221ec2d715f9095610f8254881b10543f34409881210342374371800e00d217cc2f9087904be097825686db1d3c1b68b0506e218fa046c08d0ae105860b0879704561d6a359c7570fba08ac3ca46b18d621cbc11887728d6308bc116871c8d570584117822d0e3d1aa635486ab0d6608c435d46a98d521ac411586b68eeb1ee4342808b0dd517b63ba86488bbb17c42ee808b0bd91fa61ca8b028f13009c05647759576181238cc22f0e311cc63a2878504561eea368c7890e9208ac3e0469186422bba32dc0a104460e7c580464b86360d8c19b458b81162522141c4290505037601b803901ba15ec2c5894485070e7414189bc8bdf09fc2ab456d80ca)) (q (ReplayFast.packedGroup 6 0xe9658c83a50e39203e25d87fe8f5701b446844cd899a1c3a1e3c1eb114d081646c8a6d040905b60e783c702da02323b9c271162e2842266c4cd0ee2291a299c53307751dc6101821b0a8f28b446c42478436066c123810f105e151a2a7c771101d0f8e10181ef03521244522422196660f4a0e6c6670c0219920e3ca5107c61eaa028c051061a0f5208fc221023e153c08e843b038e026446e4179807600dc0bc411f823a10b40e6811f08d62c1a08fc11d0a9e07343b9846b023d242619089068f7b20ac1b487f289a31ef426848dd84f206b246bc3970bdd1fd63fa86329183027c04888d687130e2432248a78872274a43ac9ad15951cde279814e84cb0a84132834087bb0f7439b40d781ae21d244ac3b707a50b0e1c982c291030c944ba486b894e128c0ca4835842202d2097c1f3025d18062448600884f189421389c88fa7130c3e9482f803e00644c08148903f066c0ff822104b106560bd8179032a0562394c391059201ac05787288c7309c41378638818f031c501481d86de1922374c4b90dd11e06138826f0f0120461278a5704362ba4406c14502bd200e59683d08feb0dbc32247ef89721ec63d887fb06c61fda3d8c36906de20ba268c4d10f61031e1408275012627cc544407d87361ddc03e80c6840b081405c435386520ebc1a9464b8116192a3f5c21d03362ba2391c433110d0ba60d1872284fb09f417446ab93e61aac052801504ea1382355c343128a023a0b0c6ab02c10f1e1e380e9015e072214bc493052e171a3f1c46d06b10fc622583f08aff13142bf47db834e08523ecc3af05691f5e0458a788f9f017c3e747d1872223ba0bac42d02e91f3e12082548f9b09ec0d580928f970edc15a45c588ea17123e3c08f11cd1f1601187768f87069434a47b784da207a3dac4bf0fb51ece56887068ef313143bc40a796ae029a3d3c32d0ed102f605e82188f4b126441b431787360c5a3d1c14d017e26da3c8caa316c21f9a3c6c19b0b3d1dfe2158a068ef70c84298477583ea1dbe11b81d88ed3125c4b7474b892e0c8438c473787be0eb239ac2750f451cb61c784b280ab000c02a472994f60bd41c840e181c20154063439186460e442ffc5ff00fa0e12393c05d16211c6623a846f094a0d0a376c2670029024e05180928dd70e743758343068209dc04746eb873a0c944f9808f050a0d1a133c26706850abe157828d13591ba632a83630c9102de0fc80b68dcf0c241ea46d78d6e102a33fc3af15c9163633f85828127024c00a419f83e6067c12b42f3871e0f541e783b306110b1626086d685830ec41bd82c10b1a0b1417946b3846e01ba34ac31b01161acc19b40db8416141a021c983135a022402140d9863a2c8c2c1404381b2010c06d43558116266215dc2bb06a91a1e112804f0742038a342c4bd0ff91a0e0cd8b6d1591091e0ff82468a97296459b450794ce152c51a4085810a1ca404285070ed10216042822b0e321cea340c20b04ad19fe05f8b208b8b0c842e2453388da280a08dc9f30685043611082f10a660c9c192811b021a005232bc0cd018d189611286248bf701dc01a45e18bf61782326c19f11b918fe2a485428bf7022c2fd463584e618a210ac14d0429189e216844087f313fc1fc457387b615ca312c42d009e05e2310c7f50fde200a30bc277120d18061ed8b3c8bcf08042efc21b04a51736214839911c9167e10f82588a6714cc0e6458784e20f5c4a4456588da2a22299c46d05e114be18d848907ae09c4275452587ae0fac51b89a489df02241a340d58a6e14fc28084ef09fe0352291c21b04b1147604e8a1f08da2a2423088fd0e09035e25c8aea81a317342cf80d701a2253a285c4ab04b112de25b89dc8a0b01044a044fb89722042270c9f305e11376047834489a30c7c3d9433189721304413432f86620cbc00a44cb8f7e12fc4324411843a0962170c2e1114d0ffe1b48650879721cc42c83a9111d0f1e074876e862b0174035831482eb11d40ba43ad882215921d3c4bb0cf50e262f3808b0c010e0635384bb0d450dd6431833b8976219a171c41f0fcd0b461c783b107110aee47d849306ad091e110810f039d07f61b3863483d707b4487417d85ca2934171415b809e10b4569410187ae161a077c031029103ae1ba846911bd011e11281eb01d60cec023869503d603ac3ba8047067607f4285821d0962056c3c8886b017e03bc3968101106a29ac045817d0a0a142428e84df0a5e0ce446588c104d60b4401f82bb070220720bec0bf12f62202077c4b101de05f404484dc82fb21ac05f858309ea13f428084df099e091c50d40ef90d602fc04589bf09ea13f428084df01dd056e265833a808f0cec265877503d60894110850b067607f40ad80470a22195a023c4a7095612c40be80470a22185a023c3ff008e144431f4047817e0d2c18e808b130a26fc27a84fd0a4a140426f852111820df44bd88cb06720b4402383ad0a66134219dc1fd0a1603ac0f58775044a088410e84b10956129c19d87c30d021f5c3e8817d0f6a0c7404583a708361f3a1d3c3d7083e1e9c138891906710cee3ba821d044a07f428580eb044212c425584a7074e1f2c33f87c702fa1ecc1e387c50676107c3d2433b87ae022c1b5827112320cea1e3c3a70eea0874075841b0f950e9e10e84fb098e129c25584b1043a) (ReplayFast.packedGroup 6 0x1084530816104720504497823b0545027604a8117010a071414a80c70842175c544409581d206440748a61052a106c0538239013a05840d38137012a270a0d3c161047224c404ac1a7099212ec04a41a789960d84558409d813a188a0c8c8c9039505863588161045e161c16f418996ee0f3a04ac7c10fba1eec2c387de810b02140e7809501690456036823e821f0f5c1fd8a3707d903d607a8abd107d03d64268aaf10910216042810f11aa03a2079c58502e50266115823110750216053822d039e031c0d3839903120454053829501d2298446a841f048a041407a813d08c208240448051035610e411c808515621ae42d089510a6e14f4280852101e602644b340f384e228445628aad089e2d7a042c6a902c208bc0428a3b0a6e06442d0849f06c22ab426c80f2834f029c0d3822d88361f9a0d3c0a7034e06ae0d5888f09921f720d5c4bb0f69069e0e780c70312029c11c8477052a10bc21c87e714c2107c12281c905121184104808903562ac42d08251158a275c18d81a710a106ae04281ab045e09c41b085a1158a2ab4368822d09a109463f6827104e6094216fc6d1097603ca117c7310e5608b4117871a852b029c2064189813a062208ac11514bd06ae0d58084846309b41388820845709bc13888188437029c17141ff899212fc40941cf814e188a0e4c4a10e5906ae358816103220f5c1f5810104e21e0439e822b0f5d064629e852115c62ac20c4c565039103a605387e6818f1f54053c07303fe0b6c0ff80a7043628b40e740a783fe148c09e83a5043601cc0ff847714120644236846708c211ac0d5856d018e03a4053802f0462086c0c8807303fe105c0c4423180e611dc50483a508da06ac0ff821b032215b4063846701d2107c0cc829504a608a4179824f0bd208c432c860f0c8e0d4430e429594121184236821b03fe21a40398359052a01bc181889481d321a42cf819b14d2167c1cd8317149603a407680e30b020b7c1e843c7887204f427943bb88621c8a1dbc27310950eae25e8670874b01cc1afc41f0e090c0e23082b30fc505c64e58170860315a41ac42778f6e20e20fec0110f4d01ce10d81ff04b204f40ff85230602066413b807303fe0eec0fe83b716cd0c060ff85de85ff108c4b6427783fe1c14530807283130eec0a481ab0312095a0d0c1a1124509061ea83cf00f701ec5bb42138cce09c4322420380220a3a100c341095a0d220fec1ef048101ce3b8807303fe141c382407383fe01ca049c6330c520c0c317407380e6147410d809310d2080a051c2ff0cbe0c0431d409380e6086c40f8201072e07f40f783bb039e084c23381ab01462394049835f04ee1f34217435f80e608040fe8532833b06743b142318ca619641d586788403086c03981fd077606ac0e780a3103e07bc109809308ce08043e6833f04ee10bc472420183fa2364039851d035a0eec236890706220d04256846b0692152c4998421080e248a0fec1fd0ee208c20fec0730a3a1054408894c835b08040fe40998132153a049c1ad01250bfe17f83050c7908061b3820086770e5c503424383360962118c1170841068649082a7123d01ce12181b5099a2044039416782c628920b2c8e9079d01ce118807303ca0cec1dd81a106be059c20986750ca6191c3378489063605920b3c35f0462059a1afc07303ca148c039814503ca02e219dc231022e0cec0b3c9650a96059c33a433b827a0c3e10d8ae885c3131c3ff4099900e0262128c4bb0fe1091e4788250846301cc10d81e50a8d085617783ce840b12ec414420394b600d405181ce840319841b28652839b131c3a841a7886610c442f411f874a1c7208ec855097a2192049c093039101ce039811d12ca23641018245091a2d4c21c8141023e2b044d0411f925a10cc55e843706c2216a08ec11d0a9607fc08f419d89761d9a08fc11f023a0f1c2098166832f1254187416782ce191a08fc675023b047c5a8811c82ff12ec39d411f823e04720b3c1670636166c0b6c4bb0cd5059e25d865482cb0f6c2188552823f105420d820307c6091c08f81650caa059c30482310c29047e1f186490c0e184c11881a7023d059e32785f30c1218541ed84310fb5059618d859b039a17d433286190c7e136208fc203082a091c32185f107b610c410a411d8c661944322831b0836166c33340999582204a039c35f040a152c2f3821b040209640c08183040a047c0b281670aaa0d84433868d086605b447c80990b9a01cc40d896d023a010436441678402086c12c85e7040a047c0b281810306063c47b89d30b9a10cc2aa86a710ce05b4044811d02cd059641b816506c20cea08fc5e70436080412c82050d46218c42588a502da0c6c1b08485011223dc19b851f0a3212d40bf85010792047c4464183830628041e9416786360cdc28f817f097620a436f88530082059a0b2c83702ca166c269416586360cea08fc21b04020964452818f023a1b6c08f81ef020a05943ce411f8db61d8c0ea879c823b080410d843b0856047408f819d0ba60b841458196879309c41e48a5503420414316420584360804102435f86be1c121e4c3d907910d7e100821b11b2247421c8a6d06be2afc496435f923a10e4263821b04022364536891d10fe204c3f98ac106be274a43fc20112560dac1b2882a8e3b215443f83ab0e39)))) (q (q (q (ReplayFast.packedGroup 6 0x23a4097430786160e644a987b111ea0c1c18684590a4e01ba025c9f500950c9641b86a510ca1f0c3cf42ed804a048214dca5703ca141c3f4423d835e048c3b540b7824e07644fa8531047a02da025c69106b20a6c037402f80760bb2015c04b022200bc140809f0055077e0d7812303bd0c5e39a834c862705cc0c28148852b0a5452b4253947e094a181c19b05c50ba622d8ab685c7087c57440e18b06250c267405581c2015406642c1810a12e40f48a57010a12e416084c10fd619da160caa5058212e426087650ade1b72160c499148d078613881e081ab03544a841e9954a07a45a642bd834a0ba2113c047044d014e029819483fb09cc19c41d7806201ba058ca5700f71fa412780ab00f6079416d82c5058201ec0f2824f05c6075c05887eb01560a2425c84c10662289435287ed020e01044af40b18fd60ddc03880b083af0b040f78aa4814f18e4053407d8e6623ec33f407b8582093c0f780ab03e601ec17181d680f70b0412781f305b60b0412787eb03de07f403d807c83fb126415e8aa283af12e40eb402d83e602d405c81fd005a02b2180c20b05b50b06160824f05e7082c171c9c7056a0bbc05c82c980660a2a160c085058202ac16482c1045607a412787eb09821d0c39f867b0d5a09cc169c08b020e2b6432042c989821eca160c0ab058a093c11587eb057b130425c884d104e1a9436e827306a90a563f5824e851701e418942878686099c1a082b7014909a60fc82da83030c9430b41338942282c0a780ed030222ec126846708b628e2035c6b700d608e40938261026204ca131c025105d0976096898084ab12b40ca41db86de076a08bca6707360b0408b41d78d361c2441e81db0cd60dbc0eb880484a309cc1f9424186de20da11dc4c10711085610a83d480a7007c029421b86421372104c39706b9081e18f8ab2815702ac52b420188d223040c940ab883a02aa0ebc1f505b5074e3e888ef13fa097439441bd86420cf41b98b2f07ba09ec10040ab81561fa20a9c23704a502ae055807b02a502ae0558207037a054c0fa859282a7054c12080ab037a02140eb81d306ce07cc2098a650355074e04280ab03ae09040de82090826074a0ebc241015606f44ae823b04360dcc0eb82630fa108ee0fa84130475090624c8705037a02ac103807d902e12c41ea83cf05de1a44189405580aa01f2070c39b043e03820b3c4b90932090203dc2b500f6271a055c24f0156059c2c9424189822a8c41b81db0d49037626080dc8157104c055815382a606f2055c24f037a059c05584990e0a08ee4ae8397056a271c1ae82ef044207245b889fc84430ad44e387d10f35075e1908497077d06ae19081ab11cd074e4c1832103571cbc3b440ab81561fa20b3c1f30379055e0f98148815706f4055815383e6167a03ec39b00fa195a055c1bd015612bc51940ab815606f41a4846b08ba0f840a9821d02e606145ad840482a702ac0a9815702ce2a3c110805682cf0d241f0816682af02ac1ee834882a706f40f980ab069211ac22e83e102ae0f7c234838f04d206ac02c81df026e02c40b18152815706f40428473141a08ec10f839b0b3e095440b8b1303a6075c0558a3d0f8a159a11dc1bd047615e4145816782ae059a058c1f3016108fe0cd823b83e61042118c1e50a0d06f624c8705037a295c51a8b3505de0e6c20e824113261f3c189422d833613ca0edc08b088e2b0c24e407780ee05ea0e4c3cf04ae03b41e141bd94ae021424c81db08562b2448b8413033601c44f881490416107411680a9037a0db42608389120906f61168a5703b610ac56480710336104c48b89f1083a052410581e5043a021423981c909820e243fa8481093a157c27b851b04622a040de88470e8508c637a85610dfd08b652b81db0fd2066c209842b043a11cc19d81c916ba10e439b41db883a076a115c0851549076e11581db09321e941b7854a8457076c04284c10972213441386a50eca1c54409826d034607a43eb41db89321c14260822b083a295c1168331072e076c24c84b90a962894523849b0d4a21bc1b48041057a219433b89ad04162bf44b5422d864623bc4bb89fd15fe0e42115c4990e0a0cc404284c1090208b452b841d082608aa116c4b9093a1d940f48714845712042af856309da08ac352869d15ce1a7a115c22b0fb2126425c8a2515461d94020822d03d215e45a1824f041625a2115c481093212e45128a4706622a8c43786a50eca01040f482bd093a157c28b822b05a508b627b839709de0a1a115c2fd138d086e26184c112f20da43fe420989820ffc319405381e6014c02f8158840f12e440e863683c30dbc19a410383c2073a02ec05d08dd0036005800d07cd017608189f280b3016402b800300b9076e54783d4839f03dc2d341cb89821e620adc3a102b503a60118194810b02142cb80e8838b122408741a7965a254a095c12b034e00d20d5c5ff05922c2c03580af070d026604c862081e30edc41240cf86560c02051c0f1019e250203ac07507a9017602e80c4810302041ab40938146024a0d3c53503b503be077806e832312ec3de836306de1fe20b0c4c10ef10216042820701d104a61398ac715ad045e229806e818f01b409440a78c5618d431840858436029c042809d967e12ec04ac4c90f5902160538085052a025408b809d018e) (ReplayFast.packedGroup 6 0x1e453080ae80f3105406b84c701ae0d2c08b8b5103ca027406b880f119e091422f83971406271c15a82ef0172051403c81c905d61f4208bc0d7022e035c04e81190346122c18d84bb00e6202c31b841b0fd6201419a84f0823300840bf411789761fda085c0ed14a5035e40980d709f503ee0a680e98a82160a06bc8130d0a106c400881303fe1ea403985970dde1ce40d184870c6626ac47e891d015e117c40487eb0d7a041c2788a3b063614fc3f984ff15322a22057c7fb09761fe2051c4bd0c1500a601480e8807b00dc01e82e4811b041c046406788e6019a046c0850dc5020e18d812880f7200425d880480df000c1014067885227da032c64506c21942030c2a3054201841b8403983e60194033808d0072019c041806f028a07cc20f80210b3e01ec0f98021132a262a037c1f300ca141c01c806703e6107c010806f04762402037c021082e01ba041c06700ca00e40f98083011b141c0544083824e07cc20f80210a0e01bc03dc23b0dd22632037c9950cde191c30e86690c06194c18d81a507f2160a033c1f300ca00e403381d9046a01ba033c06500720494033806f846e020a033c131033e07cc2838067118a2bec09182ed024e04941cb841f16c61c7c184806f015e03ec13e81dd12ee01ec0854067872e2a244ad845f064e0a040ef86aa80cb0d7c01c406383e6231201cc065028a019403181f3007208d412c84b102ca0f52032c06303e6019424a8039024e08dc11a81f700ce19345a7808d03060f4c476840e811b0bec3c5407f80fe0e02033c1f3048612540ef8127004209642cf814902422a54001802502d202340d9406583ee1082031c1f7124a108201cc1f7035a00840f9899e805b0e242f684350bc90086042813b022e00e4209802d007210540108a7f0b9500e60f280d70072028c1348208807300b406b8a6703ee018c01e82210b5e002400080ad00ce01942218037007216442ed85b103da162c2be40d7962a07dc06b4117805a045c20d8574822f00b401085b50b9100b6042802c821707ac21c8a290702037452387a30ab5037e114814e80fb11cc06f40598e5e16da02ac3730526023a025c49708f900b6025802d0fd61ee2025c055083a012a02ac04b0836079401687e70856044c48b81850d05012e010816d0ccd00b60168a5700b100b61b1832b03ca01542838269047a012c03e802c80ab0d9c20e83670656079402c812f0b3e1c440a9819902d602ac02a811902160cbc08b416b843e11cc0b580de825f0cac1b1805903ca0d9c09781910fde02ac082812f09321e4425c84c106490646195836300b2079409781b703220c1a0dbc32b06c60d9c0f2841300b204bc23d84990f2212e42608837064a291c352889b10ca0c6c32581b70ae50d9e01082c500b10d8e127805881930f340374083872e1b9a02cc059027501f61cb80c880b30cac0f2836306ce10742838a610826082405189950152020c1c0807d06da250402c81eb0872156c1b5897e86db28a40208205840a2092041c5070826082405180a914c226542398399085201f40f5843911a612cc041897f0ab60e041b5c0bf01b90d9e1b181e514c20d9a1b1c32b03ca0d8c1b5812f082617440f5836d03d61c5c433889d109e1e844518a87063606941ed855286db217425d86db10c61c4c44c889f10961e741ed814d06360694539838c86d70d8c2e883678042135a097c397025d0d8e1b1841b0cf2106c4a54363804207dc0b6888c85a3092416840d78042035a100c3f504010cee25d868a81bf0e8406f42db8d360b6c3844317886a222a16dc08b10790b461bb80ba820302fc26740dd8f4212ec3ce40218202008406e894c8487087412142a9957228ea137c3ab0cb9075e3978880832712bc12c409f862e027c140819282a7087c0a9410f820e043a0e2c6550c6e19242c38670832f09c40f8413b8fce04062488aaa81a312242ca8a3715cd031613782a9020102660d881968043008401e8037001200040058039010a03741f48099018a174453387eb0b2216942be8045024203440d28089015a0e4448981bf056a16fc22584f5074602fc58740c58132031424888fc818b037401085d5004203742bb4099804203742e885a880430cac09d80dd03ca1ee40108099014702141348507005902660f280dd02760cac3dc80210fd6174416d80dd010a0264551854b06ce041c19d8773167102664278843109610d40e240218042012e0938775092a116402540218ba220dc0108399025d008624a812708fa1dd41f484170ba21fac04280990a0e031401080a303ae20c4551854b148e0d8c2748ac483af0e3c1d88a3105a1028e3ba864d0a52052411a81d680430fa404c8289020a2a2c01080a30a961dcc34640d5820e03520e2c8430dee1b140e2882c86cf1afc36485870da90d8e18d83610b350d56083869486870f5c489433b902a1dcc433432b86561f520e2c10703890cd636081070de107c61b58483075207c209dc1e502760e5c09787b8827704ec195c1f70e090a6e07f80f28277174456540dd86560a5409d829b093600040428a6700120cd405680dc866b02145338a7509820fa4000800b024200e42c4858f0b7a15ec2d18107017e26c2195c5c302750a6e2d5813b849e079452b829b0fd204bc258839904b202c409d80b8825f0f3c1ea84590172)) (q (ReplayFast.packedGroup 6 0x1ec28380a9018501ee037841f01ae106c03981b5005a091422f841514c207dc03d80c1015e030e109898e8183107c06b8727149e0d6c4998137138902be054839501860e1a03dc0d7023e0ee410989e280e701cc03781b5005a1054530841f08362d0c03d888f0cce03040568991015e02ee25e8872815f141c08b8788815b298442c836506c221cc08b883880e701bc045802d048a11e40fb807304861ab4454854307ae0ff2039c1a301160f5c135802d00e62ae41f7407380de068c04583d704d600b4530810704861b1c36e85f703161b0c08b84bd0d9501be25d841f00de02b43318a61082a01cc5a1806f015a07fc122845f060a19541b289e506220c5416a83c105b20dec20189e8815b02ec0a2806f015e068c045802d048a116c26380c503261104366841b015903160a28a648177131c057807300de2984122802d0116068c170845b082a07dc0a4841b10ee02ec1548107067e0414366821d0336189c1e282468183083c15b40ad90ee041c154406f80de298420a80731686269a037c50700e606d420d80c1022e02e4037801d015a20d2060c24508be06d420d850714c22d4c1cb828701a617ac10185f90cd6035433940af8836022c0fb875707ae01cc13583eb0a6e114453087490c021d82039c08b048a117c53081f700e612ec3a4841b0eae02bc20f873a815f02bc3a88a030b0e1d12057c0c50e82161c483874480e7131c20f81b50252057c25d80c700e6022c016824508be105453080930292141c05780a900c22d4c4c840af828a141c20a8a6103ee029c3f580af149e028c0c98a6504920bbc0e482c906f20b3c16182e7070626e44dd80c112e5057e122808b0252031c03981a308be298421a843101260524283841514c2106c12180f510c2222c35086d906c20d520a4c857038a106c43b4093828a024a063c073082a29840fb890d02a2031c0d04129824207dc20a8a611336249c063c2a10546004c0634121826e266a051c2570f560982049ca650681022e045841501260482045c08b0146045e1cb824508be280c2838a61138e057c20f841b042a045c0a287d10391028e20a80a28117105409488410252105404587eb0cd9022e094841514c2216c369831b082a07dc3ac808b048a11e4449841b161a2212094c41b011600b41228479082a29840fb84bb10be1d6c42288870636068c09483d9112d04a609484eb104609c4185880a824321ec25d8878811702140454093897a024a045c4150115029e1e7859314c9022e053870c805b00b404480b4805b022c016824508c2022447184150bca141c13740a789761c2a051c671097619b2045c089048a117c01684151512022c43d8093898e226a045c089048a117c0168415151212ec25e8878805b022c044802d048a1184471845f153e2a24380402d81160224122845f005a024c29d8832812702245308415048a117c045841f005a02d4188883311de0d141dc8b430126100c4f3402d8836107c12284610112238c22f8507151200b405183890242167405385250bd900b6044824508be2a24283841b08c2238c23c841501a602d4016859d021e1772051c41f017600c40a28a65031202ba045c0a30292022c0b58a610d1e074c32a416b8666052404580a3048a118404488e3082a298420f841b02d6074c0b6416b86661a242c382da8293028c12284610112238c53086fd083e106c37885870e11028e051824508c2022447180b50ad5028e0b5831b0292141c19980a3048a118404488e308f210540d1808b083602d42f1802d07ae154a0b5c1490a0e05ac0458a61067505ae12284610112238c530816a82930914230808911c61c040a48a61011612ec34581d30ca1052625d81490116060c20f841b03a6035c34981970d31060e199841f03fe106c32f821303e1052612284610112238c38040a3839a07dc05181490306022c1d3418383be07340fb81828147141c0e981cd03ee028a0efc24508be02240fb8a89039a12f43a6414983ee0914230808911c605240e6c24508c2022447181f70dca117c3b281df0cfa022c3a28a890399077e0fb861103a7087c2a680b88067093c52b820b053a0da412780b90066296206dc0db056a271c3cd81df15aa074a11cc30d138d08b62c181b68443254438740a18cb60282107c00f00121bac0374071806e1bac03842038c3e12ec30d41ff83ba18da075c0eb0155029e2ce82a5014d02be10780ae83db07e411e412b803604aa0efc0db0441014600f805083bb12ec06b41db83b620ca0e2c5871065027e190809e836f1e4c25d878e8187087c0618252811b023435741b391be02aa0d6c3df0691067e2398902811b02343aa419183021bb20c5c48506362c7a0c1c4bb0e8505fe01082c10bf905b60e2866a82d712ec37d416988e61dfa0b2c021058103961d08225009e0394312415389921d920a4c4bb0dc104ee1bc82cc82630e5c144412f810a0292092c18b0ebd0396072814b0ae104862f0862a821b10ac232845b08c6119c25084a70826044c21c80ef00d6053c21e817b04ba2382035c46708b608b4279823900d61c82050c39f01420432021c4df0085046644c84bb1139045e16a82c705d60f1414482b70b6623ba077c4730692128c237409d882610e203cc64d01dd01ce2a5809d00f2035c0398b40815f29941ea407983ca) (ReplayFast.packedGroup 6 0x295c24c8705049e07d402580b90b5e109409b845902821dbc03c404b898200845a480330939012616082c4807712ec01cc86f007213044384039805a26a201bc085000200e2014c04f0eed008e04480e4803f08d4359400d845a1c02005c25b15e1001e4d68704800b0e5c3824001800200a40028007001615140068275003e1284165814f082e0f1a00fc00b000200a40028007001a125c1908475082e040a006c55711d62c6c2528599052e007a005c23f000a04fc01b800500520c841cf8aed08ea125c0008007004603dc00581030b3200341a640378016001c00280290002125c1908475047e00dc0e78103010a016201bc497027e008e010812b117d002e00281110016011c0ba8321000211d40058a51092e00140038029008e0a3401182f1006e255445b812e8047001c1cf8023025e00de039807a80470c84000847500162944014828d11d5002e0108005028204fc45f4007805200041908373067a0bdc003800b0532008c25084a50266102c546834114820abc16e895280470dcc190847508122c9a005c33d06e60bdc23a835d053e12942e04007867a0dcc17b8a17000a00a40008497064211d42a287e50526073c23184a1094a04cc2058719151a01d452040058052000424b832108ea001401180370fca001c00581ed00a9008e0118005142e000424b8047064211d44758341013612b4252817901e6033c07f808e806f008c002837300520f1415b821704b6023c00a801d0165008e1908545085a242429d82850075002e0058037001a21ac2374005800a01ea00fc0850f2d001e2a280290002125c023832108ea239c04188eb0e96183425684a5050201bc0bc85c5000d001600285450052000424b8047064211d400f80230b32012447380830c1a12b4003404980460014000801f0052166400681ef0f2e027c07e8b1b0572066c0ab402383de00142a28001092e011c19084a308c6128425281790e320d041338afd004a053c0248237046a03241df401f882e001600280290042011c190801f09461294178802302f605140a188be8047008c49c814f0d6e01a403540238946066c0b9817b030a005c459401f803e00140148001092e0c8423a8a51009612b421682f1051a008c03d819b00c608d40b8404b808e00140fd804b02e6066c4c18aca8097007c000859908020c8423a8957092e2d6c0f14005803e00a4002842d06420004251847514a20abc0fd8704803f00a40fd8420800b011c002804b003e0dcc02680010b3200a41f3832108ea03e2026c001003e166402583e50759012e000801f092e11d4067401f80760c8400f403b808e05e40148001092e0c841ac88db04b60bdc597828d00761284099840b02e6061c54680ed034d00ee19084750b32071c289804a803f12941a04005800a007c0ca4029883a044c00080290642067c0de4029894a17bc190834104f6104c1908a23069d009602580a4800f0f9c0e78005053500060fd800111d6009401d8029000d00ee00081af008e0c8450b80b9068201c40a0825480530094131819b0fcd00960f9800110e9001e00081b103520c842dd4001800206bc0d88007006e0202003c001036206a419080070a62260c3ec85ad014a1fac13481f9016e0822003c001036206bc24b8321000e22ac00a4007804a06a40d781b1000e0004023803b042e09a42ac80a511ce12b40bb813d032900960d780470856044c0ca4007864215141ce842d00b60642000c1af0002011c190842d009a1d3c01281948003001c00080470642099c256839f0052086c47581c300a501de00b80770069020e13a88ea8103005424b8321115501ee0fd87e6809701bc025407383e60262025c04b010a02a419f81b1010a02a423a81ab092e2d541968011013207cc0048003001e020417b812703c603b436b80f880df125c1588b54809707e40258003001e002424b8b5501020bdc2a84051868e007408d402d841a00b2018c0510061019619088eb06b2032c1ab40518e5e02a459786048063171c054402d810a00c4380808b0062019420c80510e120f5c53086fd0ad600b408b830b0df2020c379405189760142032c051097600c42b5841b00621bc438080310e12298437e808b022e161c54f4051810a0144018856a80a3021420f803108361c1c387871500a2022c06b80d10e02045c37a40518062298404286fa80632984037806500f6107c20d803101ae2164415827100a2141c3f5868b05a61b1a028ca6100de0474018c07b00ca01bc045824508f2105420f841b01ae00c405683610fd61b0c07a810e8063107c03d8065082a29840188051149e029c419405180f600c4032841503ee02e40a280a301ea27aa018c08b00de107c06b841b0126068c03d8065005a14bc0398277015e264455085070172029c3f5839900a205140a0803104ae1b3c10a810b02c502be037841b111e107c032841514c2293c05380ba80e70194039806f082a29844ef8a4f014e0f2c4f1409380f601bc0458a6103ee1d943a38743083e106c06b875301a21d7203dc07300de091422f8a6100f6107c06b407b940627f41dc811f120e0a940498311127e24d4153893c80cb01cc03781b5048a117c20a8a61083e0194501834513fa16e4049811f07721cbc150893a80cb01bc20f80d714c20194037841f01ae106c03981b5005a))) (q (q (ReplayFast.packedGroup 6 0xc0ce405f8006019a02ec00312990166001808c80a3000c08c404f80060812026c00301b9012e0018b3a8093000c5544047800603c2022c00303d500f60018044806f000c2c8403580061762019c00310c500be00188248057000c351402380061b6a00ec0030dbd006e00188a48033000c3ce401780061c9200ac0030ec5004e0018374802310a413c81ac801f01ac037400d864600e2004c28b0171000e14a84b90982000c007800d020a08ac00487650dba0af43cf8ae109ea140452b88a116be0494114818f0d0219da007c22b0012012c2af84f709821e7c2c180890cee07e405a400d883a0162001c00305890026010804e8007059404282c10096157c29c8003001202c4082801080130b04025855f0a7200340538225073e006400483f304d6028411088f301122c0400b816f01cd0026053800d05820fa4082800f0b56041400a87e10582012c2af85490a7200340098323007211b4234846508be002405383d9169629f4034814b005627cc091805c802b029c18180148033029c009846507ee003200bc01308da003411182c10096157c29c895107e6088413588f3098a022457c895b0fa60056160800d014e0fa401b4013801a000c05383e9002602c4160800f0096157c29c800d0fc21fa454984488027041404282c10096157c29c801189ee028a007c19b005e0c0c01b400d85821e94025855f0a72000c053849914ae002412881050162012438240098662000e00183930942029c2168047001a002435a400d8012000c1c984a1045606d4160804b0abe152429c80a7085a0f64224895104d6041421384c5011e08741138072801312e400180a70012128426284c3036e024c3be40098582012c2af84f70456160c044808300d2146c50880030726029c21684a1011e08744778ab0800708ac160804b0abe14ac28184f70aba074416780a7007200240118003014a0c7c1ec84b9098a1a8405f84cf06fe08cc15f85150a19000e11582c10096157c27b80090a06029c01180390006000422682c10456012c2af8503017e133c11484b90582029c00086550582029c0008b6f0afd000e160804b0abe13dc11580090b060224001851b010601a401c81e10972138c324400984560b04025855f001e02244798105014e00240008003085a1314006876d03e602b2006c1cb001e022416080090456012c2af8539089209ac1ec88f3001a241a007c2c10096157c29c8011001e00244e081cb07b20b040538001001a13043c3400d88ca0c6411581b50582012c2af84f70aba029c23f838b0372130c006809302c1003e160804b0abe14e44a881ca8007020c11582c10096157c27b80a7085a000c044801911e6160c0828009001e089404b8076801f0b04053804b0abe13dc11580030112160c00488f3020a020c0da8539001e004613584490395003e1ce8019001e07e41a08137126d003e0eb801a80130b04025855f0a36020c034803903c20132001c083014e10b41f48013001e000c0088009051e005400b85fb006a2b4c02f815902ed005600482c10106004c00880a707d2000c147815b0029006e2168077002e12c4569401583f204dc23e81d91236021a004c0130012003c1ce80508027020c03482c10096158c27380a707d2006c135801d002a004c147800100660aaa00ac2c10096157c29c84490a36020c034803903c2029c56f804b0ac6139c2168001073a22040198015055a0bf401e401b8582012c2af851b010601a401c81e1045613dc29c80a7085a0204082801b021225443af80af0f05020604082c10106005c0fc8120810308ac0da808300d202cc1d08399073a0202059c0a7010610b456482c10096157c28d80690072078424c8ad3110221f2057c39d137a1382056c19b043a0c4a055c3530071029e0538a2481530dec01c40a785820084025855f112208aa052c47f040d028e0dd822080a709b4034404980920e6c0294049847e01243c6820d0606253204fc36100d1026e0f285070fcd01ee1b0807a812710b41cc8092808f011c0474099820e070204ac95302620f52039c0730f7d008e3af8583020a008a039c4bb0f810176039805c812701cc503408f80e612ca041c41f0105022e01687d481070c2c3824059809202ac041805903660a0c100405994ae0124041804f010a01a410f80ab074210a424c84b909822a8c382883700fa0ba422a845709020dbc3cf846701de127402c855e81070124075804f010a01a424c824102cd020624c870303b61a5a027c085097207a2014c073043a10b401485cf009e1a1c5ac8a2f0272065201dc27100d100e659887c9007600e203dc30b00d101d613983f103f900e6016886d097200e2039c073028e01d203cc2a700d101ce039850b156901d64588075118e01cc45c8079095612a409a812d117a22bc01089f1116a05cc0ae807b0872233203dc47308e2111436d81650d9d01e620388c280eb01d415988c280eb11cc23884211186101c4584073828a01cc0a180b880e701cc0a18145117901ce23b847308e201c60bf894c80d701ac21b8431111d01be44183bb110901ae18b888880d3035c0ee8095005a152a033c88d0d462cec34a4063911a2a6c3ce8b3b0685016e40682e280b313dc2c180890742140c10f80670eee0b5c06f80e080ab0e64029c10d02d1013625c87848097) (ReplayFast.packedGroup 5 0x2a6c0d2801300e20014180809f00bd004e18d80890b0613f4290830b00760ce2006c00315360224014821f0136008c0258019148e0534092895901d1002e001808515361f9c04488370032002c51a809b00ee0364185803a80171f9c1cc8013001602ac03b800c80171f9c41b83990032021418e89a3005602fc54d808906fa1634296802109f200140054009810a1f9c00280090e0a1f9c049800700462a6c01788370a0e0b44015801d0082107402984d508260274022897080131f9c0448837005e000c0238025010a2a6c025800915b20a42012c0050fcd003603582bb0151002613981bf15b213f42908074800f082c04940058fd6024a000c009000e001401887e700020c441cb8013092622b2000c001000e0172000c39d000e1f9c0008705079e1f2c11c87eb0ada023c00686808013271c01240058d76001c3f3800700ba082c003803100ba001438283d5084a0022002c007000900c6003802511ae105c00987e68017002c0014025800e1c12005c04b15362b7400a40078016107c20a80068017106c247841f0b8e00c4012800a8063144420f8085091e2c6c20a8030804b0c8424783570302123c2e3841f082a2cba003c48f00c90006000841b00020cf41b982f7000e09fc20983bc800302140fd800503f6239c012809100021f9c10f8705135a1dec15a8b3500ee097c04380e2804b239c01b80250aad00de00080210aae0dcc135825b006e07b43e340378006298c01e8795006d007e10c8a46803b00bc01580490a0a008a00bc3cf042a0232009c0930fd60214028808900c602140288aa30112000c04987eb07ae004c02c8a2a8027024c3f5800307ae0224010801701261fac04481a309760aa4083801c801b0634076800d05de0bd4042805b00262ba412680a104a5004e03684af0962092c0aa817d0f56291c02b804f0042258c17f896a801b03b400f8a4b05c603b4525830f04520e8c00680771546019c03f804d017e04041a88509008620da006c0ed011a00d40338083145602240068013106d028601080a11545020e1808092801b0034037809309ca0bcc4e382b514e20c3450182eb010502660448013802612ec04f831b00320cdc28c850103aa291a02cc107150a026200bc00300b2244c00b40a1845202245238a2b01f60132027c07f14560104027408f833219341da808e812f01dc1e74093805a0172044c089005a139402e408f8732200a046c3790785021e1bc80cc80730e1c01c4083870a00e2040c3b3007101de1d7803880df0e3c01c406b865200e2013c4a100710096013802480d301a416f822f136a1ac2001c00309ad018e001806280cf)) (q (ReplayFast.packedGroup 4 0x3c0f38aa6802b0004007802102a612fc000c003082a000c530800100260054007802113ca003452e8a4f054627bc4f68115096d0006001800d0026005420d87dd002e27945a1800113c200ec558401794c2000a00ac013000629840068073013e2ac400483d5000d003e001841f0006105400189cf0002005c17c89d1002a2d0c4e6841b001d005600185110029005e001801500da1444151400f801e00ec07a4015939e000c005892914c20182000c00900022d0c1324013883e000a008c41b000500360168002801710540014009800600b41cb87d4800f022c001400581da0232001c7e700060014382809300020ad404080da800b000c38283970002001c0498005087d000e00184bb00690016287801680071c1400488370fce02241cc80851536000c02a842900460064002821f00fa115422b8a4705d2119c013814d04620364074826b045204e407740058fce10a400c80550046021454d8399011220dc015800500420c2c00680bf0016136c27a8519119623fc4b0803f020a09ac1738011042a04ea006c7e7002a008c41b801b012e0262002c01900aa008c1cc80890b0613d428080050066002c0358077148e02f401c400b8a0202fc00f40058112160c27e8521063601ec19b4003801202143f388370016006400680330006) (ReplayFast.packedGroup 2 0x15001e004c00580030002005c0a880188007005c009800305fa0044005801b000e0f4c1ea8a4f001201bc00687ab0009006e00882fd012a001a00cc99d026e2432006c00d13b6276403c89d4801b00340344015801a188a001c5970005003e1088002800300340008015010a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16257 : (runProg 6 (evenMask 217) (s16257,get4 s16257 0) p16257).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h3 h8 h12 h15 h64 h75 h80 h84 h93 h108 h116 h117 h120 h127
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u9 := (R u3 (R u1 Z9 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u7 (R u3 Z307 3) 7)
  have u23 := (R u7 (R u3 Z312 3) 7)
  have u39 := (R u7 (R u3 Z313 3) 7)
  have u20 := (R u84 Z970 84)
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
  have u4 := (R u7 (R u3 (R u1 Z89 1) 3) 7)
  have u11 := (R u7 (R u3 (R u1 Z99 1) 3) 7)
  have u19 := (R u7 (R u3 (R u1 Z100 1) 3) 7)
  have u35 := (R u7 (R u3 (R u1 Z101 1) 3) 7)
  have good : Claims4 f s16257 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5695 u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1432,(R u116 Z2643 116),(R (R Z4796 u12 12) u120 120)⟩,⟨⟨(R u65 Z422 65),(R Z5852 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1753,(R u57 Z3022 57),Z4984⟩,⟨⟨(R u65 Z856 65),(R Z6738 u4 4),(R u65 Z856 65),(R u65 Z856 65)⟩,Z2042,Z3589,(R Z5400 u120 120)⟩,⟨⟨(R u71 Z1163 71),(R Z7068 u80 80),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2334,Z4196,(R Z5532 u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5741,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u126 Z1544 126),(R (R u116 Z2713 116) u120 120),(R Z4828 u12 12)⟩,⟨⟨Z485,(R (R (R Z5870 u117 117) u120 120) u127 127),Z485,Z485⟩,(R Z1815 u67 67),(R u126 (R u121 Z3156 121) 126),(R (R Z5053 u117 117) u127 127)⟩,⟨⟨Z915,(R (R Z6813 u4 4) u19 19),Z915,Z915⟩,(R u121 Z2112 121),Z3713,(R (R Z5427 u93 93) u117 117)⟩,⟨⟨Z1235,(R (R Z7256 u11 11) u75 75),Z1235,Z1235⟩,(R u126 Z2394 126),(R (R (R u3 Z4405 3) u93 93) u117 117),(R (R Z5586 u93 93) u127 127)⟩⟩,⟨⟨⟨Z267,(R Z5780 u120 120),Z267,Z267⟩,(R (R Z1605 u93 93) u127 127),(R (R Z2876 u120 120) u127 127),(R Z4862 u12 12)⟩,⟨⟨(R (R (R Z621 u5 5) u9 9) u15 15),(R Z5996 u4 4),(R (R (R Z621 u5 5) u9 9) u15 15),(R (R (R Z621 u5 5) u9 9) u15 15)⟩,Z1899,(R u64 (R u62 Z3275 62) 64),(R Z5257 u127 127)⟩,⟨⟨(R u116 (R u84 Z1012 84) 116),(R (R Z6884 u11 11) u75 75),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,(R Z2183 u108 108),Z3784,(R Z5463 u127 127)⟩,⟨⟨(R (R Z1314 u30 30) u58 58),(R Z7569 u19 19),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,(R Z2452 u127 127),(R Z4648 u127 127),(R Z5624 u127 127)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z5813 u117 117) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u65 Z1695 65),(R u121 Z2957 121),(R Z4887 u12 12)⟩,⟨⟨(R Z701 u80 80),(R (R Z6196 u11 11) u75 75),(R Z701 u80 80),(R Z701 u80 80)⟩,Z1968,Z3458,(R Z5324 u120 120)⟩,⟨⟨Z1082,(R Z6955 u108 108),Z1082,Z1082⟩,Z2244,Z3861,(R (R Z5505 u117 117) u127 127)⟩,⟨⟨(R Z1392 u75 75),(R Z7808 u108 108),(R Z1392 u75 75),(R Z1392 u75 75)⟩,(R u121 Z2542 121),(R Z4739 u12 12),(R (R Z5647 u117 117) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5699 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1436,Z2655,(R Z4804 u12 12)⟩,⟨⟨Z440,(R (R Z5857 u117 117) u120 120),Z440,Z440⟩,Z1759,(R u57 Z3032 57),(R Z5001 u127 127)⟩,⟨⟨(R u84 Z891 84),(R (R (R Z6750 u4 4) u11 11) u75 75),(R u84 Z891 84),(R u84 Z891 84)⟩,Z2061,Z3595,(R Z5407 u127 127)⟩,⟨⟨(R u71 Z1172 71),(R Z7081 u80 80),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2345,(R Z4244 u120 120),(R (R Z5558 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5752 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1553,(R u126 Z2815 126),(R Z4838 u12 12)⟩,⟨⟨Z489,(R (R (R Z5964 u4 4) u11 11) u75 75),Z489,Z489⟩,(R (R Z1839 u35 35) u52 52),(R u126 Z3204 126),(R Z5208 u93 93)⟩,⟨⟨(R Z969 u67 67),(R Z6843 u4 4),(R Z969 u67 67),(R Z969 u67 67)⟩,(R u121 Z2121 121),Z3733,Z5431⟩,⟨⟨(R u121 Z1265 121),(R Z7293 u80 80),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2407,Z4464,(R Z5595 u120 120)⟩⟩,⟨⟨⟨Z287,(R (R Z5785 u117 117) u127 127),Z287,Z287⟩,Z1623,(R u57 Z2941 57),(R (R Z4867 u12 12) u127 127)⟩,⟨⟨(R Z649 u93 93),(R Z6012 u4 4),(R Z649 u93 93),(R Z649 u93 93)⟩,(R Z1920 u117 117),(R u64 (R u62 Z3279 62) 64),Z5283⟩,⟨⟨(R u84 Z1017 84),Z6900,(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R Z2188 u108 108),Z3803,(R Z5480 u127 127)⟩,⟨⟨Z1337,Z7659,Z1337,Z1337⟩,Z2463,(R Z4684 u120 120),(R Z5629 u120 120)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z5820 u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u65 Z1704 65),(R u121 Z2961 121),(R Z4892 u12 12)⟩,⟨⟨(R u71 Z745 71),(R (R Z6232 u11 11) u75 75),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1976,Z3473,(R Z5349 u120 120)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R Z6994 u35 35),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,Z2250,Z3875,(R Z5509 u93 93)⟩,⟨⟨Z1398,(R (R Z7827 u35 35) u108 108),Z1398,Z1398⟩,Z2560,(R Z4749 u12 12),(R (R Z5651 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5705 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u84 Z1440 84),(R u116 Z2694 116),(R (R Z4812 u12 12) u127 127)⟩,⟨⟨Z473,(R Z5862 u127 127),Z473,Z473⟩,Z1764,(R u121 Z3048 121),(R Z5035 u127 127)⟩,⟨⟨(R u84 Z902 84),(R (R Z6766 u4 4) u19 19),(R u84 Z902 84),(R u84 Z902 84)⟩,(R Z2077 u120 120),Z3656,(R (R Z5414 u117 117) u127 127)⟩,⟨⟨(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R Z7154 u35 35) u108 108),(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,(R u126 Z2380 126),Z4308,(R Z5570 u93 93)⟩⟩,⟨⟨⟨(R u84 Z184 84),Z5766,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1566,Z2826,(R Z4843 u12 12)⟩,⟨⟨(R (R Z593 u75 75) u80 80),(R (R Z5978 u4 4) u19 19),(R (R Z593 u75 75) u80 80),(R (R Z593 u75 75) u80 80)⟩,(R u116 Z1847 116),(R u126 Z3209 126),(R Z5221 u127 127)⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),(R (R Z6852 u4 4) u108 108),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,(R u121 Z2128 121),Z3741,Z5438⟩,⟨⟨(R u121 Z1277 121),(R Z7316 u108 108),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2429,Z4584,Z5608⟩⟩,⟨⟨⟨Z294,(R Z5793 u120 120),Z294,Z294⟩,(R Z1654 u128 128),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4873 u12 12) u120 120)⟩,⟨⟨Z653,(R (R Z6036 u11 11) u75 75),Z653,Z653⟩,Z1931,Z3372,(R Z5303 u117 117)⟩,⟨⟨(R Z1070 u93 93),Z6920,(R Z1070 u93 93),(R Z1070 u93 93)⟩,Z2232,Z3833,(R Z5493 u127 127)⟩,⟨⟨Z1341,Z7762,Z1341,Z1341⟩,(R (R Z2504 u80 80) u128 128),(R Z4716 u117 117),Z5633⟩⟩,⟨⟨⟨(R u71 Z361 71),(R Z5837 u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1726,(R u126 (R u121 Z2992 121) 126),(R (R Z4897 u12 12) u127 127)⟩,⟨⟨(R (R (R Z783 u8 8) u12 12) u15 15),(R Z6408 u19 19),(R (R (R Z783 u8 8) u12 12) u15 15),(R (R (R Z783 u8 8) u12 12) u15 15)⟩,(R u71 Z2013 71),Z3545,(R Z5362 u127 127)⟩,⟨⟨Z1123,Z7015,Z1123,Z1123⟩,Z2259,(R (R Z4036 u12 12) u117 117),(R Z5514 u93 93)⟩,⟨(R u84 Z1422 84),(R (R Z2585 u54 54) u58 58),(R Z4774 u12 12),(R Z5662 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z5715,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z1472 u30 30) u61 61),(R u116 Z2706 116),(R (R Z4820 u12 12) u93 93)⟩,⟨⟨Z480,(R Z5866 u120 120),Z480,Z480⟩,Z1805,Z3071,(R Z5044 u120 120)⟩,⟨⟨(R u84 Z906 84),(R (R Z6775 u4 4) u108 108),(R u84 Z906 84),(R u84 Z906 84)⟩,Z2083,Z3707,(R Z5419 u93 93)⟩,⟨⟨(R u84 Z1213 84),(R (R Z7185 u11 11) u75 75),(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R u126 Z2388 126),(R Z4356 u117 117),(R (R (R Z5581 u93 93) u117 117) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5776 u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R (R Z1601 u93 93) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z4849 u12 12)⟩,⟨⟨(R (R (R Z597 u75 75) u80 80) u108 108),(R Z5986 u4 4),(R (R (R Z597 u75 75) u80 80) u108 108),(R (R (R Z597 u75 75) u80 80) u108 108)⟩,(R u116 Z1860 116),(R u64 (R u62 Z3265 62) 64),(R Z5244 u120 120)⟩,⟨⟨(R u84 Z1007 84),(R (R (R Z6865 u4 4) u35 35) u108 108),(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R (R Z2161 u46 46) u58 58),Z3776,(R Z5451 u120 120)⟩,⟨⟨Z1296,(R Z7382 u35 35),Z1296,Z1296⟩,(R Z2448 u127 127),Z4624,Z5615⟩⟩,⟨⟨⟨Z298,(R Z5804 u120 120),Z298,Z298⟩,(R (R Z1658 u80 80) u128 128),(R u121 Z2953 121),(R Z4881 u12 12)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z6180 u11 11) u75 75),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,Z1961,Z3446,(R (R Z5309 u117 117) u127 127)⟩,⟨⟨(R (R Z1075 u93 93) u117 117),(R Z6934 u80 80),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,(R (R Z2239 u75 75) u108 108),Z3841,(R Z5500 u120 120)⟩,⟨⟨(R Z1388 u75 75),(R Z7777 u35 35),(R Z1388 u75 75),(R Z1388 u75 75)⟩,(R u57 Z2512 57),(R (R u3 Z4729 3) u127 127),(R Z5637 u127 127)⟩⟩,⟨⟨⟨(R u71 Z367 71),(R Z5844 u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1744,Z3018,(R (R Z4903 u12 12) u127 127)⟩,⟨⟨(R u65 Z847 65),Z6568,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u71 Z2022 71),Z3566,(R Z5381 u127 127)⟩,⟨⟨Z1127,Z7058,Z1127,Z1127⟩,Z2295,(R Z4108 u117 117),(R (R Z5518 u93 93) u120 120)⟩,⟨(R u84 Z1428 84),Z2611,(R (R Z4783 u12 12) u127 127),(R Z5677 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5696,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1433,(R u116 Z2646 116),(R Z4797 u12 12)⟩,⟨⟨(R u65 Z430 65),(R Z5853 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1755,(R u57 Z3029 57),(R Z4988 u120 120)⟩,⟨⟨Z859,(R (R Z6741 u4 4) u35 35),Z859,Z859⟩,Z2044,Z3591,Z5401⟩,⟨⟨(R u71 Z1165 71),(R Z7070 u80 80),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2336,(R u3 Z4201 3),(R (R Z5547 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5746 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u126 Z1545 126),Z2735,(R (R Z4835 u12 12) u120 120)⟩,⟨⟨Z486,(R (R Z5871 u117 117) u127 127),Z486,Z486⟩,(R Z1816 u67 67),(R u126 Z3197 126),(R Z5054 u120 120)⟩,⟨⟨(R u84 Z945 84),(R (R (R Z6814 u4 4) u19 19) u108 108),(R u84 Z945 84),(R u84 Z945 84)⟩,(R u121 Z2115 121),Z3715,(R (R Z5428 u93 93) u120 120)⟩,⟨⟨(R u57 Z1239 57),(R (R Z7262 u11 11) u75 75),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2401,(R (R Z4412 u93 93) u120 120),Z5588⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u8 8),Z5781,(R (R (R Z268 u2 2) u5 5) u8 8),(R (R (R Z268 u2 2) u5 5) u8 8)⟩,Z1606,(R (R Z2877 u117 117) u127 127),(R Z4863 u12 12)⟩,⟨⟨Z629,(R (R Z6002 u4 4) u35 35),Z629,Z629⟩,Z1902,(R u64 (R u62 Z3276 62) 64),(R Z5274 u120 120)⟩,⟨⟨(R u116 (R u84 Z1014 84) 116),Z6887,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,(R Z2185 u108 108),Z3786,(R Z5470 u120 120)⟩,⟨⟨Z1322,(R (R Z7601 u19 19) u108 108),Z1322,Z1322⟩,(R Z2453 u127 127),(R Z4664 u120 120),Z5625⟩⟩,⟨⟨⟨(R u71 Z324 71),(R Z5814 u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,(R u65 Z1698 65),(R u121 Z2958 121),(R (R Z4888 u12 12) u127 127)⟩,⟨⟨(R Z702 u80 80),(R (R Z6200 u11 11) u75 75),(R Z702 u80 80),(R Z702 u80 80)⟩,Z1971,Z3470,Z5325⟩,⟨⟨Z1088,Z6972,Z1088,Z1088⟩,Z2245,Z3862,(R Z5506 u120 120)⟩,⟨⟨(R Z1393 u75 75),(R Z7812 u108 108),(R Z1393 u75 75),(R Z1393 u75 75)⟩,(R u121 Z2547 121),(R Z4745 u12 12),(R Z5648 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5701 u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u84 Z1437 84),Z2658,(R Z4806 u12 12)⟩,⟨⟨Z459,(R (R Z5859 u117 117) u127 127),Z459,Z459⟩,Z1760,(R u57 Z3034 57),(R Z5026 u120 120)⟩,⟨⟨(R u84 Z894 84),(R (R (R Z6753 u4 4) u11 11) u75 75),(R u84 Z894 84),(R u84 Z894 84)⟩,Z2067,Z3596,(R Z5409 u120 120)⟩,⟨⟨(R u71 Z1174 71),(R Z7097 u19 19),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2346,Z4248,(R Z5559 u93 93)⟩⟩,⟨⟨⟨Z87,(R Z5758 u120 120),Z87,Z87⟩,Z1554,(R u126 Z2816 126),(R Z4839 u12 12)⟩,⟨⟨Z490,(R Z5968 u4 4),Z490,Z490⟩,(R (R (R Z1842 u4 4) u35 35) u52 52),(R u126 Z3206 126),Z5209⟩,⟨⟨(R u84 Z999 84),(R (R Z6844 u4 4) u108 108),(R u84 Z999 84),(R u84 Z999 84)⟩,(R u121 Z2123 121),Z3735,Z5433⟩,⟨⟨(R u121 Z1270 121),(R Z7295 u80 80),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2413,(R Z4468 u127 127),Z5596⟩⟩,⟨⟨⟨Z290,(R Z5786 u120 120),Z290,Z290⟩,Z1633,(R u57 Z2945 57),(R Z4868 u12 12)⟩,⟨⟨(R Z650 u93 93),(R Z6020 u4 4),(R Z650 u93 93),(R Z650 u93 93)⟩,(R Z1922 u117 117),(R u64 (R u62 Z3280 62) 64),(R Z5295 u120 120)⟩,⟨⟨Z1023,(R (R Z6901 u11 11) u75 75),Z1023,Z1023⟩,Z2189,Z3806,(R Z5487 u127 127)⟩,⟨⟨Z1338,Z7704,Z1338,Z1338⟩,(R u64 Z2464 64),Z4688,Z5630⟩⟩,⟨⟨⟨(R u71 Z331 71),Z5821,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1712,(R u121 Z2962 121),(R (R Z4893 u12 12) u127 127)⟩,⟨⟨(R u71 Z746 71),(R Z6244 u19 19),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u71 Z2007 71),Z3517,Z5350⟩,⟨⟨Z1105,Z6995,Z1105,Z1105⟩,Z2253,Z3881,(R Z5511 u93 93)⟩,⟨⟨Z1401,(R (R Z7829 u35 35) u108 108),Z1401,Z1401⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z4750 u12 12) u127 127),(R Z5652 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5706 u120 120) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1461,(R u116 (R u84 Z2696 84) 116),(R (R Z4816 u12 12) u93 93)⟩,⟨⟨Z476,(R (R Z5863 u117 117) u120 120),Z476,Z476⟩,Z1793,(R u121 Z3058 121),(R Z5039 u120 120)⟩,⟨⟨(R u84 Z903 84),(R Z6767 u4 4),(R u84 Z903 84),(R u84 Z903 84)⟩,(R Z2079 u120 120),Z3658,(R Z5415 u120 120)⟩,⟨⟨(R (R Z1206 u8 8) u23 23),(R (R Z7174 u11 11) u75 75),(R (R Z1206 u8 8) u23 23),(R (R Z1206 u8 8) u23 23)⟩,(R u126 Z2382 126),Z4336,(R (R Z5571 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z5771 u120 120),(R u84 Z187 84),(R u84 Z187 84)⟩,(R (R Z1578 u15 15) u23 23),Z2827,(R (R Z4846 u12 12) u120 120)⟩,⟨⟨(R (R (R Z594 u75 75) u80 80) u108 108),(R (R Z5980 u4 4) u19 19),(R (R (R Z594 u75 75) u80 80) u108 108),(R (R (R Z594 u75 75) u80 80) u108 108)⟩,(R u116 Z1850 116),(R (R u126 Z3210 126) u128 128),(R Z5222 u93 93)⟩,⟨⟨(R u84 Z1004 84),(R (R Z6856 u4 4) u35 35),(R u84 Z1004 84),(R u84 Z1004 84)⟩,Z2136,Z3750,(R Z5439 u117 117)⟩,⟨⟨(R Z1282 u93 93),(R Z7320 u19 19),(R Z1282 u93 93),(R Z1282 u93 93)⟩,Z2431,Z4596,Z5609⟩⟩,⟨⟨⟨Z295,Z5794,Z295,Z295⟩,(R (R Z1655 u80 80) u128 128),(R u121 Z2949 121),(R Z4874 u12 12)⟩,⟨⟨Z654,Z6168,Z654,Z654⟩,(R (R Z1948 u46 46) u54 54),Z3373,(R Z5304 u120 120)⟩,⟨⟨(R Z1072 u117 117),Z6922,(R Z1072 u117 117),(R Z1072 u117 117)⟩,(R Z2236 u108 108),Z3835,(R Z5496 u120 120)⟩,⟨⟨Z1368,(R Z7765 u108 108),Z1368,Z1368⟩,(R (R (R Z2505 u80 80) u108 108) u128 128),(R (R Z4720 u117 117) u127 127),(R Z5634 u117 117)⟩⟩,⟨⟨⟨(R u71 Z363 71),(R Z5840 u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1729,(R u126 (R u121 Z2996 121) 126),(R (R (R Z4900 u12 12) u117 117) u127 127)⟩,⟨⟨(R (R Z784 u8 8) u12 12),Z6472,(R (R Z784 u8 8) u12 12),(R (R Z784 u8 8) u12 12)⟩,(R u71 Z2016 71),Z3550,(R Z5372 u127 127)⟩,⟨⟨Z1124,(R Z7021 u35 35),Z1124,Z1124⟩,(R Z2264 u12 12),(R Z4044 u12 12),(R Z5515 u93 93)⟩,⟨(R u84 Z1425 84),(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z4775 u12 12),(R Z5669 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z5723,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u126 Z1539 126),(R u116 (R u84 Z2707 84) 116),(R (R (R Z4823 u12 12) u93 93) u120 120)⟩,⟨⟨Z481,(R (R Z5867 u120 120) u127 127),Z481,Z481⟩,Z1808,(R u64 Z3090 64),(R Z5046 u127 127)⟩,⟨⟨Z907,(R Z6794 u4 4),Z907,Z907⟩,(R u57 Z2086 57),Z3708,(R Z5421 u93 93)⟩,⟨⟨(R u84 Z1219 84),(R (R (R Z7217 u11 11) u19 19) u75 75),(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u126 Z2390 126),(R Z4360 u120 120),(R (R (R Z5583 u93 93) u117 117) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5777,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R (R Z1602 u93 93) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z4852 u12 12)⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R Z5988 u4 4),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,Z1871,(R u64 (R u62 Z3266 62) 64),(R Z5246 u127 127)⟩,⟨⟨(R u84 Z1008 84),(R (R Z6866 u4 4) u35 35),(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R (R Z2162 u46 46) u58 58),Z3780,(R Z5453 u127 127)⟩,⟨⟨(R (R Z1310 u30 30) u58 58),(R (R Z7473 u35 35) u80 80),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,Z2449,(R Z4636 u117 117),(R Z5616 u127 127)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R Z5808 u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,(R u65 Z1689 65),(R u121 Z2954 121),(R (R Z4882 u12 12) u127 127)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z6184 u11 11) u19 19) u75 75),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,Z1962,Z3451,(R Z5310 u120 120)⟩,⟨⟨Z1076,(R Z6936 u80 80),Z1076,Z1076⟩,(R (R Z2240 u75 75) u108 108),Z3854,(R Z5502 u127 127)⟩,⟨⟨Z1389,(R (R Z7778 u35 35) u108 108),Z1389,Z1389⟩,(R u57 Z2518 57),(R Z4732 u127 127),(R Z5640 u120 120)⟩⟩,⟨⟨⟨(R u71 Z370 71),(R Z5846 u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1746,(R u57 Z3019 57),(R Z4963 u120 120)⟩,⟨⟨(R u65 Z849 65),Z6664,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u71 Z2023 71),Z3568,(R Z5387 u120 120)⟩,⟨⟨Z1128,Z7060,Z1128,Z1128⟩,Z2310,(R Z4112 u120 120),(R Z5519 u93 93)⟩,⟨(R u84 Z1429 84),(R (R Z2634 u35 35) u52 52),(R Z4787 u12 12),(R Z5679 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z5697 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u84 Z1434 84),(R u116 Z2647 116),(R (R Z4798 u12 12) u127 127)⟩,⟨⟨(R u65 Z431 65),(R Z5854 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1756,(R u57 Z3030 57),Z4989⟩,⟨⟨Z864,(R (R Z6744 u4 4) u108 108),Z864,Z864⟩,Z2047,Z3593,(R Z5402 u127 127)⟩,⟨⟨(R u71 Z1167 71),(R Z7072 u80 80),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2342,Z4236,(R (R Z5550 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5750 u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u126 Z1546 126),(R (R Z2741 u54 54) u61 61),(R Z4836 u12 12)⟩,⟨⟨Z487,(R (R Z5872 u120 120) u127 127),Z487,Z487⟩,Z1818,(R u126 Z3198 126),(R (R Z5055 u120 120) u127 127)⟩,⟨⟨(R u84 Z948 84),(R Z6818 u4 4),(R u84 Z948 84),(R u84 Z948 84)⟩,(R u121 Z2117 121),Z3716,(R Z5429 u93 93)⟩,⟨⟨(R u57 Z1242 57),(R (R Z7264 u11 11) u75 75),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2402,(R Z4416 u93 93),Z5590⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u8 8),(R Z5782 u127 127),(R (R (R Z269 u2 2) u5 5) u8 8),(R (R (R Z269 u2 2) u5 5) u8 8)⟩,Z1614,Z2888,(R (R Z4865 u12 12) u120 120)⟩,⟨⟨(R Z646 u93 93),(R Z6008 u4 4),(R Z646 u93 93),(R Z646 u93 93)⟩,Z1908,(R u64 (R u62 Z3277 62) 64),Z5275⟩,⟨⟨(R u116 (R u84 Z1015 84) 116),Z6889,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,(R Z2186 u108 108),Z3789,(R Z5472 u127 127)⟩,⟨⟨Z1331,(R (R (R Z7614 u19 19) u35 35) u108 108),Z1331,Z1331⟩,Z2454,Z4668,Z5626⟩⟩,⟨⟨⟨(R u71 Z325 71),(R (R Z5815 u120 120) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,(R u65 Z1700 65),(R u121 Z2959 121),(R Z4889 u12 12)⟩,⟨⟨Z703,(R (R (R Z6208 u11 11) u35 35) u75 75),Z703,Z703⟩,Z1974,Z3471,(R Z5326 u127 127)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z6978 u108 108),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,Z2247,Z3866,(R (R Z5507 u120 120) u127 127)⟩,⟨⟨Z1394,(R (R Z7823 u35 35) u108 108),Z1394,Z1394⟩,(R u121 Z2548 121),(R Z4746 u12 12),(R (R Z5649 u117 117) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5702 u117 117) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u84 Z1438 84),Z2659,(R Z4807 u12 12)⟩,⟨⟨(R (R (R Z462 u2 2) u9 9) u12 12),(R Z5860 u120 120),(R (R (R Z462 u2 2) u9 9) u12 12),(R (R (R Z462 u2 2) u9 9) u12 12)⟩,Z1761,(R u121 Z3046 121),Z5027⟩,⟨⟨Z895,(R (R (R (R Z6757 u4 4) u11 11) u35 35) u75 75),Z895,Z895⟩,Z2071,Z3608,(R Z5411 u127 127)⟩,⟨⟨(R u71 Z1175 71),(R Z7133 u108 108),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2347,(R Z4252 u127 127),(R (R Z5565 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z5759,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1557,(R u126 Z2818 126),(R Z4840 u12 12)⟩,⟨⟨Z491,(R (R Z5972 u4 4) u80 80),Z491,Z491⟩,(R (R Z1844 u4 4) u52 52),(R u126 Z3207 126),(R Z5219 u120 120)⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),(R Z6847 u4 4),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,(R u121 Z2125 121),Z3737,Z5436⟩,⟨⟨(R u121 Z1271 121),(R Z7297 u80 80),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R Z2426 u15 15) u39 39),(R Z4544 u120 120),(R Z5597 u127 127)⟩⟩,⟨⟨⟨Z292,(R (R Z5787 u120 120) u127 127),Z292,Z292⟩,Z1637,(R u57 Z2946 57),(R Z4869 u12 12)⟩,⟨⟨(R Z651 u93 93),(R Z6026 u4 4),(R Z651 u93 93),(R Z651 u93 93)⟩,(R Z1923 u117 117),Z3318,(R Z5297 u127 127)⟩,⟨⟨Z1032,(R (R (R Z6904 u11 11) u19 19) u75 75),Z1032,Z1032⟩,(R Z2210 u35 35),Z3823,(R Z5491 u120 120)⟩,⟨⟨Z1339,Z7743,Z1339,Z1339⟩,(R (R Z2501 u108 108) u128 128),(R Z4692 u127 127),(R Z5631 u127 127)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z5835 u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1723,(R u121 Z2963 121),(R (R Z4895 u12 12) u120 120)⟩,⟨⟨(R u71 Z751 71),Z6248,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u71 Z2010 71),Z3531,(R Z5351 u127 127)⟩,⟨⟨Z1114,Z7000,Z1114,Z1114⟩,Z2254,(R Z3984 u12 12),(R Z5512 u93 93)⟩,⟨⟨Z1407,(R Z7843 u108 108),Z1407,Z1407⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z4768 u12 12),(R Z5660 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z5707 u127 127),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,(R (R Z1469 u30 30) u61 61),(R u116 (R u84 Z2701 84) 116),(R (R Z4817 u12 12) u93 93)⟩,⟨⟨Z478,(R Z5864 u117 117),Z478,Z478⟩,Z1796,(R u121 Z3059 121),Z5040⟩,⟨⟨(R u84 Z904 84),(R Z6768 u4 4),(R u84 Z904 84),(R u84 Z904 84)⟩,(R Z2081 u120 120),Z3663,(R (R Z5416 u120 120) u127 127)⟩,⟨⟨(R u84 Z1209 84),(R (R Z7176 u11 11) u75 75),(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R u126 Z2384 126),Z4340,(R (R Z5576 u93 93) u127 127)⟩⟩,⟨⟨⟨(R Z189 u67 67),Z5772,(R Z189 u67 67),(R Z189 u67 67)⟩,Z1584,Z2830,(R Z4847 u12 12)⟩,⟨⟨(R (R (R Z595 u75 75) u80 80) u108 108),(R Z5982 u4 4),(R (R (R Z595 u75 75) u80 80) u108 108),(R (R (R Z595 u75 75) u80 80) u108 108)⟩,(R u116 Z1856 116),(R u64 Z3220 64),(R (R Z5231 u93 93) u117 117)⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),(R Z6860 u4 4),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,(R (R Z2157 u46 46) u58 58),Z3763,Z5441⟩,⟨⟨Z1288,Z7340,Z1288,Z1288⟩,Z2432,(R Z4608 u117 117),Z5610⟩⟩,⟨⟨⟨Z296,(R Z5799 u120 120),Z296,Z296⟩,(R (R Z1656 u80 80) u128 128),(R u121 Z2951 121),(R (R Z4875 u12 12) u127 127)⟩,⟨⟨Z657,(R (R Z6172 u11 11) u75 75),Z657,Z657⟩,Z1951,Z3376,Z5305⟩,⟨⟨(R (R Z1073 u93 93) u117 117),Z6924,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,(R (R Z2237 u75 75) u108 108),Z3839,Z5497⟩,⟨⟨Z1372,(R Z7769 u35 35),Z1372,Z1372⟩,(R (R (R Z2506 u80 80) u108 108) u128 128),(R Z4724 u120 120),(R Z5635 u120 120)⟩⟩,⟨⟨⟨(R u71 Z364 71),Z5841,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1740,(R u126 (R u121 Z2997 121) 126),(R (R Z4901 u12 12) u120 120)⟩,⟨⟨(R u65 Z843 65),Z6512,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u71 Z2018 71),Z3563,(R Z5379 u120 120)⟩,⟨⟨Z1125,Z7054,Z1125,Z1125⟩,(R Z2265 u12 12),(R (R Z4048 u12 12) u127 127),(R Z5516 u93 93)⟩,⟨Z1426,(R u116 Z2589 116),(R Z4778 u12 12),Z5670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5736,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u126 Z1541 126),(R u116 (R u84 Z2708 84) 116),(R (R Z4824 u12 12) u93 93)⟩,⟨⟨Z482,(R Z5868 u127 127),Z482,Z482⟩,(R Z1813 u67 67),(R (R Z3095 u52 52) u58 58),(R Z5048 u120 120)⟩,⟨⟨Z908,(R Z6795 u4 4),Z908,Z908⟩,(R u57 Z2089 57),Z3710,(R Z5425 u93 93)⟩,⟨⟨Z1222,(R (R (R (R Z7220 u11 11) u19 19) u35 35) u75 75),Z1222,Z1222⟩,(R u126 Z2391 126),Z4364,(R (R Z5584 u93 93) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5778 u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R (R Z1603 u93 93) u127 127),(R (R Z2874 u117 117) u120 120),(R (R Z4856 u12 12) u120 120)⟩,⟨⟨Z599,(R Z5990 u4 4),Z599,Z599⟩,Z1879,(R u64 (R u62 Z3267 62) 64),(R Z5255 u120 120)⟩,⟨⟨(R u116 (R u84 Z1009 84) 116),(R Z6875 u4 4),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,Z2171,Z3782,Z5454⟩,⟨⟨(R (R Z1311 u30 30) u58 58),(R Z7508 u108 108),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,(R Z2450 u127 127),(R Z4640 u120 120),Z5617⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5809,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u65 Z1692 65),(R u121 Z2955 121),(R Z4884 u12 12)⟩,⟨⟨(R Z699 u80 80),(R (R Z6188 u11 11) u75 75),(R Z699 u80 80),(R Z699 u80 80)⟩,Z1963,Z3454,(R (R Z5311 u120 120) u127 127)⟩,⟨⟨Z1077,(R Z6938 u80 80),Z1077,Z1077⟩,(R Z2241 u75 75),Z3858,(R (R Z5503 u117 117) u120 120)⟩,⟨⟨(R Z1390 u75 75),(R Z7787 u108 108),(R Z1390 u75 75),(R Z1390 u75 75)⟩,(R u121 Z2535 121),(R Z4734 u12 12),(R Z5642 u127 127)⟩⟩,⟨⟨⟨(R u65 Z418 65),(R Z5850 u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1749,(R u57 Z3020 57),(R Z4965 u127 127)⟩,⟨⟨(R u65 Z853 65),Z6672,(R u65 Z853 65),(R u65 Z853 65)⟩,Z2030,Z3569,(R Z5389 u127 127)⟩,⟨⟨(R u71 Z1158 71),(R Z7061 u35 35),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R Z2318 u46 46) u61 61),Z4116,(R (R Z5520 u93 93) u127 127)⟩,⟨Z1430,(R (R (R Z2637 u19 19) u35 35) u52 52),(R Z4793 u12 12),(R Z5690 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R Z5698 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u84 Z1435 84),(R u116 Z2649 116),(R Z4803 u12 12)⟩,⟨⟨(R Z436 u75 75),(R Z5856 u127 127),(R Z436 u75 75),(R Z436 u75 75)⟩,Z1757,(R u57 Z3031 57),(R Z4990 u127 127)⟩,⟨⟨Z882,(R (R (R Z6748 u4 4) u11 11) u75 75),Z882,Z882⟩,Z2058,Z3594,(R Z5405 u120 120)⟩,⟨⟨(R u71 Z1169 71),(R Z7074 u80 80),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2344,(R Z4240 u117 117),(R (R Z5556 u93 93) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5751 u120 120) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1547 u93 93),(R (R Z2744 u54 54) u61 61),(R (R Z4837 u12 12) u127 127)⟩,⟨⟨Z488,(R Z5956 u4 4),Z488,Z488⟩,Z1829,(R u126 Z3199 126),(R Z5056 u127 127)⟩,⟨⟨(R u84 Z952 84),(R (R Z6841 u4 4) u35 35),(R u84 Z952 84),(R u84 Z952 84)⟩,(R u121 Z2119 121),Z3727,(R (R Z5430 u93 93) u127 127)⟩,⟨⟨(R u57 Z1248 57),(R (R (R (R Z7274 u11 11) u35 35) u75 75) u108 108),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2404,(R (R u3 Z4453 3) u117 117),Z5591⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u8 8),(R (R Z5783 u117 117) u120 120),(R (R (R Z270 u2 2) u5 5) u8 8),(R (R (R Z270 u2 2) u5 5) u8 8)⟩,(R u64 Z1616 64),(R u57 Z2940 57),(R Z4866 u12 12)⟩,⟨⟨Z647,(R Z6010 u4 4),Z647,Z647⟩,Z1919,(R u64 (R u62 Z3278 62) 64),(R Z5282 u120 120)⟩,⟨⟨(R u116 (R u84 Z1016 84) 116),Z6891,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,Z2187,Z3801,(R Z5478 u120 120)⟩,⟨⟨Z1336,(R Z7639 u108 108),Z1336,Z1336⟩,Z2461,(R Z4672 u127 127),Z5627⟩⟩,⟨⟨⟨(R u71 Z326 71),(R Z5816 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,(R u65 Z1701 65),(R u121 Z2960 121),(R (R Z4891 u12 12) u120 120)⟩,⟨⟨(R Z704 u80 80),(R (R Z6212 u11 11) u75 75),(R Z704 u80 80),(R Z704 u80 80)⟩,Z1975,Z3472,Z5345⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R Z6988 u108 108),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,Z2248,Z3868,(R Z5508 u127 127)⟩,⟨⟨Z1395,(R Z7824 u35 35),Z1395,Z1395⟩,(R Z2556 u117 117),(R (R Z4748 u12 12) u120 120),(R Z5650 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5704 u117 117) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1439,Z2665,(R Z4811 u12 12)⟩,⟨⟨Z470,(R (R Z5861 u120 120) u127 127),Z470,Z470⟩,Z1762,(R u121 Z3047 121),(R Z5028 u127 127)⟩,⟨⟨(R u84 Z901 84),(R (R (R (R Z6760 u4 4) u11 11) u75 75) u108 108),(R u84 Z901 84),(R u84 Z901 84)⟩,Z2074,Z3620,(R (R Z5412 u117 117) u120 120)⟩,⟨⟨Z1182,(R Z7148 u108 108),Z1182,Z1182⟩,(R u126 Z2377 126),(R Z4304 u120 120),(R (R Z5569 u93 93) u120 120)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z5760 u127 127),(R u84 Z183 84),(R u84 Z183 84)⟩,Z1560,(R (R Z2821 u117 117) u120 120),(R Z4842 u12 12)⟩,⟨⟨Z492,(R Z5974 u4 4),Z492,Z492⟩,Z1845,(R u126 Z3208 126),Z5220⟩,⟨⟨(R u84 Z1002 84),(R (R Z6849 u4 4) u35 35),(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R u121 Z2126 121),Z3739,Z5437⟩,⟨⟨(R u121 Z1276 121),(R Z7299 u80 80),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2428,(R Z4580 u120 120),Z5598⟩⟩,⟨⟨⟨Z293,(R Z5788 u127 127),Z293,Z293⟩,Z1643,(R u57 Z2947 57),(R Z4871 u12 12)⟩,⟨⟨Z652,(R Z6028 u4 4),Z652,Z652⟩,Z1924,Z3326,(R Z5300 u120 120)⟩,⟨⟨(R (R (R Z1046 u5 5) u17 17) u23 23),Z6918,(R (R (R Z1046 u5 5) u17 17) u23 23),(R (R (R Z1046 u5 5) u17 17) u23 23)⟩,Z2226,Z3830,Z5492⟩,⟨⟨Z1340,(R Z7749 u35 35),Z1340,Z1340⟩,(R (R (R Z2503 u80 80) u108 108) u128 128),(R (R Z4712 u117 117) u120 120),Z5632⟩⟩,⟨⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z5836 u120 120) u127 127),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,Z1724,(R u121 Z2964 121),(R Z4896 u12 12)⟩,⟨⟨Z774,(R Z6328 u80 80),Z774,Z774⟩,(R u71 Z2012 71),Z3534,(R Z5360 u120 120)⟩,⟨⟨Z1121,Z7008,Z1121,Z1121⟩,Z2256,(R (R Z3996 u12 12) u93 93),(R Z5513 u93 93)⟩,⟨⟨Z1421,(R Z7845 u108 108),Z1421,Z1421⟩,(R (R Z2584 u52 52) u58 58),(R Z4772 u12 12),Z5661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z5714 u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1470 u30 30) u61 61),(R u116 (R u84 Z2702 84) 116),(R (R Z4819 u12 12) u93 93)⟩,⟨⟨Z479,(R (R Z5865 u117 117) u127 127),Z479,Z479⟩,Z1799,(R u121 Z3060 121),(R Z5041 u127 127)⟩,⟨⟨(R u84 Z905 84),(R (R Z6772 u4 4) u35 35),(R u84 Z905 84),(R u84 Z905 84)⟩,(R Z2082 u120 120),Z3672,(R Z5417 u127 127)⟩,⟨⟨Z1210,(R (R Z7177 u11 11) u75 75),Z1210,Z1210⟩,(R u126 Z2386 126),Z4344,(R (R Z5580 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5773 u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1585,Z2836,(R (R Z4848 u12 12) u127 127)⟩,⟨⟨(R (R Z596 u75 75) u108 108),(R Z5984 u4 4),(R (R Z596 u75 75) u108 108),(R (R Z596 u75 75) u108 108)⟩,Z1857,Z3231,(R (R Z5234 u93 93) u127 127)⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),(R (R Z6864 u4 4) u35 35),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,(R (R Z2159 u46 46) u58 58),Z3775,(R Z5442 u127 127)⟩,⟨⟨Z1290,Z7342,Z1290,Z1290⟩,Z2434,(R Z4620 u127 127),(R Z5614 u120 120)⟩⟩,⟨⟨⟨Z297,(R Z5801 u127 127),Z297,Z297⟩,(R (R Z1657 u80 80) u128 128),(R u121 Z2952 121),(R Z4876 u12 12)⟩,⟨⟨Z663,(R (R (R Z6176 u11 11) u75 75) u80 80),Z663,Z663⟩,Z1957,Z3415,(R (R Z5307 u117 117) u120 120)⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R Z6932 u80 80),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,(R (R Z2238 u75 75) u108 108),Z3840,(R Z5498 u127 127)⟩,⟨⟨Z1374,Z7775,Z1374,Z1374⟩,(R u57 Z2509 57),(R (R Z4728 u120 120) u127 127),Z5636⟩⟩,⟨⟨⟨(R u71 Z366 71),(R Z5842 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1743,(R u126 (R u121 Z2998 121) 126),(R (R (R Z4902 u12 12) u120 120) u127 127)⟩,⟨⟨(R u65 Z845 65),(R Z6556 u108 108),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u71 Z2021 71),Z3564,Z5380⟩,⟨⟨Z1126,Z7056,Z1126,Z1126⟩,(R Z2268 u12 12),Z4064,(R (R Z5517 u93 93) u117 117)⟩,⟨Z1427,(R u116 Z2602 116),(R (R Z4781 u12 12) u120 120),(R Z5671 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R Z5740 u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u126 Z1542 126),(R u116 (R u84 Z2712 84) 116),(R (R (R Z4825 u12 12) u93 93) u127 127)⟩,⟨⟨Z484,(R (R Z5869 u117 117) u120 120),Z484,Z484⟩,(R Z1814 u67 67),(R (R Z3120 u108 108) u128 128),(R (R Z5051 u117 117) u120 120)⟩,⟨⟨Z909,(R (R Z6810 u4 4) u19 19),Z909,Z909⟩,(R u57 Z2095 57),Z3712,(R Z5426 u93 93)⟩,⟨⟨(R u84 Z1225 84),(R (R (R Z7253 u11 11) u75 75) u108 108),(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R u126 Z2393 126),(R Z4368 u127 127),(R (R (R Z5585 u93 93) u120 120) u127 127)⟩⟩,⟨⟨⟨Z247,(R Z5779 u117 117),Z247,Z247⟩,(R Z1604 u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z4861 u12 12)⟩,⟨⟨Z609,(R Z5992 u4 4),Z609,Z609⟩,(R (R (R Z1894 u5 5) u33 33) u39 39),(R u64 (R u62 Z3268 62) 64),Z5256⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),(R (R Z6878 u4 4) u108 108),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,Z2180,Z3783,(R Z5461 u120 120)⟩,⟨⟨(R (R Z1313 u30 30) u58 58),(R Z7518 u108 108),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R Z2451 u127 127),Z4644,(R Z5622 u120 120)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z5810 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u65 Z1694 65),(R u121 Z2956 121),(R (R Z4886 u12 12) u120 120)⟩,⟨⟨(R Z700 u80 80),(R (R Z6192 u11 11) u75 75),(R Z700 u80 80),(R Z700 u80 80)⟩,Z1966,Z3456,(R Z5312 u127 127)⟩,⟨⟨Z1079,Z6951,Z1079,Z1079⟩,Z2243,Z3859,(R Z5504 u117 117)⟩,⟨⟨(R Z1391 u75 75),(R (R Z7799 u35 35) u108 108),(R Z1391 u75 75),(R Z1391 u75 75)⟩,(R u121 Z2541 121),(R Z4738 u12 12),(R Z5646 u127 127)⟩⟩,⟨⟨⟨(R u65 Z421 65),(R (R Z5851 u120 120) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1752,(R u57 Z3021 57),Z4983⟩,⟨⟨(R u65 Z854 65),(R Z6732 u4 4),(R u65 Z854 65),(R u65 Z854 65)⟩,Z2041,Z3570,(R Z5394 u120 120)⟩,⟨⟨(R u71 Z1161 71),Z7067,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R (R Z2320 u46 46) u61 61),(R Z4120 u127 127),(R (R Z5531 u93 93) u127 127)⟩,⟨(R u84 Z1431 84),(R u116 Z2642 116),(R Z4794 u12 12),(R Z5692 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16257 ok16257)
