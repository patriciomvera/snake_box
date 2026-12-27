import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s16932 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 918834386253217846) (lf 90117) (lf 90117)) (node (lf 828759099600830600) (lf 8781650062872800903194) (lf 828759099600830600) (lf 828759099600830600)) (lf 105784551419033653416149022) (lf 3383707)) (node (node (lf 81000834017446539126980612) (lf 1144030862041186388) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9076653868811560468630) (lf 1071964475802632260) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 876589) (lf 9328951368)) (node (node (lf 83572884127876) (lf 114358336749576) (lf 83572884127876) (lf 83572884127876)) (lf 117661100425350) (lf 140203706269886) (lf 1008889886126374936)) (node (node (lf 12819112095) (lf 7231889370199221420052) (lf 12819112095) (lf 12819112095)) (lf 14027432081) (lf 3408193) (lf 1144030862041055276))) (node (node (node (lf 1204363) (lf 117653516124224) (lf 1204363) (lf 1204363)) (node (lf 4228243495) (lf 114359947362336) (lf 4228243495) (lf 4228243495)) (lf 9371954918371161194654) (lf 83571944226840)) (node (node (lf 1433735) (lf 123153356193888) (lf 1433735) (lf 1433735)) (node (lf 11732696719070564040734) (lf 122058944790596) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 140203773485231) (lf 117655797940235)) (node (node (lf 118209782161559) (lf 6125012663782550487052) (lf 118209782161559) (lf 118209782161559)) (lf 129206375243971) (lf 3244301) (lf 100059853537324)) (node (node (lf 123705863954585) (lf 122055723565076) (lf 123705863954585) (lf 123705863954585)) (lf 14698569875) (lf 3178833) (lf 1144037459110920236))) (node (node (node (lf 11074117765) (lf 112158239719496) (lf 11074117765) (lf 11074117765)) (node (lf 1450159) (lf 882806693175001126) (lf 1450159) (lf 1450159)) (lf 15101198496) (lf 6711246859)) (node (node (lf 5436219409) (lf 7305604282303086018568) (lf 5436219409) (lf 5436219409)) (lf 5033746499) (lf 1728691) (lf 8053882891)) (node (node (lf 88520954912905) (lf 7305703363693911605260) (lf 88520954912905) (lf 88520954912905)) (lf 114362968260804) (lf 3162395) (lf 119852807749676)) (node (node (lf 12013854883) (lf 96767089967126) (lf 12013854883) (lf 12013854883)) (lf 12618104419007622332438) (lf 3375457) (lf 6711410740))) (node (node (node (lf 9739988966106397196292) (lf 981896875664425036) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 34638307581975) (lf 882806693846089776) (lf 34638307581975) (lf 34638307581975)) (lf 13208400242012121219110) (lf 6711312395)) (node (node (lf 14161191059) (lf 6494019600652427411464) (lf 14161191059) (lf 14161191059)) (lf 116561924366530) (lf 139654554370230) (lf 83570937135128)) (node (node (lf 2214764557) (lf 7305631310497920057364) (lf 2214764557) (lf 2214764557)) (lf 16040730831) (lf 3309863) (lf 139646433034284)) (node (node (lf 10847144907794593103878) (lf 6272640667264605274138) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 122060489244826) (lf 3482023) (lf 1053959967663112244)))) (node (node (node (node (lf 286731) (lf 963870382527004726) (lf 286731) (lf 286731)) (node (lf 15771984035) (lf 7305676353091263610912) (lf 15771984035) (lf 15771984035)) (lf 123710025162959) (lf 83571943604235)) (node (node (lf 112159850864778) (lf 1008923970986836054) (lf 112159850864778) (lf 112159850864778)) (node (lf 1564843) (lf 1071965575314260038) (lf 1564843) (lf 1564843)) (lf 1957999) (lf 112159514984524)) (node (node (lf 1237015) (lf 5903624713299868942348) (lf 1237015) (lf 1237015)) (lf 40136939708425) (lf 3227907) (lf 100059182432300)) (node (node (lf 14966579351) (lf 96766955749396) (lf 14966579351) (lf 14966579351)) (lf 5839167571) (lf 3547567) (lf 1053959967663112236))) (node (node (node (lf 1597587) (lf 1053954470104891456) (lf 1597587) (lf 1597587)) (node (lf 12819243183) (lf 7453250307880231714852) (lf 12819243183) (lf 12819243183)) (lf 1843297) (lf 3490021387)) (node (node (lf 1695919) (lf 1144042956669141092) (lf 1695919) (lf 1695919)) (node (lf 17114325167) (lf 122059079008326) (lf 17114325167) (lf 17114325167)) (lf 1712305) (lf 123152013983751)) (node (node (lf 7895918115861830975622) (lf 7453178237092054122508) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 8634004080183119200394) (lf 3244303) (lf 963870381587218476)) (node (node (lf 123156108132504) (lf 7453178242589612261398) (lf 123156108132504) (lf 123156108132504)) (lf 186922681647124) (lf 3424597) (lf 139646433263660))) (node (node (node (lf 13221798021) (lf 119853479051336) (lf 13221798021) (lf 13221798021)) (node (lf 3557187619) (lf 7674728331454972461094) (lf 3557187619) (lf 3557187619)) (lf 15772442787) (lf 128649974349835)) (node (node (lf 14026940557) (lf 828750301493461000) (lf 14026940557) (lf 14026940557)) (lf 15235326147) (lf 8121147495) (lf 128650914381835)) (node (node (lf 828750302635278484) (lf 7305766414088694906892) (lf 828750302635278484) (lf 828750302635278484)) (lf 5436465227) (lf 3375389) (lf 128649974513708)) (node (node (lf 8338730055520019054755) (lf 108861718052886) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1108003719927611542) (lf 3514795) (lf 963882476215304244))) (node (node (node (lf 684626317392527492) (lf 1053954470105088076) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11437512784544503480342) (lf 7674728336952530599984) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 61030076604459) (lf 100062269456395)) (node (node (lf 14161240211) (lf 7674638242969750470664) (lf 14161240211) (lf 14161240211)) (lf 116561924366468) (lf 3080313) (lf 83569595023384)) (node (node (lf 156132396138508) (lf 6272631656766815633428) (lf 156132396138508) (lf 156132396138508)) (lf 14966972615) (lf 3178801) (lf 1008918473160097836)) (node (node (lf 819750800901554310) (lf 6494019610548032061466) (lf 819750800901554310) (lf 819750800901554310)) (lf 53332690034775) (lf 3252619) (lf 119854821228596)))) (node (node (node (node (lf 1106053) (lf 981884782378696758) (lf 1106053) (lf 1106053)) (node (lf 24741897609229) (lf 882806692772347936) (lf 24741897609229) (lf 24741897609229)) (lf 140202833862815) (lf 9060679691)) (node (node (lf 1187979) (lf 1008926170010091610) (lf 1187979) (lf 1187979)) (node (lf 12819194011) (lf 14899675230) (lf 12819194011) (lf 12819194011)) (lf 13503516619794991923246) (lf 116554944118791)) (node (node (lf 47830836387863) (lf 7453151215494289850380) (lf 47830836387863) (lf 47830836387863)) (lf 1477220814650114056) (lf 3383707) (lf 116553870114860)) (node (node (lf 53330676293663) (lf 999900282278887444) (lf 53330676293663) (lf 53330676293663)) (lf 14430150867) (lf 3293511) (lf 119853479051308))) (node (node (node (lf 1409359877) (lf 119854821228608) (lf 1409359877) (lf 1409359877)) (node (lf 12819226791) (lf 7305766427282834440228) (lf 12819226791) (lf 12819226791)) (lf 1585320401457250336) (lf 9328721964)) (node (node (lf 2214731789) (lf 6493884492663606050824) (lf 2214731789) (lf 2214731789)) (node (lf 1144019320927797406) (lf 130855843250256) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 811059) (lf 1053965467167572064)) (node (node (lf 18143619768329) (lf 7305631306099873546252) (lf 18143619768329) (lf 18143619768329)) (lf 1679437) (lf 3162391) (lf 100062403674156)) (node (node (lf 2617548835) (lf 87970996813846) (lf 2617548835) (lf 2617548835)) (lf 14295908500) (lf 3424599) (lf 1144042956669141036))) (node (node (node (lf 319495) (lf 8053882952) (lf 319495) (lf 319495)) (node (lf 12282388627) (lf 111061815083046) (lf 12282388627) (lf 12282388627)) (lf 1603336999258325028) (lf 9329115180)) (node (node (lf 14027202705) (lf 6493992579054663139336) (lf 14027202705) (lf 14027202705)) (lf 1613893) (lf 8523800663) (lf 83567179038744)) (node (node (lf 10404368998033136959498) (lf 6272568606372032331796) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 5302214727) (lf 3522845) (lf 116553870278700)) (node (node (lf 55528894341157) (lf 130851950936086) (lf 55528894341157) (lf 55528894341157)) (lf 1558297154224275530) (lf 3408231) (lf 1053954470104891444))) (node (node (node (lf 352267) (lf 963886875201421396) (lf 352267) (lf 352267)) (node (lf 135802102669479) (lf 111062486171696) (lf 135802102669479) (lf 135802102669479)) (lf 131407411765419) (lf 6711410699)) (node (node (lf 46732801122323) (lf 936849886690279432) (lf 46732801122323) (lf 46732801122323)) (lf 47834058006599) (lf 1720444884563640382) (lf 1008889885857742872)) (node (node (lf 6375612447) (lf 6272640663966070390804) (lf 6375612447) (lf 6375612447)) (lf 53331750412361) (lf 3375413) (lf 112158239719468)) (node (node (lf 1515687) (lf 7305703371390492999706) (lf 1515687) (lf 1515687)) (lf 69825498701911) (lf 3449251) (lf 8053882932)))) (node (node (node (node (lf 1597573) (lf 1053942375477182518) (lf 1597573) (lf 1597573)) (node (lf 3020201997) (lf 1071957877122252832) (lf 3020201997) (lf 3020201997)) (lf 140202699579599) (lf 954846692946640920)) (node (node (lf 1695889) (lf 1144034160576069722) (lf 1695889) (lf 1695889)) (node (lf 35738356211743) (lf 114361960628286) (lf 35738356211743) (lf 35738356211743)) (lf 16040943791) (lf 1008923973335646294)) (node (node (lf 84023517546408279848181766) (lf 6272568601973985820684) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 113813212455107) (lf 3260681) (lf 6711312428)) (node (node (lf 6510092321) (lf 8781532965983954173972) (lf 6510092321) (lf 6510092321)) (lf 14698602707) (lf 3457353) (lf 123152013983788))) (node (node (node (lf 2483200005) (lf 8053882944) (lf 2483200005) (lf 2483200005)) (node (lf 1450033) (lf 108862657576996) (lf 1450033) (lf 1450033)) (lf 15101313232) (lf 116553870049291)) (node (node (lf 3288473609) (lf 81372987424776) (lf 3288473609) (lf 3288473609)) (lf 175926222913568) (lf 2023635) (lf 6845923339)) (node (node (lf 1261025489527668744) (lf 828752500785184780) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 114912724082885) (lf 3293463) (lf 4832362540)) (node (node (lf 11476967587) (lf 7305649325995941199894) (lf 11476967587) (lf 11476967587)) (lf 1761367) (lf 3440987) (lf 100063611633716))) (node (node (node (lf 1368199) (lf 8634031101774372962380) (lf 1368199) (lf 1368199)) (node (lf 169328347856932) (lf 882806693443436586) (lf 169328347856932) (lf 169328347856932)) (lf 65428391780423) (lf 116557292929076)) (node (node (lf 5570224147) (lf 7231871349203642138632) (lf 5570224147) (lf 5570224147)) (lf 55531042086981) (lf 7986667575) (lf 963853888912719896)) (node (node (lf 981871590588432522) (lf 6125012668180596998164) (lf 981871590588432522) (lf 981871590588432522)) (lf 7449862223) (lf 3162407) (lf 6711476268)) (node (node (lf 11074289796) (lf 7305631313796454940698) (lf 11074289796) (lf 11074289796)) (lf 122610245066955) (lf 3162479) (lf 116554944118836))) (node (node (node (lf 1400971) (lf 1008922871475208276) (lf 1400971) (lf 1400971)) (node (lf 9076653869361651925158) (lf 891820490707484740) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 130857655943338) (lf 139647305891904)) (node (node (lf 3556941829) (lf 104462731952136) (lf 3556941829) (lf 3556941829)) (lf 98531217785703672605851654) (lf 140203773386943) (lf 8043735262827291246616)) (node (node (lf 4228112407) (lf 7453232284685629177876) (lf 4228112407) (lf 4228112407)) (lf 123709085573325) (lf 3359031) (lf 1008922871206674476)) (node (node (lf 1351817) (lf 108861986488346) (lf 1351817) (lf 1351817)) (lf 69825364451415) (lf 3187075) (lf 100062269538358))))) (node (node (node (node (node (lf 155653) (lf 918834387595395126) (lf 155653) (lf 155653)) (node (lf 10994466657705893576714) (lf 828752502127362080) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 105785658228184424395685918) (lf 3408255)) (node (node (lf 112709673787525) (lf 981902373222563926) (lf 112709673787525) (lf 112709673787525)) (node (lf 12416639129) (lf 936857586492899398) (lf 12416639129) (lf 12416639129)) (lf 827469) (lf 128651921014856)) (node (node (lf 116558434312338) (lf 122054918258696) (lf 116558434312338) (lf 116558434312338)) (lf 117661570228358) (lf 3162371) (lf 83569729634328)) (node (node (lf 14966595743) (lf 7453250299084138692628) (lf 14966595743) (lf 14966595743)) (lf 15101206673) (lf 3440961) (lf 981902372551442476))) (node (node (node (lf 1335435) (lf 6711476288) (lf 1335435) (lf 1335435)) (node (lf 7449468967) (lf 828753601907441700) (lf 7449468967) (lf 7449468967)) (lf 9371954918371161129118) (lf 83571944243224)) (node (node (lf 1695879) (lf 1144037459110953056) (lf 1695879) (lf 1695879)) (node (lf 12819292335) (lf 130855037943876) (lf 12819292335) (lf 12819292335)) (lf 1144045712696787118) (lf 119853479051275)) (node (node (lf 118209782145171) (lf 6272586616372495335436) (lf 118209782145171) (lf 118209782145171)) (lf 129207314784459) (lf 3293453) (lf 100060390408236)) (node (node (lf 123705863905425) (lf 6125012669280108625942) (lf 123705863905425) (lf 123705863905425)) (lf 8043744303020015894674) (lf 3342673) (lf 6845923372))) (node (node (node (lf 13221601413) (lf 116554944118856) (lf 13221601413) (lf 13221601413)) (node (lf 1450129) (lf 936849888703545382) (lf 1450129) (lf 1450129)) (lf 6913040483) (lf 9328951340)) (node (node (lf 9731940489) (lf 7453178234893030866952) (lf 9731940489) (lf 9731940489)) (lf 13356277955) (lf 135255098540210) (lf 9329115236)) (node (node (lf 101715631349909) (lf 882806691430170636) (lf 101715631349909) (lf 101715631349909)) (lf 114362968260748) (lf 3244315) (lf 123151745286188)) (node (node (lf 15235080355) (lf 936849887629803542) (lf 15235080355) (lf 15235080355)) (lf 1108007568553951430) (lf 3408225) (lf 116553870278708))) (node (node (node (lf 9740205138888510980100) (lf 1008918473428697164) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11437260579116744491030) (lf 936849889374634032) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 13208400238163494748198) (lf 9060532276)) (node (node (lf 10403111059) (lf 7674611221371986198536) (lf 10403111059) (lf 10403111059)) (lf 954875284410613892) (lf 25233924214) (lf 1143997876691894296)) (node (node (lf 1279039888104259596) (lf 7453205263087864905748) (lf 1279039888104259596) (lf 1279039888104259596)) (lf 13893198023) (lf 3326247) (lf 954875276826345516)) (node (node (lf 10847144912193109417990) (lf 7231871359099246788634) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 122060489179290) (lf 3359091) (lf 117655797940276)))) (node (node (node (node (lf 548875) (lf 963870383869182006) (lf 548875) (lf 548875)) (node (lf 1053937981793255562) (lf 828759099197227040) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 140202833862871) (lf 100064618266635)) (node (node (lf 112159649513604) (lf 1053959967663226966) (lf 112159649513604) (lf 112159649513604)) (node (lf 1564827) (lf 13557497930) (lf 1564827) (lf 1564827)) (lf 69826438324327) (lf 112158239719435)) (node (node (lf 30238247673875) (lf 6124985642184786214924) (lf 30238247673875) (lf 30238247673875)) (lf 44535120453641) (lf 3318163) (lf 4295393324)) (node (node (lf 14966841503) (lf 8781442893991406600212) (lf 14966841503) (lf 14966841503)) (lf 6107603027) (lf 3227973) (lf 117655797940268))) (node (node (node (lf 1597603) (lf 116554944118848) (lf 1597603) (lf 1597603)) (node (lf 16040468655) (lf 96768029491236) (lf 16040468655) (lf 16040468655)) (lf 53332689952801) (lf 4295327755)) (node (node (lf 7600842271574581133446) (lf 1144042956669255786) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 17114325151) (lf 130855172161606) (lf 17114325151) (lf 17114325151)) (lf 15973613744) (lf 123154362826848)) (node (node (lf 1253401) (lf 84671790792716) (lf 1253401) (lf 1253401)) (lf 8634058124478226456714) (lf 3260687) (lf 981884780365135916)) (node (node (lf 123156108132496) (lf 84672461881366) (lf 123156108132496) (lf 123156108132496)) (lf 1531270608053633044) (lf 3490133) (lf 8053899308))) (node (node (node (lf 1105927) (lf 123152013983816) (lf 1105927) (lf 1105927)) (node (lf 3557187603) (lf 107763280150566) (lf 3557187603) (lf 3557187603)) (lf 128658095751330) (lf 8053424135)) (node (node (lf 10805715081) (lf 7453205256490795139080) (lf 10805715081) (lf 10805715081)) (lf 13624729795) (lf 8121147479) (lf 139647037456504)) (node (node (lf 828746454143238280) (lf 108861046964236) (lf 828746454143238280) (lf 828746454143238280)) (lf 5436465223) (lf 3391773) (lf 8053588012)) (node (node (lf 1351717) (lf 111060741341206) (lf 1351717) (lf 1351717)) (lf 1108007568553853078) (lf 3375461) (lf 981896874993221684))) (node (node (node (lf 1138699) (lf 112158239916108) (lf 1138699) (lf 1138699)) (node (lf 105015777091751) (lf 107763951239216) (lf 105015777091751) (lf 105015777091751)) (lf 13355938164155175485482) (lf 100064887078966)) (node (node (lf 7748434236364146507923) (lf 96766150443016) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1630279) (lf 2089087) (lf 83567716073496)) (node (node (lf 156132798791692) (lf 6493992585651732906004) (lf 156132798791692) (lf 156132798791692)) (lf 16040714439) (lf 3211569) (lf 112156897542188)) (node (node (lf 12416508069) (lf 828755800259641370) (lf 12416508069) (lf 12416508069)) (lf 53332690034767) (lf 3375481) (lf 123152013983796)))) (node (node (node (node (lf 1138821) (lf 1008906378800791606) (lf 1138821) (lf 1138821)) (node (lf 26941055082509) (lf 891813892027105312) (lf 26941055082509) (lf 26941055082509)) (lf 140202699612375) (lf 83571943768088)) (node (node (lf 1187975) (lf 1008926170144309338) (lf 1187975) (lf 1187975)) (node (lf 104465551409306) (lf 15973417070) (lf 104465551409306) (lf 104465551409306)) (lf 13503584176538181550126) (lf 116554944118795)) (node (node (lf 47832447049751) (lf 81373255860236) (lf 47832447049751) (lf 47832447049751)) (lf 1663051) (lf 3178761) (lf 117653515960364)) (node (node (lf 4362346521) (lf 1071957876316946452) (lf 4362346521) (lf 4362346521)) (lf 14698586323) (lf 3342663) (lf 1053962166686400556))) (node (node (node (lf 2483101701) (lf 123152013983808) (lf 2483101701) (lf 2483101701)) (node (lf 16040452263) (lf 7305793448880598712356) (lf 16040452263) (lf 16040452263)) (lf 1585320401457250336) (lf 112155286667271)) (node (node (lf 3288473613) (lf 828739306377019400) (lf 3288473613) (lf 3288473613)) (lf 35738356162593) (lf 679987) (lf 123154362990688)) (node (node (lf 18143619751945) (lf 7453205258689818394636) (lf 18143619751945) (lf 18143619751945)) (lf 42336231399437) (lf 3211543) (lf 1053942375476805676)) (node (node (lf 2886000675) (lf 6272631657866327261206) (lf 2886000675) (lf 2886000675)) (lf 117112082825364) (lf 3490135) (lf 139646433427500))) (node (node (node (lf 581639) (lf 139646433263688) (lf 581639) (lf 581639)) (node (lf 1466531) (lf 114360350015526) (lf 1466531) (lf 1466531)) (lf 61029808365639) (lf 139646432804871)) (node (node (lf 1543675923) (lf 7231862342004387381256) (lf 1543675923) (lf 1543675923)) (lf 46734412161093) (lf 8523800631) (lf 83567715909656)) (node (node (lf 10671579283) (lf 7453160227091591118868) (lf 10671579283) (lf 10671579283)) (lf 7449731147) (lf 3277089) (lf 117653516124204)) (node (node (lf 55528894275589) (lf 6125039693076896153626) (lf 55528894275589) (lf 55528894275589)) (lf 1558297154224275482) (lf 3457383) (lf 112158239719476))) (node (node (node (lf 614411) (lf 963886876543598676) (lf 614411) (lf 614411)) (node (lf 135802102669463) (lf 114361021104176) (lf 135802102669463) (lf 135802102669463)) (lf 129207851638955) (lf 9328951360)) (node (node (lf 3556974613) (lf 12349145096) (lf 3556974613) (lf 3556974613)) (lf 56630151028807) (lf 1720444884563509310) (lf 83569595187224)) (node (node (lf 2080595991) (lf 6494001592850987663380) (lf 2080595991) (lf 2080595991)) (lf 53331750363153) (lf 3391797) (lf 1144026463994478636)) (node (node (lf 1368201) (lf 7453277323980437848090) (lf 1368201) (lf 1368201)) (lf 69825498701903) (lf 3473785) (lf 139646433263668)))) (node (node (node (node (lf 1204359) (lf 100063612010550) (lf 1204359) (lf 1204359)) (node (lf 3288719399) (lf 7305766425083811184672) (lf 3288719399) (lf 3288719399)) (lf 140202699579551) (lf 963853892201398296)) (node (node (lf 1302667) (lf 1144034160576086106) (lf 1302667) (lf 1302667)) (node (lf 69823350956087) (lf 108864805060676) (lf 69823350956087) (lf 69823350956087)) (lf 17114718415) (lf 117657073123414)) (node (node (lf 84023517546408279781031942) (lf 6493929530858903093260) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 120410416455883) (lf 3293449) (lf 128649974415404)) (node (node (lf 53330676293657) (lf 108861583835156) (lf 53330676293657) (lf 53330676293657)) (lf 14430134467) (lf 3195211) (lf 123152148201516))) (node (node (node (lf 9463472261) (lf 139646433263680) (lf 9463472261) (lf 9463472261)) (node (lf 35737416605713) (lf 114360215797796) (lf 35737416605713) (lf 35737416605713)) (lf 15101313184) (lf 119852807585799)) (node (node (lf 5435957257) (lf 82472499068936) (lf 5435957257) (lf 5435957257)) (lf 1597507) (lf 2023603) (lf 9328967780)) (node (node (lf 88520954929301) (lf 7305658327697637818380) (lf 88520954929301) (lf 88520954929301)) (lf 114912724082829) (lf 3326231) (lf 112155286831148)) (node (node (lf 12013838499) (lf 90170020102166) (lf 12013838499) (lf 12013838499)) (lf 52232641470487) (lf 3539291) (lf 4832362548))) (node (node (node (lf 1630343) (lf 954875279242330188) (lf 1630343) (lf 1630343)) (node (lf 169328347856916) (lf 7674728333653995716650) (lf 169328347856916) (lf 169328347856916)) (lf 61029808136231) (lf 117656804573236)) (node (node (lf 10134659219) (lf 7305658325498614562824) (lf 10134659219) (lf 10134659219)) (lf 97926681079912863791333380) (lf 17114783959) (lf 981868287690637336)) (node (node (lf 2214813717) (lf 84672327663636) (lf 2214813717) (lf 2214813717)) (lf 14027448523) (lf 3211559) (lf 6845693996)) (node (node (lf 1368103) (lf 7453205266386399789082) (lf 1368103) (lf 1368103)) (lf 122610245066907) (lf 3285391) (lf 116556286296116))) (node (node (node (lf 1663115) (lf 116555078467668) (lf 1663115) (lf 1663115)) (node (lf 9076653869361651925142) (lf 936856486981271620) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 129207784521898) (lf 6711476231)) (node (node (lf 5704687637) (lf 107761266884616) (lf 5704687637) (lf 5704687637)) (lf 98531217821735768159698950) (lf 140204243271902) (lf 954846690597830680)) (node (node (lf 6375596055) (lf 91269397528596) (lf 6375596055) (lf 6375596055)) (lf 14027448525) (lf 3277119) (lf 116554944118828)) (node (node (lf 1515697) (lf 8191246166121964421146) (lf 1515697) (lf 1515697)) (lf 69825364451407) (lf 3219847) (lf 1053942375476887606))))) (node (node (node (node (node (lf 286725) (lf 954863183272247350) (lf 286725) (lf 286725)) (node (lf 10994736874783047434250) (lf 7305658338692754096160) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 123710025195735) (lf 3506559)) (node (node (lf 79174300680324) (lf 981902373356781654) (lf 79174300680324) (lf 79174300680324)) (node (lf 12416630936) (lf 13289062470) (lf 12416630936) (lf 12416630936)) (lf 827437) (lf 112156897542151)) (node (node (lf 116558232961156) (lf 130851011411976) (lf 116558232961156) (lf 116558232961156)) (lf 963883583311200390) (lf 3187075) (lf 83570937593880)) (node (node (lf 10671579287) (lf 7231916391796985692180) (lf 10671579287) (lf 10671579287)) (lf 1008921229322190992) (lf 3506497) (lf 1008923970718318636))) (node (node (node (lf 1597579) (lf 8053653568) (lf 1597579) (lf 1597579)) (node (lf 7449600047) (lf 91270471270436) (lf 7449600047) (lf 7449600047)) (lf 9371954918370892693662) (lf 83571944390680)) (node (node (lf 1433759) (lf 8053899364) (lf 1433759) (lf 1433759)) (node (lf 12819292319) (lf 111063962566726) (lf 12819292319) (lf 12819292319)) (lf 1958097) (lf 119856096378970)) (node (node (lf 118209782210711) (lf 828747003226963980) (lf 118209782210711) (lf 118209782210711)) (lf 129207314768067) (lf 3162383) (lf 918834384642424876)) (node (node (lf 88521290481808) (lf 6272586621870053474326) (lf 88521290481808) (lf 88521290481808)) (lf 1744981) (lf 3375445) (lf 128649974808620))) (node (node (node (lf 11074183301) (lf 116556286296136) (lf 11074183301) (lf 11074183301)) (node (lf 1466419) (lf 12349390886) (lf 1466419) (lf 1466419)) (lf 7181492323) (lf 6845464587)) (node (node (lf 10805715085) (lf 84671522357256) (lf 10805715085) (lf 10805715085)) (lf 13624713411) (lf 2023543) (lf 139646433263627)) (node (node (lf 6789122479188201341064) (lf 891813890684928012) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 112713499443340) (lf 3277083) (lf 6711410732)) (node (node (lf 12013887651) (lf 12349259798) (lf 12013887651) (lf 12013887651)) (lf 999917328870719638) (lf 3440993) (lf 6711476276))) (node (node (node (lf 10268778629) (lf 8634085144969901506636) (lf 10268778629) (lf 10268778629)) (node (lf 11437512784544503578646) (lf 12349472816) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1925227) (lf 9060679732)) (node (node (lf 14161207443) (lf 7231916385199915925512) (lf 14161207443) (lf 14161207443)) (lf 112163408068740) (lf 25233924214) (lf 83567715975192)) (node (node (lf 156132798840852) (lf 87970862596116) (lf 156132798840852) (lf 156132798840852)) (lf 14966972619) (lf 3162411) (lf 963882476215304236)) (node (node (lf 12282290339) (lf 7674593216869081333786) (lf 12282290339) (lf 12282290339)) (lf 120410617757850) (lf 3391859) (lf 119853479051316)))) (node (node (node (node (lf 286739) (lf 981884781036519478) (lf 286739) (lf 286739)) (node (lf 26941055131685) (lf 7305703374689027883040) (lf 26941055131685) (lf 26941055131685)) (lf 123710025162911) (lf 117656804573195)) (node (node (lf 253963) (lf 117655798054998) (lf 253963) (lf 253963)) (node (lf 1466539) (lf 13960151120) (lf 1466539) (lf 1466539)) (lf 69826438291535) (lf 963886877550231636)) (node (node (lf 47830433718291) (lf 6272559594774731063308) (lf 47830433718291) (lf 47830433718291)) (lf 44535120437257) (lf 3449251) (lf 4832264236)) (node (node (lf 1318945) (lf 855785094202769428) (lf 1318945) (lf 1318945)) (lf 6107619411) (lf 3162439) (lf 1144031961552699436))) (node (node (node (lf 7158066364012550996100) (lf 117654455763008) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745452199) (lf 855785095276511268) (lf 11745452199) (lf 11745452199)) (lf 193520556818512) (lf 4832198663)) (node (node (lf 1187857) (lf 6051162634893771505672) (lf 1187857) (lf 1187857)) (node (lf 140200551833775) (lf 122059347443786) (lf 140200551833775) (lf 140200551833775)) (lf 974931) (lf 123154631262304)) (node (node (lf 18143619768341) (lf 8781343810401557757964) (lf 18143619768341) (lf 18143619768341)) (lf 8634058123378647646346) (lf 3293455) (lf 1008906378532012076)) (node (node (lf 123156108083344) (lf 8781343815899115896854) (lf 123156108083344) (lf 123156108083344)) (lf 186922681532436) (lf 3539285) (lf 139646433280044))) (node (node (node (lf 73735) (lf 6845923400) (lf 73735) (lf 73735)) (node (lf 1499315) (lf 7674737338654227218470) (lf 1499315) (lf 1499315)) (lf 6778806309) (lf 9060679724)) (node (node (lf 11879587985) (lf 87970057289736) (lf 11879587985) (lf 11879587985)) (lf 14161633475) (lf 8121147447) (lf 139646433427467)) (node (node (lf 828750302635278472) (lf 122055186694156) (lf 828750302635278472) (lf 828750302635278472)) (lf 6376005711) (lf 3440925) (lf 139646432968748)) (node (node (lf 55528894275619) (lf 114359276273686) (lf 55528894275619) (lf 55528894275619)) (lf 1794139) (lf 3391845) (lf 1008918473160097844))) (node (node (node (lf 106507) (lf 1144026463994675276) (lf 106507) (lf 106507)) (node (lf 105015777091735) (lf 7674737344151785357360) (lf 105015777091735) (lf 105015777091735)) (lf 131407411962059) (lf 100064618659894)) (node (node (lf 1220629) (lf 882806691161735176) (lf 1220629) (lf 1220629)) (lf 47833655337027) (lf 69826438225983) (lf 83569595121688)) (node (node (lf 2214846487) (lf 7231862348601457147924) (lf 2214846487) (lf 2214846487)) (lf 16040845519) (lf 3244337) (lf 112157031759916)) (node (node (lf 1368229) (lf 7453250302382673575962) (lf 1368229) (lf 1368229)) (lf 69825498701915) (lf 3408249) (lf 6845923380)))) (node (node (node (node (lf 1204357) (lf 1008906380142968886) (lf 1204357) (lf 1204357)) (node (lf 3288703013) (lf 936849888300892192) (lf 3288703013) (lf 3288703013)) (lf 122610245099679) (lf 83571943833624)) (node (node (lf 1302673) (lf 1053962166686482522) (lf 1302673) (lf 1302673)) (node (lf 1564735) (lf 107764890763326) (lf 1564735) (lf 1564735)) (lf 17114718443) (lf 116557293076564)) (node (node (lf 84022336846697872777953286) (lf 8781316788803793485836) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 99739700883462732043010058) (lf 3211529) (lf 119852807651372)) (node (node (lf 6509830169) (lf 7453367392674450538516) (lf 6509830169) (lf 6509830169)) (lf 14295916739) (lf 3408201) (lf 119854821228588))) (node (node (node (lf 4630585349) (lf 6845923392) (lf 4630585349) (lf 4630585349)) (node (lf 16040583343) (lf 7674728330355460833316) (lf 16040583343) (lf 16040583343)) (lf 193520556703776) (lf 112155286667275)) (node (node (lf 5435957261) (lf 7453115184498247565320) (lf 5435957261) (lf 5435957261)) (lf 175926223028272) (lf 1666396739890462770) (lf 123153356161035)) (node (node (lf 1261025489527685140) (lf 87970325725196) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 5167996941) (lf 3227927) (lf 100063611633708)) (node (node (lf 3422871587) (lf 6493992586751244533782) (lf 3422871587) (lf 3422871587)) (lf 117112082825364) (lf 3359067) (lf 918834384642424884))) (node (node (node (lf 1122439) (lf 128650914381896) (lf 1122439) (lf 1122439)) (node (lf 1466515) (lf 122056931524646) (lf 1466515) (lf 1466515)) (lf 61029808365607) (lf 139646432804875)) (node (node (lf 1812127763) (lf 7305649318299359805448) (lf 1812127763) (lf 1812127763)) (lf 55530505183301) (lf 7986798679) (lf 918817891967926296)) (node (node (lf 14698143899) (lf 82473304375316) (lf 14698143899) (lf 14698143899)) (lf 6375989319) (lf 3195173) (lf 119852807815212)) (node (node (lf 10773132750418740527108) (lf 6272613645666841002010) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 1558297154224209946) (lf 3391851) (lf 1144026463994478644))) (node (node (node (lf 1155211) (lf 981901273710936148) (lf 1155211) (lf 1155211)) (node (lf 135802505322663) (lf 122057602613296) (lf 135802505322663) (lf 135802505322663)) (lf 130857656139978) (lf 9060679744)) (node (node (lf 5704458261) (lf 999900281473581064) (lf 5704458261) (lf 5704458261)) (lf 56630687899719) (lf 140204310388959) (lf 1143997876692123672)) (node (node (lf 4228112411) (lf 828753600833699860) (lf 4228112411) (lf 4228112411)) (lf 12396576851988690042896) (lf 3424565) (lf 963886874261880876)) (node (node (lf 1450149) (lf 855785094605422618) (lf 1450149) (lf 1450149)) (lf 69825498701855) (lf 3506553) (lf 128649974825012)))) (node (node (node (node (lf 1335431) (lf 1144014369366769718) (lf 1335431) (lf 1335431)) (node (lf 4228259887) (lf 107762877497376) (lf 4228259887) (lf 4228259887)) (lf 9371954918371161194702) (lf 981868290710913048)) (node (node (lf 1695883) (lf 123152148234336) (lf 1695883) (lf 1695883)) (node (lf 69823350956079) (lf 8781541999571487998020) (lf 69823350956079) (lf 69823350956079)) (lf 17114718383) (lf 117656804704342)) (node (node (lf 100615582834835) (lf 7305586270103599759372) (lf 100615582834835) (lf 100615582834835)) (lf 129206509478091) (lf 3178765) (lf 8053489708)) (node (node (lf 53330676293649) (lf 8781559987581718446100) (lf 53330676293649) (lf 53330676293649)) (lf 14430134419) (lf 3244363) (lf 1053965465221333036))) (node (node (node (lf 10000343173) (lf 1144042956669141056) (lf 10000343173) (lf 10000343173)) (node (lf 1369121227842879504) (lf 122056797306916) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 123709957996704) (lf 119852807585803)) (node (node (lf 3288604689) (lf 6125012661583527231496) (lf 3288604689) (lf 3288604689)) (lf 4765294659) (lf 1859795) (lf 128649974808587)) (node (node (lf 84122774184073) (lf 828755799320117260) (lf 84122774184073) (lf 84122774184073)) (lf 112713566560397) (lf 3408153) (lf 116553870213164)) (node (node (lf 15235063971) (lf 91269531746326) (lf 15235063971) (lf 15235063971)) (lf 52232641372183) (lf 3318163) (lf 112155286831156))) (node (node (node (lf 40133852209157) (lf 963882477154910284) (lf 40133852209157) (lf 40133852209157)) (node (lf 169328347742228) (lf 107763548586026) (lf 169328347742228) (lf 169328347742228)) (lf 65427854647335) (lf 123154362794036)) (node (node (lf 10403094675) (lf 7674593206973476683784) (lf 10403094675) (lf 10403094675)) (lf 117111747289283) (lf 17114783927) (lf 1008889885857513496)) (node (node (lf 2214813709) (lf 6125039689778361270292) (lf 2214813709) (lf 2214813709)) (lf 14027448519) (lf 3227943) (lf 128649974579244)) (node (node (lf 30239724199971) (lf 87971265249306) (lf 30239724199971) (lf 30239724199971)) (lf 122610245001371) (lf 3309935) (lf 981902372551442484))) (node (node (node (lf 1155085) (lf 1053958868151599188) (lf 1155085) (lf 1155085)) (node (lf 9076626847213796245654) (lf 13154844740) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 876645) (lf 9060515912)) (node (node (lf 117108257235091) (lf 108860778528776) (lf 117108257235091) (lf 117108257235091)) (lf 963883583311200390) (lf 140204243271870) (lf 963853889852588056)) (node (node (lf 6375858207) (lf 8781397857995132813332) (lf 6375858207) (lf 6375858207)) (lf 15101206733) (lf 3309887) (lf 1053958868151468076)) (node (node (lf 1450121) (lf 8781541976481743814682) (lf 1450121) (lf 1450121)) (lf 69825364418639) (lf 3416479) (lf 100063611715638))))) (node (node (node (node (node (lf 155659) (lf 954863184614424630) (lf 155659) (lf 155659)) (node (lf 15772016811) (lf 91270202834976) (lf 15772016811) (lf 15772016811)) (lf 140202833862875) (lf 3539327)) (node (node (lf 918813498284261508) (lf 981902374564741206) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1564851) (lf 999907981276201030) (lf 1564851) (lf 1564851)) (lf 630829) (lf 112156897542155)) (node (node (lf 116558434312324) (lf 5534689831825006821388) (lf 116558434312324) (lf 116558434312324)) (lf 44535120453701) (lf 3195139) (lf 1143997876692353048)) (node (node (lf 14966579355) (lf 7453277320681902964756) (lf 14966579355) (lf 14966579355)) (lf 1728595) (lf 3522881) (lf 117654455762988))) (node (node (node (lf 1335443) (lf 112156897542208) (lf 1335443) (lf 1335443)) (node (lf 11879702699) (lf 7305676355290286866468) (lf 11879702699) (lf 11879702699)) (lf 9371950412022486253726) (lf 1143997877296545816)) (node (node (lf 1695903) (lf 128650914381924) (lf 1695903) (lf 1695903)) (node (lf 17114325175) (lf 114362497499206) (lf 17114325175) (lf 17114325175)) (lf 16040730801) (lf 119854821228555)) (node (node (lf 6715326495144419672198) (lf 7305604284502109274124) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 8043708269824413548682) (lf 3211535) (lf 954863182198259756)) (node (node (lf 1008894837821472912) (lf 7305604289999667413014) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 186922681647172) (lf 3391829) (lf 8053882924))) (node (node (node (lf 13221666949) (lf 117654455763016) (lf 13221666949) (lf 13221666949)) (node (lf 3691421747) (lf 7305793449980110340134) (lf 3691421747) (lf 3691421747)) (lf 15772442819) (lf 128649974349831)) (node (node (lf 11879456909) (lf 8781343808202534502408) (lf 11879456909) (lf 11879456909)) (lf 14161584323) (lf 8523817079) (lf 9060679782)) (node (node (lf 720660063086346376) (lf 12349177868) (lf 720660063086346376) (lf 720660063086346376)) (lf 114362968211596) (lf 3293467) (lf 6845628460)) (node (node (lf 15235113123) (lf 107762206408726) (lf 15235113123) (lf 15235113123)) (lf 1108007568553951382) (lf 3490145) (lf 128649974579252))) (node (node (node (lf 10268844169) (lf 112157031956556) (lf 10268844169) (lf 10268844169)) (node (lf 11437512780695877238806) (lf 7305793455477668479024) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 7449960523) (lf 8053489675)) (node (node (lf 12013756563) (lf 7305703361494888349704) (lf 12013756563) (lf 12013756563)) (lf 116561454579844) (lf 25233924214) (lf 981868287690702872)) (node (node (lf 156132798840844) (lf 8781370836397368541204) (lf 156132798840844) (lf 156132798840844)) (lf 16040714443) (lf 3195179) (lf 981896874993221676)) (node (node (lf 12282355879) (lf 8191102050933888303130) (lf 12282355879) (lf 12282355879)) (lf 1826911) (lf 3506547) (lf 119853613269044)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981884781170737206) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055131661) (lf 96767761055776) (lf 26941055131661) (lf 26941055131661)) (lf 140202833862863) (lf 123154362793995)) (node (node (lf 81605370723245044590002182) (lf 1144031961552814166) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1400987) (lf 999913478834339920) (lf 1400987) (lf 1400987)) (lf 69826438291503) (lf 1008922873824018516)) (node (node (lf 30238650343447) (lf 7231790286609372577804) (lf 30238650343447) (lf 30238650343447)) (lf 1477224663142154308) (lf 3514795) (lf 112155286732844)) (node (node (lf 4362346527) (lf 12349243412) (lf 4362346527) (lf 4362346527)) (lf 5839151171) (lf 3227975) (lf 1008926169741606956))) (node (node (node (lf 872488965) (lf 119853479051328) (lf 872488965) (lf 872488965)) (node (lf 16040452267) (lf 12349374500) (lf 16040452267) (lf 16040452267)) (lf 193520556818464) (lf 9060286508)) (node (node (lf 1140957193) (lf 6272523563778688778248) (lf 1140957193) (lf 1140957193)) (node (lf 140200551833759) (lf 122059750096976) (lf 140200551833759) (lf 140200551833759)) (lf 974899) (lf 123154362843232)) (node (node (lf 13745439023113) (lf 828750301761896460) (lf 13745439023113) (lf 13745439023113)) (lf 8634058124478159274122) (lf 3326223) (lf 100062269456428)) (node (node (lf 1335331) (lf 7305631311597431685142) (lf 1335331) (lf 1335331)) (lf 14295908548) (lf 3359063) (lf 128650914381868))) (node (node (node (lf 188423) (lf 128649974808648) (lf 188423) (lf 188423)) (node (lf 12282388643) (lf 108862791794726) (lf 12282388643) (lf 12282388643)) (lf 6778560549) (lf 8053424139)) (node (node (lf 14027071633) (lf 6272631650169745866760) (lf 14027071633) (lf 14027071633)) (lf 15235375299) (lf 8523800679) (lf 83566373732376)) (node (node (lf 1269787) (lf 6124994653782087483412) (lf 1269787) (lf 1269787)) (lf 7449747535) (lf 3490077) (lf 112155286896684)) (node (node (lf 29140078338053) (lf 122055857782806) (lf 29140078338053) (lf 29140078338053)) (lf 52232909840411) (lf 3359079) (lf 112156897542196))) (node (node (node (lf 221195) (lf 1053954471044661324) (lf 221195) (lf 221195)) (node (lf 135802505339063) (lf 108863462883376) (lf 135802505339063) (lf 135802505339063)) (lf 131407411962027) (lf 117656804573248)) (node (node (lf 3556941843) (lf 891813890416492552) (lf 3556941843) (lf 3556941843)) (lf 56629748359235) (lf 1720444884563640414) (lf 954846689523990552)) (node (node (lf 4228128799) (lf 7305649324896429572116) (lf 4228128799) (lf 4228128799)) (lf 1712209) (lf 3309873) (lf 1053954470104891436)) (node (node (lf 1450151) (lf 828759098794573850) (lf 1450151) (lf 1450151)) (lf 53332690001999) (lf 3424633) (lf 128649974808628)))) (node (node (node (node (lf 1335429) (lf 100062404050998) (lf 1335429) (lf 1335429)) (node (lf 3288702989) (lf 12349341728) (lf 3288702989) (lf 3288702989)) (lf 140202699612319) (lf 83571943997464)) (node (node (lf 1433745) (lf 119854821310554) (lf 1433745) (lf 1433745)) (node (lf 35738356211759) (lf 108864402407486) (lf 35738356211759) (lf 35738356211759)) (lf 16040943823) (lf 116556286296075)) (node (node (lf 84023517438318590189256710) (lf 6051207673089068548108) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 99740291179273090748661770) (lf 3227913) (lf 123151745187884)) (node (node (lf 4362346513) (lf 107762072190996) (lf 4362346513) (lf 4362346513)) (lf 14295916691) (lf 3424585) (lf 1144034160575987756))) (node (node (node (lf 2483134469) (lf 128649974808640) (lf 2483134469) (lf 2483134469)) (node (lf 8781505959783715651750) (lf 7674737337554715590692) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 123710025113761) (lf 116553870049287)) (node (node (lf 2214731785) (lf 76974940848136) (lf 2214731785) (lf 2214731785)) (lf 175926223028256) (lf 2023651) (lf 1144037459715145824)) (node (node (lf 1261025489527685128) (lf 6272631652368769122316) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 5436448781) (lf 3277079) (lf 1144014369366392876)) (node (node (lf 6644097059) (lf 828752501456273430) (lf 6644097059) (lf 6644097059)) (lf 14295793812) (lf 3391835) (lf 100062269456436))) (node (node (node (lf 1237127) (lf 954875277900152908) (lf 1237127) (lf 1237127)) (node (lf 29140480991253) (lf 130853024677926) (lf 29140480991253) (lf 29140480991253)) (lf 56631493189671) (lf 9060220980)) (node (node (lf 3422740499) (lf 7674584199774221926408) (lf 3422740499) (lf 3422740499)) (lf 55531042054213) (lf 7986798647) (lf 954846689523761176)) (node (node (lf 14698111123) (lf 8781325800401094754324) (lf 14698111123) (lf 14698111123)) (lf 7449731143) (lf 3227941) (lf 123151745351724)) (node (node (lf 10773348923200854310916) (lf 828750302701420570) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 1558295504352788506) (lf 3441003) (lf 981901273039798324))) (node (node (node (lf 1269899) (lf 981901275053113428) (lf 1269899) (lf 1269899)) (node (lf 7010591510958326464662) (lf 130853695766576) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 130857656139946) (lf 8053587979)) (node (node (lf 46732801155093) (lf 1071957875511640072) (lf 46732801155093) (lf 46732801155093)) (lf 98530627489893313900199942) (lf 140204310257855) (lf 918817893578801176)) (node (node (lf 6375596059) (lf 7231871355800711905300) (lf 6375596059) (lf 6375596059)) (lf 12396644407632502292496) (lf 3522869) (lf 981901273039798316)) (node (node (lf 1515685) (lf 107762474844186) (lf 1515685) (lf 1515685)) (lf 52232909938767) (lf 3539321) (lf 128650914381876)))) (node (node (node (node (lf 1597575) (lf 1053942376416755766) (lf 1597575) (lf 1597575)) (node (lf 7449485359) (lf 108862389141536) (lf 7449485359) (lf 7449485359)) (lf 8265145767599913156766) (lf 1008889888475185176)) (node (node (lf 1302663) (lf 1053965465221365856) (lf 1302663) (lf 1302663)) (node (lf 69823350956063) (lf 114362363281476) (lf 69823350956063) (lf 69823350956063)) (lf 140203773485263) (lf 117656804851798)) (node (node (lf 100615985504407) (lf 82472767504396) (lf 100615985504407) (lf 100615985504407)) (lf 120410282221763) (lf 3195149) (lf 139646432870444)) (node (node (lf 87046201075363972919787536) (lf 114359142055956) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 14698569923) (lf 3293515) (lf 123153356161068))) (node (node (node (lf 10000375941) (lf 112156897542216) (lf 10000375941) (lf 10000375941)) (node (lf 1369129474381430800) (lf 96768163708966) (lf 1369129474381430800) (lf 1369129474381430800)) (lf 123709957996704) (lf 6711246855)) (node (node (lf 5436088337) (lf 6272586614173472079880) (lf 5436088337) (lf 5436088337)) (lf 5033730115) (lf 1859763) (lf 9060679780)) (node (node (lf 88520954929289) (lf 828759097855049740) (lf 88520954929289) (lf 88520954929289)) (lf 114912724033677) (lf 3490073) (lf 117653516058668)) (node (node (lf 11476983971) (lf 6494019608349008805910) (lf 11476983971) (lf 11476983971)) (lf 12618104422856248672326) (lf 3342687) (lf 119852807749684))) (node (node (node (lf 40133852274697) (lf 963882478497087564) (lf 40133852274697) (lf 40133852274697)) (node (lf 1499191) (lf 7674737340853250474026) (lf 1499191) (lf 1499191)) (lf 13208400242012121219142) (lf 6711312391)) (node (node (lf 12013707411) (lf 91268592222216) (lf 12013707411) (lf 12013707411)) (lf 117111747289221) (lf 16577650871) (lf 83569594957848)) (node (node (lf 1812111373) (lf 6272613642368306118676) (lf 1812111373) (lf 1812111373)) (lf 14966989007) (lf 3260711) (lf 8053653548)) (node (node (lf 10846928735012479320070) (lf 7305649328194964455450) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 122060489244874) (lf 3342703) (lf 117654455762996))) (node (node (node (lf 5167751181) (lf 116556286427220) (lf 5167751181) (lf 5167751181)) (node (lf 9076653869361651826838) (lf 999906881764573252) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 876621) (lf 6711476235)) (node (node (lf 117108257235077) (lf 111059801817096) (lf 117108257235077) (lf 117108257235077)) (lf 113263053914246) (lf 140204243140798) (lf 981868288362102808)) (node (node (lf 10805829783) (lf 6494019607249497178132) (lf 10805829783) (lf 10805829783)) (lf 123709085556881) (lf 3350935) (lf 116556286296108)) (node (node (lf 1515657) (lf 8781587012478017601562) (lf 1515657) (lf 1515657)) (lf 69825364418591) (lf 3359103) (lf 100062269603894))))))
set_option maxRecDepth 524288 in
private def p16932 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2c8224fc49f09f52c6e24a8478846b062c11a4b11857a0bda24bc49701552b4616382e6846b08d45684ae586d20c12562c02b05c9180623d844903b117f656a81d88bf714242b8457b8b9215ea17cc2bd05f117e621b81aa8be3136c27d45e989f208d415845b38b6612d22f3c0c90bcb0cfc04342c98202009c0ec42c785920b1c26145e389b6102c27d427f8b8e10b213bc277097609fa2f0c331010d00ee01d80c300d10fee0be83fa8b4300642d0452580da14922efc0510bc90d8e0b68b1e85970b2c1b1400d843a0032295c16d0a5517760b68b1a8bb70d2c5ad45d980da2d62031c04d00c50186026806083bf01440ef408180da02020a8c06f02a10be602982f8862f01cc18b42f780a60bda17dc05305f5078e02881e28237013c08d4117809e045a08cc04f023104560278114862b01cc18a420580e208122d8c5f10b61165e2f885968a9717f42a5400f8bd2003a2abc5e90aad17262fc8b108a0717e428145898bf217622c3c5890b0d15de2c485768aa316242a845c78b92171a2d9c5c90b6516ae2e485aa8a9f17242a745d38bc2174a2ccc5e10b31142630085088b9f18042e7457f8afe177a2dfc57f0b7d168e2bf85a28b7b16f42ee45538bb6154a283c5fb0a0d15562fd8554896b179c25a45098bc612d2007c509001d141e283800e8a07140c0074ab980f22b92116c07904590cb602d8ac4864f01ec193408b80ea022a194c07b06510c0e03d832c83d301640f4420b80f2082a043c075010d021603a8084811301d4044412980ae04a2074c07701d1056603b81588603016c18042fd80b60c0a0bfc2cb05f904ee02c8ab8824f05fc02b813b024d2cfe223802c964b02e459f45a1805607622bdc5a106ed0fee2bd8b2502360fec29c857d054115ee1fc83f70af60a82182c05b06092d9e0c1842696cb108c2128b6387320f92599c4950a0115f62de857c8a8317e42a0452b81a604b408a40eb823a03aa034c05500d1078602881e0811f14ac0474525966602021bac08f06ea1492120c24101552d8614182788b3717ec2cd4b5f80f2089c055432b80f60caa56cc08f15b2045a5aec23509450cbe03d832e800b09840024b59805e0202296c08f0a5a16f42ee849286930d2402682c116b12d6e0268b5986160be22afc55f011d2d5e11784a28a5f14bc0474b118a4a023a2f2cb1103c115ee2bd808e8ac317f42f284b48a47148c2b04b29809a00cc0304b1b826202dc10d8004801b0acc11f4005809a2ca42de856103be00340028b1a9653013428d8539165115ee29585db0af52c56007808f162a141a2c5c5e90b15164e2bf859296672ccc04745278a4e023a5aac38d07d20f4a5a9c3e91145080e03882028a4716f42914b518bde160a5a7c38b0a1d2d3656e842e8c07180c2dbc5fd0b6d17be2f885ee969714b404745a78bfa169a581cb0304b12d261be84aa968f13441f884f2968b121441b4b4383e20a025a0c0c5164117fe30085ff160d2cbe0618b2e9587025404d8ac28acb17e42b2455d8bd2157228bc5e90a2d2cfe0288b3e964b013c0478ad90235147e58184e48283147c592823c807b00f40a04b3f8062018259ecb0509c92cee2fd851e96732b042e54b37843e14122b3c5fb0acd15a60288568966b01d40648084966714942fc851c966302cc109823c965f01d401d80848a5314a4047458f8bd2163a596c50b04792cae1b284268ad306cc0f04505811e1494282856904792ca6030800302292c9e28f8b258bf615aa591cad9011d15be2b7808e8a6b17a429a4ad98a6a17a4294456f8a562b6408a450b8a1615ba590c075158514c62fc8530963f013c01980b702622c5e0308b0f811e2c3c28945458bb615122accb170ab12c762fc85588b1b17e42c64b158bf6149a2afcb150a59049e06d81268a6f14dc2ed855e963704540308b198a622c5e2fc851295a701ec5694b1583be2c4e28585608bab17f42ea4b118ac2023c285852c961f17e42924ac3807e02120e1c4c7158507060e081c30985143e1d485ab09ce143c2fa45118a2217fa586c195085d2c2e090827c961313242714b07898e13ca582c25b160717b42b9c5fd0ae514362f7850d0b060ad22d7c5af0a2314442f584e6960308e415a43758a0a16841ba4aff89aa0bd41df4afd81da096a57dc4b304b52be626384e68b5310bc1c485c50b520ea257bc4d309e52bd60cd82b68af318042bc4af383320ada2bac575056e14342c14af1848e096a577c2f5155516a62f885a88a7f143c29f45b58c0216d2576c3bf0b4a2bae30085ae95d317c42ba4ae7804e00a42254ae5838e08bc105422d845a082a571c32306812b862718adf885a2b762f785f10b892b6e1c483a695af08f42ac85f90ad12b3e5678ad707910bfe02d82fe82830154065814100d12b662ed853695af060c56784db08452b560dd81bd09850d8e02d836305fd0bf602d836305f92b4e1b2832e95a30db40554acf8306107a566c3ed08610f2e04981ad813e06aa0d4c1ad012a06a21e2c3cb09720f12565cac907892b1e03d82c5158d2b261ae842180b60b0c17f441d8842029c20e4ac786720d6c1934ac586ba0bf22e6c5fd0b992b0e27284f10bd62b0630085fe957f132c27340e981d2056255ec4cd09cd2aee1ca839700592ae60df822d03d12ade1f48ab5871a0f42559c2f5061d) (q (ReplayFast.packedGroup 6 0x6ac28b895d12e6253c4bc890b016e05b44be8351005e14940ae820f12b20a3c4b8451780ae012c28b89571316259c4ce89150172086c098816d00e60d440178b168a2f015c02a804b06ae243445a896312a6261c488813102da01b40178516921b116c11183570142015c025801d00e60b042cf846508d2082c4a8890d12fe257c01780af026205b428bc0610a2e2f7a004c0090442027c54885f91519002602b8009138a04c450b40098442028c049805b00b2015c02a804b029a18943048a85138a29145468a17061205b41c280b714fa13a425284a9067217ac5498a6515162b041ab822308b60b045df800500122d1c17d496f95be13a227bc30914f5088602d84f704422a1230ac1f712dd08865fc822109ee18545674bf397e627640af893097e705845d7c15b124d2b3e18680a3013e016c00f801117e62a6c32bc41f173a0b9a30ac09f012618540d3c143034d18565fc84f706e6016c30a8a1f00b6015c32b89c88ceb007c00882e48caf195c2f684e9033219d24b0c4b3095e0efa32bc16d025603b42b9865704ba096c594824704962eba32bc1990cad1856076822117f213dc5f886250c36132c27485ed0bd615cc575861504b612cc1df422197f20884095860517e1188609889548c27016c02b89af025e2582110cbf9061a13dc02d801f00220884309862105ce2a6a310c0a300b6015c02a839117e6051c5ce8ace8c27184c3104bfd898e13ba309c4850c252fee191847484432fe418684f706e20dcc5fd862509d217b42f585f50b4e2b042e3842f01da0eb430c83b900b6016402b89c9149e23bc5f68627098a137c11084f297f7016c00f801102862a6c50f82e700b60164527805713920ee4050809f11de2fb426f822105622a5a5fcc4f717ef015402d88fc97d30e4c20f4be7969a13a227bc3070616015427b88fa96d7027c5b5466d803e004417344f7803e004427b82e68c17028404f82b089ef0c2c1b8837306de028c04f805517e623cc30588ef083e2e7427b8be70cd914b602c805511be012c4828ab1044614b2336c05900aa237c02b88bb00360044080812b0286233433688f909f229e60fd84aa8cdb098411082f50cd913de02c805511be015c45d84dd09ea13dc5588bf711f123be26d8bec8c17016402a88df00ae22ec05180a1013e006c0088be9084a108c26f83b9173a04040958143119a088415888f88443012c13082210c160462326c64d0cca074435f410f8b1a23ba085c10f02162c522c6c30b061a29e217bc5130b1a0bda5fbc2610cd92fd61858a8697e7016c02a890306162aa25f8c05b00ae0c2c4e48131143d2ac602d8055120a116c47e4a99813e016c02b89cd154e098422d8a990bd22ac25f4c0a3013e016c02b842517d2108a5f7c05900ae015446f89bd0262281a5f6c05b00ae0e441e44beb80aa240a5f4c3990791181604f8093034d09fe13f86048c0f161c3034bd18ae6096a32cc65917a12f9e02c8057054e093414046178c46185c17a861a8b6713542d98afe8b832bac2e04009843600225f2c21b0bbd2f8e0d8859d844607822c5c58b0b392f8626e84fc97bf087c05985288b3f0c5c24885bd0b3d2f760b980d502352f6e027817b16952f66062808487370e6c5ebc2cf09852f560cd8b7f96fe13a235cc40b08720e4435c83c297a72f4c07980fb0df52f4e37480f50fb12f4630c80fb0c29196607a80f30cb12f3e1c88bcd89be130a5dcc4df078d12b625684af17712f2e26f83c295130fb41e84a8185360ada47bca8111ee0c245444bc987ce10c25e3c0f50b952f0e03d8075004a004c5e14bc5896a16ac1d34bc385ce0d12321c4830c852f0612380f304b52efe1a9852c977b01ec03a837d06852eee1c583a8976f01ec03b8bb697730ea42bbc25b0aee16b25dbc39307c92c6e03d807916352ed61f683d2976712542554bb182be24d25d7cb1902292eb60908391075e0f1c1e48369084108662b9821904b907160e281c709852eae55b83e90b6e170c2174ba980a206c42814ba788ca082a452c0cd030202aa3d5c8a5090a1eaa2ffc5ff0bd509a602b8268974b2dfc55e46038c060f4a134c05b0789098e13184af04d125f610d821f12f92c8e51f8a5701720d4c56cc04f15b1080e10781b3040504660b68b2302312e8e574858297432b0427745cb87120ea2174c5cf0b95041e1cc83e08207041c00a810285c30b8400c82e8973f0fb42174b9d87260ec25cdc3230abd2e661c983b4972f137c13d4b9587e210ba132c247053609925c9c39107612e4626f812104f52e3e19183de971b137c09083c697170fb41ea4b898b8617142d385ef075212b42734b87833610d25c2c25b095e139a5c1c49d01552e062738b7f96a20ada5bec37d08712b2607d81688d732b241d746458d7212143224b7b96ea15325bcc06f00da2dde0cc816696eb17bc273459187160f5a004c0510b22163c5898529001207825b9c07306a617225b8c075018a02aa5b7c32b065e0b141a345f9819e17e2499ca6f11970c2453548b5916a232c0578932916b02dc05888b496db01dc207840701562dae00d815887b70f6c0744b2d82f2098408a455f873210141ef4539965a14e20bac06f00a208840ba855e967f112459f4b6986ba0bfa5adc40f16b3126c27d4b2187160f422acc1b1165215640ef4b1f818e) (ReplayFast.packedGroup 6 0x50c0b681a7127607ec4a0828b043600144a44221801a2fdc004813301da016c02b80551506051408c861e834f058400441438012016c02b8161123900365fb80090c9a12a409980b70062016c030851b0a1605844a0800d12920a2c5d7411988560882085c4df0501035e1098080806b06c40ef402f833210d2004c00907ce0c5401781b30216035c5fb8439013e024c0d3803481af06cc06b805b0bf60f9c02b8aa714de27241a6821b03ee28e421c85d9143e10ac307836281af06cc1f3826900b2015c1aa830b14a6273453981f702f60ef405c800314761834095805d03622f9417780d6805f0c5400483e700ae115c22c802f02320ccc4aa41198012046418a845708b200bc0a183e704d2027c04984691312000c0958131034a2592234c3e70665050e1f38059066625ea08cc45700120c5422c802f07ce016c199899a805f016c02c8057005e266c53789c9149e02e410d817b0286287c0988005152e0a2c32689f902ba252a017c4a50146024c1c2801b00220c2401781430232154c23485188aa70d541f3826900b2015c4de8a57140e0ef40fb821f0c1a0d8c512451981720c2419883e704d2015c02580031362271c0b881f7067e26ec48f80330c2d000e1aa804b02f60ef4306800282330c2450781f70231000e05c821b0b922b64289800300c111a6095810088b3002425283e704d2016c02c8057150a27145228a93077a116c34e445780120f9c134805b00ae015447e88bb077a015402c88df094a2ac434e4333828610ea085c05b021611a44cd431583f6075625481b380b60c5454280b186162a3201ac3e704d2015c02a88cd120222ec21583bd0d3100260588009061600d425481fb1519067e0fd8a7c806b02c4004830b08b2115c01a8333151900d622c845701620024184805900ae067c21d8035143a271c52588cb016e04c40b685dd0436001412f8a950c1613e41458289154627dc52e835708b601bc0d985de833f10dc0a18a90806b185433a400988b2115c004805b06662a12004c0b100ae016c4e484570b1e10dc50f8131016e2a1400481d5153600d4030805700b6272421b8a1f02da04c405b8059149e028c050809f0126012c00f85130a32154c0cf81fb14de086c2ee82b304be2a5c15885e9080e2db455589f916e60574552894b06760c9a0eac05700b6272422b80b10b1e10dc50f8131016e01645278a8506de0b440fb830f1472165401981b1165215cc28a855503f629bc2ee8af1042a07522cdc4df1759163e02d8aa88ad72a440fd8a748163115c22c80b106660c52293c5ff15f10cce22081438286006c0088100862b015447940b188ae2fac30a80b0857b15542b540b1814610dc04f805b00b2015c02a804b003e23f445d88df119a05b432e88b700da02c433a88fb057a12a425288eb1562241410d83570a52149c297852d0b1e166c2bf84eb05f612441dc8465084e0ca41e688ff06660c5232ec0930022021a30bc21b0362084c30b464d8126004404246178a4a020417985210aba078230ac37d08ad184626685978a3e2bc222eca150616284a22bc6110012165c30a830b08ae1abc051809300b20bd422e869914a623bc5f683850672129435b84b708ea295c24586b08c2b165c308800900b2015446f86af08bb1acc17a845d08b61a6427188ef0bd62e8435b45978012015434785970cda185c47d459780121acc30883090d1e165c274445786120c2c02c8a4b08ae114a308c00900b6184430a868f1536185e16b86aa8c2b1844051809f00b62aa41d7839117d11846004860f08b2027c02d805700aa18442fd88fd150a2aa44e481f7017628e40fd8a6f0436176450f8bf102da17741b1800504be0d3c54b85e91555184600486b305a20c3c2ca85990ae617cc271865d095e096a2fdc05b00b2293a2cbc5ed0b4e0eb222cc05b1336042c184800908b211a402c84a5005e264c22b897488d30c2c4cf445982160c2418584591342267c02b8055086e25544b281470262185a22cc9a1172610144cf801f002210dc4cb896505c60cfc5b5891302ba256a22bc45b0d5d06de0db81b50a1109fe27185090bd5042e02a88b8801310a4004805b00aa23f4004810b094a088402c8055120a237c22d85968217088402a890081af086c025852716962f942838b1308ba115c06b80d903be142408585eb09c61892004c22112de002208cc05900ae28fc5358a77138228ac19c8357044629c403983628013185418484690012088400f80110d8e0bd408c869f08a60b9c4778bed0d96131413f84ee88a72a7c2528aa282330d5c24486110612028c049805905ea116c229845914a6292c1c284a9067228fc528821f0cca0464312860517dd046602c8a3f0172015c4de804b0256050c503816d02322c8c12380d90bf6096a30ac0090442016c4b781f70c9a28e22ecc1430c09165e4b786c68a2f15cc12e446980120884234851712de1afc21685c50b2e113c187451780b61852234c00904420c244cf802f8146024c1c283310952129402c802f12ee26644c2835708d2265419d890f00da0f2c28b821303ee25b2234c05912ee116c11183570146024c1c2833101420074160859f08ca11a41058980805f0cc42548339067e00ba28bc057009602e410d8505047a15ac59d85d9121205b4483402f813e024c02c80570096))) (q (q (ReplayFast.packedGroup 6 0x27e07b85ca81272f2c093408781920222030c413020d01660438bb113b9015e3e280fb10850156263806080970b0c1964031837e08b200ec447064211d2006c04301090026221827e800b116c2ce40038146024c02c80570012001400e800300aa00c4184830b137a271c4e682ef03f6247c4e080af001a0e14252833113a2116c0fb89bb01ae148c5f1400d80ae000c0028009003a015418589cd0612271c177891f001a273c21b804a801b015c02a8309138e0c2c4e682ef123e0034025c1611361003604f8093034a015c02c8055137a0c244e381f7137606c41f38269061627340fd89c104360bbc48f80af01da0b8c4e582c106a201cc018804b02562c9428985c9001a05dc5ce8b6b1355015602b805511750046290855703ad00360258b1d03c20bd4008860d0a0603c400640a187160e9a030c51109dd016e0a080d680370a6c29340118d1a0bd434a400d8cb60bd433140038012034c00e800500b2006c185812f0006294c0fd8a7301722c9410d85130a622c740fb8a3b0ab206c412f81e104062a6455740038022002400d812f000a0c2401880d301da016402b80550096000c0a3860900b60184006861b1726102c20286190c4e18741c583a70b4a16d41e883d306a20b040b981170a6614ec283859305f6133c0db815b140d0036004801b025e001402a80ed00ae000c0a386090612016402582f10142292c0cf8a1d119602dc0b6800c8143001417882f50012006c097805501da015c00181470c12007402c804b05de028449a8a07015e07ec5078b250436144c58e85c90226078a050c05501da015c0a3808716d62e7432c408782c2056c4954061800a0c2400480ed15420b8c177806080b70f9c1de82690c35000e02d8011086e09a4004801b025e0014184805914962a840cf80031195016e00480ed002210dc134818d0852001400d812f01a6012c17182ef00c205ec1aa83bd0406016c306866f0a7616fc2748401080617dc2c382b705720a6c14e80b907f5018600280090062007402c8a55129a2ab42b5806d05822c942898ba903ee28f202dc3bd0d3d0046008801b001204bc076805700aa18941e581468023006c004812f01da027c049805700aa004430f81ab028d00460088009003604bc002830b0612034c02c84a900b6232c5258453164a086c1ab845b0a2614c42c48203165a149c249405b800a006c27485f50b8e028c0088009061603b404f82ef0cda2e745c9841f010e0ef44a6816108650046004801b000a0c2c18480ed153e0044336805700b60f14051809f00c10046002801b06160c2454f800901da028c04f801f0022021c1de8657155d021e004801b025e001418580ed00ae015434c861b09d2051c2fa818d0b8e10d2030cb9d11de108a00dc009000a03b402b805500c2006c0a3808705e6188a043c06100aa002407680570036051c30488cd00b2237c00e8005010e097c13088f90142015400480ed00ae051c46689010232110430f40a182da016402a88df01a6028c04f81fb11d6086c05e8ad907720ef45f580a1094a1094275852c8143028404f809300aa056c1588b6d1189021e304816d00aa034c025815f0ade02f4043401b80c20074002800900aa006c4808307069623ec0af81ad029607540bc81b311f107560698055009615bc0368073116e23fc19e865c836701540b9828b118906b602a8005003624041e5834b00b2237c050809f0126097c13088f9056213ac21c85e916da2314037831502e623ac060852c82bf016402a88df0436021a0a5c0550182021e0fd88ea8037024c004800500c206b4069809f0126015400d8011085210dc481817b06aa0ef4101853b0b7e10041e68159118a057c1e788b711fe0cec043406180aa0024095812d119a027c04981a4803b002402a801d00c204bc479406180ae271200ec05511e6007405c80af000a0c2c18481d514c62984177893e803b00240188061036600740ee8057138a0154002800901da015c0a58605086e09a454883bd0c35077628985310a2a0024018800501da016402b8055009605143048333142e271452282e30a5605b40698a8b06a20b040ee433380aa00240768057028a182428985310a2a0014185803100b2012c50a89c3148614ac0b680d3022e0bb417881dd83ba141a101c17b077a045a0eec1dd0b910076002830900b229041858a7b0a26162458e80a100b6015400e84a5095223dc530835708b6087c2b48491174e2962002c05b150a016c0fd8a6f000a00245fb864d04050b8e00f801106722b1c5ce82e284070ccc09780b90062016c2fd8b250a2614542988b3b03ee252c00f801104060cc4172420380b602040af80d7041e080c4ef8291144d0cce02d805713910bbe04980110bc908860bd81148407016c02b89b91462034c5964005800a2fdc004805b040607ec02d805900ae012c49980b91392293c09780d3164a086c28985310a822cb454b83cb086e0a2c55489f902ee01bc2e4811707ee0542101ca9b061a2a9a002c05b000a284c10181fb1419080e004805b00ae00144d780d300b228140768bf70c262c9410d85130aca14c45968a1b0c9a24c45f982910406282208cc42902310036592821b161d001600684410009069e26581438b5e0efa002c64d04420014004805b17e500165fb8009026602dc02d80590c9a) (ReplayFast.packedGroup 6 0x29a41848a6c88bb117446445d98c26176443b464781421e3a313c24f0c4d179e02185e68c87025c04c84a28c7f1e843cb83e90f19189e128802c8c4b0e341fc8afe8c470f9c02a461f89be2c2a06fc0df01c2130a18cc34316de0c6456942b1812e0254158427d83ca09f230ec2c30601186614d82b485b30b6430c461b8132109a30cc2d71081185e154849d09f918161c586048c2b121438e461387160e34439460389061d9a2f2c4830f9516fe24187728b730fe43c2437585ba0ed205fc0bf06e9143e26f850e8b5f120441b45a98f4e12044534589890a11f43d744d981822cda13fc4cd04fd12d626c8247096915be268838d07f2180c279455985ae02822abc4450f45154e57a8ba304b514561b2841e86cf0d9c28a832e8a670fa4217409f81ee027a194c365065114961b783e70859143e1418b0a8a170f9c27f4503897613f2278c19b0571042e090810a88ff0e2c5da4127824e2b2a22cc27709c110de04c841e8807094c12a802c8803089c10540a98152107a1fdc2c506510d8e1c384b306c50fde1fc8bfc86d70dac18243f581da2cf21e5c3f100a90d8e57e83b486570e3420142fb8b020ae2143c2150a310786079825c815b0fc45864061877e16c42dc401f803e0cac030801f0626078414380ad0a1d0a1e26d8b59050d0786030801f0b7e155c28784c70bca139c2fa85c703c2121407c879283c3225407cc3ed016b066421740ad815a12143a4879305f61e22056c3f71129007e2a980ad07260f845be801e815b02b4030843700c2154c05684f107260f842818459029e183c0df836303c21532056c55307260f840aa806100f60c6c1e580b5091615bc2c48489093a131426d80ab015a1fbc3fb87c70fea1f84221858e815b0e4c1f08331029e155c28784e70bda17d42fb854b0ae6171c2c383f50bca03e42a580ad03322ddc579842f057210d410e817d069a085c323852487eb096c12381bf0ff502d603085530662143c295839307c2053c1fa85570bca131c0cc84e70bda17dc2a5858716ee0ae410b864701690fd641e88ab09d217b42a5860f037d0f4e242874886ab0fb41fd430381e6064c1aa406188fa018429940a3849a2f3a030c47d00c2154c0518303058a0b341d7439b87f22222051c31306560f4c24085590f221e643d1819909922eac051878706ce136c143c32f09fe0a1c1cd43d3865616bc26384810ab21e443cc819907da1002195c32b087a142c2d441e1895e07821c2c393075d018623e85330aa6148c23f855906620e4c1f0814f08fa120431f875900c21ea405a8b7d0f3101862b787a30912018422284c90b1e1e1a05ac199098e139c2f685f50bee152c2e38587037e2ddc217843515e603e41a683f5016a0e1200fc50b065200ac00f801907a5183e0768b9c8c1b0664540460b87260124304c045076918161c68774814714040518295092608e4286c50d09c917fe24485fb847212aa2fccadf15f117a612682928bcb2d143a445d98712221a051c32f058a028c03d850105520aac05583810956031c1a345cf81ee0ea2195c35b065516a619785a916dd09fe123827e8b9703dc0db432b86fa0caa2e4c19906a916fe45484850f6116be24087a88b5300645ec45778aee0eb22c7c2f50b1d167e0aa82ab07c212e427f458f8b1e139a2cec5cf0bd5163e2f985d308bd018626d80610b130a2c27f455988fa156226bc24709ae14222b7c50109f612e414583e08ad70a5458045699056121439e45538aa615962b28569090a21f22b4c4810acb1dec23e877c878b0f1455e455989021d122a9c52d0aa611a42abc8a7090a1eba04fc577013d154e29885528aab0df421e455388fa14ce24087a68a6311a4296c5230a571c6c24287ee8483090c120452388fa120438c451b8a361dfa290c36f0117122425540418082022a28dc1d10a33091c12c4515859a2f5a288c47f0a221214241876e8a231e94243886888ff11fc23e84810ed5143e44f84850f39142e1ad843886ab0a6c1aa4503913e120c43244f188a6229a22cc459106d133e23f847d10d50b3e167844a895b066411f449386b60d9c255448b854e11be26e84fe87572bec1d5446981f606da22cc4831051115e1f885a888a7120c43741b7895a06da21bc7ef09061f42219c0fb07510f161238b028127024c1e2442b89b6130a209c19903261c02196c32d09cd100e1fc83d081d703f40754401885e2b7427143d380f60f4c1d743fb87e2220a1e9c2c507a600b21fbc83705f6222a1edc0dd02010f4e06e83b0879f0a6c5d243cb80061a0a051c01f01450f0e269829b09e1028e051832e874f12f425b83c2870b0a7429241b789ce17b42b985a7036d0d8e5bd81be86ab15d45784351833205aa199c2a504f50cb628b85ec86430fb4293431581820dd211fc23f05710b8e1c482e285f706645d542f381ea2d3a134c38904d10bc6222848b08d50bbe16b8ada85c703ec134c4cb0a1d08fe5ba8582845b091c07d8b051579078e4c6899309da26420f0cae904b5077616b899683ab065437641bf833205920dbcafb075106ce1a9859e835b0e645c6419f818208fa06bc03701ad05ee11488a482ef136c35c416185362bda0afc1830bf1052e24386428233061c1ed411388de2ae2078ca5f14b60c2447140c98082076205bc36d045e02aa057c24d04f1)) (q (ReplayFast.packedGroup 6 0x45616e83ae817302e408a48ad8612292234ac4cd0d2919f61f3836f15c118be039806f1351000e001867d090a18ba455c295166521a65fd84bd171d108e1bd8381084521961538886908301b4039892887b30f641b2861a876b2aec1da452587420e7c01641838882060c21c4383870612aa1e4c159052502de03c80b687370e6c45143c7888e112407f439995c614945c7434f87320f1a115c22b07910c561a783148feb1fd4489426f8c4e09ba01bca93145e2a345428037148920f61a180c70df30d0c00683408b5316a443584870f4d16a6242883c8b1316242d445b3871a0fa42d946e7892a13ea365c44305ae2f1235bc12105062e5a2efc16b043a035e06b8b2716610b0e1c88b93062e03fc16183ae8bb70ae411f8581095e2f422d1c4ff0b8e0f9c05a450b8b8616040cd8af50a1610ba2cfc43908820f9c0c68606824b1034092458f856e160e5a88af88ac711f4295451590d21be407d86e68a270e441d745078b4e2eea26cc2b70b02160c2b985ef1709083e264820e883327a44ea89e1134a177445f43bf8fd606643e04377880a2df21abc46911010d261c683f9077d050e265838d07d2050a07fc0fd01fe00b20dec1bd0d5d0b0626d841884e701b435b419f87221b2a0c8c34f09b1018e265858e801313240044053882e167a025c17f00960d0a01dc3dd0a2900de01b803b128d00de0d88005163a144c111803700c623cc35c81fd14c900ee0d880050ac6164c22d827314fa00ec1628a8a807706c400285630b26116c1398a7d008621042ae856d0b46156c111835700a60b041a485db11e62994061803b0182067c1bb85070bbe064450b484188b61912162c043058a0cf41724507807a04fc4c789c50072034c28345db88b62f8c2b185930bb607f447941459082219454d410f821e2a0a08ec11d028922a65a68abe914b0664303489b833610ba093c127075d09a607a826890cb2194553455f81f605921e9c47d07a505be0b8816f0a4d083644d820d12310d6e1c98b93080a157c1ad843f0596024a093c439024e10ea0e4c209039112fe23e875c826f11342b0404f897e12f4359404d809e013409b45f9967e11ea130ca23145a09844db40cd819a06921f9c37107e617e244dc07d041a26cc10989be8113031404442f780862b420d5c06306960bda048c091013606aa30fc1e50c3d225624a889389b613f23c8c48709061e42445c449097d221e24a84fc8667047c1268332892f126424b488585be0ed2441c19316fd1e0e44184850f05203e26484c7101e226a197c34706860b14197480f8992224c26484cd101e132c442840b8816122a437c02900320402434c0f501e61f5a28ac1870a292196420830d11f91d265ad8749015517860168449041212fe191847a84f312fc25b82788a5303740ac42f9817a0be208ac11516322ca2031c30b00c50be610f852884e70d2c18382f8846308c40f4425180620a4a072c25101ca09ca031c0bb00c50b361b282cc86b70ce41ad437781820d3c2f083769083210447d830b153d210618383091201084610886df090e1bda2dfc4850b7d084624284830da9083e584859d0886118a106c20f0422083448d420f922e083c4da483d89061dc241bc83701e603d438848378dae03ec3674125824a2ee2082c03f020920a60d0843e8ff7068421d40a1890a0b5c050442388460274055474f890a1ce21c5c48509061d3a0aec38b01ea0ea202cc05902b91fde01080130201181e303816080eb01ec03a8342845712f43f0409d813a026c03d807704551fd6108820f12d51f463e887f5115a083445847f5841e084446847ef80f201dc15385e88fc301ec03c847a8fa322bc467821311c11f2e1658b69068503be12580ef04b506d60d881b504b11f1e22184d68f87007c1ef441988322d623a4c3830e911ebe37780f30f851e4e24188028f13120c3e9476f890622323a4c1a308810b3616683d9065d197600b8ac48b17092412d40eb872609340ab80ea862f0e4432e42db87da2ff215fc2bf062e162c16d471b87222e32365cb930d8f011c1d746bf95b60e2457646b9842602cc56b435d86fa0d0217ec35d05f9181e3038a80819f10e4067843a82bb244c4ad815d12c9004601b82130022035a1fdc02702010d6e1ad83fa830b00540c246b780e201bc491418580520b92071c0e30309099e027805104cd045e29a800f071e045a359c32307c91ac620383e08d5f01240ec43ad81ea0eb2355c49508ed142e14a850a8d3f030415c469d862611d234cc0fb15e11a56123866e8d1f2d34584468d81f60eb20cfc21f033d04b6096868c81af02cc06b468d82da045a17dc21704320bea341c411087919d607683b08cdf03cc59e466d89362e0a332c07500f60d121e4c07700f60f921b4c2cb16d20d02091c12307920da41e3426f84de130a331c5430a6a2f7232ec4df02420f22321c643095509ce13984c2844f126411384aa820f1014083465b86de2aca050c0a10e81188603d8620884b0d7c212465987ce041a32bc399179908ae5b283e2844f089c11584768c9b28bc4a3821314c906160c281288c430b140164327858a124c19341338266259431088b8822f034c08b41338c9a22ec09989b08c9b04b409788cc8c370b3419345758aea0962269c0950c350da61b482fe84cb134c132461391d2) (ReplayFast.packedGroup 6 0x216e1be8a78903f1b6c5dd86d68ed3064c0b2445388a6207a267c483090a1da2229c4cf08a5207e26788a68fa31e4443047bb8b7e120c242820d0c321c92106c483090a1cea097c20d025e1f422abc557103d1df650e8a21061a233215ec2bd16611d8e0c181a508810536464877d1421019e03381a302991d6e3ad8483071712143b142d587161eea169c2d510fe0b4c16b886a85ab0b5416b885a90f3121443c47a5826e16223cac705090a1b823bec30914251bae45b86ea8ebb2d4c44c45af8f2a121444b42c78a260b1c2d74733861228da34cc30d0616299a2c6c02905cd0b9602482e481632a1405888f2808f011c17345318a6216322cec8d511ae0c1c469458d91ba236418388da8a6314c4186830b148d14c64568a4c89ef239418388e6821f043c29884f711e1155e23e881a86ef0ddc53e45318b1a0c1c476448b88fa1e621bfcbf5151d0dde479830915090d3e26f8121069d0d6e2ce84e4852f2d04042827f86fe1102119c23309f904de09b873284cf085c15c4137899a13942f6857304fe14ac12383c5167a03b413381370d3221f45ce80c50a2104de12384cd167a03b427285ed0ae6121434c877d026e0ec2133c27f091614ac26683c504ce1e9444f82150959099e26684e50bd615e41238267090a19243ce82970eb904de1c3813686330d6c28940198c620df41bb8b7d0346006418c4523951a12a4532450b871a135a13fc53108fa133427285ed0ae61204291855715e2142c13f4893848212aa06cc0d905f117ee1be85fa90a70dcc58a4841832a1d0a2edcad3003d10ae573842a8827121439441d58826075441942a5854a176a1a4c4d106910496092889290530df41a347b7881a20a235cc3b510a50dd60378840822f0e541ba40d981b2045a2f8c21b0d710c5610f831483570c2c0d54355900a11a43db42a386aa0a8a20dc41b0be122c626684c9102d206600f83e28a6314c42b2473390321cbc23e8732903312042428818915f03ec2bb4371972621bc2d74297957a17dc2c385f50b8e13345798199052e0a6411f843506e60dc42824893881a049a427c391022a213607f8b928da71b4c3cc40a9814a02a23a4c2ad09ba0abc3a4449d86d62b9427d42ad855a12745f0482591a203fc1d8443986da10e2092c3910249047e08f82a504ed1f2612c87c9090e1c4a091c4df02450ca6194801e90430d9437c47fb87020dec05542af89ba0abc20884fe8f77231441f475f8f52121c436475b8ef6121c42b474f89122f82379c4870e891b4e243886287371c64234877a85470e6c448427b85460a94055425184a20ec41d782dd01fd09461ca88d101fe0b7c1db40af849a02bc13d825085ef0d0417b83428d8f1b1c1d84681898e0fb457045af833e0b94289448b87a616ba140c3930d0104a60c580aa81c70934153848b0502104407181290526009c10546818c1617f22d7c5af0e8917fe1f888a88b3f0f0c2ff8618880b0df42cf41278722049c5c9434f880a0d3a318c37d08810d6e5cd835a8c3703ec59e45db849a06240c382510501127e0c28002876b0ed442a440f876212e4207423783ce08da1dac3b50e9d103e2ed875e876b127c1da8485071612fc3698631092a103c3ab875b033212542648b09095a17d42fb82390b8e161c2558af306de0a5445743b5893e1a043798759090e120441f884f092a103c4258199076a22c41f38820876b125424f86f3076a224c2cd82950c35103e1be85db16fa12ac20782408ebf185c3a445db88221fea285c3870ce9127e09585db0352142c4288825032604ac50b828509ba0a9c443849e8a171d3c2ed884d09b61eec0c9884b0f8a1d7c079850b0a9605ac10b8758909b064c09585db0352285c14284dd054e122c44383e7097e208642588a9108d1eee24284bf0eae225414a8bd48ebf08fc264884c8bb70ed40bb88e90ebe176c41087390f76132c0e880f30659176e0c98485097e0e2c386849506fa03cc25582390bb523a61da817710462144423819309962afc11f85ed0ae61f14079825d042a1d62471c38d0f8d1ac646883b0814f026405381a48c3721443588822876b186c42184850ea1000e00183b4816f000c05b4525800614921e3c003078d0b0e00182c281ff000c07f426f800609ba120c003048117e600185f88e93000c3a444978006125a336c0030cd9188600186208c4f000c31344038006100a470c00316bd05ee001817a91bf000c5b840ab800602aa016c003005923460018aba8c37215430d8485119f11a4386474f8e9e208a465c1f509551b9607d80f50dc909ee071827a87c314cc2e284cb16e90a4624a8b3309f612e425b83e105221aaa462c4870eb122c624a8b3309f60a5426e86b1974a1ffa1efc495080e22c41ef8b3309721aac14886b090ab21443afc4850ebd186e23487c480331be400c8084818b0df45be8441063203145ec86f90033006456944bf890a12fa24fc47d10a90f6625c861b07b2127a45fc2dd11770b7c2f0442380061acc0aa8b8f06460d7457183810846125c1038478846b000c3598157171e0c8c14885f908f208d41c0884581060d0a16cc84505b221421efc407097a12dc1ef846d1161178600182e50d66055c2f048b9916a130a45bc1990de122d60018b3e9163101c27d48af97922cca01dc03b08e9128615484a109f9)))) (q (q (ReplayFast.packedGroup 6 0x4dc19181c915c60d0c02182e7088e0e7c0a041c9826e072400441e387ce21a20e4c323094a2fec23c84bd051e1aca045c4c7099a0722023c0470116139424285ed0bd61c7c39b87ad0ae62bc4123844301da075e28483870761022e0048485026e0df45de81e315f217dc2c385eb15d62b0404582bd03ae1c8a15ec2bd0b3e1d043a386250e7d0af639587310c4a1ca2045c127024a10241f38241011601520f1c393117e2b8a023c04700120df427285eb0bee2b042c384850e461d840ebc59f0e71011e02381bf890a075c38f4047801204dc02381bf06fa0074255885b11960c040c0c1ef006d011e2428009026e06fc5de837d003a12ac42d824303fa1be418e82cb0482043c3db840d008e20dc2aa818103c5099626584cd0825094e3cd872d0f0a238c3c741d788d21e020e4c4850e6d06fe244805507ce2df20cac2db0d3a2a220b0c72d0e4e1cac5dd847f02b62e7a0a5c39302832fec5c784890c4503ae0cc858e81130114164405b8cba1aba019c5110036016c3e7803310da083c075403381d6016c00d88270066218c0cc84c715f212b42f6876b032a085410b86f7050624e40448a0281d7006c02d88270066218c40084cd078a12b410a876a8067016c00d87cf0066144400d805b01d6083c43640338036016c3e780eb0036016c3e7880110da04dc085885d05c6215c30880ed07622e7424a803281d7016c00d8827098e05844008af90bda17ac2b985b71582052c42e82e310ae14440758b3d04ba12c4259883f0d0e1a140a0886681d71a2407680f30dee03ac1d88861070e12f41fc83f70d3a0f420a5c16110022be412685f70b0e17b42b984c7029609743b582150a1a0ae414a81930d6e1bda0b0c611053603b407d814b10ae21745ce886107f215bc0ad8606829703b407d8b9310ad050626584e50bd62bac2f985d305ea018c57f846306b2123c1ff84ed006a163c286855d05f104b612981c8806712f41ec401b80361444132801b15f217ac56085ed0b6e0584243812d00b6052c38c8787037e00cc0758791071a0fe41fb83d109120502075c39301d60e14363865d0a4900ce57c85f50a7e17b42b9854b098e08440c980f3110608fc09c858b04ba05ac14e8033057a075a148c0f30ed105061898475097a0f1c1d8412d80b61d1200dc12d026e121c0b0805b0282006c38c87990f0e0bac0cc83e111521f441f382908037050402d812d02c2121c38c872f0f0e1a54108814b0c2203b45ce840f0f221d7c1fc801a837f016c3ad871905c61e1a0b0c511025a058424382c7037e083e2758264837f04b4107805b02c2121c16384870f321d7c0cc8af90b1e17b42fa82950a9615cc2db85c7060606fc12d816b029e12cc19a8337151210c432c87d08607093407986b704210bae3cc875f0e5e172445280ed07da2e743e842c780b60b1c3cc872f033213dc44a42c78ebe2be42fb858700b61e643068698841f016c243871882c3050402d812d090e1c640b084df049a0b1a0b0cb9301da016c3978af10ae22b040bb812707ce05843d44141890e0504234875a8283016c38c412d80b61bca085c4950bc502ce17a8a9a80b714440968681090a0024126848300b6099410684cf016606642c78295021617fc3b2410b862e042c3b682eb03b6083a02dc51100b60994004405b8a2204b42418009090a1a0410680b300b60634220843b06de0f9c29382b30506148a02dcaf90bee161c2f58ac10bda15cc2a5858f05720a7411c805b17262e741d883b70eca0c0c3b340b395f217dc2c385ed0ae6152c36a88ab032609740b5858f0572074c0598081053a050202dc0ed04ba05ac0e980b300b50c0e25e832707ee122423a412d89060c0c004812d04c90c0e2b1847d08d22162132c75f02db1374432412d95f217b42b985a70d021d6c06cc0fb04ba113c1d540098012120c24280d90e76234c39284cd09ca04dc2fb85870bea171c1ce84ce81b3002424180d90e4a133427285ed0ae614642fb85870bd615e45608597048e12142268561041a0a6c0b083c304ca18645d2821f077602f429c812c81b304dc3de87b50f9a13340cc84e5174a17d42fb829b0b8e161c1ce87d48013120c06c8137090a1e7434085bf0eda091c24a83df0bc600243b3838d0ec9036657c85f70b0e17ac2bc8ac1098e13ac10687bb090a1e74340829b02c20f1431a86330eda091c1e182650b2e2e941ac81d3039a0c0c004816d01b106562a5819501e6086610c816a8d031214241870e872b0ec436383af030a04020e4c449039104561ca811481c7102c071452185b6148434048d3890a1dca464c719090e1f3a301c7d1090a180a34ec4890d3923162cd8122916f07940e443d987b211d2091cb93033e0e4443781230201052609081488c8f191c3bc465b85a2196a455c6d501e61c3a449c187015506860d081a3092d149619286210a4a0a3c1f245f180222992002c1b10be200123cec4830e4b121439246998e5e121c400448b89161e720a2c4a5028910de04a8436810f022404384408c270c7405544f7852a2e92215c8a1033220e21cec0b503320f9c45582b685b3184c34c84f685a7125458d87fb112508ce16982d884630e7421541e983d208c411948ad830213fa44fc7f512d121f624b84768ebf16fc3af4325805a0c942fc486b888611822a0c54102a1) (q (ReplayFast.packedGroup 6 0x2b24333411988820edc1d885e7158e10ec08c8374819f01bc039859107aa0f5c34b83e7070e0e34350843b024a049c0678b8d034909ae00f85a8846f28044f3845b13f5031e22d8926818701ac055825f00de01c413989eb11be030c063826d04d61062115c06d1591084e00f868b09061b02105c19b173d06ce17681b283af075c2ce830d0e6507be127871c830b046436383db076100860108184839f07ec08741a3834609fa0e4c411115a1a0a0e2c66d015613f411484aa82df0c2c210877c82c3058436881990db905860c98840806300c41a54021804e0084128832682b7056c29940e181c20eda05fc4cb09c617d42e38b9507960fc40b7848f091a02fc21640a5814a0ca20afc44902c1055e14181c882ab00fc14b40e389ba038a031c3610871015e03188430eb21ae416a8331003e0554424885115f201542f684810ae6169c2db8b210f8a015c1a9825d0756073c15f415587ce007c14c8b7d1095018e16a80630ffe208c35c8155080a212a0aac2d5003e018c3ff882302aa1ae2031c85110461ae433d867f098e2be42f585f50bee2b042e3858705aa0cc400f884902ae212c16d829909e60a7c0cc806282af0b5400f88490d722be42f58ac10bda16dc1be88c5071e0fdc1fc8489156a12ac189883c82ab0a64452414788d20d2a0a2c8870ad60502099c717090a1faa082c1cb0065040608083df080e0a2c40c410187be101c27f84b90f8502de17d816a8087010c39a401b8662006a052c01f0bb5027610986e880f3091c0f7404f881e1ee2018c1990e79007e018804f003d014e2818292809f0c8c115804f111611e419281550932125c3fd8844803f00c400f87a5049a01e402982a7055a137423787ef0bd22f843fd82f70232055c336834306820b74041802d058207045b0407980f20df41bd83810952129404e827b0bd2055411b87fa80f30d0c37c80c70c85010e1c2881a803f00c403d831b063e007c1ee80a50086005c03c8336814b007c03d84bb052601e60c58241060e12ac1c0827b0f49010e167801f059a130c12687a48063010c191831f003e0b34146803109860714225403180860c8c18d828f003e0b341448079051a00c402cc4dd0f4900c625b831b06462d5c255837d0062195c3d2403182be0cec018842509c202940c4827704160a0c00b80270202016203cc03100f2100412081fb038a105c0c4841508b1010e144828f07ca0e4c1cf804306860d141be837b05ce005c252843080870a3c1f18b6307ca0e7c57283a107260a245978105084e021437c801700860df41bd815f086202dc0c48417028a051c099838f0de21bbc20d86f50dd6115a218c3e5097a12e41f18bfb09fa082c0528b64884f0a3c1f2839309720a341c082f68847213c11a419d833a1a7c21a43c983322dfc27482950b4617d21ccc2a7049a0f221b6c7df070e0b445cd83990fd50d6e264835b08c10d2e43c8778860f0db427c8b5c84070c1c1a58203077a14ec2c98b108127024c21f40e18206040407083ae809301242fe441b8dca1eba0c0c1fb0301104e17d816b07df15342a78ae90b0a0fbc12e432582ae0c92207c0fb100d04a61af812884271214367412f825e084c44f43fb802e0fea206c00911910c2e50f88cd0616288213ec02d0c4e09f2110c22107610fbe10a82b887c3091c14d8552877715cc2d383ba87b3169c2b980d88777096c25985ce871f211c242875284430e5c25e83b705be0282069c0d304410cde2018292806b086c01a42a3866e0a8c4474389899e1b4a0dcc1b903b10bf60bf82fd0c3a0d021c2c1d10f710dfe2f685eb0b6e2b040ca437989be1374213433785461d7219aca1d143e0c244664327802a163218bc94511660c244a1430386fe23d217cc48503a90bae013801503b10b1e23884a2823b047401641bf89a606fa160c10117390af60ec86af0c110a6635c83ed1091099607d877e8427244c3fa821312fd094e20580ae849f03cc370423590de045a103c099063a0de437c41ef871213545e2404b82fe012c1a241d7946628d4185859c839b21f424b82070c2611d20adc15b16a9011602281d8815f137415380ae8393093c30f41bf96561be20b0c24d116d050624a8bb3110e13ec0c587fa81f307640dc86008143007423b82090059022e168845080c70ae418a8acc808f045c1c98b99110a178201cc44300c5002600481370072011c24280eb01160994272408b826e00241da80a101d617dc2c385f50b8e17ac00481370116094c1ce87210e821d1c39f8247088616ca075c495112a0b0420d82a905a502862fb85870bea171c385839d0e2d022e58d849517f612f425b8235110d011e01c8009026e00de24a837d095607bc085801d0602232c42d80368073022c02384e50bda17d42fb85730b8e161c05080eb090a1e843a6871f0e6e194c32a84ad15e606640778611078a091c10e829901da00e422681cd172615843b0878d016a10d41c783ef10a503ae00480a10116011c242814109ca17dc2c380eb0bea171c2f580f90c220f1412380ed089a075a07cc72d0e4203e439540eb81d61c220a0c137013a0e4c0a084471176108a075c70b0c1a1c5a050c1bf0116011c27285f70b0e17d42e385ed0b6e169c24281c902c2028439e860d0ef1028646780eb05360282075c2d7014203ac32341c98012) (ReplayFast.packedGroup 6 0xb6c0638acc80f30ed408c876080b3002402b401d803a13a42f685730b4e034402c807901b214aa03cc47d01a1016603c8569069601641e440d181a2037c3ec40d180f2016423480d0803b05b403c80f701f2016424a88871636185c075801d0556050424e87fb03ea060207cc00911620164019849509f619f446540f7828e04ca06fc07900b2051c23483c90ad1034609983c90f8101e602c807901a213a42fb8587055a2ef406f8569028a159206fc0d100f201641568bbd09d217dc2c384690a5a051438584850f81034603c8059026e2f0c103849506fa2d240e48243038901e603c840d00660abc080805901a101e6019810100b201e415780d188160a9c27e824d00b20bac2d083990746044c261407980f21d6c01981cb078a0024171880880f3042c09b405980f2034402c84dd0819034603c87f100f21e2402cc059016612dc5e1849506fa11d45a4831d04821044341817b166501e603c846901a101e602c80b3096e125423a807906fa0c74113818305a501e6059810109b6016425b849508ea05fc26e86ab0276037c2ec87ab01a20ed411982e105ea291c56d8a9d08aa169426b879300f1037e26d80b300b22234241885f092a0df442d84ab076a0bf40fe80b080f3206c03c888c81b715c428c40d181a21eac059810110ee137440384db10e61f6c43f84430a1615c428d40d189ba131406884e70bda15cc06d880501ee1f6206dc4dd0011034605984dd001204dc3ec88050ad2131425b83c5040e1dec10a823f06fa1aac0c68bb30d06090c47040b389ba136c26280b3026e0024068834b09ce17b42fa85730b6e171c06f880510e22bc407c80db02b621d207cc0b301a2131427385ed0ae6137406f8009100a03de082851881bf02cc06884dd00121f62068c4dd0166002406884dd026e131409987c109ce17d42fb85c70b0e0e72068c4690167034405980db0b1102ce06f87ab09b612dc229849508ea05fc17083b5046602ca06fc4db0ede217a068c4db0bb203443d584dd01ee045c09480f901be0d2a094c5d910e6202c26b85a5086503e63d580f7022e137407c8556822f110c22288a681f3034412384db0bb21eac25a85ab076a16cc43b82ef112d03de07b84db0bb203443d584dd098a12dc24a86ab076a11d409d831302fe04a417a8117149e2aac40a80f9114104a6405888d048e1b2a08bc2f500c22bbc5278897102203e622a82d7048e2f1207bc0d10f56137426d834b10e6201c43b887f048e110c2d983b481bf205425a85ab0865036e25b84b917f613d45c740d18c2a1fc2009c02300260762067c22f09260b1a05fc4a701a213f427d818b045204a45db841e810b0a842be808480932b5402480450765000600080be818f000418a40c38002064205cc0010af5025e0008bda811f0004297408d8002023a042c0011695003e000800e80e70004282407185f20582037c2df11a101b63bb848510e901ae24287e48017002c44c403f81ee0eea005c4850f2d001e1af889280070ab412981f101c5000606780010bda05a2000c213000218a42428660800300040018485090618d2001c641090e1a1a000c22b034a01b4038800100060b7c07c81b9058a07dc49e4003845615cc00081cb04ba03b412c84b31732000a000c22b034a15cc00082df06c6001c19180038b6e01bc0398002800f15cc16f83630b6e01bc0398345007e2e64001c26d090a0f5c31e40018456045403585730456045c2f985d304b6000403581a500060824358400180d6069408b8003041200b44688247000e0234037807301da037406d825d0d66025c5a08b35010a2cbc58f8ac3013200044ed862f118627cc09880b88003036c06e81a500160004037847108e60cf406f825709be0de40bf864502ce08dc06380c313fe26b44fe88c7077a06aa063c4af0962031c231416782ce01bc138827513ae27d415989ee818f001c03782371346278c45e89e513a604c410140c388b623044ec89a70bba27c204bc06b034a082401680dd01fe01bc0368375124a11c42398285125a037c051864504e205fc06389208007091c258806b0006030c04b827301ba09dc01640c3834a01ac037807300e227b423d80dd1169025e0d2806b063a095c13b802d01ba02145618293012e030a12bc27f019d000e258806b04f6095c19e8277000509fe004866884af01cc0388a2904ae260a13dc06d00e224dc12b891284ef033c0d2806b004e04b422480a103b61914244835a84b708ac2f58ac1034a01ac12d84bd072e234405082090912057c0d28167019e002433483c30d561b1212dc22b0ae619d412d41178982091412d80ed022e2214201426d80de01cc1eb86a2845709dc13d826d04f61214115862884f716dc03780730d261a1c2c8801f0d4509de24186610d2608ae037854b045509b62428638834b069423e81a5090a19220d2c6bd04da033c13b85d70bde069213bc26d0c8a01cc03882f10d8909b632282130bda1754067813700e601c435e8445054e1d3c235421382d2033a0d2caf90d8905a6584864482cf18ac24286708233121402b406187d22adc1c684d505ea0182067c67700de01cc06786b516f215242da82130d4e2d545c583d50c9e1a8436683e70902136c37386c8819f033c10986a6819f01bc03683cd019e16ec2a8816902ce03b40c681190d2e))) (q (q (ReplayFast.packedGroup 6 0x1ac27485ed0a96063404f83e7035a002c051839b014e0fb4099834b01f60862053c3570fe5028e27485ed0b4e121405083ed0e3e1e0407d8bba814313a42f685a70ae604cc06c834a813f063404b8be701ed025e2cd806a811b01ac2cd801c8107078c005408190721fc4040818d011a18c42d44081810621fc07d8080811b020c43f80fb0f4e2284215808a810709ac00580830119023e0c980f3016d020e13586c30b5200440414027804e127a046c8a10f4e20e42158057011603b45c9888d07d20e3421785c50b622bfc3d5408b85f60fbc1a840838e0a03cc41c81930103104c3d3407f803e002a03cc2b30bbd01b641684850e7d01ae004805d80ba01043fc405d8006010402b881d0e5e01744048abf0bd62bac2438801003e002c312881680bb017440e872f026e0e44035881315f217d42e38487033202d44008b9f07ce2e3c005406b80ba2e4c28983910e5e19ac093840900d60494142839507f6055435782410c9901ae09383e7026e2e4c0cf866b01fa0f1c02a848709120284400405d80820d52028c247053615d2005c00b0b5d012616b80568017002c03580488017017427485ed001600cc0e585e5001f15cc2e6851704b203b4258808b076d002e028800f00162ef4128400b80ba121400586da801f0174242800b0db6008c007805080bb014400586a50dfe180c008c251001f031431881a1002d002e02b85af001603cc0288429101e01b44178193065a136411f84e70d2a19bc10e85ed0bd617d4124824b0036152c575853f009a04e409a801100ba017c0bc816302a2150c2a385450a6a003c2be808d02360bb415083fd12c101b600580f309d217b42fa854b0ae6121428b853f01de074c00d806d03261d02036c139026a017c0b58165010205cc2a0851c8073035c0b5400b8016014421487bf0fd2064c407823f047201b40768b930fba1f942f280511692122401c406d8f7e064c02884290fd2203c27385ed0a9601b40b5403980721f9a036c7bf00a210a4407823f042e1c52005c12b00a210a428a806d0f7e1fa43eb8193101e007413484e7001617b42fa83cf0a9614fc3b4813502e60354331815080db04ac28a807905a201b400e800b15f217b42d3868d0ad2064c00e800b15f217b42a5816b05f61dda036c07905a204ac28a8103106221dc0c98577007e1a34123824b0a7a16b409a85510ed205cc0a885430a6a2f741dc8965014e01b203cc079112e01e4095851510ee040c0ee4079803a002c57c85ed00f20f64242877680f3172c43a406d807e14f4079813900ba04d40268bc7013e043408885ad049215442af81510a86003c15d82ed060a266a028c051105e12143a0405180a22244242878e80a316bc024805100d711a403640518006002c02884c709d217dc2c385f50b8e17b42b9819915e612b414e829f172a1e0c02b859b07e610d41b9806b0c7601ca035c485042a078437f405180820024406404980d61c52023ca7f11ea0c24543402d8006011c25b802d0a2200cc0e584e90bd62b042f685b70ae61d7c1c48603032a12cc1c687c8808f000c01984e9049a14443af8389008e130c1c3837f0c05011e25e8048805b00cc1c884df0091000e00e804702da0a9c237824d17c21374152849b000600cc0168281083e08c40518113073100b63f782ad02da1d2420580e303d602ba001c4dd02da0a9c23782a50fde2f84336849b055a093400f87fb065e0d9c041834105ba00b420f8749000500b63f7824d0462028c1cc81c70059011e0208137008e00cc004801f101a125433580eb1012205c02b82f5071a050c0d3881307ce081c1be8b490a0205ec21e4047826e125402080090cd60074023801701921abc15e80eb119620a425c837b094202fc0a040478082002434c404184be00240238033039601041e287c0808f097c004804100a220b433981370f8208b42b4807910662afc30885ed0bea03b42db85c702b6011c41740178892009c00b80a080f3097c020800900a21f041168569026e19cc1be807915e22f0407686ed0762068c2208b9d097212f45be8183092e11d41b281c516cd01e6266851e80a3097c0048041099a1f0412380510c3615a2028c3f517250106266825f026e014402084e50bee161c2fa85c7092a01e41ce813306fa2d2411c82b9031a110203cc051003a010412f81370c2203b458d84950441010601980510b4201040e5825f001204dc24a81f71196015c02d8b69078a07e438c87cf00fe0c5a028c05104be002403c803303960f143f9407984be002402887a9157a17b42fb85730b0e1fcc28c8215057206340cc86311145014612f813708ca133414d807909ca070c2938b810bd617dc1ac81710af2161c15a821f017a12442bf85bd011e025c028826280f3097c06880790b06186203cc29b04be002426681c30a4e2e04247848d07ce06340b880bd0aaa00cc0e583c50f9e197c03c40d18012133427285f70b0e183426684e50bee161c14d81c3091a123c54082b5032e063c35484cd09ca17b42b98133050e01ca063c21b01ad01e6243807280b3087c06b405780ae12fc42a805910aa046403c84e9018e17b402b83b50e1a0b541ec837d003e081c3a88441118a2d9c5be40c780ae120c42a84c709d217dc2c385f50b8e17ac560862d0eae1ce416a8af3095a066400f829f0eaa) (ReplayFast.packedGroup 6 0x20ca006c0390066000416f81a900ae2cd4006809902dd003e01c8033000201ac1be800f006a0b7c01683430df22f6404a804c805b000401c803300d608d45de803505be189c020885b00c6015c004800f09d217ac57585ed0a960b14001801f014a002c0af847108da00b4310806f01ca09bc149814f01ba054c12081ff025e1c641488744806b00e40198001046a01ac007804110b60dac1be825f00ae0d1c1ae8b2f039e075c00180a503e20b6406784650a62086c01a81b10ab615742b3856d040a03c406082150479010601c803300d6003c1be805700820d740bf80a680830104000803900660b7c035800f06fa01a404a80cb009b1554001801f037d01060008039006601ac00782350602017402b4039807201ac00088c50b420c040fc81f700ae02c41bb837d05c900e603581cb03ee07b402b84e90bda17dc2c38079148a15cc0048001009a09640da80f3096212cc12284af00da010444e87010b3600e4444406d80121e8c36f80390a1e1e1a020c0f309d217b42b981b50bee161c2fa85c70a9601040008009010620d4376859b007201b2041caf3095a066405a8217047610d41a6817516ed013627485f70b0e17d42e3800900021f0438c83bf02661fb42968487056e1a3c1ce87cf052a1fcc13c814b009901e62b9854b001209743e08719077e04cc133835080bb0df4058405583fa17c2023c001022a015c0358665075e0edc07084b9072e0a0c13e813d06ed00c6332869b00ea196c35d402d8e061bf43128706803b002438085210e0d003e09180018012017400080411009000602e800910560074440877b0d22097c27485ed0bd617d42fb85b715822bac29f85c70b0e011c1a584870aca12043ad800f052a0a7443d824d003e002c01882db07da1bec1418b9110e200b400040478012017400e88810ef613a42438857049a17ac57585ed0a9620ac023808f0df6007c141887b0016015414a8b9110e20fe41c68aff00ad015627485f70b0e070c02a82b480bb017407d804680bb06dc023c00900f2131c3ec8719008e02745e982f31712002c57c852d090e17b43e785a7178e0eb41b683a8808f01e400487d900ae01740048719090e1f3c27485ed0b4e0a0c00f800b008e2eec3ef80ed011a052203cc01d00121fca026c3ed0015011e2f58ac10bda16dc04f83f9156a119c1fb403989d217ac57585f30ba6097c17a8aff08be118c1e0822303be14dc069401387e202d2007c4e90bd62b040e18b07064212240414009801e004c00484850072011c005848309d217d42e38003003e00cc3b98211015a1d9404b838b09be0a02023c07109d217dc2c385f50b8e14fc12f8003173e1d3401886e28073003c0098071090613a42fb85870bda152c24287430dba0adc15c821d026603cc01c851680632e1c5ea84f10336082c060821d17ce01340be83eb0109004e0018009001e00c40918047001613a42f685a7001e004c3ad815d0421004e023800b0662003c24284e90bee161c2f685730a9620dc28385690dae1c440c9825d00260ada023c031001e041c0a78047003e13a42f6854b0eb6083410880f50ed1011e18c80788063003c0238031003e01e61c980330c160b241d840318016121427485ed0ae6003c03c80310066072c12e80f3042100c60058057066213a423e80310dc6027c36c403188fa13a42f680f30a2e00c4036809f0e9900c627485f70b0e17b42a58030813f17ac5758ac10bda16dc1fb83f9005a08945834079890a13a42fb85870bd62b04007870b0e3e1c4c04e819307ee1a0415c8055891217ea023c00f008e12143ad84830daa09a43b240478662003c00f8485001613a42fb85870bda169c2b9854b106e2eec40f85690e220974018c8830326004e03c82b8801f027c27485ed0bd616dc560800f0066004c00e8031008e007c1be800b090a1e043ba860507ee0fe41e88489062620f45a44047811a18c2018c09f002600742b4800909d217dc2c385f50b8e093424280a100621e045798b95052a1adc3ba401380060024051800f0066166c00984650036007c242805709d217d42e385eb15d62b042f685b7016e011c3d080b50e99011e00580b7160e0154112802d0e7e02d43c2402d871a0d2457f81b31569004e5de815f04a1003e24280af0026072c27485ed090600b4007870f0023007c008402d808e072c00484e90bda1a0428b860f0059011e00485a10146166c02b830100260a0c001801f083a02dc0fc81ed0606011c08f8381037a073205bc00b0c7e0fb42dc40a7814e0d1a057c009050616840e580a309d217dc2c385f50b8e17ac56085ed0ae6173404f801d0ad2121438886370f020964263875b0962007c228800b05a202bc050803115e60b6c2568acd053e030a057c20706fa20a417f8057014f2cbc08740a38a22007c062800b09d217d42e3848509160f4c23e800303322e7c3d8409f813e1a0427483d90bd9027e27485ed0b4e007c005855900ad025e27485f50b8e0e9400e84850142120c04b84690e1602d4051807e812f11a4387408d80d6025c27485eb15820a0c1268b91052a023458383e70e360d3c00585f70b0e17b42d3818d056e15a402b855908d21f02046c06b0506023404b824d17220a540ab834f09d217dc2c385ed0b4e063415b86790586015c005883b0ab215a204bc097011a)) (q (ReplayFast.packedGroup 6 0x5c00a4003800212140048003003a0042001c003000e007c0048017000a0034002803100d601b40c9805900320004268806908860df4005853d0b02174409c8135056e0ae422f802b02220a74007400b8a9616dc0b5807d06860c4c195800a803f0004242802c8037121401840198012000400b8485001a00a40344015890a0032004c00900b9003e246807280130054214800700021214198803500b200b4024800f001a002426888af07b212c42ca85d100d200a435f846308be00dc01d83fd07fe088c05d80b8802b001c0008485006a00b4019800f001a00042428015003e0022007c019000e003c000805d007a121401684050061003e00b800900320084027801b007201bc00740218012005c0108009000e2bc42b98581000a00b4018860d0065006600480170032008600280628033137c1268009002e001c0028035005a00c401180190066008400a8b91052a0adc2c083d90001006600b800909be00140118031006a0074126800107b214f42c080250242143c02e833300ce079c00c820701550096126806b03260adc14a8b97021204d2011c031006a0934141806b032600041ec853d0b020adc14a828300d604d40848b42804301ac0c9803500b200cc01f853d0b02170c09a819d15ea13c4017889b02f20a741a68072802f005c5c98089002e00845c980450376008c28981bd00b6168407e819f03720b440bb81cb00020e44001820708ee11ec45c82ff09120ce403484c50126110c1f3845116720102010c017039600044628007090a0024018800f005a00cc00a8050802f0e4400b82d1075d005e02e8025000200841b7802700060e4428982dd00ea213400b812d0912076c0e08069098a110c43582e908a1009e02e88c5008600040038b9301da12140138031005a10140194027890a002401885c900590096010836f004a231414281a900e2285a012c8c5000e2e4c0cf8371024a049c01387f710de11043b18185068603341588383019e0cda010c05d00960004462800706fa008403581a9050a01c45018043090a0024018806500660f84016402186f60df400380250a260cfc19c80030f9600843f08047074d0086289802107221b1c42782090bf1012e025805d000601d44278a8d03e204b2025c8c5050a2a32023c07700f6026c5b24041890a13bc016403d80021214007403b8622015a01bc30f00ad00ae02f805680530bd402b400b8646002a012c0250055009e0aa808680130014004401f81f6115a00ac1990061001e003801f00b9001e003801500ba13e402382a905561fec25582410486208200ac007002a13ec25b800305121aaa00ac4950005001e0038b330005001e0038003006e125444384b708ea07ec0258ac71765001e003800b00f200dc0018495110e00f444a8053097212dc059820900d211d415e831306ca107c0c480570002110c013801504c2006c0308054804f04cc030804c802b000402181d1048e00cc2d9800c800f001c01b8495110e225425b803a800f061c0ac8255005201dc01b8ad3008208c427a80a9086e005400386f8802b061c0ac80150a5201dc01b84fd004e02ca03cc16d0005012e25c83af016501060ac80e901ce0102023c001090a0072020cae7098500f609d86ab096e11240f440378006042c03c81010016000401b8041007a083c023838d0096074403487c701b500ae015842280f3120c000406f8332022a000c001010101b600081ee809f0004027406b80021e52021c001008501a600087aa80cb000412740638002099202ec0010b510166000864a80ab0004405404d80021f8a025c0011005011e0008770808300043e9403d8002217a01cc0010ff900d6000877e806700043cf403180021d2a016c0010f65007600086508037000440a400f80021cd2006c0010f150026000871c800b0004242808080071624000c001007200cc02b806b001a0a0c0078005001208042cd84a908820bf4001801f023e00740df83028013000401c803300360b7c16e8005001e01ac006828309d217cc2cc8057001207942cd803101fe047200dc001007200cc035800d0cca006c0f282508037000400680390066144c002806b0506015c10084a905fa029a002c00d165e003c0008039006601ac141801b001218c40028251035e28bc02a8946800b00340078005001219cc0cc86ac801f000401c803300d60034141808d001e0b7416f802d007a04fc01083b1097209f45de8090805b000401c8033001a023400782df17b2012c035828300ae00b410084a9016100b60008039006601ac006808d001e0b7c16e84e90be6166402b800903ca00c4412401d807200cc0048003003e0a8a007c0390066003c17e806b05060ddc02b400f807200cc59780650096011a002c001007200cc035828300ae280c2cd82fd1426003c053814d094a12a459781f31432282c49780051489003e01c8a0300ae006c007845d165e07cc0fe801c801f00e4501801b094a12a42f38a1914160164497400d8012003c0ea81a9001a285a00ec92f1416031c522400d800200e40198235001a0da4006800f035200240ea805703fe0cd2006c00f035200240ea80390066015c0068339059607fc185400d83f607fc004800f007200cc00f80030016075427485f50b8e17ac56085ed0a960074006834306de10d40998799011e) (ReplayFast.packedGroup 1 0xba000400d8003000e01fc00c8001001200140168033002617041a440098012)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16932 : (runProg 6 (evenMask 217) (s16932,get4 s16932 0) p16932).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h14 h28 h30 h44 h46 h54 h64 h78 h84 h93 h94 h108 h116 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u84 Z2699 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2705 84) 116) 120)
  have u124 := (R u120 (R u116 (R u84 Z2710 84) 116) 120)
  have u100 := (R u120 (R u116 (R u84 Z2711 84) 116) 120)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u96 := (R u126 (R u94 (R u93 Z1530 93) 94) 126)
  have u90 := (R u126 (R u94 (R u93 Z1533 93) 94) 126)
  have u86 := (R u126 (R u94 (R u93 Z1535 93) 94) 126)
  have good : Claims4 f s16932 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5458 u114 114),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1017 84),Z7396,(R u84 Z1017 84),(R u84 Z1017 84)⟩,Z2423,Z3881⟩,⟨⟨Z270,(R Z5778 u114 114),Z270,Z270⟩,⟨Z1393,(R Z7747 u28 28),Z1393,Z1393⟩,(R u62 (R u54 Z2781 54) 62),(R (R Z4492 u100 100) u114 114)⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z6874 u44 44) u108 108),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,(R (R Z1815 u100 100) u115 115),(R (R Z3261 u125 125) u128 128),(R Z4883 u114 114)⟩,⟨⟨(R u71 Z739 71),Z7110,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u120 Z2072 120),Z3615,(R Z5276 u86 86)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5589 u96 96) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1146 7),(R (R Z7479 u44 44) u108 108),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2450,(R Z4026 u114 114)⟩,⟨⟨(R u71 Z328 71),(R (R Z5841 u114 114) u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1579 u29 29),(R (R Z7812 u44 44) u108 108),(R Z1579 u29 29),(R Z1579 u29 29)⟩,Z2866,(R Z4615 u124 124)⟩,⟨⟨Z529,Z6919,Z529,Z529⟩,Z1903,Z3375,(R (R Z5209 u86 86) u96 96)⟩,⟨⟨Z791,(R (R Z7167 u44 44) u108 108),Z791,Z791⟩,(R u121 Z2128 121),Z3689,(R Z5297 u86 86)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5661 u100 100) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R Z7589 u28 28),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R Z4231 u86 86) u114 114)⟩,⟨⟨(R u7 Z344 7),Z6772,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u1 Z1672 1),(R u121 Z2963 121),(R (R Z4687 u114 114) u124 124)⟩,⟨⟨Z583,Z6985,Z583,Z583⟩,(R (R Z1971 u110 110) u118 118),Z3441,(R (R Z5239 u86 86) u96 96)⟩,⟨⟨(R u65 Z851 65),(R (R Z7244 u44 44) u108 108),(R u65 Z851 65),(R u65 Z851 65)⟩,(R Z2213 u44 44),Z3758,(R (R (R Z5346 u90 90) u96 96) u114 114)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5726 u114 114),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1358,(R Z7689 u28 28),Z1358,Z1358⟩,(R Z2635 u52 52),(R (R Z4291 u90 90) u114 114)⟩,⟨⟨(R u65 Z422 65),Z6818,(R u65 Z422 65),(R u65 Z422 65)⟩,(R (R Z1759 u100 100) u114 114),(R (R Z3069 u115 115) u124 124),(R (R Z4782 u86 86) u124 124)⟩,⟨⟨(R u14 Z663 14),Z7075,(R u14 Z663 14),(R u14 Z663 14)⟩,(R u71 Z2013 71),Z3505,(R (R Z5257 u86 86) u100 100)⟩,⟨⟨(R Z940 u20 20),Z7320,(R Z940 u20 20),(R Z940 u20 20)⟩,(R (R Z2344 u110 110) u125 125),Z3830,(R Z5386 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5475 u114 114),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u93 Z1067 93),Z7427,(R u93 Z1067 93),(R u93 Z1067 93)⟩,Z2432,Z3895⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z5796 u114 114),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u94 (R u93 Z1475 93) 94),(R Z7753 u28 28),(R u94 (R u93 Z1475 93) 94),(R u94 (R u93 Z1475 93) 94)⟩,Z2825,(R Z4532 u114 114)⟩,⟨⟨Z493,Z6886,Z493,Z493⟩,Z1822,Z3321,(R (R Z5193 u86 86) u90 90)⟩,⟨⟨(R u71 Z749 71),(R (R Z7124 u44 44) u108 108),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u57 Z2086 57),Z3620,(R Z5281 u86 86)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5604 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1163 71),Z7506,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2454,(R (R Z4191 u86 86) u90 90)⟩,⟨⟨(R u71 Z332 71),(R Z5859 u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u93 Z1594 93),(R (R Z7827 u44 44) u108 108),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u120 (R u116 Z2923 116) 120),(R Z4649 u114 114)⟩,⟨⟨Z541,Z6926,Z541,Z541⟩,Z1920,Z3385,(R Z5213 u86 86)⟩,⟨⟨(R (R Z807 u78 78) u96 96),Z7182,(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,(R (R (R Z2159 u44 44) u46 46) u58 58),Z3710,(R (R Z5302 u86 86) u114 114)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5681 u100 100) u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u57 Z1244 57),Z7607,(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u121 Z2551 121),(R Z4239 u86 86)⟩,⟨⟨(R u71 Z364 71),(R Z6783 u28 28),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u65 Z1695 65),(R u57 Z3020 57),(R Z4715 u124 124)⟩,⟨⟨(R Z595 u108 108),Z7002,(R Z595 u108 108),(R Z595 u108 108)⟩,(R u7 Z1981 7),Z3451,(R (R Z5243 u86 86) u96 96)⟩,⟨⟨Z859,(R (R Z7274 u44 44) u108 108),Z859,Z859⟩,(R Z2239 u108 108),Z3763,(R Z5364 u90 90)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z5739 u114 114),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z1366 u28 28),Z7707,(R Z1366 u28 28),(R Z1366 u28 28)⟩,Z2735,(R Z4347 u114 114)⟩,⟨⟨(R u65 Z431 65),Z6834,(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R Z1764 u100 100) u114 114),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R Z4793 u90 90) u114 114)⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),Z7083,(R (R (R u14 Z677 14) u30 30) u46 46),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,(R u71 Z2021 71),Z3545,(R Z5261 u86 86)⟩,⟨⟨(R Z969 u115 115),Z7332,(R Z969 u115 115),(R Z969 u115 115)⟩,Z2402,Z3854,(R (R Z5395 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5486 u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1082,(R Z7445 u28 28),Z1082,Z1082⟩,Z2437,(R Z3967 u124 124)⟩,⟨⟨(R u71 Z318 71),(R Z5817 u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u93 Z1487 93),(R (R (R Z7763 u28 28) u44 44) u108 108),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R Z2848 u56 56),(R Z4565 u114 114)⟩,⟨⟨Z500,Z6895,Z500,Z500⟩,(R (R Z1842 u44 44) u52 52),Z3341,(R (R Z5198 u86 86) u90 90)⟩,⟨⟨Z768,(R Z7134 u28 28),Z768,Z768⟩,(R u121 Z2112 121),Z3649,(R (R Z5286 u86 86) u114 114)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5630 u96 96) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1172 71),Z7532,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R Z2478 u46 46) u64 64),(R (R Z4208 u86 86) u100 100)⟩,⟨⟨(R u7 Z336 7),Z6720,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1604 u96 96),(R (R Z7845 u44 44) u108 108),(R Z1604 u96 96),(R Z1604 u96 96)⟩,(R u57 Z2946 57),Z4658⟩,⟨⟨Z551,Z6939,Z551,Z551⟩,Z1924,Z3422,(R (R Z5217 u86 86) u115 115)⟩,⟨⟨(R u1 Z814 1),(R (R Z7198 u44 44) u108 108),(R u1 Z814 1),(R u1 Z814 1)⟩,(R (R (R Z2185 u108 108) u110 110) u122 122),Z3719,(R Z5309 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5696 u100 100) u114 114) u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u121 Z1277 121),(R (R Z7619 u44 44) u108 108),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2584 u52 52) u58 58),(R (R Z4248 u86 86) u124 124)⟩,⟨⟨(R u71 Z370 71),Z6795,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1712,(R u57 Z3030 57),(R (R Z4771 u86 86) u96 96)⟩,⟨⟨(R Z625 u29 29),Z7041,(R Z625 u29 29),(R Z625 u29 29)⟩,(R u7 Z1990 7),Z3458,(R (R Z5248 u86 86) u100 100)⟩,⟨⟨Z882,(R (R Z7289 u44 44) u108 108),Z882,Z882⟩,(R (R Z2316 u46 46) u61 61),Z3786,(R Z5369 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5755 u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1376,(R (R Z7719 u44 44) u108 108),Z1376,Z1376⟩,Z2761,(R (R Z4447 u96 96) u114 114)⟩,⟨⟨Z450,(R Z6843 u28 28),Z450,Z450⟩,Z1770,(R (R Z3233 u61 61) u64 64),(R Z4842 u100 100)⟩,⟨⟨(R u7 Z714 7),Z7095,(R u7 Z714 7),(R u7 Z714 7)⟩,Z2035,Z3563,(R (R Z5266 u86 86) u124 124)⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),Z7346,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,Z2407,Z3861,(R (R (R Z5406 u90 90) u114 114) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5495 u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u54 Z1095 54),(R Z7452 u28 28),(R u54 Z1095 54),(R u54 Z1095 54)⟩,Z2444,Z4010⟩,⟨⟨(R u71 Z322 71),(R Z5827 u114 114),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1559,(R (R Z7787 u44 44) u108 108),Z1559,Z1559⟩,(R u120 Z2855 120),Z4594⟩,⟨⟨Z518,Z6905,Z518,Z518⟩,Z1898,Z3355,(R (R (R Z5202 u86 86) u90 90) u114 114)⟩,⟨⟨(R u14 Z774 14),Z7151,(R u14 Z774 14),(R u14 Z774 14)⟩,(R u121 Z2121 121),Z3656,(R (R Z5292 u86 86) u114 114)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5641 u96 96) u114 114) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1182,(R (R Z7548 u44 44) u108 108),Z1182,Z1182⟩,(R (R (R Z2501 u108 108) u110 110) u128 128),(R Z4215 u86 86)⟩,⟨⟨(R u7 Z340 7),(R (R Z6744 u44 44) u108 108),(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u121 Z2956 121),(R (R Z4675 u114 114) u115 115)⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z6949 u28 28),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,Z1951,Z3428,(R (R (R Z5235 u86 86) u96 96) u100 100)⟩,⟨⟨(R u65 Z843 65),Z7208,(R u65 Z843 65),(R u65 Z843 65)⟩,Z2189,Z3737,(R (R Z5325 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5713,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z7644 u28 28),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,Z2630,(R Z4274 u90 90)⟩,⟨⟨(R u1 Z402 1),Z6810,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1729,(R u57 Z3034 57),(R Z4775 u86 86)⟩,⟨⟨(R Z647 u78 78),Z7055,(R Z647 u78 78),(R Z647 u78 78)⟩,(R u7 Z1997 7),Z3498,(R (R (R Z5252 u86 86) u100 100) u114 114)⟩,⟨⟨(R (R (R Z915 u86 86) u90 90) u114 114),Z7300,(R (R (R Z915 u86 86) u90 90) u114 114),(R (R (R Z915 u86 86) u90 90) u114 114)⟩,Z2332,Z3818,(R (R Z5376 u90 90) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5768 u114 114),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1389,(R Z7741 u28 28),Z1389,Z1389⟩,(R (R Z2769 u118 118) u125 125),(R Z4468 u96 96)⟩,⟨⟨(R u14 Z457 14),(R (R Z6852 u44 44) u108 108),(R u14 Z457 14),(R u14 Z457 14)⟩,Z1788,Z3257,Z4860⟩,⟨⟨(R u7 Z722 7),Z7101,(R u7 Z722 7),(R u7 Z722 7)⟩,Z2058,Z3572,(R Z5270 u86 86)⟩,⟨⟨(R u116 (R u84 Z1012 84) 116),(R (R Z7379 u44 44) u108 108),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,Z2413,Z3866,(R (R Z5437 u96 96) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5462 u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1044 u29 29),(R Z7401 u28 28),(R Z1044 u29 29),(R Z1044 u29 29)⟩,Z2426,Z3882⟩,⟨⟨Z286,(R Z5790 u114 114),Z286,Z286⟩,⟨(R u84 Z1428 84),(R Z7749 u28 28),(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R u62 (R u54 Z2789 54) 62),(R Z4498 u100 100)⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R Z6878 u44 44) u108 108),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,(R (R Z1816 u100 100) u115 115),Z3317,(R (R Z4889 u114 114) u115 115)⟩,⟨⟨(R u71 Z740 71),Z7112,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u120 Z2076 120),Z3616,(R Z5277 u86 86)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z5592 u96 96) u100 100) u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1148 7),(R Z7491 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2451,(R Z4030 u115 115)⟩,⟨⟨(R u71 Z329 71),(R Z5842 u114 114),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u93 Z1590 93),(R (R Z7814 u44 44) u108 108),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R Z2877 u115 115),(R Z4627 u114 114)⟩,⟨⟨Z535,Z6920,Z535,Z535⟩,Z1905,Z3378,(R (R Z5210 u86 86) u100 100)⟩,⟨⟨Z802,Z7175,Z802,Z802⟩,Z2131,Z3696,(R (R (R Z5298 u86 86) u114 114) u115 115)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5666 u100 100) u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R Z7592 u28 28),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,(R u57 Z2509 57),(R (R Z4232 u86 86) u114 114)⟩,⟨⟨(R u71 Z361 71),Z6773,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u65 Z1689 65),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4688 u114 114) u124 124)⟩,⟨⟨Z584,(R Z6993 u28 28),Z584,Z584⟩,(R (R Z1974 u110 110) u118 118),Z3445,(R (R Z5240 u86 86) u96 96)⟩,⟨⟨(R u65 Z853 65),(R Z7252 u28 28),(R u65 Z853 65),(R u65 Z853 65)⟩,(R Z2236 u108 108),Z3759,(R (R Z5353 u90 90) u100 100)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5732 u114 114),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1362 u28 28),(R Z7692 u28 28),(R Z1362 u28 28),(R Z1362 u28 28)⟩,(R Z2637 u52 52),(R (R Z4294 u90 90) u115 115)⟩,⟨⟨(R u65 Z424 65),Z6824,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1760 u100 100),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z4783 u86 86)⟩,⟨⟨(R (R u14 Z673 14) u30 30),Z7076,(R (R u14 Z673 14) u30 30),(R (R u14 Z673 14) u30 30)⟩,(R u71 Z2016 71),Z3506,(R Z5258 u86 86)⟩,⟨⟨(R Z942 u20 20),Z7324,(R Z942 u20 20),(R Z942 u20 20)⟩,(R (R Z2345 u110 110) u125 125),Z3833,(R (R Z5388 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5479 u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1072 u86 86),(R Z7434 u28 28),(R Z1072 u86 86),(R Z1072 u86 86)⟩,Z2433,Z3915⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z5803 u114 114),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u94 (R u93 Z1476 93) 94),(R (R (R Z7755 u28 28) u44 44) u108 108),(R u94 (R u93 Z1476 93) 94),(R u94 (R u93 Z1476 93) 94)⟩,Z2836,(R Z4547 u124 124)⟩,⟨⟨Z496,Z6888,Z496,Z496⟩,Z1825,Z3326,(R (R (R Z5195 u86 86) u90 90) u96 96)⟩,⟨⟨(R u71 Z751 71),Z7127,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u57 Z2089 57),Z3635,(R (R Z5283 u86 86) u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5611 u96 96) u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1165 71),(R (R Z7518 u44 44) u108 108),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2463,(R (R Z4203 u86 86) u96 96)⟩,⟨⟨(R u71 Z333 71),(R Z5871 u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u93 Z1595 93),(R (R Z7829 u44 44) u108 108),(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R Z4650 u114 114)⟩,⟨⟨Z546,(R (R Z6928 u44 44) u108 108),Z546,Z546⟩,Z1921,Z3386,(R Z5214 u86 86)⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R (R Z7184 u44 44) u108 108),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,(R (R Z2161 u46 46) u58 58),Z3713,(R (R (R Z5305 u86 86) u115 115) u124 124)⟩⟩,⟨⟨⟨Z88,(R (R Z5687 u100 100) u114 114),Z88,Z88⟩,⟨(R u57 Z1245 57),(R (R Z7608 u44 44) u108 108),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R (R Z2556 u114 114) u115 115),(R (R Z4245 u86 86) u124 124)⟩,⟨⟨(R u71 Z365 71),Z6787,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u65 Z1698 65),(R u57 Z3021 57),(R Z4730 u124 124)⟩,⟨⟨(R Z596 u108 108),(R (R Z7018 u44 44) u108 108),(R Z596 u108 108),(R Z596 u108 108)⟩,(R u7 Z1984 7),Z3452,(R (R (R Z5245 u86 86) u96 96) u124 124)⟩,⟨⟨Z864,(R (R Z7279 u44 44) u108 108),Z864,Z864⟩,(R Z2240 u108 108),Z3775,(R Z5365 u90 90)⟩⟩,⟨⟨⟨Z194,(R (R Z5741 u114 114) u124 124),Z194,Z194⟩,⟨Z1372,(R (R Z7708 u44 44) u108 108),Z1372,Z1372⟩,(R Z2745 u61 61),(R Z4348 u114 114)⟩,⟨⟨Z436,(R (R Z6835 u44 44) u108 108),Z436,Z436⟩,Z1765,Z3211,(R (R Z4826 u96 96) u100 100)⟩,⟨⟨(R (R (R u14 Z678 14) u30 30) u46 46),Z7084,(R (R (R u14 Z678 14) u30 30) u46 46),(R (R (R u14 Z678 14) u30 30) u46 46)⟩,(R u71 Z2022 71),Z3546,(R (R Z5262 u86 86) u114 114)⟩,⟨⟨(R u84 Z998 84),(R Z7333 u28 28),(R u84 Z998 84),(R u84 Z998 84)⟩,Z2403,Z3858,(R (R Z5397 u90 90) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5488 u114 114),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1088,(R Z7446 u28 28),Z1088,Z1088⟩,Z2439,(R Z3982 u86 86)⟩,⟨⟨(R u71 Z319 71),(R Z5818 u115 115),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R (R Z7765 u28 28) u44 44) u108 108),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R Z2850 u56 56),(R Z4567 u114 114)⟩,⟨⟨Z512,(R (R Z6897 u44 44) u108 108),Z512,Z512⟩,Z1871,Z3351,(R (R Z5199 u86 86) u90 90)⟩,⟨⟨(R u14 Z770 14),(R Z7136 u28 28),(R u14 Z770 14),(R u14 Z770 14)⟩,(R u121 Z2115 121),Z3651,(R Z5288 u86 86)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5632 u96 96) u114 114),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1174 71),Z7539,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R Z2479 u44 44) u64 64),(R Z4209 u86 86)⟩,⟨⟨(R u7 Z337 7),(R Z6721 u28 28),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1614,(R u57 Z2947 57),(R Z4666 u124 124)⟩,⟨⟨Z557,Z6940,Z557,Z557⟩,Z1931,Z3424,(R Z5218 u86 86)⟩,⟨⟨(R u1 Z823 1),Z7203,(R u1 Z823 1),(R u1 Z823 1)⟩,(R (R Z2186 u108 108) u122 122),Z3722,(R (R Z5312 u86 86) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5697 u100 100) u114 114),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z7623 u44 44) u108 108),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,Z2625,(R Z4249 u86 86)⟩,⟨⟨(R u1 Z389 1),Z6798,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1723,(R u57 Z3031 57),(R (R Z4772 u86 86) u100 100)⟩,⟨⟨(R u93 Z637 93),Z7047,(R u93 Z637 93),(R u93 Z637 93)⟩,(R u7 Z1993 7),Z3472,(R (R Z5249 u86 86) u100 100)⟩,⟨⟨Z884,Z7294,Z884,Z884⟩,(R (R Z2318 u46 46) u61 61),Z3789,(R (R Z5371 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5759 u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1377,(R (R Z7723 u44 44) u108 108),Z1377,Z1377⟩,Z2764,(R (R Z4448 u96 96) u114 114)⟩,⟨⟨(R u14 Z452 14),(R (R (R Z6844 u28 28) u44 44) u108 108),(R u14 Z452 14),(R u14 Z452 14)⟩,Z1771,(R (R Z3234 u61 61) u64 64),(R (R Z4843 u100 100) u114 114)⟩,⟨⟨(R u7 Z716 7),Z7096,(R u7 Z716 7),(R u7 Z716 7)⟩,Z2048,Z3564,(R Z5267 u86 86)⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),Z7347,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,Z2409,Z3862,(R (R Z5407 u90 90) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5497 u114 114) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1135 7),Z7454,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2446,Z4014⟩,⟨⟨(R u71 Z324 71),(R Z5831 u115 115),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1560,(R (R Z7799 u44 44) u108 108),Z1560,Z1560⟩,(R u120 Z2859 120),(R Z4600 u114 114)⟩,⟨⟨Z519,Z6906,Z519,Z519⟩,Z1899,Z3357,(R (R Z5204 u86 86) u90 90)⟩,⟨⟨Z777,(R (R Z7154 u44 44) u108 108),Z777,Z777⟩,(R u121 Z2123 121),Z3663,(R (R Z5293 u86 86) u115 115)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5642 u96 96) u114 114),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1196,(R (R Z7557 u44 44) u108 108),Z1196,Z1196⟩,(R (R (R Z2503 u108 108) u110 110) u128 128),(R Z4221 u86 86)⟩,⟨⟨(R u7 Z341 7),(R (R Z6760 u44 44) u108 108),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1659,(R u121 Z2957 121),(R (R Z4676 u114 114) u115 115)⟩,⟨⟨Z573,Z6964,Z573,Z573⟩,Z1954,Z3430,(R (R Z5236 u86 86) u96 96)⟩,⟨⟨(R u65 Z845 65),(R (R Z7211 u44 44) u108 108),(R u65 Z845 65),(R u65 Z845 65)⟩,Z2202,Z3741,(R (R (R Z5340 u90 90) u96 96) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5715 u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z7662,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,Z2632,(R Z4278 u90 90)⟩,⟨⟨(R u65 Z415 65),Z6811,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1735,(R u121 Z3056 121),(R Z4776 u86 86)⟩,⟨⟨(R u14 Z653 14),(R (R Z7064 u44 44) u108 108),(R u14 Z653 14),(R u14 Z653 14)⟩,(R u71 Z2007 71),Z3500,(R (R (R Z5253 u86 86) u100 100) u115 115)⟩,⟨⟨Z917,Z7301,Z917,Z917⟩,Z2334,Z3823,(R (R Z5380 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5774 u114 114) u115 115),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1390,(R Z7743 u28 28),Z1390,Z1390⟩,(R (R Z2770 u118 118) u125 125),(R (R Z4489 u100 100) u114 114)⟩,⟨⟨(R u14 Z459 14),(R (R Z6859 u44 44) u108 108),(R u14 Z459 14),(R u14 Z459 14)⟩,Z1791,(R (R Z3258 u125 125) u128 128),(R Z4862 u114 114)⟩,⟨⟨(R u7 Z723 7),(R (R Z7103 u44 44) u108 108),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u120 Z2059 120),Z3610,(R (R Z5271 u86 86) u114 114)⟩,⟨⟨(R u116 (R u84 Z1014 84) 116),Z7380,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,Z2415,Z3868,(R Z5439 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5467 u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1049 u29 29),Z7416,(R Z1049 u29 29),(R Z1049 u29 29)⟩,Z2428,Z3885⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z5791 u115 115),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R (R Z7750 u28 28) u44 44) u108 108),(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R (R Z1443 u90 90) u96 96) u124 124)⟩,(R u62 (R u54 Z2790 54) 62),(R Z4529 u114 114)⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z6880 u44 44) u108 108),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,(R Z1817 u115 115),Z3318,(R (R Z4892 u114 114) u124 124)⟩,⟨⟨(R u71 Z742 71),Z7120,(R u71 Z742 71),(R u71 Z742 71)⟩,(R Z2078 u100 100),Z3618,(R Z5278 u86 86)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z5596 u96 96) u100 100) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1149 7),(R (R Z7497 u44 44) u108 108),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2452,(R Z4042 u124 124)⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5855 u114 114) u115 115) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u93 Z1591 93),(R (R Z7819 u44 44) u108 108),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u120 (R u116 Z2910 116) 120),(R Z4628 u114 114)⟩,⟨⟨Z538,(R Z6922 u28 28),Z538,Z538⟩,Z1914,Z3382,(R Z5211 u86 86)⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z7176,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,Z2136,Z3707,(R (R Z5299 u86 86) u114 114)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5670 u100 100) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1235,(R (R (R Z7593 u28 28) u44 44) u108 108),Z1235,Z1235⟩,(R u57 Z2518 57),(R (R Z4235 u86 86) u115 115)⟩,⟨⟨(R u71 Z362 71),(R (R Z6775 u44 44) u108 108),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u65 Z1692 65),Z3018,(R Z4691 u114 114)⟩,⟨⟨Z593,(R Z6994 u28 28),Z593,Z593⟩,(R (R Z1975 u110 110) u118 118),Z3446,(R (R (R Z5241 u86 86) u96 96) u114 114)⟩,⟨⟨(R u65 Z854 65),(R (R (R Z7253 u28 28) u44 44) u108 108),(R u65 Z854 65),(R u65 Z854 65)⟩,(R Z2237 u108 108),Z3760,(R (R (R Z5357 u90 90) u100 100) u114 114)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z5734,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1364 u28 28),(R (R (R Z7693 u28 28) u44 44) u108 108),(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2719,(R (R Z4306 u90 90) u124 124)⟩,⟨⟨(R u65 Z428 65),Z6831,(R u65 Z428 65),(R u65 Z428 65)⟩,(R (R Z1761 u100 100) u114 114),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z4787 u90 90) u100 100)⟩,⟨⟨(R (R (R u14 Z675 14) u30 30) u46 46),(R (R Z7078 u44 44) u108 108),(R (R (R u14 Z675 14) u30 30) u46 46),(R (R (R u14 Z675 14) u30 30) u46 46)⟩,(R u71 Z2018 71),Z3517,(R Z5259 u86 86)⟩,⟨⟨(R u84 Z945 84),Z7327,(R u84 Z945 84),(R u84 Z945 84)⟩,(R (R Z2346 u110 110) u125 125),Z3835,(R (R Z5391 u90 90) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5482 u114 114),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1077,Z7437,Z1077,Z1077⟩,Z2434,Z3939⟩,⟨⟨(R u7 Z308 7),(R (R Z5805 u114 114) u124 124),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u94 (R u93 Z1478 93) 94),(R (R (R Z7759 u28 28) u44 44) u108 108),(R u94 (R u93 Z1478 93) 94),(R u94 (R u93 Z1478 93) 94)⟩,Z2842,Z4554⟩,⟨⟨Z497,Z6889,Z497,Z497⟩,Z1831,Z3333,(R (R (R Z5196 u86 86) u90 90) u100 100)⟩,⟨⟨Z758,(R Z7128 u28 28),Z758,Z758⟩,(R u57 Z2095 57),Z3642,(R Z5284 u86 86)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5619 u96 96) u114 114),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1167 71),(R Z7522 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z4205 u86 86) u100 100)⟩,⟨⟨Z334,Z6717,Z334,Z334⟩,⟨Z1597,(R (R Z7837 u44 44) u108 108),Z1597,Z1597⟩,(R u57 Z2940 57),(R Z4652 u114 114)⟩,⟨⟨Z547,Z6931,Z547,Z547⟩,Z1922,Z3388,(R Z5215 u86 86)⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z7187,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,(R (R (R Z2162 u44 44) u46 46) u58 58),Z3715,(R (R Z5306 u86 86) u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5693 u100 100) u114 114) u115 115),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z7613,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,(R u54 Z2567 54),(R (R Z4246 u86 86) u124 124)⟩,⟨⟨(R u71 Z368 71),(R (R Z6789 u44 44) u108 108),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u65 Z1703 65),(R u57 Z3022 57),(R Z4731 u124 124)⟩,⟨⟨(R Z597 u108 108),(R (R Z7031 u44 44) u108 108),(R Z597 u108 108),(R Z597 u108 108)⟩,(R u7 Z1986 7),Z3454,(R (R Z5246 u86 86) u96 96)⟩,⟨⟨Z873,(R (R Z7283 u44 44) u108 108),Z873,Z873⟩,Z2295,Z3776,(R Z5366 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5742 u114 114),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1373,Z7713,Z1373,Z1373⟩,Z2757,(R Z4350 u115 115)⟩,⟨⟨Z440,(R Z6840 u28 28),Z440,Z440⟩,Z1767,Z3231,(R (R Z4832 u96 96) u114 114)⟩,⟨⟨(R u7 Z710 7),Z7087,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u71 Z2023 71),Z3547,(R (R Z5263 u86 86) u115 115)⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),Z7337,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,Z2404,Z3859,(R (R (R Z5403 u90 90) u114 114) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5492 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u54 Z1089 54),(R Z7448 u28 28),(R u54 Z1089 54),(R u54 Z1089 54)⟩,Z2440,(R Z3986 u90 90)⟩,⟨⟨(R u71 Z320 71),(R Z5824 u114 114),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1553,(R (R Z7772 u44 44) u108 108),Z1553,Z1553⟩,(R u120 Z2853 120),(R Z4570 u115 115)⟩,⟨⟨Z514,Z6900,Z514,Z514⟩,Z1893,Z3352,(R (R Z5200 u86 86) u90 90)⟩,⟨⟨(R u14 Z771 14),Z7146,(R u14 Z771 14),(R u14 Z771 14)⟩,(R u121 Z2117 121),Z3653,(R (R Z5290 u86 86) u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5638 u96 96) u114 114) u115 115),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1175 71),Z7541,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z4211 u86 86)⟩,⟨⟨(R u7 Z338 7),Z6725,(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4667 u124 124)⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z6942 u44 44) u108 108),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R u54 Z1934 54),Z3425,(R (R Z5220 u86 86) u124 124)⟩,⟨⟨(R u1 Z825 1),Z7204,(R u1 Z825 1),(R u1 Z825 1)⟩,(R (R Z2187 u110 110) u122 122),Z3733,(R Z5316 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5703 u100 100) u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z7627 u44 44) u108 108),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,Z2626,(R Z4251 u86 86)⟩,⟨⟨(R u1 Z398 1),Z6799,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1724,(R u57 Z3032 57),(R Z4773 u86 86)⟩,⟨⟨(R u93 Z641 93),(R (R Z7049 u44 44) u108 108),(R u93 Z641 93),(R u93 Z641 93)⟩,(R u7 Z1995 7),Z3489,(R (R Z5250 u86 86) u100 100)⟩,⟨⟨(R Z885 u20 20),Z7295,(R Z885 u20 20),(R Z885 u20 20)⟩,(R (R Z2319 u46 46) u61 61),Z3803,(R Z5372 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5762 u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1385,(R (R Z7727 u44 44) u108 108),Z1385,Z1385⟩,(R (R Z2766 u118 118) u125 125),(R (R Z4462 u96 96) u124 124)⟩,⟨⟨(R u14 Z453 14),(R Z6845 u28 28),(R u14 Z453 14),(R u14 Z453 14)⟩,Z1773,Z3254,(R Z4848 u100 100)⟩,⟨⟨(R u7 Z719 7),(R Z7097 u28 28),(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z2053 u56 56),Z3566,(R Z5268 u86 86)⟩,⟨⟨(R u116 (R u84 Z1009 84) 116),(R Z7353 u28 28),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,Z2411,Z3863,(R (R Z5408 u90 90) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5498 u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1137 7),(R (R Z7464 u44 44) u108 108),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2448,Z4018⟩,⟨⟨(R u71 Z326 71),(R (R Z5838 u114 114) u115 115),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1562,Z7802,Z1562,Z1562⟩,(R u120 Z2860 120),(R Z4602 u115 115)⟩,⟨⟨Z522,Z6910,Z522,Z522⟩,Z1900,Z3372,(R (R (R Z5206 u86 86) u90 90) u124 124)⟩,⟨⟨Z778,Z7162,Z778,Z778⟩,(R u121 Z2125 121),Z3665,(R Z5294 u86 86)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5649 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z7561 u44 44) u108 108),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,(R (R Z2504 u110 110) u128 128),(R Z4223 u86 86)⟩,⟨⟨(R u7 Z342 7),Z6766,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u1 Z1663 1),(R u121 Z2961 121),(R Z4679 u114 114)⟩,⟨⟨Z574,(R Z6972 u28 28),Z574,Z574⟩,Z1957,Z3433,(R (R Z5237 u86 86) u96 96)⟩,⟨⟨(R u65 Z847 65),(R (R Z7223 u44 44) u108 108),(R u65 Z847 65),(R u65 Z847 65)⟩,Z2207,Z3756,(R (R Z5341 u90 90) u96 96)⟩⟩,⟨⟨⟨Z156,(R Z5719 u114 114),Z156,Z156⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z7663 u44 44) u108 108),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,Z2633,(R Z4286 u90 90)⟩,⟨⟨(R u65 Z418 65),Z6813,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1743,(R u121 Z3057 121),(R Z4777 u86 86)⟩,⟨⟨(R u14 Z654 14),Z7069,(R u14 Z654 14),(R u14 Z654 14)⟩,(R u71 Z2010 71),Z3501,(R (R Z5254 u86 86) u100 100)⟩,⟨⟨Z928,(R (R Z7303 u44 44) u108 108),Z928,Z928⟩,Z2336,Z3824,(R Z5382 u90 90)⟩⟩,⟨⟨⟨Z247,(R Z5775 u114 114),Z247,Z247⟩,⟨Z1391,(R (R (R Z7744 u28 28) u44 44) u108 108),Z1391,Z1391⟩,(R u62 (R u54 Z2777 54) 62),(R (R Z4490 u100 100) u114 114)⟩,⟨⟨Z470,(R (R Z6865 u44 44) u108 108),Z470,Z470⟩,(R Z1813 u100 100),(R (R Z3259 u125 125) u128 128),(R Z4870 u114 114)⟩,⟨⟨(R u7 Z725 7),Z7106,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u120 Z2070 120),Z3611,(R Z5273 u86 86)⟩,⟨⟨(R u116 (R u84 Z1015 84) 116),Z7382,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,Z2418,Z3875,(R (R Z5441 u96 96) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5471 u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u93 Z1064 93),(R (R Z7419 u44 44) u108 108),(R u93 Z1064 93),(R u93 Z1064 93)⟩,Z2430,Z3886⟩,⟨⟨(R Z295 u78 78),(R Z5794 u124 124),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u94 (R u93 Z1474 93) 94),(R Z7751 u28 28),(R u94 (R u93 Z1474 93) 94),(R u94 (R u93 Z1474 93) 94)⟩,(R u62 (R u54 Z2792 54) 62),(R Z4531 u114 114)⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z6884,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,Z1819,Z3319,(R Z4893 u114 114)⟩,⟨⟨(R u71 Z746 71),Z7122,(R u71 Z746 71),(R u71 Z746 71)⟩,Z2083,Z3619,(R (R Z5279 u86 86) u114 114)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5602 u96 96) u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1158 71),Z7505,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2453,Z4046⟩,⟨⟨(R u71 Z331 71),(R (R Z5858 u114 114) u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u93 Z1592 93),(R (R Z7823 u44 44) u108 108),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u120 Z2914 120),(R Z4643 u124 124)⟩,⟨⟨Z540,Z6925,Z540,Z540⟩,Z1919,Z3384,(R Z5212 u86 86)⟩,⟨⟨(R Z806 u78 78),Z7181,(R Z806 u78 78),(R Z806 u78 78)⟩,(R (R (R Z2157 u44 44) u46 46) u58 58),Z3708,(R (R (R Z5301 u86 86) u114 114) u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5674 u100 100) u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u57 Z1239 57),Z7605,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u121 Z2550 121),(R Z4237 u86 86)⟩,⟨⟨(R u71 Z363 71),Z6778,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u65 Z1694 65),(R u57 Z3019 57),(R (R Z4702 u115 115) u124 124)⟩,⟨⟨(R Z594 u108 108),(R (R (R Z6997 u28 28) u44 44) u108 108),(R Z594 u108 108),(R Z594 u108 108)⟩,(R (R Z1976 u110 110) u118 118),Z3447,(R (R (R Z5242 u86 86) u96 96) u115 115)⟩,⟨⟨(R u65 Z856 65),(R (R Z7268 u44 44) u108 108),(R u65 Z856 65),(R u65 Z856 65)⟩,(R Z2238 u108 108),Z3762,(R (R Z5359 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z5738 u114 114) u115 115),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z1365 u28 28),Z7705,(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u54 Z2722 54),(R (R Z4307 u90 90) u124 124)⟩,⟨⟨(R u65 Z430 65),Z6832,(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R Z1762 u100 100) u114 114),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z4791 u90 90)⟩,⟨⟨(R (R (R u14 Z676 14) u30 30) u46 46),Z7081,(R (R (R u14 Z676 14) u30 30) u46 46),(R (R (R u14 Z676 14) u30 30) u46 46)⟩,(R u71 Z2019 71),Z3519,(R Z5260 u86 86)⟩,⟨⟨(R u84 Z948 84),Z7329,(R u84 Z948 84),(R u84 Z948 84)⟩,Z2401,Z3840,(R (R Z5392 u90 90) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5483 u115 115),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1079,(R (R Z7440 u44 44) u108 108),Z1079,Z1079⟩,Z2435,Z3947⟩,⟨⟨(R u7 Z317 7),(R Z5806 u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u94 (R u93 Z1481 93) 94),(R Z7760 u28 28),(R u94 (R u93 Z1481 93) 94),(R u94 (R u93 Z1481 93) 94)⟩,Z2843,Z4562⟩,⟨⟨Z499,Z6893,Z499,Z499⟩,(R (R Z1839 u44 44) u52 52),Z3337,(R (R Z5197 u86 86) u90 90)⟩,⟨⟨(R u14 Z761 14),(R (R (R Z7133 u28 28) u44 44) u108 108),(R u14 Z761 14),(R u14 Z761 14)⟩,(R u57 Z2097 57),Z3645,(R Z5285 u86 86)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5626 u96 96) u114 114),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1171 71),(R (R (R Z7527 u28 28) u44 44) u108 108),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z4206 u86 86) u100 100)⟩,⟨⟨(R u7 Z335 7),Z6719,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1598,(R (R Z7843 u44 44) u108 108),Z1598,Z1598⟩,(R u57 Z2941 57),(R Z4654 u115 115)⟩,⟨⟨Z548,(R Z6936 u28 28),Z548,Z548⟩,Z1923,Z3390,(R (R Z5216 u86 86) u114 114)⟩,⟨⟨Z811,Z7195,Z811,Z811⟩,(R (R (R Z2183 u108 108) u110 110) u122 122),Z3716,(R (R Z5308 u86 86) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5694 u100 100) u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u121 Z1276 121),(R (R Z7614 u44 44) u108 108),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u54 Z2579 54),(R (R Z4247 u86 86) u124 124)⟩,⟨⟨(R u71 Z369 71),Z6794,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u65 Z1704 65),(R u57 Z3029 57),(R (R Z4768 u86 86) u90 90)⟩,⟨⟨Z599,Z7040,Z599,Z599⟩,(R u7 Z1987 7),Z3456,(R (R Z5247 u86 86) u100 100)⟩,⟨⟨Z881,(R (R Z7287 u44 44) u108 108),Z881,Z881⟩,Z2310,Z3784,(R (R Z5367 u90 90) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5748 u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1374,(R (R Z7714 u44 44) u108 108),Z1374,Z1374⟩,Z2758,(R Z4434 u96 96)⟩,⟨⟨(R u14 Z446 14),(R Z6841 u28 28),(R u14 Z446 14),(R u14 Z446 14)⟩,Z1768,(R (R Z3232 u61 61) u64 64),(R Z4839 u100 100)⟩,⟨⟨(R u7 Z713 7),Z7088,(R u7 Z713 7),(R u7 Z713 7)⟩,Z2030,Z3550,(R Z5264 u86 86)⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),(R Z7343 u28 28),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,Z2406,Z3860,(R (R Z5404 u90 90) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5494 u114 114) u115 115),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u54 Z1092 54),(R (R (R Z7449 u28 28) u44 44) u108 108),(R u54 Z1092 54),(R u54 Z1092 54)⟩,Z2443,(R Z4002 u100 100)⟩,⟨⟨(R u71 Z321 71),(R (R Z5826 u114 114) u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1558,(R (R Z7778 u44 44) u108 108),Z1558,Z1558⟩,(R u120 Z2854 120),(R Z4583 u124 124)⟩,⟨⟨Z515,Z6903,Z515,Z515⟩,Z1894,Z3353,(R (R Z5201 u86 86) u90 90)⟩,⟨⟨(R u14 Z772 14),(R (R Z7148 u44 44) u108 108),(R u14 Z772 14),(R u14 Z772 14)⟩,(R u121 Z2119 121),Z3654,(R Z5291 u86 86)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5639 u96 96) u114 114),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1177,Z7547,Z1177,Z1177⟩,Z2489,(R Z4213 u86 86)⟩,⟨⟨(R u7 Z339 7),(R (R Z6727 u44 44) u108 108),(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u121 Z2955 121),Z4670⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z6947,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R u54 Z1940 54),Z3427,(R Z5221 u86 86)⟩,⟨⟨(R u1 Z827 1),(R Z7205 u28 28),(R u1 Z827 1),(R u1 Z827 1)⟩,(R (R (R Z2188 u108 108) u110 110) u122 122),Z3735,(R (R Z5321 u90 90) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5711 u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1296,(R (R Z7629 u44 44) u108 108),Z1296,Z1296⟩,Z2629,(R (R Z4262 u90 90) u96 96)⟩,⟨⟨(R u1 Z401 1),Z6801,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1726,(R u57 Z3033 57),(R Z4774 u86 86)⟩,⟨⟨(R u93 Z644 93),Z7052,(R u93 Z644 93),(R u93 Z644 93)⟩,(R u7 Z1996 7),Z3491,(R (R Z5251 u86 86) u100 100)⟩,⟨⟨(R Z887 u20 20),(R Z7297 u28 28),(R Z887 u20 20),(R Z887 u20 20)⟩,(R (R Z2320 u46 46) u61 61),Z3805,(R Z5374 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5766 u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1388,(R (R Z7729 u44 44) u108 108),Z1388,Z1388⟩,(R (R Z2767 u118 118) u125 125),(R (R Z4463 u96 96) u124 124)⟩,⟨⟨Z456,(R Z6847 u28 28),Z456,Z456⟩,Z1787,Z3256,(R Z4853 u114 114)⟩,⟨⟨(R u7 Z720 7),Z7099,(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z2054 u56 56),Z3570,(R Z5269 u86 86)⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),(R (R Z7373 u44 44) u108 108),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,Z2412,Z3864,(R (R Z5413 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5504 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1139 7),(R (R Z7470 u44 44) u108 108),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2449,Z4022⟩,⟨⟨(R u71 Z327 71),(R Z5839 u114 114),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1563,(R (R Z7808 u44 44) u108 108),Z1563,Z1563⟩,Z2865,(R Z4614 u124 124)⟩,⟨⟨Z525,(R (R Z6913 u44 44) u108 108),Z525,Z525⟩,Z1902,Z3373,(R (R Z5207 u86 86) u90 90)⟩,⟨⟨Z783,(R (R Z7163 u44 44) u108 108),Z783,Z783⟩,(R u121 Z2126 121),Z3668,(R (R Z5296 u86 86) u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5657 u100 100) u114 114),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R Z7584 u44 44) u108 108),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,(R (R Z2505 u108 108) u128 128),(R (R Z4229 u86 86) u114 114)⟩,⟨⟨(R u7 Z343 7),Z6767,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u1 Z1666 1),(R u121 Z2962 121),(R (R Z4686 u114 114) u124 124)⟩,⟨⟨Z577,(R Z6982 u28 28),Z577,Z577⟩,Z1963,Z3437,(R (R Z5238 u86 86) u96 96)⟩,⟨⟨(R u65 Z849 65),Z7227,(R u65 Z849 65),(R u65 Z849 65)⟩,(R Z2210 u44 44),Z3757,(R (R Z5344 u90 90) u96 96)⟩⟩,⟨⟨⟨Z159,(R Z5723 u124 124),Z159,Z159⟩,⟨Z1341,Z7668,Z1341,Z1341⟩,(R Z2634 u52 52),(R (R Z4289 u90 90) u114 114)⟩,⟨⟨(R u65 Z421 65),(R (R Z6814 u44 44) u108 108),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1756,(R u121 Z3060 121),(R (R Z4778 u86 86) u114 114)⟩,⟨⟨(R u14 Z657 14),Z7070,(R u14 Z657 14),(R u14 Z657 14)⟩,(R u71 Z2012 71),Z3503,(R (R (R Z5256 u86 86) u100 100) u124 124)⟩,⟨⟨(R Z938 u20 20),Z7313,(R Z938 u20 20),(R Z938 u20 20)⟩,(R (R Z2342 u110 110) u125 125),Z3825,(R (R Z5384 u90 90) u114 114)⟩⟩,⟨⟨⟨(R u14 Z267 14),(R (R Z5777 u114 114) u124 124),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1392,(R Z7745 u28 28),Z1392,Z1392⟩,(R u62 (R u54 Z2780 54) 62),(R (R Z4491 u100 100) u114 114)⟩,⟨⟨Z481,(R (R Z6870 u44 44) u108 108),Z481,Z481⟩,(R (R Z1814 u100 100) u115 115),(R (R Z3260 u125 125) u128 128),(R Z4877 u114 114)⟩,⟨⟨(R u71 Z736 71),Z7107,(R u71 Z736 71),(R u71 Z736 71)⟩,Z2071,Z3613,(R (R Z5275 u86 86) u124 124)⟩,⟨⟨(R u116 (R u84 Z1016 84) 116),Z7391,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,Z2420,Z3880,(R (R Z5448 u100 100) u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16932 ok16932)
