import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s40370 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227913) (lf 101166210547750) (lf 57349)) (node (lf 106113677910169) (lf 123154362794038) (lf 106113677910169) (lf 106113677910169)) (node (lf 1581121) (lf 963869282075590708) (lf 1581121) (lf 1581121)) (node (lf 53332690001951) (lf 8412724221582542372950) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 110511187435657) (lf 3309873) (lf 107759119564868) (lf 110511187435657)) (node (lf 11879637129) (lf 981902375571374166) (lf 11879637129) (lf 11879637129)) (node (lf 127007083520195) (lf 1008908577555300406) (lf 127007083520195) (lf 127007083520195)) (node (lf 1603338648727093284) (lf 693629115311538184) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 10134659219) (lf 3391845) (lf 10134659219) (lf 10134659219)) (node (lf 3154468903) (lf 963853888912801816) (lf 3154468903) (lf 3154468903)) (node (lf 5436448837) (lf 8855337977568157040698) (lf 5436448837) (lf 5436448837)) (node (lf 15906676909) (lf 828753600296828940) (lf 15906676909) (lf 15906676909))) (node (node (lf 828750302635278484) (lf 1026904286984699928) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 846777897163571348) (lf 94563100704812) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 14698569923) (lf 1053952271081635912) (lf 14698569923) (lf 14698569923)) (node (lf 8121147495) (lf 855766399552307222) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1335429) (lf 3178773) (lf 891806190613872682) (lf 1335429)) (node (lf 2885984291) (lf 1053944576446644282) (lf 2885984291) (lf 2885984291)) (node (lf 141300197630113) (lf 8265006135112823734324) (lf 141300197630113) (lf 141300197630113)) (node (lf 122610245099679) (lf 9150593986731289870426) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 94567664820356) (lf 3162431) (lf 94567664820356) (lf 94567664820356)) (node (lf 90068884532267570048622602) (lf 1117012563415990362) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 57729796874311) (lf 1026930672914726966) (lf 57729796874311) (lf 57729796874311)) (node (lf 108203214782563847118798918) (lf 765686710423339016) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1220755) (lf 3211631) (lf 1220755) (lf 1220755)) (node (lf 8781505959783715651750) (lf 900803493458673688) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027448523) (lf 9150566947541339553850) (lf 14027448523) (lf 14027448523)) (node (lf 16175194343) (lf 828744804740546580) (lf 16175194343) (lf 16175194343))) (node (node (lf 981886983952621714) (lf 94563100622859) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 16711622837) (lf 7379562415175108132908) (lf 16711622837) (lf 16711622837)) (node (lf 103367511432038939215151174) (lf 8412724213885960978504) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 206716307046488) (lf 828753601236353050) (lf 206716307046488) (lf 206716307046488)))) (node (node (node (lf 2483200005) (lf 3244315) (lf 1071961177267748926) (lf 2483200005)) (node (lf 29140078338053) (lf 1035933474257109003) (lf 29140078338053) (lf 29140078338053)) (node (lf 14161584323) (lf 1026919677798481972) (lf 14161584323) (lf 14161584323)) (node (lf 123710025113761) (lf 8855491120846208843872) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1695903) (lf 3293511) (lf 1695903) (lf 1695903)) (node (lf 1417261) (lf 1080989263955099748) (lf 1417261) (lf 1417261)) (node (lf 99135754527523827993837576) (lf 1035945568885194806) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 57731273498697) (lf 882780299661443080) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 47832447049751) (lf 3252619) (lf 47832447049751) (lf 47832447049751)) (node (lf 16174686383) (lf 1116976278525280280) (lf 16174686383) (lf 16174686383)) (node (lf 62128917192781) (lf 8412616123096857378880) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856716849) (lf 999880487445659668) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2214846491) (lf 864790088797028363) (lf 2214846491) (lf 2214846491)) (node (lf 105015911276699) (lf 1008900880974053420) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332287348761) (lf 1026938369496236108) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577847487) (lf 101165808025632) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 188423) (lf 3309863) (lf 122058139484248) (lf 188423)) (node (lf 15369281669) (lf 1053952273028038728) (lf 15369281669) (lf 15369281669)) (node (lf 125907571876035) (lf 8412724202890844700724) (lf 125907571876035) (lf 125907571876035)) (node (lf 15772459235) (lf 828743704423596040) (lf 15772459235) (lf 15772459235))) (node (node (lf 11879456909) (lf 3408215) (lf 11879456909) (lf 11879456909)) (node (lf 97318390243469) (lf 8412490000317058220056) (lf 97318390243469) (lf 97318390243469)) (node (lf 99740291233317385788735498) (lf 1080989262411497526) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407546245323) (lf 1071931485487693832) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 48929945346057) (lf 126452897726475) (lf 48929945346057) (lf 48929945346057)) (node (lf 3959873587) (lf 8855446045267516456984) (lf 3959873587) (lf 3959873587)) (node (lf 1008921229322158224) (lf 8486484164185122619456) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1153054011731607728) (lf 7305676347593705472022) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 14966579355) (lf 1053941275965161483) (lf 14966579355) (lf 14966579355)) (node (lf 1548461) (lf 9150566939844758159404) (lf 1548461) (lf 1548461)) (node (lf 52232909840411) (lf 1035953265466703948) (lf 52232909840411) (lf 52232909840411)) (node (lf 17248952513) (lf 101166076461092) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 548869) (lf 3178765) (lf 882796792335859750) (lf 548869)) (node (lf 12953329817) (lf 128651921014838) (lf 12953329817) (lf 12953329817)) (node (lf 175926222913568) (lf 1053941275965177908) (lf 175926222913568) (lf 175926222913568)) (node (lf 12913153249393488019486) (lf 9150593984532266614870) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 106507) (lf 3473717) (lf 936857580050448454) (lf 106507)) (node (lf 12416491657) (lf 1035945571099918422) (lf 12416491657) (lf 12416491657)) (node (lf 127008023044291) (lf 1116994970222805046) (lf 127008023044291) (lf 127008023044291)) (node (lf 129757741859012) (lf 720650713075810312) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 10403111059) (lf 3539301) (lf 10403111059) (lf 10403111059)) (node (lf 7449468967) (lf 1053925882802389016) (lf 7449468967) (lf 7449468967)) (node (lf 12248998395249496195084) (lf 1008908577555447866) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 62129856929871) (lf 765688909446594572) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1269787) (lf 1053925884748972056) (lf 1269787) (lf 1269787)) (node (lf 34638307680295) (lf 1035922479140749356) (lf 34638307680295) (lf 34638307680295)) (node (lf 1720468) (lf 8265105225299742343240) (lf 1720468) (lf 1720468)) (node (lf 7986798647) (lf 8191246163922941165590) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1597575) (lf 3326229) (lf 93465468403754) (lf 1597575)) (node (lf 11476967587) (lf 900825487650652224) (lf 11476967587) (lf 11476967587)) (node (lf 9445602264933595480224) (lf 900818886621462580) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 14967038111) (lf 9150612001129799385178) (lf 14967038111) (lf 14967038111))) (node (node (lf 385055) (lf 3440961) (lf 385055) (lf 385055)) (node (lf 129204361732267) (lf 1026943867054456843) (lf 129204361732267) (lf 129204361732267)) (node (lf 57729259986953) (lf 1117002666804314166) (lf 57729259986953) (lf 57729259986953)) (node (lf 127008828350631) (lf 855785093397463048) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1253525) (lf 3342703) (lf 1253525) (lf 1253525)) (node (lf 62126769446959) (lf 8412616101106624823320) (lf 62126769446959) (lf 62126769446959)) (node (lf 13893198023) (lf 8855446063959214129210) (lf 13893198023) (lf 13893198023)) (node (lf 16175194287) (lf 720657310145576980) (lf 16175194287) (lf 16175194287))) (node (node (lf 10403094669) (lf 1008900880973791243) (lf 10403094669) (lf 10403094669)) (node (lf 1116998273120764056) (lf 8265006130714777223212) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 122609976631447) (lf 9150593976835685220424) (lf 122609976631447) (lf 122609976631447)) (node (lf 16712122552) (lf 882790195266093082) (lf 16712122552) (lf 16712122552)))) (node (node (node (lf 10000343173) (lf 3178785) (lf 936857586492899398) (lf 10000343173)) (node (lf 10773348923200854310916) (lf 1116998268757737479) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15235342531) (lf 1116991671688069172) (lf 15235342531) (lf 15235342531)) (node (lf 123709957996704) (lf 8855473108646722584676) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 1140957193) (lf 3162443) (lf 1140957193) (lf 1140957193)) (node (lf 26941055082509) (lf 1053968763756265483) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912455614601) (lf 1026940568519524406) (lf 114912455614601) (lf 114912455614601)) (node (lf 66528037642341) (lf 891787498916200456) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 118207768879251) (lf 3449251) (lf 118207768879251) (lf 118207768879251)) (node (lf 16174686381) (lf 8486466127796380549144) (lf 16174686381) (lf 16174686381)) (node (lf 101553310987325458780586000) (lf 963875879145537600) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1657386792661942320) (lf 6051252714582900473878) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 2080595991) (lf 98961147199499) (lf 2080595991) (lf 2080595991)) (node (lf 855787295844221082) (lf 1080958476085723180) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 66526963769417) (lf 1117010363385823308) (lf 66526963769417) (lf 66526963769417)) (node (lf 140753999085758) (lf 891800693055733792) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 1237127) (lf 3244331) (lf 130854232637544) (lf 1237127)) (node (lf 8412526040113556504708) (lf 119855827861580) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907571875973) (lf 9150593965840568942644) (lf 125907571875973) (lf 125907571875973)) (node (lf 15504007363) (lf 8191020976244990836744) (lf 15504007363) (lf 15504007363))) (node (node (lf 14026940553) (lf 3277145) (lf 14026940553) (lf 14026940553)) (node (lf 130303739076749) (lf 810731499434704920) (lf 130303739076749) (lf 130303739076749)) (node (lf 129207314768067) (lf 1080992560946430006) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407411765419) (lf 675616916899020812) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 48930482233353) (lf 83566507786251) (lf 48930482233353) (lf 48930482233353)) (node (lf 12550824099) (lf 9150611964845915668504) (lf 12550824099) (lf 12550824099)) (node (lf 1080987069898621072) (lf 8634085138372831739968) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 811091) (lf 792716003695263766) (lf 811091) (lf 811091))) (node (node (lf 1318945) (lf 1116991671687872523) (lf 1318945) (lf 1318945)) (node (lf 35738356211743) (lf 8855446056262632734764) (lf 35738356211743) (lf 35738356211743)) (node (lf 122610245001371) (lf 1053968763756265548) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195139) (lf 936838888352776228) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 286731) (lf 3293453) (lf 999890383050309670) (lf 286731)) (node (lf 15101075617) (lf 864793387331960843) (lf 15101075617) (lf 15101075617)) (node (lf 106115691389089) (lf 837768491838160948) (lf 106115691389089) (lf 106115691389089)) (node (lf 123710025195679) (lf 8855473100950141190230) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 1155085) (lf 3408183) (lf 1071965570348023878) (lf 1155085)) (node (lf 96768164659336) (lf 1008926172358901850) (lf 96768164659336) (lf 96768164659336)) (node (lf 8486466157489772093574) (lf 981890277923356726) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 129757741613220) (lf 6494001586253917896712) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 14161240211) (lf 3342697) (lf 14161240211) (lf 14161240211)) (node (lf 12819243183) (lf 7896044216647034552344) (lf 12819243183) (lf 12819243183)) (node (lf 6376005711) (lf 1080966172667117626) (lf 6376005711) (lf 6376005711)) (node (lf 61030076833839) (lf 101164465848332) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10671579283) (lf 810742494416699403) (lf 10671579283) (lf 10671579283)) (node (lf 11437260579116744491030) (lf 7379535393577343860780) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 48934106587207) (lf 8855401035659521736776) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712130775) (lf 936831192845123606) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 873787397950718084) (lf 3277079) (lf 891809489148756016) (lf 873787397950718084)) (node (lf 12013854883) (lf 981890280943468608) (lf 12013854883) (lf 12013854883)) (node (lf 4765294659) (lf 8412616116499787612212) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018337) (lf 9150666044325327929434) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1187975) (lf 3195205) (lf 1187975) (lf 1187975)) (node (lf 129204361715875) (lf 1080987064931844192) (lf 129204361715875) (lf 129204361715875)) (node (lf 57730333745221) (lf 125351037075510) (lf 57730333745221) (lf 57730333745221)) (node (lf 1108016365720846534) (lf 101164197281800) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1220741) (lf 3457393) (lf 1220741) (lf 1220741)) (node (lf 11215908654132681342992) (lf 9150485864056349065240) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16040714439) (lf 8855464078357723643962) (lf 16040714439) (lf 16040714439)) (node (lf 16040943823) (lf 891813891221798932) (lf 16040943823) (lf 16040943823))) (node (node (lf 12684894349) (lf 1053936877918584843) (lf 12684894349) (lf 12684894349)) (node (lf 1414164371814629402) (lf 900814488574951468) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1108007568553951430) (lf 9150611991234194735176) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1941693) (lf 7674593220167616217120) (lf 1941693) (lf 1941693)))) (node (node (node (lf 11074117765) (lf 3326241) (lf 1071965575314260038) (lf 11074117765)) (node (lf 99517413499043) (lf 963880280480464968) (lf 99517413499043) (lf 99517413499043)) (node (lf 1613893) (lf 8634040095779488186420) (lf 1613893) (lf 1613893)) (node (lf 1859683) (lf 8855491124144743727206) (lf 1859683) (lf 1859683))) (node (node (lf 2214731785) (lf 3490125) (lf 2214731785) (lf 2214731785)) (node (lf 1351106279510409228) (lf 1117019159478976523) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 110514207752328) (lf 1117012562409111606) (lf 110514207752328) (lf 110514207752328)) (node (lf 13282196222757368004680) (lf 909801897425715208) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 963857191877664902) (lf 3187075) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12953460881) (lf 8265123213309972791320) (lf 12953460881) (lf 12953460881)) (node (lf 123709085573321) (lf 1035933474257207360) (lf 123709085573321) (lf 123709085573321)) (node (lf 141303419363505) (lf 720658409657204758) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 6375596055) (lf 981883680853491723) (lf 6375596055) (lf 6375596055)) (node (lf 12685107381) (lf 8412679162496524402732) (lf 12685107381) (lf 12685107381)) (node (lf 12691792317210438467608) (lf 1053962166686400588) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2105593) (lf 87967910264864) (lf 2105593) (lf 2105593)))) (node (node (node (lf 40133852274697) (lf 3391789) (lf 936853182003937342) (lf 40133852274697)) (node (lf 11745419427) (lf 125353386082380) (lf 11745419427) (lf 11745419427)) (node (lf 47834058006599) (lf 9150611980239078457396) (lf 47834058006599) (lf 47834058006599)) (node (lf 8634112179769926238370) (lf 6272568599774962565128) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 7674638256168252833928) (lf 3211615) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8707709976289488486540) (lf 7896017195049270280216) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128657491845314) (lf 8265006138411358617658) (lf 128657491845314) (lf 128657491845314)) (node (lf 1071986469458493610) (lf 693631315408535564) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 84122774184073) (lf 864774695634010123) (lf 84122774184073) (lf 84122774184073)) (node (lf 29140480991253) (lf 7379508371979579588652) (lf 29140480991253) (lf 29140480991253)) (node (lf 5839151123) (lf 8634103152771341254720) (lf 5839151123) (lf 5839151123)) (node (lf 2023651) (lf 909828289865531414) (lf 2023651) (lf 2023651))) (node (node (lf 10625756950164884619280) (lf 105557411676171) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 106115691405487) (lf 8855464070661142249516) (lf 106115691405487) (lf 106115691405487)) (node (lf 120410617757850) (lf 1117021358502264908) (lf 120410617757850) (lf 120410617757850)) (node (lf 3326211) (lf 828755801064947750) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 548899) (lf 3244303) (lf 101166478983210) (lf 548899)) (node (lf 123708011454609) (lf 1026922978682372154) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115557171361) (lf 7379562419573154644020) (lf 106115557171361) (lf 106115557171361)) (node (lf 15101321423) (lf 8412724223781565628506) (lf 15101321423) (lf 15101321423))) (node (node (lf 9887797121270329483274) (lf 3391803) (lf 114356189331536) (lf 9887797121270329483274)) (node (lf 1400875) (lf 1035947767908483083) (lf 1400875) (lf 1400875)) (node (lf 48933166964805) (lf 109956263641142) (lf 48933166964805) (lf 48933166964805)) (node (lf 57731273252903) (lf 747672311913824264) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10182836929063844724740) (lf 3457387) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 16040452267) (lf 7379562404179991855128) (lf 16040452267) (lf 16040452267)) (node (lf 7449731147) (lf 8634040099078023069754) (lf 7449731147) (lf 7449731147)) (node (lf 132507192090855) (lf 936825694213242892) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 14698111123) (lf 864785690750451723) (lf 14698111123) (lf 14698111123)) (node (lf 11437512784544503480342) (lf 8412553061706957799468) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 52232641470535) (lf 8486484168583169130568) (lf 52232641470535) (lf 52232641470535)) (node (lf 2039929) (lf 1071939182068957206) (lf 2039929) (lf 2039929)))) (node (node (node (lf 4630585349) (lf 3490073) (lf 891817192172601406) (lf 4630585349)) (node (lf 8338730055520019054755) (lf 1008911876090232843) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5570617411) (lf 9150485879449511854132) (lf 5570617411) (lf 5570617411)) (node (lf 6510223393) (lf 9150612004428334268512) (lf 6510223393) (lf 6510223393))) (node (node (lf 1302663) (lf 3162439) (lf 1302663) (lf 1302663)) (node (lf 1053937981860438178) (lf 1117015860944044043) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 48933703852041) (lf 136347495530550) (lf 48933703852041) (lf 48933703852041)) (node (lf 1108016365720617126) (lf 7305766411889671651336) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 47830433718291) (lf 3391859) (lf 47830433718291) (lf 47830433718291)) (node (lf 11879702701) (lf 1026904284635693080) (lf 11879702701) (lf 11879702701)) (node (lf 62127843434569) (lf 900825483691229248) (lf 62127843434569) (lf 62127843434569)) (node (lf 8855513644349823500462) (lf 855765298966937620) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 103364831690892) (lf 98959670804491) (lf 103364831690892) (lf 103364831690892)) (node (lf 105016045559979) (lf 8412616112101741101100) (lf 105016045559979) (lf 105016045559979)) (node (lf 1108007568553853078) (lf 9150639012831959007304) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17248936159) (lf 909828290536620064) (lf 17248936159) (lf 17248936159)))) (node (node (node (lf 13221798021) (lf 3260709) (lf 114361558040656) (lf 13221798021)) (node (lf 11611185285) (lf 1008916276754251848) (lf 11611185285) (lf 11611185285)) (node (lf 97926681079912863791333380) (lf 8486484157588052852788) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778806307) (lf 630578721601978376) (lf 6778806307) (lf 6778806307))) (node (node (lf 5436088337) (lf 3260753) (lf 5436088337) (lf 5436088337)) (node (lf 130304007577771) (lf 774702703892070424) (lf 130304007577771) (lf 130304007577771)) (node (lf 50033081294923) (lf 1080987063388209206) (lf 50033081294923) (lf 50033081294923)) (node (lf 1630363545429098570) (lf 999873890375893000) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 13745439023113) (lf 98965106622475) (lf 13745439023113) (lf 13745439023113)) (node (lf 8855301943827497320592) (lf 9150566928849641881624) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 123709085524113) (lf 8265105220901695832128) (lf 123709085524113) (lf 123709085524113)) (node (lf 1153054011731837136) (lf 7305658333195195957270) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 12819112095) (lf 1026919680147488820) (lf 12819112095) (lf 12819112095)) (node (lf 12953559213) (lf 8412697176895033917484) (lf 12953559213) (lf 12953559213)) (node (lf 1794139) (lf 1035951066443415628) (lf 1794139) (lf 1794139)) (node (lf 17249018097) (lf 828759099465662500) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 9740205143286557491204) (lf 3178801) (lf 891820485338775620) (lf 9740205143286557491204)) (node (lf 11879637157) (lf 128651921014860) (lf 11879637157) (lf 11879637157)) (node (lf 98531217785703672605851654) (lf 9150666023434607001652) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731139018789) (lf 675614716802023432) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 5570207763) (lf 3342687) (lf 5570207763) (lf 5570207763)) (node (lf 3288719403) (lf 8486313005409049673752) (lf 3288719403) (lf 3288719403)) (node (lf 44535388921869) (lf 8043681238323460374586) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906726117) (lf 720652913172807692) (lf 15906726117) (lf 15906726117))) (node (node (lf 101715631349909) (lf 981868290710913048) (lf 101715631349909) (lf 101715631349909)) (node (lf 1387137825643986964) (lf 8855247897879028072492) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1728659) (lf 981894675969966152) (lf 1728659) (lf 1728659)) (node (lf 1859763) (lf 101165136936982) (lf 1859763) (lf 1859763))) (node (node (lf 10625756967207516176400) (lf 117656804573238) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 12953575583) (lf 9150620983040286703660) (lf 12953575583) (lf 12953575583)) (node (lf 1826911) (lf 8486484176279750525014) (lf 1826911) (lf 1826911)) (node (lf 3547567) (lf 882806693175001126) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 90117) (lf 3260681) (lf 999900283486847014) (lf 90117)) (node (lf 123705863954585) (lf 123151745204235) (lf 123705863954585) (lf 123705863954585)) (node (lf 35738356162593) (lf 981883680853508148) (lf 35738356162593) (lf 35738356162593)) (node (lf 52232909938767) (lf 8486511197877514797142) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 13490069641) (lf 3375413) (lf 1071964470836396100) (lf 13490069641)) (node (lf 12416508041) (lf 1008923973335646294) (lf 12416508041) (lf 12416508041)) (node (lf 118211393167559) (lf 1026922976333217846) (lf 118211393167559) (lf 118211393167559)) (node (lf 130307497681093) (lf 693629116385280008) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 10403094675) (lf 3424613) (lf 10403094675) (lf 10403094675)) (node (lf 4228243499) (lf 981868287690719256) (lf 4228243499) (lf 4228243499)) (node (lf 44535388872717) (lf 9150485882748046737466) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080994218402152620) (lf 7453232280287582666764) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 828746454143238280) (lf 1026904284635267083) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 828761849185206420) (lf 963864884029079596) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14698569875) (lf 1080973869248512072) (lf 14698569875) (lf 14698569875)) (node (lf 8121147479) (lf 882787996242837526) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1597573) (lf 3195157) (lf 891806191687614506) (lf 1597573)) (node (lf 2886000675) (lf 1080966174210916410) (lf 2886000675) (lf 2886000675)) (node (lf 7121298999747529801888) (lf 8412580087702768582708) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 14967070927) (lf 8486529214475047567450) (lf 14967070927) (lf 14967070927))) (node (node (lf 253969) (lf 3350935) (lf 253969) (lf 253969)) (node (lf 90068884532267569981440010) (lf 1117012562409111563) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535120453641) (lf 1035937872303685686) (lf 44535120453641) (lf 44535120453641)) (node (lf 108203214782563847118798886) (lf 7305703361494888349704) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 12147925139) (lf 3244399) (lf 12147925139) (lf 12147925139)) (node (lf 1450033) (lf 7896107267041817853976) (lf 1450033) (lf 1450033)) (node (lf 14027448519) (lf 8412724206189379584058) (lf 14027448519) (lf 14027448519)) (node (lf 132507192058063) (lf 7305586274501646270484) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10805797013) (lf 963864887317676076) (lf 10805797013) (lf 10805797013)) (node (lf 12953526425) (lf 864785691555921964) (lf 12953526425) (lf 12953526425)) (node (lf 103367511432038939215151126) (lf 8486511190180933402696) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17181909238) (lf 936849887898239002) (lf 17181909238) (lf 17181909238)))) (node (node (node (lf 4630683653) (lf 3277083) (lf 107764488273988) (lf 4630683653)) (node (lf 55528894341157) (lf 1053947873035026443) (lf 55528894341157) (lf 55528894341157)) (node (lf 15235326147) (lf 1035926877187440692) (lf 15235326147) (lf 15235326147)) (node (lf 141302345490593) (lf 9150639026026098540640) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 1695919) (lf 3342663) (lf 1695919) (lf 1695919)) (node (lf 26941055131685) (lf 1080989262411497483) (lf 26941055131685) (lf 26941055131685)) (node (lf 99135754527527676485861384) (lf 1053959967663112246) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66528037642343) (lf 882780300735184904) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 84022336846697872777953286) (lf 3375481) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 132504104607919) (lf 8043744270026546003992) (lf 132504104607919) (lf 132504104607919)) (node (lf 62127843418129) (lf 8486403099391829803072) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129454063665) (lf 81370840498196) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2214846487) (lf 900818890580885556) (lf 2214846487) (lf 2214846487)) (node (lf 105015911211163) (lf 1026915279751970860) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526426882121) (lf 1035945568885194828) (lf 66526426882121) (lf 66526426882121)) (node (lf 16577716415) (lf 1071957877122252832) (lf 16577716415) (lf 16577716415)))) (node (node (node (lf 319495) (lf 3326247) (lf 12348883032) (lf 319495)) (node (lf 99517413499013) (lf 1080973870792310856) (lf 99517413499013) (lf 99517413499013)) (node (lf 15369543875) (lf 8486511179185817124916) (lf 15369543875) (lf 15369543875)) (node (lf 15369789635) (lf 7305577260705321746440) (lf 15369789635) (lf 15369789635))) (node (node (lf 14026940557) (lf 3490135) (lf 14026940557) (lf 14026940557)) (node (lf 130304007577765) (lf 8486276976612030644248) (lf 130304007577765) (lf 130304007577765)) (node (lf 120410416439491) (lf 1117018059967332406) (lf 120410416439491) (lf 120410416439491)) (node (lf 131407546245291) (lf 5903633720499123699724) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 18143619751945) (lf 774702707851493400) (lf 18143619751945) (lf 18143619751945)) (node (lf 12550840499) (lf 9150593950447406153752) (lf 12550840499) (lf 12550840499)) (node (lf 1080978823360086160) (lf 9150566950839874437184) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1153054011597390000) (lf 828759098526138390) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 12819095703) (lf 1080962875676033076) (lf 12819095703) (lf 12819095703)) (node (lf 1564735) (lf 8412724198492798189612) (lf 1564735) (lf 1564735)) (node (lf 12765570287405265141786) (lf 1053967664244621388) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 17248821441) (lf 1071957877390688292) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 155655) (lf 3195149) (lf 891803991590617126) (lf 155655)) (node (lf 15100813465) (lf 131950455947318) (lf 15100813465) (lf 15100813465)) (node (lf 106115691421881) (lf 1080962874132054068) (lf 106115691421881) (lf 106115691421881)) (node (lf 123710025195735) (lf 8486529212276024311894) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 221195) (lf 3506485) (lf 936857581124190278) (lf 221195)) (node (lf 12416589961) (lf 1035945568885194763) (lf 12416589961) (lf 12416589961)) (node (lf 7896134315035445444742) (lf 900825483422728246) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 129757741858980) (lf 720650714149552136) (lf 129757741858980) (lf 129757741858980))) (node (node (lf 12013723795) (lf 3359079) (lf 12013723795) (lf 12013723795)) (node (lf 7449600047) (lf 1080947480969265176) (lf 7449600047) (lf 7449600047)) (node (lf 1695823) (lf 1026922976333365306) (lf 1695823) (lf 1695823)) (node (lf 62129856929839) (lf 828759097855049740) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 50031738740763) (lf 1080947482513244184) (lf 50031738740763) (lf 50031738740763)) (node (lf 30239992635415) (lf 1053936877918666796) (lf 30239992635415) (lf 30239992635415)) (node (lf 14094467220) (lf 8412679177889687191624) (lf 14094467220) (lf 14094467220)) (node (lf 7986667575) (lf 891795196571336726) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1335443) (lf 3162391) (lf 101166881636400) (lf 1335443)) (node (lf 12013838499) (lf 105562176585792) (lf 12013838499) (lf 12013838499)) (node (lf 9445602264933327044768) (lf 7896107282434980642868) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 8265145767599913156766) (lf 8855473103149164445786) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 647199) (lf 3473729) (lf 647199) (lf 647199)) (node (lf 102815948431523) (lf 1035951068658057312) (lf 102815948431523) (lf 102815948431523)) (node (lf 48933703852101) (lf 117653516156982) (lf 48933703852101) (lf 48933703852101)) (node (lf 135805726941383) (lf 891813890416492552) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 10268876933) (lf 3375473) (lf 10268876933) (lf 10268876933)) (node (lf 62126769446957) (lf 8486403077401597247512) (lf 62126769446957) (lf 62126769446957)) (node (lf 14966972619) (lf 9150593969139103825978) (lf 14966972619) (lf 14966972619)) (node (lf 16040943847) (lf 828753600833699860) (lf 16040943847) (lf 16040943847))) (node (node (lf 12684845205) (lf 1026915279751708683) (lf 12684845205) (lf 12684845205)) (node (lf 1531963) (lf 8412580083304722071596) (lf 1531963) (lf 1531963)) (node (lf 135804653068487) (lf 8486529204579442917448) (lf 135804653068487) (lf 135804653068487)) (node (lf 17181909176) (lf 891797394520850458) (lf 17181909176) (lf 17181909176)))) (node (node (node (lf 11074084997) (lf 3211553) (lf 108863999901766) (lf 11074084997)) (node (lf 11611185315) (lf 1116998269764829248) (lf 11611185315) (lf 11611185315)) (node (lf 14161633475) (lf 8043744285419708792884) (lf 14161633475) (lf 14161633475)) (node (lf 140752589668512) (lf 9150621013826612281444) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 2214731789) (lf 3195211) (lf 2214731789) (lf 2214731789)) (node (lf 1351106279510458404) (lf 1080990363466727526) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 114912455598217) (lf 1035947767908483126) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129454227529) (lf 8191246156226359771144) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 711652314142883974) (lf 3473785) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 106114751766673) (lf 8634040080386325397528) (lf 106114751766673) (lf 106114751766673)) (node (lf 101553901283135817486237712) (lf 981890277923455040) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1657386792259289136) (lf 828750302432985110) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 4228112411) (lf 963869285364187188) (lf 4228112411) (lf 4228112411)) (node (lf 855787295844155546) (lf 1116987273641558060) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 53332287234073) (lf 1008926169741606988) (lf 53332287234073) (lf 53332287234073)) (node (lf 140753998954686) (lf 891800694129475616) (lf 140753998954686) (lf 140753998954686)))) (node (node (node (lf 1368199) (lf 3260715) (lf 882809986475393086) (lf 1368199)) (node (lf 1368103) (lf 119852807847947) (lf 1368103) (lf 1368103)) (node (lf 15369543813) (lf 8486529193584326639668) (lf 15369543813) (lf 15369543813)) (node (lf 15504007331) (lf 666607518621007880) (lf 15504007331) (lf 15504007331))) (node (node (lf 11879587985) (lf 3473755) (lf 11879587985) (lf 11879587985)) (node (lf 6936768500368374268044) (lf 7084360455804573614104) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 119860593516738) (lf 1117021358502264886) (lf 119860593516738) (lf 119860593516738)) (node (lf 129207851638955) (lf 8781325796003048243212) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 10330573015638421454868) (lf 837753102634795032) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 12550824083) (lf 8855473066865280729112) (lf 12550824083) (lf 12550824083)) (node (lf 1728595) (lf 8855446067257749012544) (lf 1728595) (lf 1728595)) (node (lf 811059) (lf 855785094336987158) (lf 811059) (lf 811059))) (node (node (lf 35736342700049) (lf 102263641554998) (lf 35736342700049) (lf 35736342700049)) (node (lf 34638576148527) (lf 9150593961442522431532) (lf 34638576148527) (lf 34638576148527)) (node (lf 122060489244874) (lf 1080990361923141708) (lf 122060489244874) (lf 122060489244874)) (node (lf 3227907) (lf 936838889426518052) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 548875) (lf 3326221) (lf 91266445148198) (lf 548875)) (node (lf 106113677861009) (lf 900822189115768890) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115691323553) (lf 8264979113515059462196) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025162959) (lf 8855491115348650704982) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 9887652990688889487364) (lf 3424567) (lf 999907975907491910) (lf 9887652990688889487364)) (node (lf 101166211170440) (lf 1026940568519524359) (lf 101166211170440) (lf 101166211170440)) (node (lf 8486466157489704943750) (lf 1026926274868150326) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892455) (lf 828753600028393480) (lf 1892455) (lf 1892455))) (node (node (lf 7748434236364146507923) (lf 3359083) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040468655) (lf 8043618169236979400728) (lf 16040468655) (lf 16040468655)) (node (lf 7449747535) (lf 1116994970222952506) (lf 7449747535) (lf 7449747535)) (node (lf 110620845065368920025317422) (lf 7453376395475658784780) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12550660251) (lf 94561624227851) (lf 12550660251) (lf 12550660251)) (node (lf 11437512784544503578662) (lf 837764093791649836) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232775721031) (lf 9150548940839411433544) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023655) (lf 8781587010278994346006) (lf 2023655) (lf 2023655)))) (node (node (node (lf 872488965) (lf 3293463) (lf 891809490222497840) (lf 872488965)) (node (lf 15235080355) (lf 981890277923356683) (lf 15235080355) (lf 15235080355)) (node (lf 5033730115) (lf 8486403092794760036404) (lf 5033730115) (lf 5033730115)) (node (lf 53332689952801) (lf 8486529217773582450784) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1302673) (lf 3227973) (lf 1302673) (lf 1302673)) (node (lf 129205167055019) (lf 1080987063388209163) (lf 129205167055019) (lf 129205167055019)) (node (lf 48933166948361) (lf 126450682921014) (lf 48933166948361) (lf 48933166948361)) (node (lf 1108016365720846502) (lf 999900281473581064) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1482901) (lf 3482023) (lf 1482901) (lf 1482901)) (node (lf 11216124826914795126800) (lf 963853888912982040) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16040845519) (lf 9150611983537613340730) (lf 16040845519) (lf 16040845519)) (node (lf 16040943791) (lf 936849887495585812) (lf 16040943791) (lf 16040943791))) (node (node (lf 12684796045) (lf 1080958476085461003) (lf 12684796045) (lf 12684796045)) (node (lf 1414164371814563866) (lf 7896107278036934131756) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 999917328870719638) (lf 8634112164368642523208) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17181802684) (lf 747685504979615776) (lf 17181802684) (lf 17181802684)))) (node (node (node (lf 13221601413) (lf 3178789) (lf 936859785516154954) (lf 13221601413)) (node (lf 125905692565667) (lf 963880277192015883) (lf 125905692565667) (lf 125905692565667)) (node (lf 55530236715075) (lf 8855401024664405458996) (lf 55530236715075) (lf 55530236715075)) (node (lf 6913040483) (lf 9150666050922397696102) (lf 6913040483) (lf 6913040483))) (node (node (lf 3288473609) (lf 3178833) (lf 3288473609) (lf 3288473609)) (node (lf 97318390292645) (lf 1117021359509012586) (lf 97318390292645) (lf 97318390292645)) (node (lf 114362699792520) (lf 1026943867054456886) (lf 114362699792520) (lf 114362699792520)) (node (lf 13282196226605860044872) (lf 909801898499457032) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 963857191810515078) (lf 3219847) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 16174817457) (lf 8412697165899917639704) (lf 16174817457) (lf 16174817457)) (node (lf 132505178595529) (lf 1053947873035124800) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507191877809) (lf 7305649325995941199894) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 6375858207) (lf 1008905279020367879) (lf 6375858207) (lf 6375858207)) (node (lf 12685107373) (lf 8855401020266358947884) (lf 12685107373) (lf 12685107373)) (node (lf 12691900403601495359512) (lf 1080983764853276748) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2105585) (lf 828753601907441700) (lf 2105585) (lf 2105585)))) (node (node (node (lf 9739988966106397196292) (lf 3440941) (lf 104460584681534) (lf 9739988966106397196292)) (node (lf 15503515811) (lf 125351037075467) (lf 15503515811) (lf 15503515811)) (node (lf 56630687899719) (lf 8634112153373526245428) (lf 56630687899719) (lf 56630687899719)) (node (lf 1876069) (lf 6493929528659879837704) (lf 1876069) (lf 1876069))) (node (node (lf 1204243) (lf 3244383) (lf 1204243) (lf 1204243)) (node (lf 8707709974640019669132) (lf 8043591147639215128600) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1053962173398212802) (lf 8412580091001303466042) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1062978719843958954) (lf 6272613637970259607564) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 101715094462613) (lf 900803497418096664) (lf 101715094462613) (lf 101715094462613)) (node (lf 1387137825643986964) (lf 810742496027377708) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1761491) (lf 8855464081656258527296) (lf 1761491) (lf 1761491)) (node (lf 2023635) (lf 936849887629803542) (lf 2023635) (lf 2023635))) (node (node (lf 10625756967207516225560) (lf 109960223064118) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 106115691405471) (lf 9150611975841031946284) (lf 106115691405471) (lf 106115691405471)) (node (lf 794715) (lf 1117024657037197388) (lf 794715) (lf 794715)) (node (lf 3449251) (lf 828759099599880230) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260687) (lf 101166479114282) (lf 77978150488493595035746308)) (node (lf 8265006124671624741008) (lf 1026922976333217803) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 106115557105825) (lf 864790089602433076) (lf 106115557105825) (lf 106115557105825)) (node (lf 15101321375) (lf 8486511200076538052698) (lf 15101321375) (lf 15101321375))) (node (node (lf 9731940485) (lf 3440955) (lf 122052770775128) (lf 9731940485)) (node (lf 58827831877675) (lf 1053962168632688730) (lf 58827831877675) (lf 58827831877675)) (node (lf 57729259987013) (lf 963880277192015926) (lf 57729259987013) (lf 57729259987013)) (node (lf 61029808365607) (lf 7305676339897124077576) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1243006692703223812) (lf 3506539) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12819226791) (lf 7896071238244798824472) (lf 12819226791) (lf 12819226791)) (node (lf 6375989319) (lf 8265123232001670463546) (lf 6375989319) (lf 6375989319)) (node (lf 16175194347) (lf 76972793987084) (lf 16175194347) (lf 16175194347))) (node (node (lf 14698373275) (lf 900814492534374444) (lf 14698373275) (lf 14698373275)) (node (lf 12953526453) (lf 8633913990591875072044) (lf 12953526453) (lf 12953526453)) (node (lf 52232641470487) (lf 8634058121173113978952) (lf 52232641470487) (lf 52232641470487)) (node (lf 1693419988264484952) (lf 999881587628425238) (lf 1693419988264484952) (lf 1693419988264484952)))) (node (node (node (lf 1409392645) (lf 3522841) (lf 936853188446388286) (lf 1409392645)) (node (lf 1351717) (lf 1026926277217255488) (lf 1351717) (lf 1351717)) (node (lf 6644359235) (lf 963869282075770932) (lf 6644359235) (lf 6644359235)) (node (lf 53332287299617) (lf 8634112177562782056544) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1433735) (lf 3211591) (lf 1433735) (lf 1433735)) (node (lf 1053944579064430763) (lf 1035953267681312868) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 57729796874249) (lf 981902372551442486) (lf 57729796874249) (lf 57729796874249)) (node (lf 9076870067985174806694) (lf 855758701897170952) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 30238650343447) (lf 3424627) (lf 30238650343447) (lf 30238650343447)) (node (lf 106114751783085) (lf 1035911484024651800) (lf 106114751783085) (lf 106114751783085)) (node (lf 62128917192783) (lf 7896107289032050409536) (lf 62128917192783) (lf 62128917192783)) (node (lf 1974385) (lf 891794095985967124) (lf 1974385) (lf 1974385))) (node (node (lf 103364428988556) (lf 837768495797583924) (lf 103364428988556) (lf 103364428988556)) (node (lf 105016045559963) (lf 9150485875051465343020) (lf 105016045559963) (lf 105016045559963)) (node (lf 9076798001593970114710) (lf 9150666034429723279432) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17248936127) (lf 936849888300892192) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 7231862348606289805445) (lf 3162407) (lf 999913478834339920) (lf 7231862348606289805445)) (node (lf 15369347237) (lf 1026930675263766600) (lf 15369347237) (lf 15369347237)) (node (lf 11953940559313576148996) (lf 8634058110177997701172) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7181492323) (lf 5534689829625983565832) (lf 7181492323) (lf 7181492323))) (node (node (lf 5436219409) (lf 3293521) (lf 5436219409) (lf 5436219409)) (node (lf 95119232770189) (lf 7895981166252251250712) (lf 95119232770189) (lf 95119232770189)) (node (lf 58829979623499) (lf 1117015860944044086) (lf 58829979623499) (lf 58829979623499)) (node (lf 1630363545429098538) (lf 74773770731528) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 48929945346069) (lf 109960223064075) (lf 48929945346069) (lf 48929945346069)) (node (lf 1466419) (lf 8412724187497681911832) (lf 1466419) (lf 1466419)) (node (lf 132505178546321) (lf 8412679173491640680512) (lf 132505178546321) (lf 132505178546321)) (node (lf 1153054011731837104) (lf 7674593214670058078230) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 14966595743) (lf 1026919677798285323) (lf 14966595743) (lf 14966595743)) (node (lf 1581245) (lf 8486484153190006341676) (lf 1581245) (lf 1581245)) (node (lf 6376087627) (lf 1053965465221333068) (lf 6376087627) (lf 6376087627)) (node (lf 17249018081) (lf 891813892295540772) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 9740205143287027277830) (lf 3211569) (lf 936856480538820676) (lf 9740205143287027277830)) (node (lf 12416508069) (lf 131948912148491) (lf 12416508069) (lf 12416508069)) (node (lf 98531217821732469624815622) (lf 900822184887795766) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1603338648727339076) (lf 675614717875765256) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 1812127763) (lf 3490145) (lf 1812127763) (lf 1812127763)) (node (lf 3288719399) (lf 8855247886883911794712) (lf 3288719399) (lf 3288719399)) (node (lf 5167996997) (lf 8265042167208377647162) (lf 5167996997) (lf 5167996997)) (node (lf 15906726061) (lf 8781370831999322030092) (lf 15906726061) (lf 15906726061))) (node (node (lf 101715094446217) (lf 1008889885857349639) (lf 101715094446217) (lf 101715094446217)) (node (lf 169328347742228) (lf 9150395803058917769260) (lf 169328347742228) (lf 169328347742228)) (node (lf 14698602707) (lf 1008916274136842312) (lf 14698602707) (lf 14698602707)) (node (lf 1728691) (lf 1071957876451164182) (lf 1728691) (lf 1728691))) (node (node (lf 10805829785) (lf 117653515976715) (lf 10805829785) (lf 10805829785)) (node (lf 12819325103) (lf 9150666019036560490540) (lf 12819325103) (lf 12819325103)) (node (lf 53332690034775) (lf 8634058128869695373398) (lf 53332690034775) (lf 53332690034775)) (node (lf 3383707) (lf 891813892429758502) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 155653) (lf 3293449) (lf 101166210678822) (lf 155653)) (node (lf 123708011454623) (lf 125351036895243) (lf 123708011454623) (lf 123708011454623)) (node (lf 175926223028272) (lf 1008905279020384308) (lf 175926223028272) (lf 175926223028272)) (node (lf 105784551419033653416149022) (lf 8634085150467459645526) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 13490135177) (lf 3391797) (lf 909835982286176326) (lf 13490135177)) (node (lf 12416589989) (lf 1026938371845161046) (lf 12416589989) (lf 12416589989)) (node (lf 127007486189767) (lf 1053944574500094006) (lf 127007486189767) (lf 127007486189767)) (node (lf 125909316706469) (lf 828750301493461000) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 12013707411) (lf 3457381) (lf 12013707411) (lf 12013707411)) (node (lf 7449468971) (lf 1008889885857595416) (lf 7449468971) (lf 7449468971)) (node (lf 5436448781) (lf 963872580610654266) (lf 5436448781) (lf 5436448781)) (node (lf 1957999) (lf 828755799320117260) (lf 1957999) (lf 1957999))) (node (node (lf 828750302635278472) (lf 1035911486239457304) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 846776247694688404) (lf 981879282806997036) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14161584277) (lf 1117002666804346952) (lf 14161584277) (lf 14161584277)) (node (lf 8121147447) (lf 7674737329858134196246) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1204359) (lf 3227925) (lf 909820589123387434) (lf 1204359)) (node (lf 3422904355) (lf 1080966172666970123) (lf 3422904355) (lf 3422904355)) (node (lf 9445602264933595545776) (lf 8486367063997741006900) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 14967070879) (lf 8634103167064992415834) (lf 14967070879) (lf 14967070879))) (node (node (lf 385041) (lf 3375425) (lf 385041) (lf 385041)) (node (lf 96218878664867) (lf 1026943867054456839) (lf 96218878664867) (lf 96218878664867)) (node (lf 57730333745223) (lf 1053952271081603126) (lf 57730333745223) (lf 57730333745223)) (node (lf 131407143526599) (lf 792708307113869320) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10268876933) (lf 3285391) (lf 10268876933) (lf 10268876933)) (node (lf 35737416622125) (lf 8043681219631762702360) (lf 35737416622125) (lf 35737416622125)) (node (lf 14966989007) (lf 8486511182484352008250) (lf 14966989007) (lf 14966989007)) (node (lf 132507192058031) (lf 675621313871790100) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10805797005) (lf 981879282806915083) (lf 10805797005) (lf 10805797005)) (node (lf 16711688377) (lf 7896071249239915102252) (lf 16711688377) (lf 16711688377)) (node (lf 103367511405016791359471638) (lf 8634085142770878251080) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 140754200477880) (lf 101165405241370) (lf 140754200477880) (lf 140754200477880)))) (node (node (node (lf 4630814725) (lf 3293467) (lf 107764488405060) (lf 4630814725)) (node (lf 55528894275589) (lf 1080969472745799744) (lf 55528894275589) (lf 55528894275589)) (node (lf 13624729795) (lf 1053941275965358132) (lf 13624729795) (lf 13624729795)) (node (lf 141302345375905) (lf 9150666047623862812768) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 927837191354318982) (lf 3457353) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 26941055131661) (lf 1117018060974129252) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912455614661) (lf 1080981565829988406) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129454243913) (lf 7453376393276635529224) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 84023517438318590189256710) (lf 3408249) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953460909) (lf 8265105198911463276568) (lf 12953460909) (lf 12953460909)) (node (lf 62128917192777) (lf 8855337980866691924032) (lf 62128917192777) (lf 62128917192777)) (node (lf 1657386792662138960) (lf 828747003898052630) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 4228128799) (lf 900818886352863243) (lf 4228128799) (lf 4228128799)) (node (lf 102816351084699) (lf 1035922479140929580) (lf 102816351084699) (lf 102816351084699)) (node (lf 48934106505241) (lf 1053959967663112268) (lf 48934106505241) (lf 48934106505241)) (node (lf 16040845503) (lf 882793493800976416) (lf 16040845503) (lf 16040845503)))) (node (node (node (lf 581639) (lf 3162411) (lf 130854232637528) (lf 581639)) (node (lf 125905692565637) (lf 1117002667811340360) (lf 125905692565637) (lf 125905692565637)) (node (lf 15369576645) (lf 8634085131775761973300) (lf 15369576645) (lf 15369576645)) (node (lf 15369789603) (lf 7674512142180183867400) (lf 15369789603) (lf 15369789603))) (node (node (lf 10805715081) (lf 3178841) (lf 10805715081) (lf 10805715081)) (node (lf 130304007577741) (lf 8855211858086892765208) (lf 130304007577741) (lf 130304007577741)) (node (lf 129206509461699) (lf 1053968763756265526) (lf 129206509461699) (lf 129206509461699)) (node (lf 130307900137643) (lf 7305586270103599759372) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 48930482233365) (lf 810731504870522904) (lf 48930482233365) (lf 48930482233365)) (node (lf 12148170915) (lf 8486529178191163850776) (lf 12148170915) (lf 12148170915)) (node (lf 1080987069898670224) (lf 8412724209487914467392) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 974947) (lf 7305703369191469744150) (lf 974947) (lf 974947))) (node (node (lf 14966579351) (lf 1080962874132037643) (lf 14966579351) (lf 14966579351)) (node (lf 35738356244535) (lf 8486511174787770613804) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610245066955) (lf 1080989262411497548) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162371) (lf 882795692824231972) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 548871) (lf 3244301) (lf 891803992664358950) (lf 548871)) (node (lf 12953329809) (lf 131948911968267) (lf 12953329809) (lf 12953329809)) (node (lf 106115691421857) (lf 1116991671687888948) (lf 106115691421857) (lf 106115691421857)) (node (lf 123710025195727) (lf 8855464093750886432854) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 352267) (lf 3522869) (lf 999907975236354118) (lf 352267)) (node (lf 828759099600830600) (lf 1080981565829988363) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8486430125394151096454) (lf 105558217064502) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 125909249589412) (lf 7305649318299359805448) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 14161207443) (lf 3457383) (lf 14161207443) (lf 14161207443)) (node (lf 11879702699) (lf 7379535382582227583000) (lf 11879702699) (lf 11879702699)) (node (lf 5436465227) (lf 1035930175722324026) (lf 5436465227) (lf 5436465227)) (node (lf 62129856897103) (lf 936849886958714892) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10404224882845061103626) (lf 1080947480969019403) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 34638307581975) (lf 1080958476085542956) (lf 34638307581975) (lf 34638307581975)) (node (lf 1605780) (lf 8486466154184659615816) (lf 1605780) (lf 1605780)) (node (lf 2040055) (lf 8781541974282720559126) (lf 2040055) (lf 2040055)))) (node (node (node (lf 1597587) (lf 3211543) (lf 101166881767472) (lf 1597587)) (node (lf 15235063971) (lf 105558217064459) (lf 15235063971) (lf 15235063971)) (node (lf 9445602263833815416992) (lf 8043681235024925491252) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1843297) (lf 9150621008329054142554) (lf 1843297) (lf 1843297))) (node (node (lf 647215) (lf 3522881) (lf 647215) (lf 647215)) (node (lf 129204227498147) (lf 1035951066443415563) (lf 129204227498147) (lf 129204227498147)) (node (lf 57729796874309) (lf 119852807847990) (lf 57729796874309) (lf 57729796874309)) (node (lf 135805726941351) (lf 909828288926007304) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 12147957909) (lf 3408241) (lf 12147957909) (lf 12147957909)) (node (lf 62125695672337) (lf 8633977029991542095896) (lf 62125695672337) (lf 62125695672337)) (node (lf 16040714443) (lf 8486529196882861523002) (lf 16040714443) (lf 16040714443)) (node (lf 131407411994831) (lf 747678907909849108) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10805747853) (lf 1035922481355735084) (lf 10805747853) (lf 10805747853)) (node (lf 34638576050203) (lf 8486367059599694495788) (lf 34638576050203) (lf 34638576050203)) (node (lf 122609976533143) (lf 8634103157169387765832) (lf 122609976533143) (lf 122609976533143)) (node (lf 2105581) (lf 84669375381530) (lf 2105581) (lf 2105581)))) (node (node (node (lf 13221568645) (lf 3244321) (lf 999907981276201030) (lf 13221568645)) (node (lf 12148056227) (lf 109960223096904) (lf 12148056227) (lf 12148056227)) (node (lf 15235375299) (lf 8265105214304626065460) (lf 15235375299) (lf 15235375299)) (node (lf 1153045214564843680) (lf 8855491123045232099428) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 3288473613) (lf 3375437) (lf 3288473613) (lf 3288473613)) (node (lf 1351106279510458380) (lf 1080990361923141643) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 114362699792580) (lf 1053962166686400566) (lf 114362699792580) (lf 114362699792580)) (node (lf 66527500738633) (lf 891787499989942280) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7895918115861830975622) (lf 3506553) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132504104607917) (lf 8855401009271242670104) (lf 132504104607917) (lf 132504104607917)) (node (lf 101553901350691461298454544) (lf 1008911876090331200) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132507192107217) (lf 7305631311597431685142) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 6375596059) (lf 981883680853491719) (lf 6375596059) (lf 6375596059)) (node (lf 846779546229620890) (lf 8043744281021662281772) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 66526963769369) (lf 1026940568519524428) (lf 66526963769369) (lf 66526963769369)) (node (lf 140753462083774) (lf 8781559994178788212768) (lf 140753462083774) (lf 140753462083774)))) (node (node (node (lf 1630343) (lf 3309867) (lf 891817185730150462) (lf 1630343)) (node (lf 10846928735012479320070) (lf 123151745384459) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1026930679425286276) (lf 8634103146174271488052) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15772442819) (lf 5903633718300100444168) (lf 15772442819) (lf 15772442819))) (node (node (lf 14027071633) (lf 3539291) (lf 14027071633) (lf 14027071633)) (node (lf 8707709976289488486564) (lf 7379508360984463310872) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128656686538946) (lf 1117024657037197366) (lf 128656686538946) (lf 128656686538946)) (node (lf 1071986469458690250) (lf 5903651734897633214476) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 10330573015638421454856) (lf 864774695634010119) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 837768498751226002) (lf 9150638986443679940632) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 6107619411) (lf 9150593972437638709312) (lf 6107619411) (lf 6107619411)) (node (lf 679987) (lf 882806692101259286) (lf 679987) (lf 679987))) (node (node (lf 53330676293657) (lf 102258474139659) (lf 53330676293657) (lf 53330676293657)) (node (lf 34638576148511) (lf 8486529189186280128556) (lf 34638576148511) (lf 34638576148511)) (node (lf 122060489244826) (lf 1117019159478976588) (lf 122060489244826) (lf 122060489244826)) (node (lf 3260675) (lf 999889283538681892) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 286739) (lf 3162383) (lf 828759099868315690) (lf 286739)) (node (lf 123705863905425) (lf 102263641702458) (lf 123705863905425) (lf 123705863905425)) (node (lf 141300197744801) (lf 8412553066105004310580) (lf 141300197744801) (lf 141300197744801)) (node (lf 15101321431) (lf 9150639020528540401750) (lf 15101321431) (lf 15101321431))) (node (node (lf 9887797105876965343236) (lf 3522871) (lf 1071965570348154950) (lf 9887797105876965343236)) (node (lf 101166882275464) (lf 1026940568519524363) (lf 101166882275464) (lf 101166882275464)) (node (lf 1646665) (lf 1035933474257109046) (lf 1646665) (lf 1646665)) (node (lf 61029942616135) (lf 7305658325498614562824) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1220629) (lf 3391851) (lf 1220629) (lf 1220629)) (node (lf 11745452199) (lf 8264979098121896673304) (lf 11745452199) (lf 11745452199)) (node (lf 5302214727) (lf 8265105217603160948794) (lf 5302214727) (lf 5302214727)) (node (lf 13503521126143398363182) (lf 891789697939456012) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 14698143899) (lf 837764097751072812) (lf 14698143899) (lf 14698143899)) (node (lf 11437512784544503578646) (lf 8043618180232095678508) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232775720983) (lf 8265123239698251857992) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023639) (lf 999881586957287446) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1409359877) (lf 3326231) (lf 936845485422542896) (lf 1409359877)) (node (lf 12013887651) (lf 1008911876090232839) (lf 12013887651) (lf 12013887651)) (node (lf 5570601027) (lf 8633977045384704884788) (lf 5570601027) (lf 5570601027)) (node (lf 6510288977) (lf 8634103170363527299168) (lf 6510288977) (lf 6510288977))) (node (node (lf 1433745) (lf 3260741) (lf 1433745) (lf 1433745)) (node (lf 129205167022243) (lf 1117015860944044039) (lf 129205167022243) (lf 129205167022243)) (node (lf 57729259970569) (lf 128649974612022) (lf 57729259970569) (lf 57729259970569)) (node (lf 1071983720075411622) (lf 101164197412872) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1237015) (lf 3539313) (lf 1237015) (lf 1237015)) (node (lf 91882494649641645491191824) (lf 981868287690899480) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1712209) (lf 8855473085556978401338) (lf 1712209) (lf 1712209)) (node (lf 16040911055) (lf 101165002588180) (lf 16040911055) (lf 16040911055))) (node (node (lf 87971266199692) (lf 1116987274648551468) (lf 87971266199692) (lf 87971266199692)) (node (lf 1414162721943142426) (lf 8043681230626878980140) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1108007568553951382) (lf 8855473093253559795784) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17249001695) (lf 7674611234566125731872) (lf 17249001695) (lf 17249001695)))) (node (node (node (lf 11074183301) (lf 3195173) (lf 111063023157322) (lf 11074183301)) (node (lf 125906229436579) (lf 981894678989979720) (lf 125906229436579) (lf 125906229436579)) (node (lf 55530505183301) (lf 8265123228703135580212) (lf 55530505183301) (lf 55530505183301)) (node (lf 7181475939) (lf 7305541231908302716936) (lf 7181475939) (lf 7181475939))) (node (node (lf 5435957257) (lf 3211601) (lf 5435957257) (lf 5435957257)) (node (lf 103915728511147) (lf 1117024658043895920) (lf 103915728511147) (lf 103915728511147)) (node (lf 114362699776136) (lf 1035951066443415606) (lf 114362699776136) (lf 114362699776136)) (node (lf 1925227) (lf 936823495189987336) (lf 1925227) (lf 1925227))) (node (node (lf 1253401) (lf 3416479) (lf 1253401) (lf 1253401)) (node (lf 16174686353) (lf 8634058094784834912280) (lf 16174686353) (lf 16174686353)) (node (lf 132506252353743) (lf 1080969471202000960) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507057660081) (lf 738672808166719510) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10805829787) (lf 1008905281637974068) (lf 10805829787) (lf 10805829787)) (node (lf 1548475) (lf 9150548925446248644652) (lf 1548475) (lf 1548475)) (node (lf 103972048137830297584074776) (lf 1117012562409111628) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2105569) (lf 828755800930730020) (lf 2105569) (lf 2105569)))) (node (node (node (lf 79791760533807327459983364) (lf 3457325) (lf 7674737355146901635140) (lf 79791760533807327459983364)) (node (lf 15503581351) (lf 126452897726540) (lf 15503581351) (lf 15503581351)) (node (lf 56630687948871) (lf 8855473082258443518004) (lf 56630687948871) (lf 56630687948871)) (node (lf 57731139264549) (lf 828744803935240200) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 1543675923) (lf 3277151) (lf 1543675923) (lf 1543675923)) (node (lf 8707709976289488437388) (lf 8264952076524132401176) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535388921925) (lf 900822185156345914) (lf 44535388921925) (lf 44535388921925)) (node (lf 1071985919098699946) (lf 7305631306099873546252) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 88520954929289) (lf 83571944030232) (lf 88520954929289) (lf 88520954929289)) (node (lf 169328347856932) (lf 8043591158634331406380) (lf 169328347856932) (lf 169328347856932)) (node (lf 1794259) (lf 8855473088855513284672) (lf 1794259) (lf 1794259)) (node (lf 2023603) (lf 101165136805910) (lf 2023603) (lf 2023603))) (node (node (lf 10625756967207516225552) (lf 9060319286) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 12953575611) (lf 8634112148975479734316) (lf 12953575611) (lf 12953575611)) (node (lf 745549) (lf 8265123247394833252438) (lf 745549) (lf 745549)) (node (lf 3482023) (lf 8781442903887011250214) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1106053) (lf 3293455) (lf 882798991359115306) (lf 1106053)) (node (lf 1335331) (lf 1035930177937129530) (lf 1335331) (lf 1335331)) (node (lf 106115288670369) (lf 7896071253637961613364) (lf 106115288670369) (lf 106115288670369)) (node (lf 122610245099727) (lf 8634085152666482901082) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 11611021453) (lf 3473723) (lf 130849266532440) (lf 11611021453)) (node (lf 90067113590792198824411146) (lf 1080983766396960858) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 40136939708425) (lf 981894675969933366) (lf 40136939708425) (lf 40136939708425)) (node (lf 56631493189671) (lf 7674611221371986198536) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 10268876947) (lf 3539307) (lf 10268876947) (lf 10268876947)) (node (lf 16040452263) (lf 8265006119719660945432) (lf 16040452263) (lf 16040452263)) (node (lf 7449731143) (lf 8412697184591615311930) (lf 7449731143) (lf 7449731143)) (node (lf 132507192090831) (lf 5903633724897170210836) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 120409073901723) (lf 900814488306286603) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115288703129) (lf 8855274919476792344620) (lf 106115288703129) (lf 106115288703129)) (node (lf 47834326425623) (lf 8855419050058031251528) (lf 47834326425623) (lf 47834326425623)) (node (lf 206716307161192) (lf 1071939182069088278) (lf 206716307161192) (lf 206716307161192)))) (node (node (node (lf 2483134469) (lf 3162395) (lf 104465953390654) (lf 2483134469)) (node (lf 29140078338083) (lf 1026926274868150283) (lf 29140078338083) (lf 29140078338083)) (node (lf 13356277955) (lf 981883680853688372) (lf 13356277955) (lf 13356277955)) (node (lf 12986944728738332016672) (lf 8855473106447699329120) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 1695879) (lf 3227975) (lf 1695879) (lf 1695879)) (node (lf 1053944578930204834) (lf 1035953265466703883) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 57730333745161) (lf 1008923970718318646) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129454243941) (lf 7305793433487435923464) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 47830836387863) (lf 3506547) (lf 47830836387863) (lf 47830836387863)) (node (lf 132503030849709) (lf 1053925882802569240) (lf 132503030849709) (lf 132503030849709)) (node (lf 53331750395977) (lf 8043681241621995257920) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856913489) (lf 891794097059708948) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 103364831641740) (lf 837768490630152203) (lf 103364831641740) (lf 103364831641740)) (node (lf 103916399583387) (lf 963864884029259820) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332287348809) (lf 981902372551442508) (lf 53332287348809) (lf 53332287348809)) (node (lf 17248805055) (lf 101165807894560) (lf 17248805055) (lf 17248805055)))) (node (node (node (lf 1105927) (lf 3211559) (lf 114361558171728) (lf 1105927)) (node (lf 12148056197) (lf 1035937874518523976) (lf 12148056197) (lf 12148056197)) (node (lf 11953940561512800755716) (lf 8855419039062914973748) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 7181459523) (lf 5903624711100845686792) (lf 7181459523) (lf 7181459523))) (node (node (lf 9731940489) (lf 3342673) (lf 9731940489) (lf 9731940489)) (node (lf 130303739125925) (lf 8043555118842196099096) (lf 130303739125925) (lf 130303739125925)) (node (lf 99739700883462732043010058) (lf 1035953265466703926) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1630363545428901930) (lf 1071931485487562760) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 18143619768329) (lf 117656804573195) (lf 18143619768329) (lf 18143619768329)) (node (lf 3691421747) (lf 8486511163792654336024) (lf 3691421747) (lf 3691421747)) (node (lf 132506252353681) (lf 8265123235300205346880) (lf 132506252353681) (lf 132506252353681)) (node (lf 1085498367919390896) (lf 747680007421476886) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10671579287) (lf 1035926879402246196) (lf 10671579287) (lf 10671579287)) (node (lf 12685058221) (lf 8634058105779951190060) (lf 12685058221) (lf 12685058221)) (node (lf 6376087579) (lf 1080987063388209228) (lf 6376087579) (lf 6376087579)) (node (lf 17249018049) (lf 936849888569327652) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 13490004101) (lf 3244337) (lf 936856481612562500) (lf 13490004101)) (node (lf 11208532105) (lf 136348502523980) (lf 11208532105) (lf 11208532105)) (node (lf 98531217821735768226848774) (lf 102259682132022) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1603338648727339044) (lf 828747002958528520) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 5570224147) (lf 3514795) (lf 5570224147) (lf 5570224147)) (node (lf 4228259887) (lf 900803493190090776) (lf 4228259887) (lf 4228259887)) (node (lf 42336231399437) (lf 8412616119798322495546) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175177957) (lf 828752500785184780) (lf 16175177957) (lf 16175177957))) (node (node (lf 6789122479188201341064) (lf 1008889888475185176) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 103916265447573) (lf 837764092583657516) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430134467) (lf 1026930672914759752) (lf 14430134467) (lf 14430134467)) (node (lf 135255098540210) (lf 7305766419586253045782) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 12953329823) (lf 119855827861558) (lf 12953329823) (lf 12953329823)) (node (lf 12819325087) (lf 900818886352879668) (lf 12819325087) (lf 12819325087)) (node (lf 53332690034767) (lf 8855419057754612645974) (lf 53332690034767) (lf 53332690034767)) (node (lf 3178761) (lf 909828290939273254) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 286725) (lf 3326217) (lf 1071957877524906022) (lf 286725)) (node (lf 10805780625) (lf 126450682740747) (lf 10805780625) (lf 10805780625)) (node (lf 175926223028256) (lf 1026919677798301748) (lf 175926223028256) (lf 175926223028256)) (node (lf 12913153249393756454942) (lf 8855446079352376918102) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 7379382255801213173892) (lf 3424565) (lf 909835983359918150) (lf 7379382255801213173892)) (node (lf 11879620745) (lf 1026938369496236043) (lf 11879620745) (lf 11879620745)) (node (lf 127008023060679) (lf 1080966172666970166) (lf 127008023060679) (lf 127008023060679)) (node (lf 130307497435301) (lf 7305631303900850290696) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 14161191059) (lf 3506533) (lf 14161191059) (lf 14161191059)) (node (lf 4228243495) (lf 1026904284635512856) (lf 4228243495) (lf 4228243495)) (node (lf 5167947789) (lf 981886979388571706) (lf 5167947789) (lf 5167947789)) (node (lf 62129856929895) (lf 765688908372852748) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 828750302635262088) (lf 1035911484024225803) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 846777897163456660) (lf 1008900880973873196) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1720516) (lf 8043744296414825070664) (lf 1720516) (lf 1720516)) (node (lf 7986798679) (lf 891795195497594902) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1335431) (lf 3277077) (lf 909820590197129258) (lf 1335431)) (node (lf 11208532131) (lf 900825483422728199) (lf 11208532131) (lf 11208532131)) (node (lf 9445602264933595545760) (lf 8855301945472603127860) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 14967038159) (lf 8855464095949909688410) (lf 14967038159) (lf 14967038159))) (node (node (lf 647185) (lf 3408193) (lf 647185) (lf 647185)) (node (lf 102816082665643) (lf 1026943869403299936) (lf 102816082665643) (lf 102816082665643)) (node (lf 48933166964745) (lf 1080973869248479286) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407143526567) (lf 792708308187611144) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 12147957909) (lf 3309935) (lf 12147957909) (lf 12147957909)) (node (lf 62125695688749) (lf 8265042148516679974936) (lf 62125695688749) (lf 62125695688749)) (node (lf 16040730831) (lf 8634085135074296856634) (lf 16040730831) (lf 16040730831)) (node (lf 16175194319) (lf 828750302298767380) (lf 16175194319) (lf 16175194319))) (node (node (lf 12684894363) (lf 1008900883591462956) (lf 12684894363) (lf 12684894363)) (node (lf 16711622809) (lf 8043645201829859950636) (lf 16711622809) (lf 16711622809)) (node (lf 122609976631495) (lf 8855446071655795523656) (lf 122609976631495) (lf 122609976631495)) (node (lf 140754200477880) (lf 101165405372442) (lf 140754200477880) (lf 140754200477880)))) (node (node (node (lf 9463472261) (lf 3326235) (lf 1071964475802632260) (lf 9463472261)) (node (lf 10773132750418740527108) (lf 1080969471201902603) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14161600707) (lf 1080962874132234292) (lf 14161600707) (lf 14161600707)) (node (lf 140752589668560) (lf 8634112179761805312100) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 1187857) (lf 3490121) (lf 1187857) (lf 1187857)) (node (lf 24741897609229) (lf 1053968765702455398) (lf 24741897609229) (lf 24741897609229)) (node (lf 110514274869385) (lf 1008926169741606966) (lf 110514274869385) (lf 110514274869385)) (node (lf 66527500755017) (lf 7674737322161552801800) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 84023517546408279781031942) (lf 3424633) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11879686289) (lf 8412679151501408124952) (lf 11879686289) (lf 11879686289)) (node (lf 62127843385361) (lf 9150485886046581620800) (lf 62127843385361) (lf 62127843385361)) (node (lf 1657386792662138928) (lf 7305604289999667413014) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 6375612447) (lf 98965106819124) (lf 6375612447) (lf 6375612447)) (node (lf 855787295844221098) (lf 1053936877918847020) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 66526426882073) (lf 1080981565829988428) (lf 66526426882073) (lf 66526426882073)) (node (lf 140753999085790) (lf 8191237162221244547104) (lf 140753999085790) (lf 140753999085790)))) (node (node (node (lf 1122439) (lf 3195179) (lf 122058139566174) (lf 1122439)) (node (lf 125906229436549) (lf 117656804573260) (lf 125906229436549) (lf 125906229436549)) (node (lf 13490495621) (lf 8855446060660679245876) (lf 13490495621) (lf 13490495621)) (node (lf 15772475619) (lf 666607517547266056) (lf 15772475619) (lf 15772475619))) (node (node (lf 11879456905) (lf 3227993) (lf 11879456905) (lf 11879456905)) (node (lf 103915460010125) (lf 9150359763266782461976) (lf 103915460010125) (lf 103915460010125)) (node (lf 129207314800843) (lf 1080990361923141686) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407411962059) (lf 675616915825278988) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 48929945329673) (lf 83571943850008) (lf 48929945329673) (lf 48929945329673)) (node (lf 12148170899) (lf 8855464059666025971736) (lf 12148170899) (lf 12148170899)) (node (lf 8855446076609906933904) (lf 8486511185782886891584) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 974899) (lf 7674638250666331865110) (lf 974899) (lf 974899))) (node (node (lf 14966841503) (lf 1116991672695062580) (lf 14966841503) (lf 14966841503)) (node (lf 35738356211759) (lf 8634085127377715462188) (lf 35738356211759) (lf 35738356211759)) (node (lf 122610245066907) (lf 1117018059967332428) (lf 122610245066907) (lf 122610245066907)) (node (lf 3187075) (lf 891802892078989348) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 155659) (lf 3260685) (lf 936839987864404006) (lf 155659)) (node (lf 15100813457) (lf 136348502523958) (lf 15100813457) (lf 15100813457)) (node (lf 106115691389105) (lf 7379535397975390371892) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101321435) (lf 9150611998930776129622) (lf 15101321435) (lf 15101321435))) (node (node (lf 614411) (lf 3359031) (lf 108858631192646) (lf 614411)) (node (lf 101166882275492) (lf 1117010364392734806) (lf 101166882275492) (lf 101166882275492)) (node (lf 8486466154191170060422) (lf 963875879145439286) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1062975421309026468) (lf 738665111585325064) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 12013756563) (lf 3178857) (lf 12013756563) (lf 12013756563)) (node (lf 11879702695) (lf 837753098675372056) (lf 11879702695) (lf 11879702695)) (node (lf 5436465223) (lf 1053944574500241466) (lf 5436465223) (lf 5436465223)) (node (lf 62129856897071) (lf 101164465717260) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10404368998033136959498) (lf 1116976279532273688) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 65424633159703) (lf 1116987273641377836) (lf 65424633159703) (lf 65424633159703)) (node (lf 1761367) (lf 8634040106774604464200) (lf 1761367) (lf 1761367)) (node (lf 16712130791) (lf 936831191771381782) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1597603) (lf 3227927) (lf 882802289893998640) (lf 1597603)) (node (lf 11476983971) (lf 963875882433953856) (lf 11476983971) (lf 11476983971)) (node (lf 1597507) (lf 8265042163909842763828) (lf 1597507) (lf 1597507)) (node (lf 53332690018385) (lf 9150639022727563657306) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 81605370723245044590002182) (lf 3547567) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 129205167038635) (lf 1053965467167572064) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535120437257) (lf 123151745384502) (lf 44535120437257) (lf 44535120437257)) (node (lf 135805189808295) (lf 936849886690279432) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 12147925125) (lf 3441009) (lf 12147925125) (lf 12147925125)) (node (lf 62126769446929) (lf 8855337958876459368472) (lf 62126769446929) (lf 62126769446929)) (node (lf 14966972615) (lf 8634103149472806371386) (lf 14966972615) (lf 14966972615)) (node (lf 131407411994799) (lf 855785094202769428) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 12684894357) (lf 1035922479140667403) (lf 12684894357) (lf 12684894357)) (node (lf 1414164371814629418) (lf 8633941012189639344172) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 135804653068439) (lf 8855464086054305038408) (lf 135804653068439) (lf 135804653068439)) (node (lf 2105533) (lf 828753601639006240) (lf 2105533) (lf 2105533)))) (node (node (node (lf 10000375941) (lf 3277089) (lf 108864000032838) (lf 10000375941)) (node (lf 15369281699) (lf 963880277192015879) (lf 15369281699) (lf 15369281699)) (node (lf 8338874188302428700867) (lf 8412679166894570913844) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 140752589553824) (lf 9150666049822886068324) (lf 140752589553824) (lf 140752589553824))) (node (node (lf 5435957261) (lf 3391821) (lf 5435957261) (lf 5435957261)) (node (lf 1351104630041640972) (lf 1117019160485757030) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 936859236700815496) (lf 1080983764853276726) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 66528037642313) (lf 8781541966586139164680) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 963853893275631750) (lf 3539321) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 132503030833297) (lf 9150548914451132366872) (lf 132503030833297) (lf 132503030833297)) (node (lf 101553901350691461164236816) (lf 1026926274868248640) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 132507192107185) (lf 7674566193072293806102) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 4228112407) (lf 981883683873701940) (lf 4228112407) (lf 4228112407)) (node (lf 12953559227) (lf 8265105209906579554348) (lf 12953559227) (lf 12953559227)) (node (lf 66526426767385) (lf 1035947767908483148) (lf 66526426767385) (lf 66526426767385)) (node (lf 135255903944894) (lf 8781587015776552484896) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 1122313) (lf 3375405) (lf 891817186803892286) (lf 1122313)) (node (lf 10847144907794593103878) (lf 125351037075463) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1630279) (lf 8855464075059188760628) (lf 1630279) (lf 1630279)) (node (lf 15772442787) (lf 6051207670890045292552) (lf 15772442787) (lf 15772442787))) (node (node (lf 14027202705) (lf 3162463) (lf 14027202705) (lf 14027202705)) (node (lf 8707655931444491223180) (lf 810731500911099928) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128657491869899) (lf 864793388137316410) (lf 128657491869899) (lf 128657491869899)) (node (lf 1071986469458690218) (lf 7453178237092054122508) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 88520954929301) (lf 864774700399067160) (lf 88520954929301) (lf 88520954929301)) (node (lf 1482805) (lf 9150666008041444212760) (lf 1482805) (lf 1482805)) (node (lf 5839151171) (lf 8486529200181396406336) (lf 5839151171) (lf 5839151171)) (node (lf 1666396739890462770) (lf 891813891356016662) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10625612834976808763408) (lf 105562176487478) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 11732412989545260630046) (lf 8634103141776224976940) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 122060489179290) (lf 1080992560946430028) (lf 122060489179290) (lf 122060489179290)) (node (lf 3318163) (lf 90166933520420) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548883) (lf 3211535) (lf 792726999885283370) (lf 548883)) (node (lf 123708011454617) (lf 102259682131979) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115557171377) (lf 8855274923874838855732) (lf 106115557171377) (lf 106115557171377)) (node (lf 123710025162911) (lf 9150666042126304673878) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 81000834017446539126980612) (lf 3359035) (lf 111057654448202) (lf 81000834017446539126980612)) (node (lf 101166882259080) (lf 1035947770123173978) (lf 101166882259080) (lf 101166882259080)) (node (lf 44535120453701) (lf 1053947873035026486) (lf 44535120453701) (lf 44535120453701)) (node (lf 61029942616103) (lf 747672310840082440) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 29138736029715) (lf 3441003) (lf 29138736029715) (lf 29138736029715)) (node (lf 12819226795) (lf 8633913979596758794264) (lf 12819226795) (lf 12819226795)) (node (lf 6375989323) (lf 8412679170193105797178) (lf 6375989323) (lf 6375989323)) (node (lf 13503516619794991923246) (lf 909804097522712588) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 12550627475) (lf 837764092583575563) (lf 12550627475) (lf 12550627475)) (node (lf 11437512780695877238806) (lf 8264979109117012951084) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 48934106488855) (lf 8412697192288196706376) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577781975) (lf 82470352125974) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 2483101701) (lf 3408153) (lf 96764003287088) (lf 2483101701)) (node (lf 15235113123) (lf 1008911878707740736) (lf 15235113123) (lf 15235113123)) (node (lf 5033746499) (lf 8855337974269622157364) (lf 5033746499) (lf 5033746499)) (node (lf 6510288929) (lf 8855464099248444571744) (lf 6510288929) (lf 6510288929))) (node (node (lf 1695889) (lf 3342661) (lf 1695889) (lf 1695889)) (node (lf 837765199746654370) (lf 1117015861950873696) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 57730333810761) (lf 131948912148534) (lf 57730333810761) (lf 57730333810761)) (node (lf 1108012517094375590) (lf 1071957875511640072) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 30238247673875) (lf 3359091) (lf 30238247673875) (lf 30238247673875)) (node (lf 11216124835161333678096) (lf 1008889885857775640) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 62127843434573) (lf 9150666026733141884986) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040911023) (lf 101165002719252) (lf 16040911023) (lf 16040911023))) (node (node (lf 103364831690900) (lf 98965106638900) (lf 103364831690900) (lf 103364831690900)) (node (lf 11584834533905444192282) (lf 8265042159511796252716) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1108003719927611542) (lf 9150620998433449492552) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17249001663) (lf 891813892027105312) (lf 17249001663) (lf 17249001663)))) (node (node (node (lf 13221666949) (lf 3227941) (lf 111063023288394) (lf 13221666949)) (node (lf 12148121765) (lf 1008916274136809479) (lf 12148121765) (lf 12148121765)) (node (lf 11953832472922519257092) (lf 8412697181293080428596) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 6778806339) (lf 630578720528236552) (lf 6778806339) (lf 6778806339))) (node (node (lf 3288604689) (lf 3244369) (lf 3288604689) (lf 3288604689)) (node (lf 97318390292621) (lf 7379472332187444281368) (lf 97318390292621) (lf 97318390292621)) (node (lf 1663051) (lf 1053965465221333046) (lf 1663051) (lf 1663051)) (node (lf 61030076604459) (lf 936823496263729160) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 18143619768341) (lf 3383707) (lf 18143619768341) (lf 18143619768341)) (node (lf 132504104607889) (lf 8855419023669752184856) (lf 132504104607889) (lf 132504104607889)) (node (lf 132506252353737) (lf 1116998268757835840) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419117745) (lf 828753600967917590) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10805829783) (lf 1008905279020367883) (lf 10805829783) (lf 10805829783)) (node (lf 12953559221) (lf 8265123224305089069100) (lf 12953559221) (lf 12953559221)) (node (lf 12691900407449987383320) (lf 1026943867054456908) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2105537) (lf 765702102512386084) (lf 2105537) (lf 2105537)))) (node (node (node (lf 9740205138888510980100) (lf 3522861) (lf 891820484265033796) (lf 9740205138888510980100)) (node (lf 1035923583015338118) (lf 126450682920971) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98530627489893313900199942) (lf 9150620987438333214772) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 55531981545509) (lf 7305586267904576503816) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1812111379) (lf 3318163) (lf 1812111379) (lf 1812111379)) (node (lf 1433647) (lf 8412526029114077249560) (lf 1433647) (lf 1433647)) (node (lf 5436448843) (lf 7896107285733515526202) (lf 5436448843) (lf 5436448843)) (node (lf 16175177963) (lf 7674566187574735667212) (lf 16175177963) (lf 16175177963))) (node (node (lf 88520954912905) (lf 963853892201398296) (lf 88520954912905) (lf 88520954912905)) (node (lf 169328347856916) (lf 8264952087519248678956) (lf 169328347856916) (lf 169328347856916)) (node (lf 1728707) (lf 963880277192048712) (lf 1728707) (lf 1728707)) (node (lf 1859795) (lf 999900282413105174) (lf 1859795) (lf 1859795))) (node (node (lf 87046201075363972919787536) (lf 5100716043) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12953575599) (lf 8855473077860397006892) (lf 12953575599) (lf 12953575599)) (node (lf 794701) (lf 8412697199984778100822) (lf 794701) (lf 794701)) (node (lf 3514795) (lf 855785095410728998) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3326223) (lf 882798992432857130) (lf 1204357)) (node (lf 2617548835) (lf 1035930175722176523) (lf 2617548835) (lf 2617548835)) (node (lf 141300197695665) (lf 8043645206227906461748) (lf 141300197695665) (lf 141300197695665)) (node (lf 14967070935) (lf 8855446081551400173658) (lf 14967070935) (lf 14967070935))) (node (node (lf 11610988677) (lf 3522875) (lf 11610988677) (lf 11610988677)) (node (lf 90068884478223274941366282) (lf 1117012562409111559) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933703852103) (lf 1008916274136809526) (lf 48933703852103) (lf 48933703852103)) (node (lf 61029808136231) (lf 765686709349597192) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 12147925139) (lf 3162479) (lf 12147925139) (lf 12147925139)) (node (lf 16040583343) (lf 8412580072309605793816) (lf 16040583343) (lf 16040583343)) (node (lf 7449862223) (lf 8855419042361449857082) (lf 7449862223) (lf 7449862223)) (node (lf 132507192090799) (lf 6493929535256949604372) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 120409073868947) (lf 94567060308012) (lf 120409073868947) (lf 120409073868947)) (node (lf 12416622745) (lf 9150422824656682041388) (lf 12416622745) (lf 12416622745)) (node (lf 52232641372183) (lf 9150566955237920948296) (lf 52232641372183) (lf 52232641372183)) (node (lf 206716307161176) (lf 7674566195271317061658) (lf 206716307161176) (lf 206716307161176)))) (node (node (node (lf 4630618117) (lf 3195163) (lf 104465953521726) (lf 4630618117)) (node (lf 55528894275619) (lf 1035933476472012864) (lf 55528894275619) (lf 55528894275619)) (node (lf 13624713411) (lf 1008905279020564532) (lf 13624713411) (lf 13624713411)) (node (lf 141302345490641) (lf 9150621011627589025888) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1433759) (lf 3260743) (lf 1433759) (lf 1433759)) (node (lf 1053944579064422562) (lf 1053967664244621323) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 99135754527527676485877828) (lf 1026938369496236086) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66527500755045) (lf 7674728314962298044424) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 47832447000599) (lf 3539315) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953460911) (lf 1080947480969445400) (lf 12953460911) (lf 12953460911)) (node (lf 62127843418185) (lf 8265042170506912530496) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856913457) (lf 936830092259754004) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1302559) (lf 864790093561856052) (lf 1302559) (lf 1302559)) (node (lf 105015911276715) (lf 981879282807177260) (lf 105015911276715) (lf 105015911276715)) (node (lf 66526963769431) (lf 1008923970718318668) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577847519) (lf 999900283084193824) (lf 16577847519) (lf 16577847519)))) (node (node (node (lf 73735) (lf 3227943) (lf 1071971072872398928) (lf 73735)) (node (lf 15369412773) (lf 1035937872303685643) (lf 15369412773) (lf 15369412773)) (node (lf 13490495683) (lf 9150566944242804670516) (lf 13490495683) (lf 13490495683)) (node (lf 15504023779) (lf 6493920521460625080328) (lf 15504023779) (lf 15504023779))) (node (node (lf 10805715085) (lf 3359063) (lf 10805715085) (lf 10805715085)) (node (lf 130303739125901) (lf 8264916047727113371672) (lf 130303739125901) (lf 130303739125901)) (node (lf 99740291179273090748661770) (lf 1053967664244621366) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1630361895557480490) (lf 999873891047030792) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 48930482233367) (lf 123154362793995) (lf 48930482233367) (lf 48930482233367)) (node (lf 3959857203) (lf 8634085116382599184408) (lf 3959857203) (lf 3959857203)) (node (lf 1080987069898670280) (lf 8412697187890150195264) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 9445818464107209818288) (lf 8191102048734865047574) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12819095707) (lf 1035926877187244043) (lf 12819095707) (lf 12819095707)) (node (lf 1548469) (lf 8855419034664868462636) (lf 1548469) (lf 1548469)) (node (lf 6107521051) (lf 1117015860944044108) (lf 6107521051) (lf 6107521051)) (node (lf 17248952545) (lf 101166076330020) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 10268844169) (lf 3260721) (lf 999906875724726340) (lf 10268844169)) (node (lf 12416589991) (lf 136347495530507) (lf 12416589991) (lf 12416589991)) (node (lf 98531217821735768159698950) (lf 981886979388424246) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1603336999258325028) (lf 7305604282303086018568) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 5570256915) (lf 3375461) (lf 5570256915) (lf 5570256915)) (node (lf 7449485359) (lf 83567984427032) (lf 7449485359) (lf 7449485359)) (node (lf 5167996941) (lf 8633977048683239768122) (lf 5167996941) (lf 5167996941)) (node (lf 16175177901) (lf 738667310608580620) (lf 16175177901) (lf 16175177901))) (node (node (lf 720660063086346376) (lf 1008889885857349643) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 846777897163571364) (lf 900814488306368556) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14430134419) (lf 1035937872303718472) (lf 14430134419) (lf 14430134419)) (node (lf 2023543) (lf 855766398478565398) (lf 2023543) (lf 2023543))) (node (node (lf 15100813471) (lf 119852807667723) (lf 15100813471) (lf 15100813471)) (node (lf 864796144299262110) (lf 98961147215924) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 53332690034719) (lf 9150566962934502342742) (lf 53332690034719) (lf 53332690034719)) (node (lf 3211529) (lf 936849888703545382) (lf 3211529) (lf 3211529)))))))
set_option maxRecDepth 524288 in
private def p40370 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x75c0625223890e16da865c04d2195488629786ba84df018c137481b903602ba90fc2c1243b011c06e80a0a437332c2fa8cb2a43303bc90bc525018948562cf8dbca427462404b5211867e0312907c3410189209e4928826a41b1d042a5520b880607ba904c0e30379481e45c87fca40b24d445788ad0811480e05a8562a31722ec465c953119522f618680c4869f0d3c0624819815e462c0a24815815e205440c895112821ff445e8075001211da900c06b061e03120fbc4af0a9101ee03d91bd03ed47fe1c6826ca3fb00cc04b481f903e02ba8fdc0af102a25443fe8076a3f318cc8f251f79002235a8fac815015d45868b0826e9273255449c876ea327017c8c951f3900221f28f8c0d123df017c03d5193806e01ca8c2c15d01a20bec136517380be4612430c05f007212d403a433788060cda419c6330a9909b602f883311ee21841368015000e45ca419c05f100a20cc8c95177815e45dc0fb51eda31a21028bdc01b015e45ec3f4486d91ee21b2459c941116547ae11482f0a3d304048e148c39146230a8c4d189015d479e40b80aea2fb0eb4057917d0319436e05790db0a914796057854d21b7436c40a51e3a3a210228f0c05f0192024c03a91df900220328eec0fb02850a761d6829ca3b7023414e489992aa22628ecc92510d5475e46e88a31025475643688f71021474e10b864ea3a322a44a3c949128d207640e80aea20b0d7c1bb486590ca441419848a5822a162244bc405114a225a46fc8df06e9473e1088428a39b0d7c1ba51cb8d7e42f28e4c35f0762471e44b895712861e728e2c5270189470e03481e3029546de1af91b6a3830a7c057917b10cd46fe4a8886490bf250442f51bd909a20064a08800a35f018c8d751bb82ba07ba8dcc879066d46de1ba9139076146d64ab8896a3670dd48d8c8df0f3943d602490f4a35f00d40395153a2a61e72405c9531015456e8ad8332a2d31dbc8b488fea35b11442c35197811a018c1119197053e21748d5c95310cd46a6108842ca34f01448d2c0e30141468e0319196a34302bc04a9189902a2544404485b808e01240dd47ef8a4213ba3f3c85b10c21f9c3f787fd118246228cfc819015d46268c48076a33b02bc23c88192337250445e519990c223dc4605197844609ba8cac4370b3e11fa8c9c073000a050a8c8c093066221ee405895310f5463e29080c4a31b2504417518b905e250440c48818fde22028c4c00908f120ae4a8882aa30f018401b80d102ba46160398931815e24c43fe5183924a210a8c0c4c508d945be8b7885aa2ff254442d483f92a620fa45cc951117145f641f917b92a6205a8bcc84903e145de4988848a2eb04040a55173828601cc8b8c82b22df25443fe516d909645ae4a98822a2d3255c49b5167808e02828b2c7ef10c1458e108864c922b255448a516190c202bc3f7881ca2bf0c5c15d515d821206828adc0af10f224c64a888148feb1fd4498515988ca161a886c25f221922563e987210f911fe63fc8894a27344e444b4233846208cc3be4373822a08ec1b9407f80fe0612894d129112d455e1af91558f3e454e1bb88df928a22164aa88848fe7251c3f988a908091fee46f87fb12861e7a8a8c3230809453e08a8376a29b1f643d1514b845a00c2452c7fb114945262b99144a28f07b42035145826616228a1c407072a4506452888f92ae223a89fc207025206da89ec573227704a42c4513787a244da443c887080e1fcc454513992ae220a89bc39f226544d61ae8376a2670d8c898c12d070144be09f8394a25b2f8c2fb8bc2927724ec3b7512b8f1a1f2241cc619223d1fde3fb8838a253255c4a151278422193a892c95711bd448e1e483cb06d20ae2890c949110d447e1ab834301894476015802d0ce1446e3c585c1223304fc2d1432f862e0ada0f5c32f03d6102288bc315057115a63ed87a28abf157c05b8568a22b0f241e6822922270c5c15c511187ea0f2286cc44521b1443e294844509e544361cd83d706fd442e885910d0d7a1b246f6510d9be61afc6f5510b9bce37943618de0a20f441c76a84a11d9144263ed87aaa20f43e476b84a51d8d44164a88878a2070f4c1e651018f2a16da87fc52f03ca16b431548a192a2228287ec7d721f70f643d950f9896e127c76650f780da12343cb848aa1eb019c0728177010d43ce00480050002143c24f859708ee0514878c8bf1063249441850ef87a20d8c1bf50ed817a00c2116c22b045a1df22d9c7970b6601b4294848ca1d701b4294848aa1d314cc06250e78a4a43960ed862aa1c71f743d547a98f1e1ea2870c7951c1123be4a888eea1bf1e343d350dd8a9222e486dc95111a5436629484ea8b7316e43b985b2a1af19143d950d58c7e1eca869c7e30f6543462da85b30f2e4332867c43f21914336291806d098a10f424650cb80ce03a42658086a1931484275426784ce095401850c78f0a17343cf50c587c21eca861c3db0f65430618c82baa17f08bc15b50bd8f3a19f485dc9451203255448050b98aa2156406250b78f06171c3cf50b58f0a1e7a859c5770af200c2858c79f0ece0dd2857c32b0e9542b61b083e5075d42ae117831504ed42a62de853d213d429e85385bf0b8634fa853cd3b0b923562852d0a51936172465e50a58b7e170c64f50a386560b2a850c53f0a8a377a84fc473097d) (ReplayFast.packedGroup 6 0x185454c8a8b0ada178a98acac9262329dc97f8aad011602342fa8a990c1e15d42f585ed0336287c9889313876a0d845035311a5fe2ab444e891926022af4323864b0b0e148407684650ac5297e36786c914be456455e530f8776287a986c2af0ddd4c2e045808d07c60ecc1fa8a1ea6130abc1e35307811602341ea83b3143d4c161af83b4a60708a415c5301811e023497752ff8bee29da97ec39b070d4bee4a38916a5f30d1421252f78f860f2297ac52525e7157406252ed811e0234382871b25d94bc6047808d0dfa1bdc55e8ac925df195436f52ed8dba2b22008c0631182466c8b2919f002209ba975c08f0a3223f2974c0df01894b9e40588baa1e311e49038076927b076c0769216828f01842cf893d21e2051a972c6670dd94b8e01c849d08f24b869038074a05f1274253902ea5bf0c4c3a985270e714b7630e92db8af617aa96cc73d0d2a1c4a96bc09324fa07c296ac1dd25a705cc0a552d1839e0e340a152cf8af6182c2f552cd830e052a965c43d0b5a49da964c0cf007e140c04b527b8df249ea963c7fd00ed4b1602980a0a587075c209821aa3bb19bc8ee46ab8d4a1aac3be46718ce21df2960c6150c8d112622484470ef945f6046830322f945be254869900f245bc13752bf81ee046a20dc42108361eca95ec0530b194aee2b98586a5731f4c3d952b785ca028295ac7270f8d4ace3b887a4a563144447e52af80d2078c06252ad809e0282955c64104354aa620b87b2a54f1e543ea86150f954a9601984af0a0601d4951d1df01294a860f2814aa53f4504202529d8e621f1a429c853048d4a6e3308688881f078c188840f07fd4a6637b871b0de1496e1808223011a018c40e886d24b5489603492248eaf1d5c3aa87b2a52f194c33f5295860a467a949c0c30ac14a463eb87c8a51f079c1ff528d81c2014417080a087e70fcc062528b8622079c90c528983ce43a28b0c221053e458412452878c761522942c43108ed4a0e38e80c4a50304040a9527f8d26123293ec80b109543a618f90e8a4f719843795279a37a07c293bc52f091549d61af83aea4e7140c04a4f139e261a6478b52718a46122a937c375110a229c202526d8c7607c2935c14510621fb2934c5230ac10b9e17482e70f65499e017846ca36f46dc08c5265828a20ac4105263a19616328bcc8fd22f1498633c8248a3db05148f6818ea497492c1ff525f904e1fb292ec43d0925496e15183ab07fd49662f9818ea4af0eac0c65255845a09a2929c80100ed4946298843d0919465606984b92329493e3f88882a49b1e343d1524b863e1f1a924c43108f1491e2918492a48b1e543e352438df60bb2920c101029548fe2ab876285df14c406242eb85de1ec4175523d91a6152291dc0df0141484e4008072a3fb10f4236476f8ff21dba178c6fb05e147d6412811aa3c30234161822110c9472622184410ef946660e688fca32f014417480a0a32b1d04289854aa1bf1f4486f51918faa1e5430a87c6a30f223c44151858fb21eaa8b0c85710d143e6066803d0592254a4abc6850b0d25568cc8478815f0744057407b80be01ea432c2f910c9254e044919092a30224909494980c645824a0c78523911f9e03287e6927f070c8c345b38b6616d214ec08d053907de06a81f690671444419433785fa0cda49ec517232924ee04491e09267070c8c24929811247f2493c301232d249625c90f880ef017c03b407380be01ca03cc05f00f101d602f8074831b022c0c640978112025a14fc08d053d063e045818e88f7019423d447980ca11e2049c0890125137e04784de88ef019423b447f80ca11fa23ec06508f9051e0308146828b01840a2414380c2050a26ec08f09b9025604480948133022404c42a3811a0a8a270c08f09c10a8604682a0923f252449d48939292224a481c9491205233e4aa88ce90e3255443847eb92821faa473c94111cd215e4a08856904b250441248fd92a247d23f2c9510fc923264a8891e915f254446448ad915e22b244fc8af113d2236457888c90ef22bc43b483b915e20ea47dc8fd11f5238e47e88e291a323f446848c791fa231a48cc93312312436499890c918b24cc4624905926624123f8c9570fe1244e4ab89129217255c48548a3914624a2488c8a3122123e645188f891bb228c46e48b7914622da47bc8f7124d23d649288f491d32494474484f924a213a3f4c9530fd122c64a988b090ab254c42a476f927e1dba49bc93d0edd1fc649b876e80371fc400d47ed8fda006a3f5c7eb00351fa63f4801a8fcb1f9400d52398f221e9a899c3d1226509de0358276891b01b4246414b80d2052a0a8c06902a1054e0348152810f019c043414f80d2053a0a6c0690299123e036848e892301b4248448b80da122a91bc17323d148d63c7914ca1d7111487550ab80d642aa919c7d50f652196432829ea46305a40f8517583ae01a40b7917480f718ec25c807aa3bb19b401848238ffe254c411811aa35f0b3c4448875926621d2873c0d3235d219e3c887a2905f0bf406b84030661205e0e58063071a4772301c64121cd02be43488671282254c4178817015e0512249c06d092502be30180aea45f1c6c8ecc7d30f99210e8ec8842885703b42b1442388561ebc211522d901220f64a8883ca457022406682c9007a024a914c1e12431489e0818030a44b)) (q (ReplayFast.packedGroup 6 0x42cc2c5543fa1da1232a1ec53109194ad63e992b4a3ab1cb433386b0908b10fc275429d8bce06820c6c3ad058a0a740c68005002a475214ec845230621b4407829d000e024aa1dc3d50f650fbe0e9830b07dd475617c91d4a87301840e8881ca86f11343be416f82de0532a1ac5e921b150ce02b84d308d91d763ae87ad0ec150c60e480fb02ae47b2196c69f011e1b5c111894904de249c431832d11461c4aa17c1ed15161e82a16c3e1037206f408181a0a8574ed4a1553eb8a5a1b9c22684eca76b1f5497f93b522ea4faaa15c7830f0a3312a14c9131105509e0c483b0a84b2514480867aa8470f3c3d954218e42507e3c987c6a83b1e043cd541b8fc643ea923c4d1248e1352a0cc58d0aee11b2a0bc6550cf550562bd85eb266616eaa09c4550d9a19eaa08c1a32645473e3d887ad239d1e9e1d287a6a81f1ec4a06c1b9255b4ab40db532d8caa4cb436c540b86ce048c1c25409824206f2a03c7070cb61b62a02c46108d200c2a01cff11ffa1b5c8035401920624ba9ffc78f0f4d4ff632a867d264f4c9c48453fb910a0de29fcc257070d4fde23284d0a7eb406c78882c5205922563c98894a7e70f8c3e44f0585923c129f8c53f0e894fbe3c787a4a7db04fc7bb53eb8ae618543ca85b4a7d3085c21653e78dfa1eca9f2c24323994f8e38c875aa7c325144429104a7bf253c3cf53dd8ad646b29edc9051111488e3cb9222a7b31c5447b881ca3734bac8dc53d7a24247329eac945110a47329e9c6550cf944be3c5912ea7a3195414d84db0dbd4f3e2ba85f0a79b1f4491c53cb8fea1d129e4c6fb21f94f1e14d83b50db64f1648c889ca78714d426953bb872a4eec3ce53bf8f0a4efa9e0c7d7042e4ed29dfc395277b1e7c9ddc7f9129d4ee6019807523be24a29dbc78506c20ddc8c3d18707294ed630a864a8fbb119495d47a78fba1e9a9d9c94f0f394ec611a82370ef94ebe3be823707994eb61f091a4a75703bc2b247e580c6087c3f253a981f620629d3c08f0a2e23f29d2c30703a6467a7e3d3a50c5e18ec7e353a5a0fe18cc7e253a381c20b5c05053a181d64e7e0ec80c4a73b03ac9cdc1db01894e662988490a72f0c34169939584520ada9c9c04b010d36d636686c91b694e4636186c70d7e36ba9c7d09d20261a7c847538d8d921a049c5d0bb0f394e263ea8646a6ef01a49bb53878af629da9c2c6550cfd4e0e97d86daa7031d1c9bfc7f512954df654590b4a6f715cc2db52e1a5c211da9bcc4eb0de94dde03685b89f1b14c43e343999f163e3434b8f5887230e443b38398a6eb00cc9b9c4f901294dc62f084dca3ab0b1404991d523b54dbe0e480fb03194db63e887a2a6d70c441ff5369a3ea20329b3d1f70a954d968ef8092a6c719042b053618086046a9afc3170189208e259882300e94d7608783c10c3e06829adc10f034120660308818a6b3016401853578faa1f1a9aac2f904420b0c14f53538a3a1a5423c487b90f60cca9a8c1dd0212054a9a7c52f09214cce2949332a69b077c1e1831707fd4d2e1e1832ea6930b9407080a0a68f44844545345a68a10b2998c21726614d16945864ea687194c33e50e3874a438a9a0c12d073a0e0299fc57b0bd94cf62c3933b8eee1a2299cc60d09d94cde2ba8586a66b1bdc3d95333888a1232998c64f0c9610b49458426a65f1dcc2c3532d8cf6240c48b532b8dfa1d8a466d301119a1422994c7a30ee21a2a993c88d06e94c962ba858aa64715d42c45321833606ea98fc7e106a61d6a98cc5730b154c56232858ca6230f5c12f8386a61f1f7c3d9530b8fbe155c32752ff8ae61622978c3d70f654bb61eb8380959b082c3244ac9913644848824abd855e440a556c6610dd92a661088426919b244c4664a77833617b2520c7b10f5e1d6250fc08509a9277e3f08353085926be45888d4930f25143cf48ed8fc21eca475c1310b15227e33286630061178e2ba85ea87670ecc3ea92ff15590ece4759315135e4bfc5568a771532183c2f188ed113e022c046898725da17b43e683e30f660ecc98748eb935e4bfc5568a771532183c2f188ed113e022c04688eb130e48bc38d85ed07c61f1c1d98771143e0f0c37748eb935e178c4758875159a4c643d949af8bc623b444f88eb123221d4044808d0f624bc4566931115921be437d8abd135e0b3c166824306460cac4ef8a4107364c2c21253118bc623ac48c92f126214c763b985ea869f023c04686dc867b0cf41a752ed8bc623ac48c92ec94bf0f4c3d949878bc623ac48c877325da1f1a2f1c5e314ee2a624b0ca070c99178e52f92ff155a178c4c387730f8e1c6c39389610b024c7427685eea63b1dcc3e387cb03be4c6e3948727018a281c2ae864c95a31ca40624a8ba3a2101a4c3ca5f25fe2ab42f189870f8e1c9c39489610c96281e10781ff0189261e3c68ad1140e1e545458775130e297a983c2a907fd261e044808d130e4c1c3d986fd0dfe4bc455e89af123a21dc167823b0486277c989c13307094c1e1ed83d5260e29041f28a1e930f226c4a390b72276261a52fd2ff155a178c045808d14ee2a642ba85ed0336287c98992ff155a178c98a8acd14ee2a642ba85eb113622744a388752632297c3d986e10f8d297e3bf878d15a2297c3ce5319811202341ed83e1148226bc98bc32b059929de2fa8a768bc7022c04785f90c1e) (q (ReplayFast.packedGroup 6 0x3a0c32087d5092a01b40348fcb1f1641e406881c31d421ecc767906f1d4e183c86790869d9f01a40368f8b03860574068806b298e4032753c06b00da403405d80b908160ffc3e283b9212a408c28c86d724b53a8605e80b1295e158a745cad50656292a741c06d211a12f48494e5980da3cf21bec06d00ce0df48838ecd00da019c40bd1071db601b40339107093e3b5a1dec06d00ce3aac758849f1d5d0df679c8edf00da01a4033864106fa3aac73a8eb11d0a061430a94d486fb3ce47328edf0c8218fca608495017a02c4036806b00d2019c2b1837d077a12942588e771d2a3a1c75e94db02be52bc72a88170ea61ad476786970252261240bc06700da43543208e870c7e1d6c40b81ab1cfd205e065806700da01a473b81c300d63a540f8884d231a205ca5949a380d6532a1dec4950c7e0ef405880bd0ac6019ca6d8e58877b01ac0338e9906fa01b40338ed31d9a125405880bd0ac652bc86a80890c8201a4033805d1cf63a2c2cb815f0386032c1de87531dc20c2428e869f13450ef603386411d16032c0348e7b02be1254a57863f0eb63a9c1f083bd1d420b140948962877b02ec01382b705720ef43748e829da701b40338e9f9d9a126476149a39032003c00b847e86fb01b40338ec906fa3b0424d8eda86fb019c31f80b1092a02f42b194db1cae00a400e846d1db618fca6e837d07c201ac0338e9700da3b2434c863f29ba190474480cb011201a473c81c313463b4c3a986b51dba0a144d689dd06121474747823d1291268e03580671d2e01b47648699019602240348e79038602ec01382fb13460b1474f83d5056d268e39d805d135a456ca5b89a2a9bb019c0368ec9092a1ecc76d94af09363b02a6dc01d275a46949d4c6ff0f653b4e036806729b53a0e035806900ce129473d8e991d163b4c741859705f6070c04785152751536e7538ea3094a3a92a69c785297f46c489a545d8e561f2276fc06700da3b2c76c84a51dbd268e23889a29e7f1bec2764f399e7e3ce4a2cc4a3095252fa79cd4c126da2adc033945915561b1c79c8edaa8b34db455b8495017a02c4036806729862a0c2e18edb28c6159c8834f39a9824db479c8ab69e83251444291349e7f125405e80b100da019c2b08f411e7e3cf47634f41892a02f4058856100da019c79e8ec89e7f01b403389249e7b3cf425c84bb211d3cf684484bd21153ce62e18f2da9522a0a732ce6500ce01b47318e699e7a12f479d4e659cca12547349473094e128c79f4e69892a399425384a325fe3d0479f806d00d601a403386411e5a3c94794817f02ba51642c487730eee1aec3e2945d1e71399697f80671cd21254a698e652906399a732c06700d2396c7328e5d29aa399aa6cc5e91089535e3f88942a9ab057c2cb89769ccb1904733849f1cc9534e0338e6900d2396ca6094d31cba399c24f85971cca190454154d380ce01a4a62c1e902fd530624a80bd0162019c31694b1298253142b08e64801f22fc8cd8831233e003c0a254c58c5a5312a68c7e121855316a60936d2962531424a806728e63b52a67c65f0d1553363bb87710b6d532e0338290a993231c4a654c7860e47faa62c5c90b9604a44c754c38f2e4deaa5fc495017a02c425394bea98352c424a806d2982530c25e94732111530e24a80bd016201b42b0908aa8ef1f84a1148eda8ee23b410d54c1894e125425480bd016252c4a5fc56121311ae6442837a8d6b1ae43b886b4a97b52f425e84a7209d52f682584a920c552d624a9472a96301b403394b1296a3aac25c904aa96b52d425d84b9296201b484754bb82ba3c92a5cc655284a1e82a5bc79728a952d6a58936d00da019ca5a85c90b9618ec2de8a8f131e3a1c0bc92fea96b52c4033806d1d9152ce3e28eb8a963128c250849f00ce3b6aa57c029003a1bf423654638f26518aa56c0bd0052526aa55c43709b952a63ca937aa94f0df41ed8129075152964da89e704862b12a51c88506e95286329867aa7c34f843d0549f84861a02a4ec0b90162055410d9478a6d34da404a549b8dee13b2878c019000e43c2a4cc6fd0d1151e6034806728f104ee236858a826f04ec09b917aa92f1ff445c8476a92b4b9c04a54938e0243f2a48c7010f65523e4be854513155236036806709a549be1ae926ea5c710c4971548ba49e0dd2a44d3272685521e8f98332a6db1e349b6548580d601a40338e971eba05747d95483a906521454185cb14a152162e085c514b1520e4be89730b7a25da9bdc06d00d24deaa40c8b108ad51fe1d390dea8fb3ac40af8e74a8f33c9ca3c8e6100d2019ca3dc1571ce951e60348f2700ce3a12793cf2702ba058c7904f279e4e05647a55477817202c4a3ac3db043551ce05e80b10ac151c63a98294a8df01b4826546d8be625e2a35c3d5033606daa34c23b28cf0c8c148546594b225cc0f68a28a8c701b403587210d7151861fa83cf0851517e44588fb0c7951761c68966a8b701b403480671ede3aac0ae8fb6a8b326144b9847312ed515e03480671ee63abc0ae8fbaa8ab01b403594538cbe1adaa28c803117e128c23b800900e91bae37486eb0d611f9e3f3826ea28707240e59142a2834504203544f8eee1dec11c544d821e04140db544b8862126423b5449843e511e184826ea4a7152492988d6a88b011c06e8086a887008c014802f2883) (ReplayFast.packedGroup 6 0x126c7608e55037a06d420583ba9d03019c002811500d205fc76a94b112fa39fe3ea864e9ccb009440b8495017a02c401288ed0ac2019c32093771db2167c105897691db001408a88ed0b192a0608a858c91db009424a8005022a055403381571d12205c0338e951d423b44476864121ae4ddc76c859f034e2a0474048ed9d4202f405c80b111d90ef60028067077a39940ac815b1d613996012806900ce39d42538f7491db23b42b343bd877a39940128005022a125405e80b100d2019c2b092ff1cfe190475881831d66164c4bb4e7f80ce01a47328e75004a001408a817d1d0a53547584e559d4202f4058801d0ac21fee2b193ad261d0e3e0e8859f028909b68e887a0804b009403694bd004a001403687fb071e39541368005004a39fc0ac80d3022a125405e80b100da01ac02e8f3d1d2a3a6c25e900d210e0bec87387fd26c63a348494e9b82b2034c05e80b100da01ac02e900b210a0bec87387fd26c63a348464e95a646433a746c1d1274d39fe03680691da5398e1648092828707440a14e55804a01b420b495d865610223fdc7fb092a01b44ae8f3c8ff701b408a84950052007420b846d0b121ddc196c2850d1509b6012806d04da3f2c03684bd1f9109b6136832c8b431e0c3fd85a0877702ec05c83bb07fd09b624a80bd016201b4034826d038607040e38f471f123954731860f0ac1395613681c300d201b40e38f89000a045424a94b521aa3e2c0de426d892a02f40588561004a00140b180d1006a09b4909884c84db18b4012800502c603440f8402580da019c0028eab04da00947644643811a088c3f4463f81960252012c06700da01a473b815b022a4c8c0128e550c7e39fc0d286428c7f0454991806700da01a473b815b01ea07240a2882d22d620fc0128e55022a02f408d818f0086010475e8e8d108a3b142f08ecb0c7e190e0bf92ff12ed18fe0589197017a02e40d887b30c864bfc315402580ce01b40348e7701ea009473f81c924ca408a012c03b00ce01b40348e7701ea01ac74a80b9004a068408d8821104a20ac40692d1028a3ae405183c301263a8c74d426d80ce01b431f826ca06f4c8c73150238076046a7e2c82510813a1e22893248c7f3f14033806d00d239dc002811520463a1c0ab902300ce01b40348e771d9205fc2ca85c31d96263c31f87a320671dcc2c4502f8076032c9b4502380ce01b40348e770c823b2c2ca8ec8a03b1ddc2c54fc580ce01b47e28ec8a013518c55544c18f3653242604fc58b7a170c9b68ab69d470b141638ea3050a3a327c5c7ad017a02c4a6d856292670e344994f438592025a79dc94b0f413ce612f83a8883f107c9544ecd853642b2734c06d00d21ddc3b885ba9cc702e401283d503413966a6484be950317bc2f08a8085ab1e0c3cf4005800a0cb2136d1071d9900160348e6304da12a42538f97092a0b5472c8e63296a09b424e84a9094e3ce42fc937721023d0c81b8ea11cd2001486b815d1fa13ce6035901284db398c036806b04da402c25e900c84db398c036806904da3b4e7c384bd1f1509b672c8e6300da09b41c7d031097a40ca136c2d51cc652d42fc849500da09b40b0815d1e763f24734895d21ad09b617d8e6301a60b540e88ed3296a17e49bb826d071e0e2c79c84bd0b2a25dc1d3839f151e454c4e54f39892a01b479d8e690faa1ecc4aecea1082d001628d805d03a2167c4ae80d305f623f440c87fd000a01ca769ce651cc752d416a806d00ce3b4c76485f91cc639a424a8edb09363ce47604ed385aa17e47318e69092a3b4c79ccea124653b4e03680671da639ae25284b11d7939a63d781af0c95398e03680671cc5396603680671cb239a4731ce631cce12947354e699cb239a425484a71e8539a60368e689cb30b5472c832d0f5e17e424a80bd016206bc32585609ccb01b4a5e43bd80da0ef473284a709464162732d04b0972412272cce590659205e03680671d06205a72cc495017a02c43ab8562882f105c83b84bd20f1105e25984b5211d0df624e84a9094e4202196c06d00ce0cb4492837d1cb23b1a1bec4a5094e3b5a196c32d082e3962196c06d00ce441c76d42d5a982399479c837d05aa128c25484a7065a426424a849d094e12a43ea806d21023a843d981af297a01a41428fef1fa23e5c01b8fa981a205740e1927900e53a9e42781f0865b0df416a8e651e721f54753832d035e193a196ce651e720df416a8ea7094e12743ea80bb017201ac03481af0c960cb47e290431f06402481780d102ba070c17d91ff20d6102c1ff87c507760ee48418fa9203a147434f808b1dc3088c4a4432d9cca3ce41be87d505aa129c75381af0c9612a405d80b900da01ac03494bd1fa2404c7cb903701a205740e182fb23fe41cc20583ff0c1e1f141dc90cf213a40a484b851d06593b7e121837b1dbb4f6c3404ea78faa3a0c25384a9093a12543d98ea121013a0e25384178952128c84c42d586fa01b479e8f3906fa3a0c3ea849500da01ac03486411d4e412c7c3900b1f9203440ae81c3211e12d483b8ea10f660b5481882fb23fe41b43e2875b0d6a424434b873f15950b560368417050a3f9c01b806d00d6402c05d80b100e61ff43ff917f10aa0b541ac875321221a5ca2442d5843e0b0416a824920421b04767c30123453a9e1be806d297a0df425e84b31e72)))) (q (q (ReplayFast.packedGroup 6 0x2492a73d135268f4d1c20454e5890e4232873d0e70309538e36490bca9c30d2c17a54598fae5162a6fd30522724732a6ec91f122e1b7aa6dc2290d1d535644683769e833d0485a54cb84ca1a3aa64c91f122d531e0ea80c4a9830d347c554bd8d8e38caa5ac25b0d1d52ce44c90aca96300144e1548984b61a42a41c25b0d1552064a2879a862b02140bf422f845e0c5415f54598f9a1f2c3c99094a8a31e343e55447898e0a42a17c3e30851509635e9488a4a70354929418d85fa0632a10c5cd285d4b5e06592d6a59b0794966517d839645f203dc0d500f5254e066895290cb02344324e7b8d7e39ea731c0d71cc54ea606a9450a74b018c9d2523181a248c296cc1e726b9051e0e88146a587147496c4e9b8df63a6a811c0eb25853d0e07b90228c8700f47a1441780c6190a1bec37d082d4e863ec924ca723082c3254db58d7e36d2939c0cf24e54d9618893a0a6c700ec049523f8fbe48fa952c0cf254920ce06c8832866f035c19b493b806624ea7a3c50d1e8d44c61ef91308c7f00ec31f416f83ae05ba9a0c3d726814c4635e9342a5ab042496a52fb87364c4295bc0e3256d24a60648928a2230f3c88851d186c64742556c6f9155904460f08110a4b71f4ca10512b8fa244aa85fc315217d27864f0925b01414b860288268a5a313bc2768575087e162a954c9e9143549e627784ed005e112c53b82bca4cb0a2c3ae525b8042008c15c80c309d9484e3d687c70f9a1dcc1e185eca3cb1a7c3f350e9833617ba80bc7b103363bbe2f6877b079927a6045808d2609278605a80b7057200bc27649d18a660c6406249c987c6473a4acc775078d246e12182ce91a323444d586f91361234638086fb157d2336361879c90df066c835476191a227143b089e510de023c04489c90a7e246c4e0832b13221c0437d89db13c21154466491b939217d44e8891b13ae1eb4108891d8c1e192a468c8d113ae246e2fb89c891a31d8448e88d10aea161c232891b0e0524d629a864e923b23443b089e50e021bec4ed89e1260219549098917120615d48d6867a923721bc3b089e50df6264419589c111a20c8c4ac87ad0aea4c8c2c3805708be048410891cf0062193c32581e70cde15642a8940f21d24d7c2f486f491a327442fa89c890ef17cc4e84761926a1bdc4f086fd13b64c0448d88d1123a21dc4e486ff132221bc19187ad011e022404685f70bea0b3c4eb89d10cf2142429a87611dde271436686c113d248d41d94eef8aea1bdc3d6808b011e022498586470b0e4c8c0d1853308be06b42768eee926b1bdc4f086fd13b64c0448b89030caa272433d84510bea4cdc4e8486f8112023443789e50dfe1bdc37e899113c2276c980891d10ee0b32437c9590f5a023c044808d126a278443791e50766496c36e93010dbe1c144ed86510f26507c38086b30d621f2413a8ed90a5e079c062901701c23c2292dc915125a247443b8917120621bc49a89e10112023416689910e02276c4e486550cf614043a551e590de24d44f0808f0e0e4794a03486f926a2784044808d2426276c380899113920b343d6808f011a21bc48986dd280e1c141d9941f0bea17dc4e8860f13ad484e3d686bd0d920ecc4f48ef18f1e1e8a49ac089011a1bec4c882cd13921be44ed87ad01160224046887310de21dc48191b5126a484c4f486c90e9614d42a089d70a0219ec3b585f5076a27444de819b2646193c0d68ef0a42721d4455887312061be44ed87ad24260ecc32986bd0cf611442c387730f45484e3c787a7138210141f1872b225547fe1fa87c8a3cb24544968746a3a30f441e34815902a000c00992e0a3871e5494851a3a5f61e7a8cbc7790d6d445e33086f90d15441e3a5937f0f4143c61b183d10791439e0a89281030d425629683190dd21ce23f3d0f10fcd42363ca857b0c3e16c2843c61f267d420e3ea87ca9c971b2c36286cf1c9541e632f86b09e7b2cc43618b2a9d073a0c88349259d063b5c4928eda9d073a0c79e4de99bd211546d950738d7a1b2c3648db69da736c49c88daa853b00cc769411182220a72837c06701ba43a2835c5750bd940de3be91c9201b19ac0184fcb887a49c27c5c7e10ebd3d1e21984f509b93b6611791169da703249b280729da31e542d84ecb8212470a762c3e10fbe4ea275cc10125a53a8e11382769d370abc1764e9784120f6c3eb84269d1b0bf406d874323c93a062558503007e143c2188e812896520445d4e818956140c01f80cf0b8226be22b89af0a9139ee3c08653284a1e72732c6530d7e3956a6b879c804b1a7ca23400580d200140128e55094e12a47cb4e5580d2019c73c84a51cf52a0e42e826e91db176431548178e321ad2205c1c301ae20621dec0bb01620e8c1ac43bb939611cc4ee4005804a205c1dd8025095212742539081004a0ef400283bb02b2019c08a8069150605fc73288ed092a395475090d5022a40dc2054e658bf2167c9bb8976950700141de86410c5a00941dd815901ea23b40e8851b0b3e0e3c41a88f90c1123b601284a9094e426a1dec02528b20eee0128005022a0eec2cb8e6525fe2a0c2e483bd092a23b4a414e65804a0eec002815b0b2e045497f811500d2019c4bb820b02fd23b61d38a8e881704540da43bb91da019c002811500d239940bf806b1d2e0ef4012849512ce0e3475d8e811db6) (q (ReplayFast.packedGroup 6 0x1e7c4a385f70be6374c5df95df8656577ab16c3d502522cd4235846508c654d4b0b962907920f1c0cb80310b121dcc3e594f58f5a53d2b14c36906d600c2b0bcb3508ca0f5489e9535025211ac1f183fd2b6e55fcaee835d0b121dec2bc962302a60f0c8599609258a06f40f48407114e22a444288932abe0e4c135823b289d582610381bd01ba05fa99ec66504712cd699b8b34a4271e7c647c7850f06323a4f0c3d522460f2c05a89e1043606e259acb350b0d352e1e487752c2d2cd6b04933d07aa484c1f183f51a96163408a81292c520ddc44288a7080e07b459a5609ac12161aaa2d5452c1558ae1fa8426ac530d74b105619a2aa56da745ce8b1369582699e83d50ee61ddcb0595c12c120f8c6a59621166a07b420388a7110a5862b13cb4b09b62cca59ac5f70be62cd2b12c1b70376037c10d56098ef61dccb04562382520f540dd9113227e00840505619ac32557ab10c5f70be632b299ed3372679587e1958404ac3b0c3415c5609ac121f3a99ed33d2c374db4adb561984761a32909c57324254cf699b933cac2f1f5c1fa91230796585618c87c8aaff1e0c3c28cbca67b4aec2c3933d07aa15ac90983e303ce1f14315852f0b1a04540948e1d2bba0d743c283771106223444287f1129e55fc32d8e03216e2d72909c77b0ee60f1c1e481e10c56030c29992132c271eb43e45611818618aa99ec5870ee6582c2c68115025257741ae878506ee45544418885111e229c99e95ad0f5a1f2c1f18395080e057cb07cb510bea2cdab06c11b22da07c2b04c3c706325822b05c7d707ea1f2ab04c77b0ee61f2c1e387ad2425581e1ae95dca5731bf495c56058aea21bc0cd85f10a5657fc2c356038bee37cab00c5f71be157fe21f84ecabfb0da4332877cabf716fc2e685c91aee44f459055f98b9a1724ade913d165957de2a28d78abeb17dc6e955f3841a10a293cc12924f1453e2b5876d229d4f2e4a5853f0d9e4f2aaf8c68d04c2093cad4543f8cca197ca1f55ef8d6e1accaf6c531091557ae2e7913d16bd57a605f81e72245579e08a9154a29f453c2c555e582524c52af1cbd72bc317d45e055df87aa21cc454840508120f8c0f483c7037a0a6404882ccabbb331caedc5f5195d576670f85f51bb9575e3679106abab229c20455d38e0a1d1aa4fd49f280242baae8c793206d55ee0188369206d238644288e0aacf1f44ab35459879e51643eb957aab9f0cac121926eab9b093c85954a3a17a25143b594a2ab97090c364938d293e57263b39326ab8f21c44a255c59c3a570e2fb85f31ba1387670e85f51bb55706094858cab7f1bfc52f55bd8b7e17246c755bb84862f6aadcc5f70be63732adbd5b70bea17cc6ef55b79c4217dc6ea55b585021ad2ad9cc3f0bea3152ad8c9472a81444e1e69113079156be1ae9154ab5b352c6a685f51ab9352e2f985f71a9556ae6eb85f51c3156a68598586ab4f357c2f98d64ab4b1de41e355a38b863802ac8d12112060de4ac8867eab4311449c5559fa1761e6aacec05708d9566e08a9134ab3315d42c3843f08da015c2c455978cca093c34555958f2e1df2ac9c13f1edd5646228958f822a162aac6d1352b17045499155898dfe1f4c52f55878aea561602c80550b15560e37e94f6aabb1bf4aae5581a242557a909d213057155fe448839304d61ad2a60c6ff29811fce3f9879ca7174e2ca0b557d84862e2aa6dc8f7118149e610481bca4271994a6d498786ba24e44c35017a02e49e42969212aaf70fd44ac55558f5a5552abbc4730d8e170cabb5579833a0ff42f687730f9555de3cf894b121a1a82a79c6530f1253caabac2432397194c3c091caaae70d743c487f0a2a30f8c8a850b192122414446894b216155c61a98424a7b74f6c1bd556f848654cea9990b4aadb090c46fc35d11be1e7aab5c35501893e2e1a98f8aa41f0d5490755698f2e121c2d855678f1a1f1aab2c2430ca60d74993867eaa831e04aa05563842e192aab0c2432abf0d741ba5437889650daaaec7d90eb1556e2ab8758aab3141c16755578ee617b2aaac5570c8d552e1ae954aaaa74f6c1bc555186460bb2a0ec6bf2839553e2908646aa9b50a436f554b84760dd2aa4c4ed2a8f1484296875eaa8b1dd488855438a4213b2aa0c6bf0f3954fe2ab950aaa7b1e5c358553b877e1df2a9cc4450a5213b2a9bc25b05d952d621f94b492b325643e55535800a2962a99c35d11bd54c62e1879aaa5f45d42dc552d8f2a1df2a95d10506ee0d746414dfb9c3a16fc6fd46b98d721e7aa94d0b30b0e162421f81210061549e36486cd186d549609f93beaa4754846d085cf16b554862e485cd1651489e2c38589087e489aa8fc1a30c9554762e485c31c09546e1f2937caa331f44a285517800a2992514c005145154560028a60aa270f8c1c9551183d2101aa87c57d006154361918408a3c7478c3cf550b8fbe191aa84c34905e9541e3c2879caa0b07ec06255038faa507aa80c64729ff14d43a254fd8fae1f1a72ac65b0f023952a7dd13924e953e689492748d771e4c35d54f7889a10fc34454f5846e08a434551a38f02468ca0354f386ba493c89a54f18d9e1e6aa77c8df0f41221e4439134a8b30fd4a2c54ed928a1e72a75c9470f4153a648a892d0e8953263c494c884db09b420446b98d722512741c03106d615fc3be49259d06) (ReplayFast.packedGroup 6 0x30fa804d6f515364024b7256f79cf6318ab72d6e72b65402609992ff0b1a114473d83d502660e1411d8a9b2afe5b949c6900915615bd654d936d18d22a6c9b683d502660e1455b96e4953717cc54d56f39e7619f2b74cc3d282630b2ab8c7e12ae155b6121948b0ad65b5254dca9b2ada4e1cb6085f7270e15cca968651195a5b56121835d06ea222448291ad0cfd55b654d96d52dce2a762fb8a9d177d37eead0858a953b2a7412196e91bf61954b79856b0eda162c2289327a64e4e126fdca9d199a37ecab656f3a91632b2b74ca9d022a04a4b7486b895372a6cb738b34ade30cac857863908115b36121835d2d995bbe228858cadab5b540cd961aadab4db4b6a95b6addb0d74b2c56eb83da04fc7a556e783365b561ea83c90aea5b5254dc5f322622a6a54ec7830f0a32ea54dd6e707aa04cc1c2911503365bb41ea8133070a44540cd824d04ba5bac3c28a9d15365b9254ec3d502661e7c4a28901070a44540cd823b21764e1435f86c908a2162c8598a9d28c62a5ab76d2ff2dd15bae4fe96e4add316fc2e68b42adcf4db41ea8133070a44540cd95b6adcb097412690b30b115b8e126825d00615b8618f831b0d695b7e1d189deadbb21c445356db8d92596ab6cc7d30e42496c3ad928b0eb13cee4828f3a90a71f9410f8852930f1e144c356d786aa156c3ae50bb8f3642ec9e950f1833643c41b183d52dab4ebc3e18a76926f1e2c1ae8936ada71ca488f96d1abe60312470c37711c2168a47ac81b11ea1812b67c5f51b7d522e1ae948aac5b0f54015962cad9b1e2c927955ead9704c41b49528ad9315acac8558184865602b63c35d0f16247ab62c2432d455b0e0c481b6a7ff0e949ff56c18bee2efab32c32b2cc959661219658ad7f195436d53afa75e444ab5ec35d27fb090c9fe5205a40a1d2ab5dd4010e9551463e8912b0a665142b5cc52b0c5513ce296943709e50bbe03682ee8907120c39c56b78bee35f2b5ac19b0aea56642f856b3978e558465a56b183364f3ab57cba32ac23232b56c1ed15c15aae48388c709855aa60cd9606ad4f04cc2c6838500b25a968e4846cad470d74a1256a18892124ab4fc7030f655a762fc85a2ad3703042b0569981860c64b4a56978a6618aab4ac7d7238618ac3e65693821a053ab48c7930f915a3e076821b2d1b03042b2568b8afa54b2b44c00514c544c61cf9130ad0f17d46ef5685a2d622eab41d23b2d03014c0dd567f8ada17ec88d567d8f5a1e8a495c32b0e8d242e485892a9a970fd46a5567ba80a1a32b3cc52b09d959de36790aeaceb1c9c2a98758ace7121c269567184e61adab37c27d09a15876114961cacdb197c346565f87aa597ab35c6fd299d59a637e8690accf0e8c0c3566583da1022b31c7952c1559860c481b48fdb460c3f6565fa226008491dc1b7247606eab2ec2610d214e1e30f9386acb70cac3f95383a7061e72b2cd1af06e9595e1ae8785072543468ba90d0ac5f00144b95455ac520f1a891c48b0d6924ce7ba90011d6240ac7de893320791a0e9a88153017e448a12ac68308d6119423183d528aa0d8c099838504aa58bcb2ac005149a17dc52c563193aa58baa2ac68328aa58c2b29c52b2bfd59462e48aecac9f15042a28c28ac9b173c617513f825244fc96281baac9716fc61556498242162ab23cc4d18d23014a928af4ac8b196c38386daac871e143c18c008d074cdc34156418bee3112b1fc5f7188d4cee2c387ad267558f62f98c2c8d071a0c2c681332c3158e6b1c8af50b8e3132b1dc427050a10a2b1cc5cd0b7e2bc2b18c6832c332cd4ad9560787aa58941e495f783b206daa9ac6cf186553d661786cf18cd2cd62fb85f318791a0e59a868328ab15d4437819b0c4657fc2f84683a6da53d459a846b08ca118c1ea86830ae61e54afe962f0f2a4ae405e8a2907ea51548e146838d0654d459a83d525721194b1c95f697ab58a41e44ae795ce17045ea55f78abe56dc2fb85f32bee374c6bc86cf21311a0ea9a94f5166a118c235846507aa4ae4ad687d707ea1ecc34196070ae61e54a9691c32c1614ccb1494558176515439c5607ac620454adb95fb2afe581cb0c563187ea1f5c2c487732c161f24b1896338a664392a9ad4f5166a04a4ad683d50fae0fd410481bd0852038496254f5a6da2cd4235846508c60f5495c94f52a6a58cc2b987952bfa52a4b175633ac6658e6adb96378b9a16fc2e48b22ac670dbc20083a90abe4164afbc5f70be657dc6e955d98f0a1e0c6618cab09b632eaa9ac3d529ea2cd423184f108d6119495c95352c5258bc33295d92bbf15cca9655d98802157c1b795b7075257ecabf905520b2581c3cf915509ee251caec81152bbe2f02b17c3d52c5200c4b16c197222557eeafd85c70b9e3622afdcb270b862d12a7acb3508ca44f4a7a962d2b6e57ec2df85c90bea361ab16d5b7166a118c23583d5025258b489e963121ca02f4b1494f5257258bc3c29620ac630f540de81b7258a064cb0bc0b70c5553d6b1683d5025244f459a846b08ca118ca9a96292c46064c0cb862b006214ccb0b83c70b121dcca7a87c8ac5b0f54094913d166a118c232846b2c5a58c4b149623032e4d4401885892c121dcc96281bd03d258ccadb85f72bf558ce33283d52c660f8c1e387cb045258d63d6868aac6756dc9be9620ac6300142fb8a4cac5f))) (q (ReplayFast.packedGroup 6 0x14347d28f0f1eea4dbc06784f9108e23742a54b6dad4e37c43bd8589026213c4094858706d61dd41ad969f16da11b421f843d22ce3a3489fc5b7254216c25b6c2550ef6161c3cc858902520ea4098836b06d24c2c22f81a32c5243b42768b6d1f4a273c2ef9054991734ec645813f16313a36b21879f227e251432a89012dd224e42b685f5187537c612a84f12e025a7c3cc96a7276a37c41d4962d2c2a054c7ba96e720c601841ea82550f320ea49da87df0f6618b4366971b2aaa155c985861920b207a42779055011e5764286879f128a253c27b8885115a5abc2048407039e3a32b91cbb10bea2ed2b90cd810bea366a9d7d71b0d9a1e844a28901110a4ebc32a93d32826090c5df8bbd17025c7e2b68986ae375c6c2fa8bb52e3b55bc64e571b976255bc64c5701ad3e13c4b539700ae331144a0b5713985a17d4614570184aa5b9c3cc93b52c2a37c41d490630d7e5c026f8c255041637c2b80d7010bea271cab58c42ae03273cab58c58ad671954a09565f978e17d45ee5623a6a206dab04c6bf0d9231d2abec40903d239fa9d7d7010bea5aca9d0cc5d267317d4623531b800a266a979c37706f60d74abe5167833617c289fcc45222717d462d4ed9837a385607192c49be30f5409496230b1a06f49a8960925892d665ac85f516812db643793390be12a7671785f51be124ce2fa8e308fdb4b142c5468384760a32278d6a704aa0f543ea87b32d3e13c4341877b0eea0da42c495db0f920ae43a6971307951a0e12a83d50faa1ecc27893a1276a58b41e483c70d063b643f687730b12161c09481a30752193c3ab90cb12651fb61ea83c704aa1f54aed87cb0f920ae430c874d004e4c6a278c2550faa0f543d993b507fa4934278877b0eea0dac1df83c10b0e5a1cb8a8153227e18643e284ef16d913c61fe83fb04aa0f543ea87b30fda13c42c48a9d0346192c327930b295e4bd254ec3fd07f609543ea83d522264ebc01387c325e6191a278c7ed04aa4ed41fe962d02a62a741ea924d0faa1ecc3b985770b0a5c5427887c52cbe0f0c5b6820b02fe58248b381bc96db0ea47ba906520aa406436b8ceb1c2a04fc5b6524d8faa4932b8bc20b0c9d1fb612a93b507fa58b40a98a9d07aa0fec3ea87b30b0e16343b98577025213c4b8a87a307523dd482a9043011e10cc3f681a30c9e4c2ca8b92f48fdb01841ea83ab222a444c7d28fdf043a4dbc07d80450fd95c563ea86470e9a1f1ab89c1a30c9d5c46323864f0c32281ab87c44f2c515c3621e848ea5e71554979570b98f21b2c61c5709852a4e4c1474e538d82394ab53d69f04aa0f541b18133070a0e0412e8289049a5a9ab83c5f514a95a9e2c4877321665a9c03696fd8aae134ab4fc3d504aa20e63ea969e868709543f1821107aa0d0c3ba96fd0f650d0e12a87e304220f54b0a83f5078e10a41a187570572458c0138838ae0b0e6c4ef5703827e3dd2b80d70118b555ae92d88952ad60fec97a556ba4b61c8444a86190eba0fecab556ff88a239eab7ec3f508521d3c3e456fb8c2a496a916d22d26dd5b2e365874aad0f183c53b52c18faa4b02b23cbfb048631e2b18d1a50c9d57a61ea81932bd158561ea83fd03260f22afcc243264d576e1fd87290f9156ce30c87cca637281c32750e98faa4c6c3e3501787f658541e34a9d84aa1f5430790e9202e50ea12ac25513c22a745538dd70bea38642ba819b2dce4c8cb6585f0a1e32d6c2e38e0097cf16fc5f34e1d88a213425f3c5cd168d2a7612a89e12b722a744f082550aea066cb738a770be20d6c31192d1022a04a45f38377111a253c2fb8b39218e32c25f3c57521e2278412a8ad38bee310254ec25513c24db454dc5f71bcd27869b68a9b0ef60d6c1b4836b06c62a744f08c651c862f9c66b824306ea22344a78785155e1e7436685890b0e38746d249e1953a2a6c1b5836906b61dec56989e10b12161c08a812902621144ad99553134e2b7c01885cf08be2edaad9ca9b0ef627842c481310252161c5698a9d06c60da457a96310b9e117c61749e1ab66278432a8a9d15361decb4395e2ab672a6c1b18a9d2b6627865698a9d15360d6c3bd819b14ee4e1c2f886232afe4b4408a915515360d8c1ea819b1a964db43bd8a770c4617c496881292bd24e1c54e835b2c8e0f8c4f04ad3a6da2a7454d836318d2576c5f54a9d95360dac1b4877b26da2a74b7d85890b0e04a40988ad32bf2173422f89892c512b4e5698b6d0062172c22f8db8adf72a7454d96fd2df65bfc2f99701999a55bc5ee56ff86b61dec0cd8a770be214ac968811522aa1e0c3c2938719855bee54e936d2c01554e121955327095be62f996c0adab1f8488f842c953b2a7454d93872df61dec2f986552d825b542fb8cac9c3b04c422f8030953b5be470e96fd0be62a72b7ed6f915365bee1b18b34adf32a6c1b4877b033629dc2f8862325a204c427680292a515bd61f193be9c3b38749b685f71795387670e95db95361dec1ad824320130dd44448905235a4e1270eca9b06c64db42fb8c4895372a6c80496e71c394026b738a9b2bc6576c2b986552dce402454d9687adaa5772ae4d5c90cf9576e54d96e72bc65a1c32a96e72dea4024b438655153655fcab695daadeb402454d8df50f0655b4663500d8cd24032b43ca9b26da5b9cb438e20ace319acb3856e589b6) (q (ReplayFast.packedGroup 6 0x1742c88475022a0ddc446894f0f3a1a642698aab28c6159223ad36d000a296455b806d00d6162498a87730eee2a9c73286b715550176be88007073e2754500835d074628dc9b681550ff22adc3c1806900ce39e446f93bf043e00dc1f3916f1f2d001ebe887f926da2adc2c7806900ce25f42e388371cce04cc9b697d107524db455b897d0b8e019c034858f0ff25f4441b89d51cf23d44068800512be01742008a011dce071418381f5109a2124400885f11fa01dc23a80069dcf0d749b693bf156d20de03480671cf225f4002895f017a02e4058821b082210041cd841d1efe27545008f6907120c1c06988371e4a00d403b9323100218ac7ca851b274920de0f48115035a05ac773883721f24feabe8d36d156e01a4be7897d0b8e3dd2be7c06900ce3d7e09481829eb31e4c35b47f980d601a47ab97cf00d201b40358f5926da2adc3c1858f017a02e41cf8a0113aa0d741cb88910ff222144a783770f3e04542c993230c563d7abe7c06900d64db455b897d0b8e3d72be6c36107ca0e4abe5c6ff0fc20d343ad57c988ca5262984c3d326114076380901d0d1d5f1e98682af2b494c3637d930caf8b119499b4e638076398a9d4c50f27515efe0ab97beac571f5cb1550158dee4052aedc7d32bb55c161eb9704a2c71f8c8b157c38e025222837c1e720dd3a6e1e98e9a8c870334321536381964d8abc0c7012f0105be080816e826f018409b57c182b647d28a1c1c122854cc63f19330815f0184057400f80c2003a4aac69f12aa0092bdfc1c32ea95ef6257803900e95eee0398007800e09babdcc04b22955edebba8254a68f4d1c88257b586960cec06257a18faa5e82bd9c66909155ec602480869147207c4518716af5f1e4c39b87c8af5b09d435957ab8faa192a504ca09196a1f54325860f0bea333296fd2df0f994bceb6c889499d70f743d94c098c3619325c5c1d9063e191c52fc0ed2389282652f8b8b21061f543e3831f141230245034c8584ae43ba604c5270c8d2e2e3078ccd0bea32d252fca5f18121dcc8a24a5f8f1a33ac3b9877f0f2a1e4c6728a5f19d22e2c6618c85128a22143b888a506f64bcc11d8cdf192f1bf43454c858f3e55042e18cdf0b0e11946524b8b99861f54adf86ff190a1ecc1ee8c0906be22948829155111a170c4a78587194a55042328cde94bf1e346758211192e1e4c672877f0ee607a43ea86c30f3a25144a78885115a25745c597ab0f66297c1ee8c851812229488257ab8e02337c8d68e7a95172a2c3ce4ad18e4e2b42bd4c4252f4f0c4c9ce57a587f20fdc06257a38faa0fdc3e48313239d5e86307864cac570f3cb15579f88be119cb14579d9e6a3ac40ac8f74a9c30274a70574786fa3b04ba38edaaf37367c2f98da8af330f94202579786821c943ae579586821c7c3ae57938cc6118c34449df87b608444ef418d819a0632bc8c16302ae39cabc7c6fd2cbb11acb2e578d8eee161abc5c83f0ffd5e26356877caf0f0f6c10881bcaf0b17ac2f892dd03c20312b97c46b2e5d5e0e2ba857903415e0633282530d155dfe0ea81a0aefb07640da577b8062065c5ea57798252082c32581b502221622bbbc29b05954cfe305933ea8f73f8478882c720352b9e5738bea9e4f3c9c742947b1cc150a6a1486daaeeb0f54987577382524c8abb8c1e103695dbe1618404acc307a4b30576d88c6510abb5d76b1a3617d4684576b8be617dc68357698bee2e5a80ac7190ddd37c685f8df09fab1ebc0de4f05a02a3c147ea4fd78f5e1d6a783cfd705860b247834fd79dfe0b147eb4df18d6a37c487554b5833252d2bb3c30d0575448e6f89122aecb0c3418986eeaec70c3415b576185360ebab4dc0b32d355d7e0ee814ca4e700fc939575d84520af2badc1dd2eb304240a5575783be0682a5dc43f00613ca621f954709d5399eba88f292976399abaac0f502895d4e1a682f4aea33a2473c81631ea13a260ab81591d115d3e29885baae9b1b5c14f574b889613aab87c77b0ef25c3aba4c1a50352061a0c8c52f0919044e0c881b703ae044aba3c49b1d9105260a4817ea1db160c0cc90ed2e8b59e42f850ed8bd617b4276819921d95d0e0ca85ecae83167c6c457338ec65ccc3ad5637806a01d2afdd6372bf55cfe086877cae7b128425d8eaaae771bcc38f82b6823f047c018573986ca0d9c018572f87be118cb97573783ca0612b9ac35f1ca95cce2938560ae6314942b0572f82665cb2b8dd71b2c495cb6a05838506ca00c2b95d0b3006204842c45729837a06ec0fd81a0902b019440a5727820a041c3be5725816e030410d5505840e5412b8dc1db036d5c061af835d19015ba608585b6ad5f02740dc56a7940e031404e942ca96b160c2f64eef87c2198437d82af0dde52d40cd8eef0f8a0f2ab4fd1bf109152d615786610df61bcc377852d296a13aa1f9c3f107e558b60c983caa8371beca0d55d9979a2ed42e28adcaadb082c98555558a5e134a9d7c6cd0d92329a76ec901282d3a363c2956c9be31e5c35944f1a6a205fa1a1c25507aa13c43f187b306861c0a5b6cedd06e913c6b5384f11be21dec3ba836b0b12161c094813116da3a34236843f087a459c89f93ae9d1b13c46f882550ef6161c2c481290f325a9c1d4836902620dac1ea83ab092a117c87684ed20aa20e439d8557261641640d181ad22ea) (ReplayFast.packedGroup 6 0x1c84548474d8e9a2a424acc959000d1a6e3c191568d071e0cac591568b3b199c986459b8d36001a2ccc189127d00a63c6859900521e544e140298052166c3b987950b3a2a3a2ccc0290ee616642cd936d0d06167689d859c92d71dd43b9819b14ee0f5497b459d941e001c05c80b100d21672341c59926da1e54547459d931e086c1d496ea8b371e345254599805216744df85990efe1a0c2cd89ee8d0717e4003806d00d228c42fd85b9145d16764fa8599000e1a0c2ce89790bf625aa341c77f000e273c3cf894f115a1e64014806b00ce05540f6840906460ea4a4e81150d061ae24fac0070bee27d44e7877f0b35273e2cc85f9000e1dcc4db90b5128a22643ca89cb0bf6273c50a83e514ee26ea50aca77137617b41b09426941717dc51545998b3216763b9913a8b331e64014859907521674a4e896b8f2a25da2cec5990efe04543ca89cb2b5e27e22ccc59d0efe001c3cc80290f3e250c44783a9016202e410d877500da1e4c505896512de26144b3859906ba1efc3e19155022a5aa44b583e52f9a410434f903894171e4c3bf87990f3e250c892888f128a221400283a90eea01a4a2d9479022a282c2cc91050f7e1f0c50a89eb033628661ea83c8942b0d7409f911b06f23dec1cb856f12ab147410f8954941701a44df96eb136d16762c78029016202e410d8799017a01a43158793075216644db8f77027e25922ccc06d00d601a40338f77209a400c7598fbf0b3a05744c2859912cd2656af3932287331ba4276405d913224fa014c399000e28dc02e8795138602e405e862b005225662fb89f480530f6c3eb87b30f7e1dfc3c9879f128a22143ba8773005217c48b3818912b217dc50a4959913222143b89105260a045414c85f70dea256453c829b133d25663cc877f0ee61c0437f8a7914e2442c6fd402987b602f40588029003a135c2f494ad22222564882811503763cfc0504959932a28721ccc77f146e001c02e87930f2a270c3cf894511321f5c3b98959141617ac2f690c309ae52b40c483990f9a0f8c49f8a1d13d6265651191a314421bec37c89952ade2862505c5f30bee29a24e1c793000e16fc4e149598fae1e4c1e783f512b21f3405e80bb28461b8c39c95bf04a9271e094817e93872a240028a5100da019c268800514a211442328e7b1509269e73d8980927f0d7c1d8469b8bee299a2cdc79f128a2214ac645998d3a261a1ddca0b0a8227d21ccc0bd01761b8439c405d800e1e543b980bd016201b403489cb0fae0e642fc85fb139e01742cd85990bd6430ca5689e3138e15942a08f8480bb1e544e58007073228dc2df877f00d601a43cf894512860eec7ae91250efe16fc2d289b70f262774034869f0d3a1a6402e43bb8efe16fc3c989dd136e1e7c4a185f900da167c09f896507760e2c1d18aaf0f821fc434d9050877704fc4b283a3127d0e6651b80070f2a272c2df806d00d60e6480587950f260eec4e18795139628dc00385bf0f2627741cc80bd017201ac808862b266e11444d34399936e1e4c4ee89cb0b7e1dfc03483990d3a1a643cd894315562ac47ca4aab8f26277434e89b70efe2aac558c59d07161fc2555c7bf0f26277434f80691f310e664db879313ba01b4035806915561efc3e18399155f01b409f838d12ca0e8c81c4aab80da01a47c4946f027e0e8c4b24aa781a207bc8de807494b3296456a4a378f1a28da550c0bd016201b40338a7d8aca134a51bc06b00ce00740138a370fc20d4c14883db0f661bfc53e4a9180ce0d4c0358291003a009c98f97cb14fb1bf41344a378f2a2a3c51b8a0f0746263c09f80070b8201a43c98acf14fa2a447cc806b00d21a7c7ae4a9180da01a47c34a7d8f261f5c50783a3131e04fc2e08773017a02ec39c87bf14fa17ec55085eb0dc2430a53ec0691f2929662a08a7c946f28dc5078793159e2b5400380bd016201b4035806914fa15942a090491ffe3dcc1c6869f20761f0482f4a3780d6019c1a982949403001c2fb8a7c93ab17dc53a49a788ca39ec4ec497d87460612003c0071e59257e9bf879c800f01ac0038aab00da4db455b800514b21ad44af8aa70f06019ca31872b15622abc3648e1d2715257e0368067000a4fdc52c493f80da01ac7fd859f2005001e9b68ab7140239944be89d506ba001452c8007154e2a4472a8aaf0fcb198437c84650d11001e9b68ab70f063994500897d13aa1e744a788ad12961fd41ae800712be01ac03391b30476090c1498291134e1f941918349146e102455887f307ce0e343a38e990e1a24fa4bece65000e280409f897d26da2adc036806b00ce0e7c149823b04be40148278aa70b2e1a74b794e65a6da2adc3638a590d7e2a9c2c786931cc92a462b697c515213996033802908ca491a41bc35f0fe11fe6442835f229e1fc23f2c007074625f409f8a0088eb00dc3f292c68713035406c816c80bb3e743e087bf1f023e6c1c485991271001e9b68ab700da01a40038f870b8e25f42e187f90f063dbc1cf8a0113aa0d7402e8115264611d42b68a9080bb25f4034806d1ede0e7c4ea8a0106ba0e8c51b936d14b2019c73b8ab71e460ddc0bc8883111a3d34447894f01a20e548f783e708061ff47b284d122fe0a142328f53154e087caa0826e800f1fe49b68ab70f0602f4058806d00ce5f440028a59000e0e7c50089d506ba))))) (q (q (q (ReplayFast.packedGroup 6 0x115433d54738c8e03b4325495f92be1d2a93ec0cb0c7e49f40fc4f69806e01d243fc1f5109e21fa739d47d02d205747ba4e6f9cde05a40ae8f689cdf51cc73944759cde05a423a547382be3a92737ce8f02be39baa37c033012551b62fa8b56a8b703ec0a254278cc21be4a13544b81f6063aa13d7652431508e1ed81b8a80b4ec415b54018a5653629fdc52b10894e960e1815d154d4dfe0198fa88887110c23652f7a7620cba8f9d1f306614b6e3ab80ef0ac51f9e34c87e69f9713147e552c7886e145423c52b3806601d2943c0b30182158a086c10d02a549b629095fea41b007c906524786c20ec25cecb79220a2e7272fc1e502a1256e4ad97911cbd485e1808416a41b00b423651fb88da46ce017802d06da472281ccffb071a40e28d1d0cb0c9d45be45b8812a26303940eb821aa2370364936504dac4a075c0db504182125d7a81dc151029e02cc00f8086803314a422284928023004423c801300322522808c49f250d113622685f10bda594c3464fbfa9b61c4a541c6fd263d242e37c890a80c701840318396882f105c5414f81a88a0a323f5d18d0fd615bcbaa4f3f8c1e17b25e1c173133f04040a748df83c605423d4c60d2a9e17aa341c6830eca5722341d4a30f39184e9b68bcb0c262f2436486c317862f1432f86830d1a08ec4cf4683a6da2f2c3098bc90d923e045e146139e7e4db45e58613177a1e0c3d48b730d062ec436686c717862f14b35823b11be2e027cac0d3290e01da4cfd36d1796184c5de87a916e63cfc3c18a810d711eae2f98bbe8e4b0c7475146839e7e1ea45b98613177a4db45e5868305aa25144428b8106ba2a041bb4683a6da2f2c3418bc50d7e1eaa341c7930f524db45c08f3f0c262ef44cf8f950ef61a0c5df85f317821f7c2ab930b0e4a162432381db15b24a0409f8f7504220ea2341c7a916e6267c7ca979f17264db45e58f3f0c261a0c5de4f959702119c4cf8f95177e15d47df90369f2b184c5de856d1e7e4db45e587a916e6267c7ca8651130d3efe3be8667089a040c9914f8984120f6cb6f4f3f8c262ef49b68bcb0b7e2f042e38ad90b862ec44cf872517921b243618bc3178a197c23293150d1a161c09595cc8e4b02143ef855726163d4432384d30406085429780c52f2e4972309d36d1796184c3b88797178a1afc36386c317862ec4be48bc88c27184c9b68bcb17621b3c5e486cd1786267c3638bc50e471bf49794613a6da2f2c3098bc90d862f1424386c91786197c35b87232cde1a32391d36d1796184c5e486c3178a121c3648bc30cbe59c44cf94050afe5ba43be461d8a1a152a309d36d1796184c5e286bf0fba2f0a309c99f090e3e243bb86130e461c942d885b703ca03142ad808309a5184e2438f890eee1ad413a85b12dae267c30980c50c2e188479f46138c26187479fcf3f177d3e6692d87210c525b5c7cc4f89890e1c843584f6580b209a27a6c11525fd1eae2328bc28f533d345e583a11eca2f0c3d587d917921af43d48bc48f573d345e583a10f553d961d0825f1eca0dfc3d887af25661a2a7b2c7750ef258d43d24f4d9eca3e245e186c90d9a2f247a68bb09f33121c31386b504ea03127a9c4c905293d363c98f9917023d3456c9011177a15cc7df4f4d9ea63d32808c7850b8e42dc09f8943224a161c2b585a30bf2496a7dfcf4d090e44fc09193189f333e643bb87790ee2267c23390371f3b048c2c44f9988ce267c22f97390f263e56390877d0d6609cc8594f8984be197c346966b17923e06367846517613d967b28bc49eff19a424486b69ecb1afc36386c317862ec45e4825f0dfa11943484f538ef644c27a8c55709a93d36096858a86cf443412f836706ca59ea79fc5f3178111363bb85ed0be21134b3c4f2d8f2a1f1c792c61f1e4714ac2754f1f8ef61dd42da4ee782664c8a478c605031e20fc4784e998a7e11543a28e77a80219ea732c4f50e89396632f84650d19387619182949bf7551c38e86ec956f39643cd4ab1911a4732557c3cf079610a40ea8a5e95570d7c14d93270a0e5962550d3ff074a42ac1474a9187b20d343f0842894f353a436c4a7180b252ea534c61f25b5299e11d82f4946f1a7c34b904e85670acc15382549447036c906401b9186006a510c05f23f5287664e85f3193d285601a80f701a2063cbc5807493eb07442ca975493c7146ca2549dd8a1e165ca2549cf81d2019c0f39216937f145421b847693771314965499581ee07040c7423785760adc11b86ec92cb18c40e39230904700d4411495b82c6057478f49598df61984a41490b8cc21bba3a6c71b0eb5017602e88a68d431c6c377459b92161a821c4c3890b3511d60ae8f5487134db44ac896506ba1e2c0028029000e02f405c806b00d2019c4dd874d2a2e256c4b990b7027e25144a1894d1cf23d747ba93bf110a44943fb83a907c61f5c3e585f90c564c8c2d19473022a15c42b78f8f06f20e2423a474d800e26ec4ac896506ba1e2c3a6813f131e26544e749bb8b7e17044c7474d80d23dd41d4806d00ce134c550874d29a125964ac878b0052001c05e80b900d252c44b285c1027e3dd49b689e7075242dc4a289431202223c89289bb0bf218ac88d8769266e114423289d9137e19ea4e7d46d000d270e37f90fc93771f5c3e5960b07c626ec1b08394937f1b2435f89e313ba) (q (ReplayFast.packedGroup 6 0x1dac1ba56e991722392a60d4c104a95b46bda96d0ad773efc23e56a981fe2d7203cc079240f481c4df566f8422192a8b4d1690cf5599e86e89beabe3194cab95495819e26fc27c9494ab97073cbaa555d81d60bd2aa8c0d52f79553e27c9252aa331e1454555078c4e4ad28e3c55d238d53e63618b66a9670824b3354518e521d6a9c1d6590eb14c162ad8762a3a303840de51c7842a193a877c35f1e730a6c1da4e658df6199c3774e598dfa1f44aae954f0eb532168028f79071a40fa4bfc65b0e0e1b0c9c1497b83b60754aa2474787ea5144a8c912b079e1f5cbd4962a87a31c1c732940686cf199c39586ee81ff4db45b180ff1e722d841b38b5b0d260f443a38adf12fe2c744bd83dd075125fe5af872b0d260d9c5ad8f3916c203fc9b68b631cb2199c37782990e8e2b7c2ce8b150d921e4c3eb839b0f922bd41f194f92a0d25ee1e88b5f0e561a4c1b38b5b1e722d8407f936d16c6396433386ef05321d1c56f859d162a1b242008c8512f62c14a5988a692f7095c58292910f0a471a3a3c6c912f625fc9798af507362c1458e878506561e744a5894f0fea22b44ae90af0e8e10140e280d90a260f9c45143d186ce2d6c79c8b6126da2d8c36483d10fae2c7458287850f3a4e2c4a587f521de2b7c8578501166d43be1e887af06ce2d6c32a8f3916c24db45b186c921de2c143c290bd047639643eb8b1d0f3a251444c894f115a4a4458a938b122a474414c9304a3a30bb48a891d0a5230f94856840505325542877c3d10fae32169b683a901fd0f461b38b5b1e722d849b68b630d9203fc1e8839b2b962bd21e8c36716b63ce45b0936d16c61b2407f8e5907a1278632a8417882e1e721e8cb1d16c62c141d487850f3a1ecc4a283dd07a2226456f8ecd162903fe07f90df16c503fe07f8b048f4f5c9c01840ff8f4e2bd472c80ff16be1cac33386ef06ce2d6c79c8b610d9227843c282990f3a25144388899215a2c5415790ef15be08ec85147a781fe2d7c39586671cb21bbc14c836716b63ce45b086c90f262c14a83835d25e6251456f8899055e2c541d790ad07c64a4458e437f8e56199c1bf40ff81fe57c457a40ff8f4e2b7c64280feabe30d9c5ad8f3916c21b24ae5c655160a541c3c2835d128a250c9c587f12a7b2214228914e81ff0d9c5ad86551e722d843648b1501fe2bd458295070f0a105e4a28943271611443fc437f8f261aca07fcb050f4e2b7c1ee8b1506ce2d6c32a8f3916c21b2472c86932a7a2414a0b867d047601141bf80ff21fa2c7207fc3610f0a0f943ce89451286253c44c8939111e22b48569247086a5f34b3782f9044603fc20b553d8f0a0d9c5ad8f3916c21b244a5879c92270fd421247a7922611443d38586a60b1b7c27d8b3693c32c743eb92f092270d9c5ad8f3916c21b24a0b88ff122646d432a86d50f26278458a829b0dbe572ca9e93370b1a2d4409985df260a2bd2ae5c77b06b6162408a81332aa62bd2a9ec0072a7a1e9e3d38b36aa7b47243be85890cd6015cb9549e185820d9c4f08b5aa97310149f9c70527e54bce1218682a163199c243872b2a79396659b87a71cb13e7615591029cb33ce45b0836716b6001c2c3936d16c6396422f846721622bd4b9c8f9d2ba142c622886c9160a1e14ae5938b15be1bec5af4e5986ce4db45b1858708a22cdc8a28af5216257ec2c4805708da10f48468e58a1633ce45b0836716b61b24858824315be1beca5c8b5ea1630d9c5ad8f3916c21b248588680a4cf1cac3584f998042499a79ccf390eee46b400392f30dfe2b7c91a8b631e72199c5af889524b6079c390836716b62c143c295f127161b345938f992d5227841ff56a983ce030cbcb831b0c561ad42629336abe30f8c00383f707ea0d4c58a875d05360d8449e83af2e0a226c57a912127c93ce679c923516c53ce692d836716b657c437b8b3716be5aa459386cd1e715aa644a925b03ce1c843c980070d621acc242831b2dae0312af8c00725e53ce65938455282e24144a587a12bf6187c72cc5f516a11e9e2fa857516a10d9e32f800706ce1194af84367800e1c8c5b08b2706ce1b3c7788b6286cf0d9c9b68b6286cf0d9c59b80070e462d84593853f0e9624bc4a3950686cf2cdc1b380070e462d8432f96a9163a1e4c3d38b630d9e2c9c2fa97c516a10d9e32f80070e462d84b548b1d0f263ce459387a716c60d9c57a8b052a0e0d744a2888506ea08ec72c4f398cbe001c3918b612d522c743c98f39125e251c3d38b632a0f541c58256a986562b7cb1ac25b0e021a2a79cc0070e4612542af8b3716c214fc32f87930e8a1c1477896350efa0d6c7788b630f26197c359826b20ba2c143c2879d1286223c1c983e30f921eb43eb8f39299d3bc63e88ef0ac6b2d8cb1a9098acf714fc3a5566f86c62c14bcc8b14acb314ccbd35635892a15ccafd560dad761a02af3c7950c521f2aae6c28f052202141d44ff5860a0c0417c8ff4ab9318cc0fa558d80be034c17c881aaacf1ec40dc51f3805e009c01083d528a9464e8f99192aa9f559c945912aaa8f03d40e1960ca9d34bfca6dc0570b0d40563339014a9b31c6497254d1836a4eb40db54ada63205327bfc7972ce23dfc01851e58a3a4792a51c0c900ed52760e280d9103d521e39c85330f95520e18c82be912f42b41f28896a8fb1f5cbd287caa8f3) (ReplayFast.packedGroup 6 0x170c84f58c18aae444ca8558bfaf9a249c85658bd863a0a52c5dd3370f664c8c2ba926d035617c2a4dc43f2935444e622860f2225618ec319088aa6f1c041ec83452a6d62e6a3985630c8d62de3c08e7b08a255044a287f9128562d61219424b05b149cc1658b38f2e16dac58c6230e6253f2bc2d78509ce0314310c6212e8562be39592e50dea1bec85f5383a7061d8a8e0c08d2381434632390d10c9562b6075821ab15716dc080913eb15304fc1cb58a7976e17dc5d858a59f5e3d5c0ae8e92b1470c6c13b52178446485ac50d21d02f96236c4687caa5a715cc97f858700ae11b4016843d0b6216dc0f292d2aba71fd4ae9589984266262c21c6f93085244e3eb83cf12255bae1b08938a2df00fc22b916f012919f61218901110a5bac33e589f8b7e0b52c4ec1bd036a0f54bc1589ba23e1f84bbe46ad8d5a1a9c119836cb1330d442165897964a17d45905895838607c23a8c7510e9e1ecac49c16526c128560b18a1496db0d7c5b657f7af4a5fdc56847db8fc61f6c1d458918f261864c47c7350f8d62363eb8427084a59643e4588b81220b1478244498892122a472c31b251d11fe28d859f08fd029e2e888e511ce22e442684770156029c0f858898a3618c42c984772dd21742925c7930f952f0e92587ca82e72f0c0b992372bce052a8dec4b312ca46f4c1a516d82ca446c8b69360904703dc41153718a2e4dc2a4bd8450a1e525ac43c1b9009e06daa87c05500a206ea083c1072a1d01fe109807e87070e7c09685890ef615dc2bc8382a78b1b6c9e283aeb10b1f7c99a58838e3662063ca87d30f9161fe3798e538a5a2112725c5f71af136d66da8e4b1ca61b343638e489ca7392c7298e4e8c231844ba14e538ce6392c729559fb0a61b34acf587d8dfe503ac3dc3c3022161e60f38894b0ef1bec15783d305e561d62a08744aa131bfc12c9508b0e71c6c3e446eb8dee536480a90d90dd551463e9834128a10d363f086ff069a1d8a941c71f250561c61ee972cb0df1a3434887790f620e12c36c3e1036d05ae3d0816b0fee25321d6d03f20360eb47d34cc78f0a61a4663586b87aa0f1ac34c7830f0a4ed465d586797f62fac2a08bcaa73714ac9cd58658f5a1ec42124f339ee63ccc0ac8eaeaf3b2d8c2fb8b40ad730784b5c4f2183c20682730d79d1cc23c840b38e749cc305840ad8e6095331f8c1ed8a98b0c7600c2578ec8b0c32edc2f98bb4b0bf022417c82c522b5617637f856288871bdc55684430dd9471e3ea97ef238e0312c24c06b30913b861808ee0aff339ccbfc585b8e021a3ac2cc7051215615e2318586b0ab5b3c6fa531387be4c4a8f6c0fb23d945663b99158ac47588c0be58538d9a1a02c28c6fb055e1bcac27c70104b6533ac26c51103a623f29cfc31f273d612e033972a9193035c464577d87b610a290ac5e124294ac60ef977ca0e70c4c3a983589da703649584db59da636d48398dbaa377070c8dd5849844e4d62304c6330c11611e21e848ab02300e4257981086670b04199584589466042177c31305dd232617f919e90f3232443c58378a5a60da924c50f092e4922c21c6610d1d61062549352a74f071c9d351c581de4712c1fc52b0bd213aabc4c6e9290545c68b881448d531aa4357877c8d4f1a9cbc4583d8f8e1dc437651f9838e47e2c1dc233224560e6289830b233d60de1899818a38b0c4c8e2583581a260ce0b48074ae9b0c14ba6400f801e11dac18c8dd0a9160be24b9284b05b1d4c2b35171a2e247bac15d3b1057d60a641a88c308f9609e2cf847cb04b0354510582383c6054ac10c0eb2449607e286981d8866137ac0dc7430c395cfe085973ea3f314448fc581980ce039c0625817838a0bf447e5815811a0c0c8cf5359a3924d62c09c1e50299604606a8076b01f036c3a1854ca12b0c6429686e9212a13b43e9802f057e56fc15c4ee1811a3b82c06c0db0612128c8f2580b91ee236ac04c3d5037921fe564893e905f20bc20181c510fd601e1708e14b00b0f8404e81bcb007600c76084a320f5600e24b849d1da95ffe0f197feb0031e54bffc5730b695ff605081b4aff73a8c14b57f99f7a3a140b08f4a9e3b05840b381691e3946ee06891baafc70f4cbf157f78fa6579abfacb530bea2ce2bf9c43126a55fc6287863b093e1532bf7c619256921664138858a77303249dc57ed89ea187436b88d51196137a30ec4f50c395fae06a84b90a9a47dc03a57e9a3ae152abf3c819001e5f9600b8476afc7440c0ef83c6afc3080c32457df8406192abeec243183d5ec607497b087075b8c1c157db849e445aacac5732b2959aeb3582770521522e32a878529155f660a9817eafaf0cac44b5129a16a44a485657d588da1632be9c77b0b115f4622892baaf7b1dd43bc86b0af5308ec17557a78536225a797c1591e5d461e3c5813f230d5e7e2b69572aea3059cba854778dfa51da7acc65f1eb1465e3ba9196a5f30f6497c5799879e0f2a933c7930cce499abcbc02f005a0db2bc8c56d09b65b1c48b86d8aecb0f6c95c540b87ae502aa6ad417271624243b394d4aebf567ca0b56d187c25b420cfc661005a0abc1b5930d24f6440c296819f09d5532e380846b29953a663658e98a48b187c922539381ca4e4aba7c6bf16d55c1629685eaac13582463586c318dd5bceba787c6a3631e148d8955eadd7))) (q (ReplayFast.packedGroup 6 0xb0e1618efc802739142f98e30801f5f9c009800e8bcb1794295974ab01760a40a2523d8c6648f290ac4f524291c56c73980b0e2963d628e847c8e2b144c17f87410e2963ce1e983c6b1e3389c2fa8de4a3af143427c854923ae025a8cec0650a3a4672c77d6b90b15116e021845ab1db1f54bd758e98efa160e2c198e8b1d7082cc3658e98b0200c2c73c5130e8215320bdc17b20b96396075841306b12e2e3ea90831716192ac71c901122a505c27d940692ff1e044bf58e1b0a214b498658df818213aa10ac21501e163762e785c316990c061118301053d5e2e4ca978b3121636e37d866f055a1bba8b8c16122e13cbe7978ea885e30f4c15782f0a7f30f749fc43998a5a0e62c0dc0db095a606a973d4d925ce4b228ccc08b23314e9e2ca8332a47b143406c93a72479636606491e4b1af13d436c58d587ea634e1e783c68f4f019c02487a6b1a341a451b9004a3c303348f058cf8b2e3feac66cbf917f61af45f958af8f9259643e55891806a03440b18072ae2f023417c919e8acf03bc2b350658b1e57ec6d485c1166100468328fdf20b2412c0089000a9571eb4b8b518ba956462c4df54618fae51823a6c7d30e9961ce157890a93bf0e6c4ef58638ef615dc2bc96e3262560beafd8b4f1b26172c704582d8eea1de435957a18a6a5e82a3cc6c10ca651e2a18c1891e7d48e629684ec8f231e4491c4f8d8f2a10f47c6848c8bfb1cac972405d80ba101a205c3e506c242d49be93bf128a253c0ab81c701ea5efc44c88ad231a42b49238405109a023417c943101ae102c2fe81f0b04f49ec485852d09d5396e0af8e5ab04701b42698a289e9b3d348aa581f9b6a418ac01c24b04b200c2354c23306da1aa20ecc1d92bcd5f06be092feae170f949235527aa4e5c2a9d7c6832a664ebabf9c61f210e1e543e581df17850c0e18383031fe14dee014937aafe342ac13b831d12155f0699f860b2a3d5ee638d9244aef71dd43bd982a9f1b189c7c657538216608a117c7790eea1dec9d8822f29061acab69c77529fa5b4c3e7573b8be617d46bd56d98bee372255bc6cf156d5b4e06080c32c520ffab5cc11d025600c221cc1c108715a6633398ae98e703b46394a15838228520b9c10102e501fe1d1807ea37b00e48de56758a36609ab37c0d92fe157ce1ed95f2ab1b0234ac6557981a647ba955c1db2555288e2898a229bf71bdc6fd501980564062a70c3db29c10d0e33983429d133a2444a4d4b817e352a0c6c1cb031952ae28a94aaaaef13d4c0f556381de60b2a83c7e32ac553a63f1966ea9b3143cc1754d78fa661ca839c0ef20e54ace06492b2a94700cca51513182ea44c24fac15b13e9278e2c989e28d431bdc35049238dfe248aa37c7d531214a6e37c929aa8b71e54a83543f8dee5362961c57329d145760ee915ca4031f84b6951db80ce5ee28a5c0f52f8143b61ea977aa0871bdcb9d502b8f0655da80cc01f21d93a26a3196d89a970fdcb4c407b82d201ea4a4c15b1d11248e1ec975290c70f3c6a548558cc650fa369c7d32ce91806312957889435fec14a449b898a49a223cc5e92d7110ee02a914a8873032c0f843338392516a146c2c528dd091e1ea83e12ec5009602a803104d2118cad44011843e00948bf87fd10be21f443189111186217442a91ab0d3e0c2428e823b04d6492482183331e1e014c008849508f211f4004843b08726114758828d243a418c9d182c10e7a1b4c80c824723b61e0c16a835f29ad0cce250821f004a218c461885f0d3e0c2428e80cf129218048314011843e009443188c30d3e4924821885f10fa217442a8309047609ac491905508fe19cc14680e10936004400482c104910a36815828d01b61d04199921c924710dc24d44a18d3e1c14135846f0d6a0eca23fc053087e11b2008c69f2892218c461885f061214749249043258a3c3c83180cf08fe1284008449b92aa1284831447f8936410c49181bf0152028c300905901de4b0c39d847f08f210dc82a85212402158c80084cb0fce3ac223fc0ef037e126c821800509521b2c75890cb05020a1c8008fdf043e00f4a24885d10aa09241639019061a463c90c905520c210dc23f81c71eea05d47de52c381521c52300c0a30152248c46b873d09424b0c2a5854d08f211f436a84f90c0210bc82a967920c1110602684cb2196385412d846d088244ea9ecc1df26bd41d618c86e9260521ee066887b0125126e24d97f29d8f074c9ec4ebd9d7a600c253849f09323afa75ed8631d7a12cc2558ec69d7b41d425c8ebcb0c7618c83b58cb826204848065181887a4602c64d25b11ca2252c63c12d25fd48e69699238b18b1bfc86258c387ca4e02c60c3e3225d55a63bd87732c16179c888416b827e05aaa92c3612a49120e3ca87d70f9655a42d883f7090562361ed8351041a10b2b8ac7d731195aaea3c84552d555c0e2ad925d89aa497426956c3831217c2b20c23305213196622964118c94e061b0912ea68b04349408588a2271f8c1ed93451531434622f8586988b444c622509fa7021e7262dc1152d8531163ea8647188a17d462d813da66e49b42f14139827a04e48bd4c738a4e4e7a636c5c72e0531463c0879c986b4bfc2b990d10b0d241eacc85e2918f630461a86fd18da1b34622845522261f7c92d8c730ca6504c48388c70c8e5c5429a879518a2) (q (ReplayFast.packedGroup 6 0x28ac8c885c71509258e361817900d6019c4c0896312b2096c4c4829113cf0c8c1cf41af877a00140d7899b14b65e34a4c41af877a05e40d7962f08ca26020d7c179074202e4058806d035e2764003821b0b9a07b44f39484835f0014a578a4d14261f7c98785f514aa4c8c0d7864b000a17d43078a54942705e400280b9016201b4035800728ca086c2e68fb313cf3f2434c8fd093b301b403396fc936f0014036806714c64fdc56049a387ca5dbc85643bdaa82251448086530d7e00144d1867b08a2266c1de49a3adfe0014526899b80da019c26843bda66e5c1a1d3c0bd016215921cfc781134505e6443800502f20e7c1d38a64873f221c0bc839f077a00140bc89f30176019c013899b136e096c1a4966a936f0ef40bc800513e6266c37e89b713b21d3453049d99336019c03582910476557c4419533000a01b403486d513b25334a5b949914ba196cab9856b0fa63e324ecc6fd000a29442df80070fbe4cac52685f5317629524dbc88702f200144f983bd13360e8405d802706460a1488b8c9705721de44db88a7080a0f8c1f2986b142526de0bc800513e60ef44cd8c970eee2214452913493370014035806714b626dc8d892f30476266c1a48290936f001435f946314b9268e383909e877b05e444383bd073f0e7ca5843bd800a05e453183bd14b61b2403580670d0608eca33800502f227cc3c2835d07421b248a981150f3a253c456806900ce531420443bd82f2221c0028a6313e601b4035839f29620ef411d91b10d863d6452e43bd910e00140bc89f3073e52c41ae8785077a454c08a8a4d0bea4c8c52a43bd800a298c03580670d860a441de8a5c82f329f403689a3110e019c268817904760e7c1d38a4508a227644db913a93b3279c3c28a97138e4e3436191b113b12a5e565938d1575279e4f38ad5158a5a8c5674a7d803a221c1cf89a3004e29141348a4b8dfe1f4c8624a4580da019c9fb4a3f8e021194a4449fd88a24cda4fcc6c3157527be36486bd159d271e73d8ac0936f1ddc3b9806d00d61ada1ded84f0779268e05e80b900da019c4db956d2ee644f489d862b0ee6268c4e387d309a641cc3e349c78692268a4dbc0bd016201b40348067025205fc1058a7c934f17d454b49798faa5a420bcc17900ce01a4c8b417982f201a403389c682f3221c0bc80070be64c8c4fe497584be0a4a443c9b72f9e221c99b89790bea25d2443d0df136e5f3c4c78887134e25dc3c1845108ca260473d898528c642f44c589890d924e2a4d3d2bb29861f7422889a7130906160338069041606124f5c12702f9272e0e381f0936f291451f83a100d2019cbfc8e61295239cc08a81ad034626dc4f58c6d139527ae1d0806b00ce27ba4dbc06900ce398408a8e7313d60eac4db990513f2171c7ba8f0f1f4a478c35c922d245527ae4db8a4b220a27aa525c88d129e42dc4fc4a45a1be52a45478a0f0162055403480672ff2221c036813f1ede3dd42c98f772556134a51fc06900ce04cc7304a3b82660f7c2c5877b070127be70e94e6910f0014a548a5113e60e8405d80b900d2019c4f783e307fe28ec09f962f2266060c0c294b1022a07a44434a3b817202ec1ff800513e60e8486f951700da01ac03480671ede39d47ab8f750b8e16fc2c9962f000e3ddc8998183030a19043e294b1022a07a47b98f7b301a539a4f7c00514a2437ca8b806900ce27bc7ba85c71ebe58ba4f7c9ef00da01ac81c838d1463165c80049ef80d227bc7b58597207928a65188fda93df01b4035806920723df21d0ca29074227bc86f8a4a93df644c52289ef147e1b0c1d080bb016201b4035806719d60a5411d832306b2096c51d9311120224b49e1874a93df644c52283a1017602c4036806b00ce1ad4382829506460d64c278a3b21be292c4f786c90f0a427a675c3a100d6019c1494a318d3e3f8a517c6ff19d528ae036806b271d282e035806919090e86c888a290742608c522496f8e0e1d121d0c3a11416001c3078a310bea28aa1d0d37712de292c3c683a092df4ddc517896f28d201b4034909b2126165c7cd54698d8628fc3c9950092df17e44b78a4b0f1a4ddc1d0c3a7074215a41c450bd80da01ac734c6670e561aea4b7c96f147e1e4ca8085f900da01ac03386b528a61adc3828a3b0ca239a45178783217a51a484f550180da01ac3649453147525be2fc87810d861e744a1888f2a021c1450580070faa46443e38a2f0ee6646c38287d513de1f341f19191145e01b4034991912de04fc1c8869f1f0d64663ea87c70ee66462c8dc7d50b8e25bcc8cc58902f2192aa80c7810d861e744a587f50bf264643c086c30f3a252c3fa87d52a01646600398751455645e10589c6b22b194c35e867ab227644451498238aae608ac88ca0b000d608e0339822ad5f0834b57590f8ef6160cc86c2b507995a0602b9680b2171bec1578abd07961de43d999098f764c32c83c77d078a5012c82c7830f0a27e2c81cda90d963912c80c62320d563febd29714b1330e8cc4c5341825a5f4c9a058fd979e170c5db58fb8dda1bcc18c9404aef70c5cbbd4cf5b1f633d42a08d00b1f714f42a28d10b1f317dc67a58a1a6a26282c7bc36106be301299dc46526761e8ac6bc7073053635c3a257f7abfa3a0abf3d7270b0a10ea7c6c7951f1a16da77ed7f72f4a6202494c4f91251) (ReplayFast.packedGroup 6 0x535a4f3c349030927662fa8d96938f4fe414b90f5085926de00287930faa540ca3790830e0a0c7ca7f8960935b499c1bf90d92d31266e3b9974b0bca4a724c7c5f71b29262e333872b0de926063c9872b2c2617f24bbc3d3321525d615795a530a125ce00283d503365ac42748bd48dcf183c3bb87710bd61b9c1dd496787aa4c823f3caed04862ca2323c59d0ef917fe2fb8d7e8b3b00148ee4475800a15d430787d528e63cfc22c87a90bc6191c9138771027a158c15a86a088b300143078b8b0775107e395859c8777183c9ab43af88f21bb21c6c66d1e450e2e832982e870f0a64c2c41858dee1d3209ac72b283d04be30797aa823f04b499140bd8df61eca05dc61f0b6902e63c9924b0f8e0f8c38283af0ed61b6a058c6670e561bbc3d6941e80db5dfc0de406b807e4b24281880d116601ac24b839c80d7001403592c91026237440488af101a22cc42b8801019e140c2888535007e11447c384cd211e12b42a4854b0c661cf43a18fc9212240c407581d706260314058852d201642140368bb108663d1c7f384590bfe0b4c35e8ee1204101ae964881311ba203442b88011012033c2818511007e0244044806103a201a447e806b201602c6288908f095a152c3a1903105026044764406b826a0bec818853508a217e4c088ec9050e01ac847806d843e4982035cfe71fca3bfc7aa8fe91fda01a62cf92e680cf0014097811e80531f7caad4027a79653c200ec1010299001eb9f814c800b001405d83a521be0016003899b0009001e00280bb01720d141a9802900da01a4033845108ca001c1cd841d050a107c26987030a6a52a400e898f294a283c5478475027e3d2200ed905217a02e405d8353003a271c565401d817202ec1a9832313b2257a003c00508ca02e405d834500d6019c00e8027030a02e405d8345003a02c405083db06a602f4036806b00d2019c099838725da06f4bc391970826001c9d5838b1e660eec52c80b900d601a44bb8c84871700a44c789751416259a002c0bb000a08443f183db017202f496d864e800b545c05d83db017200a400e800707160e6c20e841f000a58bca5889f30b9a1e141ae9155022a4d240de438b800e545c05c80bb06a600a4191838b131625cca4786cf0b921d2c49789470f361e144b3438b800a02e405e80bb06a6159c0038a630716104c4c094568717001ca8b85cd00d601a403389f30f0a0e347b58ff71d523cbc1c5815902664554a58438daa2e01a403589f30f0a02e405d835314c602f42b38007064601b4033838d1ede3d5c73a8f73060e035429d91e50fce427a1c6c00700d627cc05c80bb06a6298c05e8567071a3ffc4c0c541149925f636492f286130c24c6c4975805202e405d835313160e6c03580670d920a4c12f8980873b10c422b416b8b8e05aa014c029073a2914a8b439d817202ec1a283a300d6019c149801d004e09a405d83a3135900a605d9341005202e405d806b00ce00740138345074606161348292805302e41ce80bb00da01ac034806706a60e8c4be8185082600a45229453000a5a244f98a5d0d8632121cec0bb00d6019c1ce897492ef097c05d8353136e25dc4ecc9f9136f1afc3648aca92ef02ec1a9825f15810e264db8292817302e405d806b00ce0e8c14a40b992ee279c1c480bb0fc601b403384d100d60a4401384651eca0b9c05d80b9042253a43079461285925de4f389d9017601ac033829104760014a8b94b113e654cc4bb937b26ee4aec75083db21a928063f0932a93df04544f5c56b0b112766a4689d893cf02ec035806707360a524ecd655017627563f1912692ef27542e785c312ed27564b985c714a126de11d9532874f1f8c1ed91a8870b0e9c1c243bd82660ef24dac1332fa64c4a0fcc037274907ce99a8254814707e405181f2935b02ec0348067041227aa470c13f06ba23824d3c6f90f6526163ef93e6910f143c23b439f8d860e7a31ec5d909d50ef698983a78ef6162a1d0c701218906be12b931282f307b431e40bb81761e4c9b68179110e0ea4036806b0d6e1ddc8a240bb877a02ec0bc898526da2b3c1d085c7035d0e861d38a750faa0e840f4864b0c1e269a1d0d36d074e1f540028a5d00ce01b42698acf09a211441d08acb02f226144da864126ee2a2485b8783129e22b44ae89ad07c226dc55d86c9218a5d7c37d8ac6936f1c0486b49b5a6da01b4033800514ba13445658fd113de119455d43a780ce01b40028a5d074e134a1dec0bb000a518c52e89d913aa001a0d7d4a9151102ee9b683bd035e05e400283a1017602c4034806714ca263c56289b7136a07b400389d906b23a2c73749b780ce01b4443800514ca134c29a84d108a2194c349817900d626dc1488257075126de191834915aa27bc73b874a936b2b143298067000a299405d80b100d626d414889b706b126d656289b500ce01b40028a6509a211441d0823b0cfe2424456895d15aa26de4ec8a0092c71bec3ea90c4871352a41c444f789ee4cb21dec06d00ce4fdc0d7936d2a2d06be0bc8887000a1e041de81af136e1b0c3ce894f115a258cb178a5b13ce0a1412d8a132635279e361806b00ce445c14889e72a29284e1d0806900ce0cac737895c93131bec91949638f020e841de81af136e1b0c3ce894b0fea02f4058806d00ce134c29a90af12c629142b287450e0a)))) (q (q (ReplayFast.packedGroup 6 0x7ee205972903f64182203d2f32e450b566d88daf1a82362c6508c3105aa0f944a2894f113222b42034d9b8f42251448094171b4a17cc6cd52e9a5d230e2958d13b028d41863d78bc289e7014c236440b9faa2f0c95887ca828f4b6c18783a926b24cc43bb877b0aea15cc2bc85770716053c7ba8c8b303e051c09881df959e09ccaf74147861e0e2cc0f869320c24d6479a80f503be1cacaf684f32096415483181470b3e102c35641df8f9e1f1cbab87af03be5892205c40b1b254d663ca87930716607a998c5890262048496d83a9266210ec018935784664d0614992e7051d4cc68d98586a6370a4c147804d25cf039c043504d80b211b2507d75b20991ab65078d02861f1f549da92db2636048409892e7061e36d43c991390f921ab435b95ef087a15dc2c346ad84e62b3c35653218d6e57bc4b0d79708910c3e9da92db0faa284c98d92e712c2183c30d8121034205340988619075240fc7bc8fa700c2322c07d9321016a63b4043934f1d6a413c99890690a3a4d04855830f203640b4069917ca68332148028a3719454cc618998bca64318b450380c51f82100c816981901c23ad49bf8f10a63740cc3ea8a1325b64b9c1d48961276a397c98d87c9264263b4399831d063236d4642901b18f6329414d8b7ea6431f5497392db142625841d493b51cbe186c30c862d140e031406393211b6a16243bb85790aee6274af7809b04e600c2996c28f30320a4a990cf371ef240fc7e08c8b02ae551c2018b0d15da2bf402089c6a637186c30786190faa3d7c2c487730f920c7418c9320a5cf4c6c4b0861b0faa284c47283ff016a4b9a990c3e10b121ddc3bd85772f0606ec173809f04723e0a98dc7d514264c4696d83a8a5ef16245039783036d4ba61218bba92c31f5450992db276a4ba492587cb0f9a36d49cc8773075240fc833904f25ee3de40a8899f26a202fc06081ff0b1606d44b0986d1c294bde645859f19ee0f9464d52e98faa284c97692db25d12e2e5c587c6a5eb2584503920901894ba61d492e8a5db02fc52252e987fe02d418d92e786225c220efc1df2bed4b6e09991c70b114aae099826304a25a9490c4a13aef244ec094820b0b1a193c325805302225342203c93f080e284c202529da53a0f94650529da70232825eac6230f990d5e1ab87d717a937ee1fa87d72be637ec77ed45b1df937ee1fa87d72efa57cc6fd81fd12d62b443e44dfb87ea1f5cbbe95f303fa2b4494496950f9a1dc42928dfb29814a2e6d085f31b2d2f565ea8ad12b654a261fa87d72c165a5c3e45283aad251642f5503786a240da901c7d729d233ac3278619240548b610c864e99d753a46758a84a4571f5c1089461067e53a43278ceb8c3633aa7bed25b0c363df2914c4d72d8535ee2fa8c2c951f2a3c6bd4005800a643a913c0052fcd4866002944093a300144e85211800a531a907c00531fd480600298e88b0700142c14b8b800a2e2a8f2c00531dd477600297f68877001421d51c7800a618a8e2c005315d46a60029802a31f0014b5c5145800a5b4a3a3c0050e8d44e600298caa2670014bc24c73800a31ca88fc00527b1444e0029112a1db0014b8a50e9800a4e0a012c005004942f6002920e870700141c150b9800a61c2859c0052735041e002810692c300144b0500d800a4032849c0053135424600291c6a10b00149414efd800a3bf283fc005231d41de002935894e300145385065800a471281ec005273d40e600296d0913f001444f4e83800a3a0a81bc00524214086002947c8e4700143914e59800a3962805c005284d3fb600295a89eff00147bf4fe5800a51527f1c0052f693f6e00297a494bf001452f4ad1800a2b427e4c0052cb12abe0028aae9f8f00148764fb3800a54127d2c0052e1d3e6e00294ba87e700141f94f83800a5caa7bec0052ad53dee00297389eef0014b974f6b800a5cb27afc0052d4d3d6600292009eab0014b6a4f49800a5b8a799c0052c513cbe00295d09e1f0014abd4eff800a54a2770c005206d22f600288bc9d9300149ce4ea9800a4d7a750c00526c93a2e0029330867b001419e4e77800a4ba2503c005140d39d600292f4927b001449e4e73800a4a22737c00525153986002922899d7001490c4bd5800a447a133c00504cd031600280c495ab001485c4031800a00c2567c00521652b0638d82af15812b2e38d87d3261a0abc3bc87712532440c23c87c6958f1bfc7444ab1956234e2562cdb729e632a2560c38d0f8d2aee37b8e8886870f5476298850685180600287d30c1e25ac30090e8956317d469e4a978cda5a2a547c5f51b292a262ce930c950b00143ea971094fb0d8c3c9946f0892499a53acab11211299689c956094c70b546c44a61862e535a52ec3db14b71f4c99a4755800a0f6c307916324661d542ae85552f4a473a52cc71b0fa648bc3e387730ee217b49a686a094ab0f7c99a46e78e36183c1dd86e7245e1dcc350934d1e7d294614d93c4949b3e0c83d907f20ee3f1cba04a45800a0304943896094575e843a247a98c1e1164c5c87730f51166644c8599036d284e0c4832b03d261b45dc42bf857e520c18b87c8938f0f94937439b87360f5c1a28257138d283e67e86c91a01282e18b823713364bda1c6d299071a1a824fcc3610f0a247a4f9c0050dee1c6c3e98759030a60f4376928b0ee2) (q (ReplayFast.packedGroup 6 0x5e627e8c62701893eb61a2946085cb0fd417282df28c20694bcc4f97a64616242bc806c9dff04444cd4a4d8bc2462a522c7d708264712035c14721c601aa078c0f11fb5266e83b87ca8f535d5c0d0861b210505763ca8627311d01b603681ba80d7051c1ed87d70f6601ac38191fd024204cc098815d0ae61ea46cd879507b61f5c8f1859d037254b410681fd13361f2c3e486270e6603124cdcfdb2f2e189c39891448f5315cc3ca8131026604841ed87d70f6606a40d680a12692167484380b5016e5df4216952d280a48dcbcb93790f8a16d20aec1470f5201ac1ed87d70f661c0c8fe81290abe0e2c0ae87730ef615d42bb899b0b0a29144d68db5091e42648479081212e3c6c27a8431019e45ba522c129071604c4090814707b61f5c3d987030abe06a40d680a1016602dc0a684490c5604d45268db521323e5c84790971f5a485484d415d8f52051c03591fd02520e2c09881330abe10042c38f991dfe3d944cf939d0f2636d484c8f97212e3fbc52281a9035a51147d68fd11db607040ae8037154d47f61ed81f89b3729a4370924483f34c8c2c4858d0af215dc23693a500a601b2035c7a90abe051c1ed87d70f6610046cd8129026201ac3b987950f26267c1c585871b6a42647cb8f991dfe425c0fc8a459e3613e45908d77027e32620fcc1ad288a0ba47e88edb03f23fba035c06b0aea2912035cd9b0262048409482c10f52157c0a387d7148a1ddc2b985770b0a0e2c8fe8acf00d6508cbab81110f9501ae3eb820d00d61f2cb1987c880d71f5c2088fdb00d614bc3e2981f04e61aea035c7c72bda1cd46da908121323c6c035909aa3fb15cc0988129028e0f6c3eb87b3080206b4a2282e905ca0b7c567977d289e237c1398db51db63fbc7cb81f91fa12916522939ca3c75d5caf381a0a2835d5cbbe4d9ba066366a83bc5e32ead366e991858d028e0f6c6cd81bb037a4834bbf4d9b948a027c8fd4a4582663b9c8198133028e0f6c52281bb037a0754bbf935b2556502a522c14702660f6c3eb87b305d24bf23d4c14707b61f5c3d98d9b148a1dcc7af812102621ea4108904d22c6186c3e181a1239e508c070940ea09b4a1c8d28fa98342508a7afc3db2f0e162c96280b5016602dc97b4a4587b61f5c3d987030422291409081311f523d7c30d81a12c62508a7d4c60f07761b842f14f5f8422458c84191a52eae508a522c3db0fae1eccbd18daf0f8e291439892f49b5f186430d92f69b37051c10883db0fae480c3d494e9085206be30c861b07ee3d7a0a3c1af028e23eeb5a88fa835f49340d7430f818a281c9048a84835f051c1ea81af061e361c6d3830f028e0f540d78d8709e6366c9af86c926c9366e0a39137035d361e09487d5041606f43278e150b190c3e0d781471b0e0f541878da69b0f051c1ea81af061e04a489e8c45227616343b9877b0af215dc2288f9908da41dc029987725162ac436495c527161e0c6c385f51aed31160cd96b1320225dc968430f82521f5410592330c96193cc02861930b906be0a38c45028e06bc1878d9b07161e546d74d9b89e64d7c36493650f422514480836302664c4c11d96ef0d0129f661c8aed0b8e30aa203cdb11652171c6c5430f98660c3c4ec8ab10d92101a187cc332e264ed461989d907aa48cc381836314fa4c4c11d830f156336142fa8d9e861f472c6bf85f51b3106be0a381af061e30cc55841af828e06bc622cda7186636742fa8d82835f31140d7836f07524d640a38daf2d6a366a6d7c38b0ae64bfc2c3813123fa62aa6cdcc450abe06bc1b783a9028e13cc1ea95b70d924ebc3d0823b048a25144428a1d0f0a44d408a8a0f1b3661dc74d944506463ad47bc905d23c618e47d44d9b8f42251444295c51b3619546d1c451229e261a622c1af028e0f5491986fb276a051c61989d9188a2c942fa8d85164235ee2e38d76964b367c59285c71b0d3116b908655188a17d46c28c992e3e35da622c6551b3e61a464e86c90f425d7c4c3953d128927664ec8d7c986715d4b4341af828e368c61981af266130ce1ea93b524661bec0d78c3915da549c6158c29188a1e0c85b8655271625144a589150fea635c61989b70c1e35ea6d1cc31035f0d8c0d74d398bee34e247dca8f0bee17cc6bc4147a6da051a470cc9f0bee3262445d8f919f51ab63c588e0861f34e42fb8d3e85ab0f940f69141270105e60998589136a16342bb904c828f0c3c0a392db1b461ab49cd8db11b4205e4094913d1b1616fc16a4179986236846a08daf1b6217e4a908b2902f204542c4857305a905e60f69105268e222c3a188fb02f1368e96d8147061e4dec9bf913b0aea0444bcd830f227a04a42bb8da30b1a4e3c1f093a5ad0211b26d1c30f0aee15e42ba81291b460f84b94809f2fa94e7e63d8b912ade303a9bfd37b25b6051c187939f0aea5e6c2b9838b022215d46d183e12e3604549bf539f861e4b6c1d49359273b162409891fb0b0d4e6e9cd99030bee36129cdc6c91b4f360c2fb8da680bb06241f1805ca71f4e0c97998fd0b7e2eca9c1d64b185d4dfe9bb93e119f217cc67d537b861e13ca6d1c7a1128a4ddc33e98608bff17fc6d15377ac7a30ba9b2d33125e6629a9afcd850bee36a2998cc2f256317dc61450619b4617cc6cc44f3ad6e36820a3c14702524ac43b985750af207ec2bb84f30b19) (ReplayFast.packedGroup 6 0x19d441b4c198a660c4c06248eb88ce23aa607c6b317fb1ddc89c858897772eec70385c716c12eee2e685bf16992ee6b1f8c66974317dc6e34b91a58611b495d4b8b88be463a5bfc7d517152dc63ea8a850c96186c56a44e38c1a17ac8b184e309ce550a598c53320712cb6042812929652cae2fb8de496531cdc39a80c4964b04840184b0d8bee442a562c5f7167129f62fb8d4e94a317cc7114a419b421b3c71b4a2f87a65f1a4fcd3dd0fe1240e1d183ae87af0e8c1eb48fb8f2e4b4a470c3a31d15231e0ab95469117566c97f47e78e324c7a3a8c7df0c9516661b0813f225e4edc44881150b311d3627486ec8e5f0624835472d84e63e0a33fc7e304225df21ebc7e327d10ebe108911329d10e36396872f01890d5e39691d50a524b920f9d3b1057904ae3e9871b0dee0e34a6b406b87ca294202ed36d00d61f4c02e812b0fce0d5c0f943858e361bdcc4194d7245e1dd43b883af079104ae1c287e7177604ac6818db100ba01ac3e983db21864cd46c28db914aa30e49748ca905360f5c93a83e3112a36dc1b083b503121e2433f8d9f0aea64042f8949b0b0d19fe14d865527a2136c48b96c929b90f5e32a889b113a240c43a89190cfe246c27e86de82570e14681806b00ba32a41b093b51b261e2c4e18db10eaa0f6c0958d9f310a30e4974856d1b72473432a924e870b01741c2806b15ae0d5e1fa83cf24660f5c1ab91ce87af0fd41e787d30c3625ec3e6875108510e16035805d118e0f5c1c2874d1386238444587d307b64cd447d93310bee2ec43738d8091f70d846ca8c2f0aea46b453e474d87ae1d32463c3d72e751f9e03589c300b913ce2ba9430880f250c3cd43d780d601744e193b5070a1f4c3aa8a1307b604ac861988507ae101c2798bb5164a5c72279c4f30bea2c846bb8c990b8e55ba279c5f51761101e6158b71185230b44638bfd0ada4f4432a89f9122d0f5e67b8b9119f2303c67f8c7b0ada090ca45438589e64ed46c5878319fa0e14618835f00ba01ac3e98755318a284c1ed8d7d1b2e2ee45948407261e62142b68dad0536136ca6e865b1b561e4c92d97a30bf236bc65081150d590e1602e806b14aa01ac095c7d3145e0f5c3aa821102663d7c0db87730af21ea202ec8fb070a36c402e8b3100d61f4c5868c3915824ed40958a411b26367c3f381150ada1e4c5624b0d91f60e1402e9137166129062c487730fcd23ee47d838526bd23ee03587d300ba0e145098b308fcf1f4c5058a40870b0e143f388fa95af1f4c560d58903e51f9e1c2806b0fce1f4cadf89d88fcf2b0403587d3070a56fc02e8ad7161a1f9c8e58f7d16552c367be8b2b1cf6472c1dec45104760ef2560c06b0fa60e14adf805d13b22ca2520d5db2121282e30d97de93b30f546c343859416276496d806b1482222c9988a1d025244f4991838494fb2edcafc8da494c7090c9ea989e870b418492d8385112929064ec806b0fa6284a50ec653316d282e4ec806b0fa6284c27949d9a5b601740358b0d13b2292c56b49d995da2ca403587e7239a472c4418b2b236a225474483e30dee49d414d8b2c8e9b295403546e38fa62b02300c71b0eb117763ca861f0f9501762ee806b0fa62954c62860100ba07ce1ea81f280bb01749af46b985365afa02ec7d3318a1ae402e86e32fe64ddcab78e8d0e9a173432a8da48dc71f4cbf98a1c80bb1e545d08b71176e2e440f685f300ba2ed235cc1550fa663141c586e30d7227644538945216e50745318d8d112a0f8c8a38d3a93b322149f293308d73303c67d8cf7048617cc3c186b92b1633e2371cb71176e2ecc5c885f30d36562c5da46018bba13ca02ec61f210e01743e545dda5b64ed40aa806b0c0217746198343164a17d46bd8d848bbb2764300806b1d8a4ed42ee8bbb18721b8c6c9956106ba461a2eec9d90c0201ac76293b502aa17742e38a7d1e522ecc6c786e78caa3a322eec9d90f0a18040358ec502aa4ed485a939f128a250c44c888f224a17743738ba12ade3062373d8c3215a2ecc14d8d8e8bbb0d849da806b0e361bdc3738a0b0ee21bbc14c90ad076a34ec64585dd1a792766300806b1d8a05549da91fd17fa2dfc63d914504864f52300d3b500d635046d88d8b216e27644a18601111e4a7467e474d8f2a1f4c38d86f731064cd43a687c71cde290252ac7d302660f7c52a8a2f04aa07e2794d09b1d8a1f4c38d86f7310a282c3b987710b0e1a843768f99048e3ca28fec3431952171c64d4a0b8fa61c6c37b86e729ae1f1c1c6ca0b0719462e3c9945c88eb521c3e4412ba64604ac23a514599522bf485b8c9aa2232b3c2c4509b8faa15d49918f3f0c1e547a847c793201a1df22eec56d0bba168a809c29b25dd0e160f3961107fd098e1ee858b070a15e42bb826304a200c278dc339068e03126a3d2870c991b8e6818d4707ca32a2184c7930e561f3a0a3c1d702a101a68278f1120ce41747bc8069208901ae0a390e3028e01ac84d911128c258ac1fa83db0fae1eccb5a870324064514094813105164d24a11819323161dcc3ba87950f26161cc69838b1b6a42acb868f1b211e1b8c76d9013061242728c5d2d3251145162c681bd00a64d22888d6b520ed426eb5a8fad20ef0fd43eb8211041a07f483b81a32a8a4444bcc877513a21f2283bd2ff0b121dcc9444fef841a07f487289d10336))) (q (ReplayFast.packedGroup 6 0xe9c1f188fb1c1a1664a308d3080ff02e40fc86cf0d9a13cc03f85c30b9e1a9c8128e4d31b901fe279807f017207e4367825d204a0d8c520942b186642d44a1888f224a2de41c885f51bfa04fc96d8799075231741ae9533072e08ec135931b2cd90e463c98dc71ba604fc2b685a30b4a17e4237908328a60f8c135839096f351b459f4a41996e17d46198cce86c7197c520913b2f26533cb2e87731f06089caf7425d89e601fc36781f901721b3467083d503be1cb47068b7906c604cc8e393130b1644540cb825d1e5d2de66708b67027e42d44a1888f28561e6463783a906ba54cc897839704760f8c135946f0faa492cc7695e926591cb697f9149022a3d0463741dfa27a19a4105913b025206f42bb92bd03bd13ce05c81f90d9e1b3427985c30b9e1a9c72693b531b91a9e706913d16cd13ce03f86cf03f21b343968c270172197ca15879f128a22142798b9d022a4bfcbb68b792a6608ec3c9946f2cda533caf7848b08d61ec413a82730d62077c5038031289a1a9a5bccc6517e22de2279d42b0f3e251444c8ce9171a302c65b8c870bea43bc2798cce9c9b290489d97930af248b2613c65f04be480ca67846b08c61ec47b58f7b00ce09cc11c90c1271e0aea5cecf41173a31945f8cc2726fe305a0efc77303bd1cb67268ce117e234c49bf8d7280ff02e40fc86cf0d9a1cb42e784bd094a41341e7910d204a01fcc6e510d91c22d9a826c72d01721f8c0fc86cf14263df4c6e407f8fc6474ca838217250e14942b180e9074601fc87385ad1d551cb605c83650e59409632f87970ae64b0c95d846323b929060948ed90b191cb605c81f907b620e40f981f901721b3c1ed883914821cb27bec2110fc64bfc96197c1224e3606090904c9483197c3f18a1328561e4ca3793b5264209ac13f83e31482305c57d952518a529069de965684ff08443f18a9904fe5df2396c6cf03f202e41ed8211285633a45c68c0b190e455c3cf8115128a06dc44c929c86cb0844a37886328c2064c81b40b99482613c0fc86cf0172170c2e785c91c0e44f45b040b983f202e4367939d04aa0d9226dcf7724050d9636781f9017233f46c085f71bde2f249bf8d54817309540fc86cf181e02e42e785c916c102e652080b903e7480c97d910d08c60d9403340b9948207e436787930fae3df4a7a80b9047659b4235846303e61cb497b41f39c8234a45f4829b1bba1e4c2b9815d03e657fc5348e1f09b640927bec6cf03f233f4b1f87852b5e562c97a4d818bee344267ec5f7196d303e1d183db227a04a410481bd314206da520c1f90d9e1b345958a408c2f185c61a49dfae7a3abc254904883f32b1c0fc455d8fbe15720fcc72303f2277c6074c99996217d46644c0f83f2095452ac7930e42632460749df8f261c8444a925b2df6186c6c0831b1efa0ffa0fcc1f913be29540fcc1f90b86173c64c91ad075e23ec67e4c998b92173c3668c99227a2d6a0fcc6cd03f24ebc62087550bea315a9d7d3af03f232a61a987850f3e250c447867f07c6595c13595332b5e08ec08a8291243a5e1a0fcc6cd03f22b4c65441f984aa4ebc3c283db2b5e04540fc5113a226348a9d7c6cd275e32c42fa875519914ebe36693a599a617dc658539f8f5206543078bc29db31ec41058ed929554e7612a8e411ad633645f4937f1a5102e63eb879304aa33645f48e411a52557c14d8889110621d448c91b52eee49d405c832307c65ebc3e4977d2be61cd40ed80c4a737449c70a9786889b066c226538f8186448a9bfc29b22514dee0fe8a90a6ef084412a5365a01a1aca9adcc210bee306a904c46524114d660809812a68f02fcb0853318faa0e8269ac4631f0516862b685a09a0334d43638d00a63f1bf4bc797932b2e3e0a4abc9570ef93cf679e8b2e8abb157406252fd8e6213aa97bc65f28a610f4af752f58bee17cc6bc86cf1ba54ba62fa8bd6a5cb187ca0a455da17a157499552ab8bee319a63acc750d8654d263acc370d8e31d2901c25f24054a760c490eea5171194944c587241215dc2bc9244a4f309841278feca49f1f8c861524d8bee37aa922c261049e00c2916d4cf2b2e09840185215959e361a904d78d0d19480e346986f0cc6199403351fd816a030c2b251e58b9e170c5a451d588ca5e4c34487770cca47927dec6910d1611ac44f4f359d623cd40b18fbc94030d4c50051cf9a9e17d46af51ad8fbe04a41058a130b1a193c1ea95bf1db135066b786c71a812aae35f8e3b18c62f946928dd904862aaa8c3c6cd2979298e35f87d3318a17dc6e18bc51a1a298c62151478bee37828a2c5cd0b7e2d2289bc5250eb12e2e9918b8b266d444e2fb8d0aa123007c050506187b649e22ddc5730b753f5e104842c9f6707f41ed81951ebf621c05094228c4315ec3104f29805e0ada746c7e130ca1d6a745c2370de13696ade8da49b732b3c3be4db780a606f26d8c5750ef9135623384d5009216326d7c5530ab603126d6c7b11fad36ae1f082f29b4339bc3ac4d978b8e173c67b46698cd61ddc3348d87a31e16226c0c6b50d6614bcbd94d7d9f6604940be4d03a9b6162267fc7df28e533f659186cd168d32a661786cd18c1328653e8d649933172436695a299172b4c6304c7b83ce031261cc5f51c5530c656a8a8498532b5491680c493df171c85b8945128622148ab89ef239a) (q (ReplayFast.packedGroup 6 0x37f23b6c06700fe4b6c547942b0fc60f6c10894e9224e1db42e38e1317e238346298bfd0dce2f4c1a2842903ce1f1456a831b14c51db63cf8943111e44943b68dc718a617d47a0958b1bf91db6a7485f90fc604fc2d190c30eda1c0c89783451391309e0a7899f0af216225f8ce0d0d7e38425b3d74f16cd2e76155823896f31cdc35944598f261162571ce370d7e38f2555cce10d7e339a547d28b00fd28ee65f85c7160d0f5e1ec834507ad16663ea93b50f262dfc30d8ad50e6e5ebc18d8a630d6a1ddc2cc455b9c6e16fc70645538f061e1465f43dd8ee659c4567412386ba321a033c07f00ce048c1ee813304af098c233845f04ae3daa279c61b2a1507ee73787c68247019c37f834902461f4c3b1412380fe019c2ad85530246019c1a484f30dfe01fc3cc83e103f628ec19e4a638d6a1acc7e5932e94ab01542c647158e2a3e0a51dc24b159e162409091a90e2b117c7f645999f96161a279cac700cd048e0918fdb26f513563c2878119b9103e8e6955f19050cf6ae690ab05d909fe2f0978a83f70f8404f950882471f4c37f833d15a21d6a033c07f0b32095403380b70da6516c52f87b125b60d4c20795c1025213ca033c27f00fe1a9c033855b06aa020c92e87950ae64aec97f84d508be04cc92a96411f05019e03f85990d4e09fc0fd812300ce4b6c20745998aae2a1439483410eb9103e03f86a704fe09542078a5516f1103e03f86a704fe09540fc879f128a250c44c888f081e166438a8aab1c022d6cc618d64881f09fc03f82550d4e298c2fb91130c2632c46a78ecd1bc5048e03f87d30bfe430c1a983db1fb61d3cbbe8f5914761d742ba8589034617c4936933680cf1e643ca85731dfa1cb40338d0302460ea492a834106360a3a0fdd5c1235a44f4094913b2ee615f404292c504aa1dcc2bc925d03f6180cbb8862a8247048c39640678ae61cb409183fb00cd048e3ca8ae280cf15cc3ca92bb25fe117c091806731563d2411984c705220a4c85e840f151d2de655590f095c703149578a8f8c5216d252fc5530e4e1d7252ac5bf0b9a4514520c6bf168d28ee7ed8ad12d291d3e3e980b307f207f4c3e977d03c21d3a4dac3db28b63bf4059820d1ea91d3e3a791d88e5b1f4caf38ad131011c5669186bf1a4907e63c081f88d4f1bf4be484652cba1ddcb24889e8d1b2b8c2e68be48bff1f7c2ab821122c60d4cbbe87c50eb9166666a86bf19a515f604283a306a60a5c14a8ea3063a0c6c746427f80fe1e4c13f82552bb6155c542427f84fe29522aed13d06c9147e2c684f3a58a3e5a1c0c13307be28ec1c0846708be3dea226cc810bee31f21b2c797090e15cc1b24449805a102e2be913e874f036c38a439b8a3e3b1a1b2d8ab25fd0c3e68a85c7162909fe390889507f20d4c1fb81f39b5e1d7203fc07f04fe07cc3cc83631b6909fe0f983df257205e212fd69b14bd07e63c18785198107ce03f825f18ea07cc13f87850f320174187839b0d86360c2fa8d9d0aea5dcc1b28f3d0f5a5f040fc8d90873701fc0f9825f0f3201741878c7504fe1e146bf85f51b3215d4bb98f3d06ca1eb4be08d8d03f3171c0fc4365af26565cb2e901900610c3e2ff86c31b4d097e98f805d03e701fc36686c703e631d498f8c6a83e71b1c36786cd00fe07cc7248deb061e097c380825b2f263ef480c8c38861f170c2e78e11227a2daa12fc6cf0d8e01fc5fb86cd1c9237ac7288ce704be35d49bf85f52a663404715823b0aea113212fc6cf0d8e01fc9268e3d07b6238410887e3276a48cc12f886307ea51840c990370c324b7c8b1425f8d9e01fc3638ce716d6384409f83db04221f8c5fb8e510d9a3924680829b0b320f8c33f8a992c760cfc1a8828b2ece11d4a0787712eb61a34738970d09523d820f9c07f03e61bfc1f092330d8e1b341f092b9061d07ce363807f06ca46b40f986fd2f265974bdb93b52eca479437e86c700fe565c018901904be486a0f9c365235a1b1c366807f19ba2d942e78de1073607cc2fa96b51c450e6e36386cd235a2d942e78ca919b90d9698f8364872317d42fb8e1a86cb1b1c366807f061f451c8c3427f99461b0c653425f8dfa51443ef8f412a66045411d9669192e1dc4bf78a070aba186c3268e15081507ce36386cd00fe2fb47238d2d26fe35020efd7931f0502e6c27805c80ff01fcc2780b880ff01fc02e81df04be09fa0efc07f00ba0e443c9946f0faa077c1ea81f30ef6585480b92890b0a0c3a0f9c65f0efa0dac9448d0308c63c3a0efc3910faa51bc3c981f300fe077c02e865f26420d943bd857908924e7c358831d140e4a24542846b0b0a53421b2c07f00ba197c1c8946f0f2607cc990877d04665e5c1b6801f1f0507ce9da839083bf01fc02e81f303bd09fe7bb966c83bf01fc0ef839106ca0f6c91987932f4651bc02e839b04221f8c32f932104fe0fe4944912721360c3c2358d80873740947be439180fe077c02e865f04aa1e4c1c885751b625e5c80c836d0466465caf7953914d10e4697a8a8e86c704ccbb689b50b1215e4133425d8aea1e140fcc8a52b5d077e39180b980ba01fe36686cf03f202e403f81df0b86613c9da8e0c83bf01fcc27807f017207e436786cd19c209746b990b51286223c1f081df16ce1cb470698c31a6230ccc78425d99c20f643f18345221a0e6c63782110cfe) (ReplayFast.packedGroup 6 0x2bda58dc7850f3a25144428901226a04542c692ff2bf630cc232885c95d71e143ce8943111e0d841f2839502be5462445cbe70f0a019c3ce8945110a0f844868701246617342e785c715d630bc4458d8895d71f7498a959b2c7124360338be7121a171c9da878500ce2bac6278c3b2716114499b8b198bea312a575c7850f3a2514442835d226a3d6408a8dc12646386a486c5cd0f0a1e744a28885120224342b992ff0b0e04542289135282e3182486c5cd0b8e1e143ce8945110a2404b1c8e01226a0454619433d867a2bac1ae83e10f0a2f9c033890d1bfa3d6458f490d963a17242df8b1916361f7495d95a1163d1a8e6ac87dd1a7d0cf65f385cd0b9e171c3cc83a907c21e140338f4904b6613c19e879d2f86252c232890d0d46350a7a4c78500ce3d547b0835d18463d2460e4f619eb24ed46ad4f598f3a251432a938b27ba24e27aacd651ab23d26ad092ba9e7b1c14b484f3987c65a424dbc60f136d3cd61f092b88c175f4473d45b38c424b3c30592410b653cbeb1095dc9e1f17dc66c4cfd886233f2769d11d2a5916ee3ca8da30c4229a430f814b0b75384e2358d34867b0ea41a486ff067a384a763d3b504a93a8e3148fd0893b5ec424e8eb49c270d2437f8e129d1b02740624e719b5e1d8a726ce4d207631b2728c15126a2267c05981d72ff90fb61f693809c9b31b4724c151133e075c79a4e47a66e2c0a720cc4126b538d65e88ecd1a2d31166e085f71c012fbe6228bee997f2b3c155944e970732fc9798b829c3717d46fb46a380ba351412d86a29c270bb417a90ab1f01044e0a781510216044a706c47318751a8e32d897f0e0e0e7c14c86a306460bac1358f809bfb1c0491944f38aae13ca505c7d51415366e3d68d9a9bdf0f64b574deb81b6639a146c0c905191826288860898eb036463a4c6f81b231ba4bac3d312e936e618898e49b4f1f4cbdc4da3805a40626cec3bf2ef504e603081388fd703f43f54d83b0fe1bba6c0c50d2fd935fe1ed8f589aeb0334c2f4d73809a612a478c1cd11e1350601a914a9a0315ec8994cfd8946525a674c3233115208e0b388229983035cc0b4ca9838e3b4a304c1c70c1120be06b882e9947034c8c94c758a1e4042637c1c72b9131ae2fb8cbc988b268c6974657a6465712229c4530cae19ea5aac5f516a931063d08945110a240461cc6551b46505a619d6ef282d2f9e96d87990752019c8314ba188a20ce224bd045209e125c82e4b798b9e2de22ddd5390b750ce6ae29417022d09d613a8339051d2d863c98b60890f1e5c2438573227d2e76390925b07ee24f43ae4b798b862c6a5b0d00d1b712d5e4a788ad12961fd419594b91255102e0168489081503fe2e485cf01fd2b8e3eb87b2958b470c3138fda951f0844bc38103284529be1ae912e94c7309c63649c984e62e72126c12930d9076697f92bb1a06048422f8f33235200c4155910303520baa0aed4610fae0fd40ec815d2f5e40e209ec14718d901fe3c987d729fa43b4216873506a23f6a033ca8f00fe093436480670d86337422c93a480cf2a3c12686c9027a019c10fd773022f56e4ad54067827a2a3c12686c30d924b6c033885d022e2b145ad41178f0a1e7c4a1821f0bee37046f18c4114e629bc08b421f8f0a1e7c4a18c61154a2aa471a8e01022f0d74a998f410082045c10f485d97ce43c2033ca8f049a1b2409e86c300ce01fc3cc855d0fd32c34719413d80fe04f439bc129227a0c56ae0820b062904f603f8a8f049a1cdc22c86c30d92019c3cc8b652216171c2fa8e0b1c464bfc305933f027a068c324473780fe1cdc22ccbfd0b321e4c22c97ad15091cde547824d0d861b24033879925b658248858f410bea04549918e22860f04fcb7a426f87b60e8c1049622843f223c09f912f072e087c183826f10ba1fa432e856f0fe11b9e3c992008d6f02cc7d946758f262de22adc3611e7111662cc87371509093603386b70eda093453186b708b2019c03f8ae32ee604a489e858d22762ff4233856b0ee62b3c5dc82730d661c1433a855b13921b9c2df86551bba5e4470f4675aa66261c33a95b91c6d2b8e3cc8b0d15c5298e03f95e508b127be3d687af05d91ade22c913d00fe116410595c102520c56233831526a24d14a6881e52fc1116603384590eda2a3c22c806700fe093435b836525fe2b8cb048b67022a17347a046b78d6e019c22c824d17722eec4e489ef0f0a09343cc83a92a6608ec1ae879f129e22b44a1888f00ce04fc1cb826b14c617dc6aa828f03da5432531cf41022a1e143cf8943111e1164033939d1ad63774c6185f51a52311470f46b780ce11641268bb91776272437386b713df2d842fb8b3e8dcf39042fb8dee8d6f1e143cf8943111e0d7409f839704d63d0408a9125128a221454780670dce453c2c589870b4a1dcc3bb869d0caa11bc35b8e4893932e8470346e780ce1b9c2f985f72646374a373ca8f08b2019c03f8e3715c61b9c3c98be9068a0d74720845108ce117c993823b1f0609cca239670849b01fc09983df238e162c233845f1ed609347c1476d99fa336222cc06700fe50ac96d8a8f08b22c2c5558c0b19c232dc2ae8cc513de321c2fa8ccf0aea4cdc437916708be59e222cd3b500ce2a3c3b68b67167e17d422c8b568edb309c0338a8f0f324b6c3b683a918da2fc46e385f508b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18e3ce87831706590a020c041024e099a020c11f18ca0d74033878522a60454133804101f24bfc0bf40418d46087c096811f01f23194031815500820d74033878522a60454105946b072a38942fa8de2872b019c979965e80c703e40aa811f025a087c63282550083019c8d887850f3a253c456894511322fbc3c280670f3a251444c8943111e0d748a991b10082018c979823f13622e6c1f2970b215a5f343f9839522860be414f892710d2194c3f58836843f047c6b8811f1aa60f7c10f8127825a03e4c63812687bf047c0968baf00ce4bcc63240bb8af61e5405d412d81f2099c096913d02fe03e2096c12d01f229f4133c11f01f204a432b421f8bee35a2096d13d01f1047e07c913d023e0d8c10f411f843e03e4096811e824f082c09383df037a099c0db411f8f0a047a18ac65f0dcd095e9a687cc82f31a1c919412d825a082c1ef8179037a06dc12b8267a43a13c208fc0670f3a2514480811f1219087e1338315043e03e40bf865d2bca4e0a32ec5c90b863132133c267043e03e40bf80670f6e09543c2879d128a221489a8115236201041ae8943111e226489d93230ad65dac72a89392e1642b4be6865d01ee485a3dbc0670f0a1e744a28899236208ec380894f115a0f849488885226a04541ae8943111e44ec2c6932308d630ccbb54315843e03e40bf831501f204a49919618862b087c07c817f043e099c3c280670f3a25144429135022a03e40aa8673062a1edc12a93232ed51ede3c280670f3a25144429135022a46c411d81550ce60c54bb6835d1286223c380901d08d64c8cbb5943b18663e0cafe82ab0f6e47ca42ccd050bee345218ad1b10f0a1e744a28885226a01041ae8943111e22649bf83e52e1644a41ca80fb0442092442c811a843f099c03380f9043e27e43c2879d128a2264094831514fa163402e84510b864e2c4ec8e3493f31e144fc421f95d603e410f89d901f21f545094aeb843e03e453ec129062a0cf251dc4512b81087e03380f91476087a0a0c3e902820e5251dc1290f0a3104baf8e872c3127e6033879d128a2404bb9890d97425702351c38301f1094612890b88b6719544fc867a89b719548b443b5816e5c0a133c26701f20ed40bfc17f077b1ebc1ea8a12876b03e41c1806701f2099c0948315067a2c841da85c300b90ed63c281290f36251448093230b1a1144a0b91ce867b082c1f081bd013e506489d417f841644ec09481bd036e16349a8846b02fe2b3cbc0921c84cf1e1407c806704ce429c19e94ec84cf019c07c87850b660ef403387850f3604a41338d3f1a9a5db44a587f5128a226403385f51aba368c992874b08d606240cd803119e20d841da829905362ea41f087011e6a094c1768d6b064659ea133c12902aa5db469c95ad1b461a8c13384da8d475db4033932508a21d2c0c4819b0f0a1e6c4a28899110a252c9ad85f72abe33bc35190ef17451d2e2ba974520d51a8e3fa88c505823cd46aa854509861d143a5870b19450ef603387850f36251448080f90b660ef469f8d652d6635321dec06714fa1e1485d938b077a39022d9d481067b570422897731202505caf295a681f32f9c07c833d1612171c2e78cc3194a4aec1b287dd08a2339473d8cde867b03e419e878500ce1e744a2888525b6319459e9135022a4c8c5aa433d867a03e43c280670ae64b6c2c48c65022a52fa19ecbe701f21e140338799184e1e744a2888525b60ea4632913502b63de207cc0f9067a2f9c351890d15fe15cc97f87dd0b0e2bf423185c90bea2c142d98b02921b03e45f386a3067a2c042e18afd08ca4cdc58185f515fd1a8e07c833d00ce2c1c486857325b64bfc2c386a315d1243619e80f916021e0c583806715fe4e2c2fa84511c8d0cf65f380f90b8e173c2e6833d121a4ed464d846519564cdc2fa8cba921b32f43ee8c9e867b2f9c96d80f90b8e173c2e6833d276a171c0338a3b180232ac2fa8cbb26464cdc351c11508a2535219eccd3197a327c1b292bb2dfe335207cc0f9067a1e145f3806706c62c6c3ce8945110a1a8c9da8aeb226a0454991890c95d72bc42e18aec921b625c2e18b330bea2d0a351c363262a119408a9337226a350a07cc33d25b6019c3c2879d128a221407c8af7167244d42fa811526462d4a07cc78501f2386a19ec33d17ce019c2e385cf0b9a24343518aeb174a4ed45f3833d0b8e173c48686a300ce2bac3c2879d129e22b44a2888516322ecc6cb92db07aa30ac95c91351b2205944ae4b1997ce171c48680670f0a1e744a28885262a119408a9337226a4b6c58c4ba5974a1f7412a8cfa974b095468a46a3921a2f9c2e685cf0b8e019c35193b50f0a34ec98a81150f3a2514442913525b63072486d2db12192c6658c8c3a964330745d296bd1ab503e63c2879d128a221489a91b11286223c1ae806301f1222e59985c316410cf696d8be7067a222c65f40f980821e744a289150caa4c049c5823f127203e421a925f26c132fe3c280670f3a253c4568943111e251444c888512020f8458d8cbf1e9237f457b4f4980ce386e9c58451266e350e57985f515dd32fe1f0835d2abe44d411d81150b1216349918451282e5fd4380846b252230cc589cb0f0bea2c4a619cacf0ef632fc155826b2a2663ca58dc7850f3a25144808b1b15ea58e42e4857315da161c2328451282e) (ReplayFast.packedGroup 6 0x1c0472a8e41145539566b88ae78aea610c1f087011aba3954573890a9cab19841568a2a9ae3095c88b80411ae20f6c73292db0f0a58641ae82550f3a52fc4a295c52ed6045444288991e3243bc0c496832cda453c72a83909e335be4af14d71a22e095c96d8e65266e018c0c48d710f0a562ca5f4d7184aa31943c2879d128a22646b885f716e6156c6084d7196ee156c6094d43856a3e0a69ac5f7182500161ea8f3300092c6e1ed8ae29457532c69a4257930a095c88b8041249e48ac94594e913aa149410887e307b61b9c2b1867f01c61f146b84257a22e0104108812e834f3cfc12b81a70e0a28aa4c2c98507b6350a176c62129c20f8458d8d011fc60aa41764f0d8c3e598a1ddd46f0e561e4c2fe83bb10893bfe3ca82be9db71c6c4854ed58f021e1466a4ed38a7e593c6174c87a2a652fc1af8c869d87043c0184ec187c649d2505c3a3042e02149e08a0a986730cc3254a0b9416439a735c5730cc21e54aef91dd1cd52cbec6e8d910b8e2cba75fc2010426098a75dc3f5079e1f5c37c86612c560cb42144ea5855e360a74fce9f0b924ac274fcc4d0b8630ba747c1e101893a2e3cb8e829cd71dec3ba86610df263ecc1384eb01865012732d11700cd395e4858aad056e030c4224e4781665a32600ce3500da01446004e41855a360a11cc2390ef92b9e13182ed01c20bca11cc239159d2b6e56d8ae69c7f1cac4854da98166585a371c2af1b521b8a338c22d0ce138d6a87923a84c71ccc39880c484a304cc131846708be09440184d7184221f5c5478d712acd0afe9d882be96331f5c1fb97ae96231e141b093ba861f2c4418746bb8e56199c242852b2d321aea240c48116312b5656a864e962317342df8b1095b738d42e685bf15b538d656f85c7179d2e0e38d86f725321bb43b88a60862f0c5c5c1425784ae242a078c7d701e210a2702d29b00cd2d7e70285c716bd352e6a593949a7301b469c96829b4f1cfcbbb4d978faa1cac732813512f20aa46d3476f8ede630a6aac5f51c5112765ec85f317c5125e8279045093a125a530c7d31b2e29846aa4e25aaaa4972575c4d115d535563e9871b1aaa535a70dc52d0f8d113e227803082771ddc336813a9bfb1bcc3768733272937c6c13843f24f537a697e86f29bc73a8cb794dcfa76a56da2bfc57f1da5099e13b98a304cd36a63b886a09b4f186c1ff4d97a182457c3e44d478f5e397c0a881d71a8d361691995b69ae35d5c0d081e10f9935ae23393249ad31bbc378866d09d5237e46f8e5f0f95095e3d782570bd90c5e197831707fe00bcc6f41078062041c08085b49abb1894ba144e589ca1cc43764d55a51e1f1a6a9c0373089350e88b804099c31efc79186ec970713ac9fd8b828d031e6c4a289010d0242ec9a18de88b07155c960437d89a20df402e444f8b06113a3a6c59d0e9a00c2472c7930e56199c35986670e561e4c85f80b10dde2394b094cdd99c21b0c66e4d3f8b9a38f269cc053180133c63ca92e482571f4c38d87951b4e04aa677c7d30e3604ae09587c699cb0d841f293be800b25ac0cd80050ef9337e843975b0175330e2fb8cb8997f17dc6a44cbd88a26452308c611018932ee99992510dd93296061827697cf09cc1484a7d94fa395a5d2d333174a00bc5f34c9f809a021a620ce5f02a2075c3254c33ae6e439a600cc0100d930768318fc102be3de2600c0a1016606825fcc19b0b0213a42f84bef9c7e17dc6f64be78cda2e6a5d7c31306b12e868398294889f13a422747198dee2e8438c802895db42845764b6f8d7a2dba251d0711d76128c8364ba5891a50f499980c31d152e8680a8667287e1c646f84b9b8dee410c3764b838e621f325aac6bd17f12d1e0b48fc0964319b437a4b1b89ce4b72210c42128452c66242866726f12c262e385cd1b7d2c1e17582f50df660aa492d25112492c0e95d843d172129f653e8f1895ef03ec8b846e78c9e192c07787570a4a158a36bd0970dae40a225acaf7096a12f425884b71d7d0df6ba3837d1cd61b9a580c6f70ec52bf6333959495ef12d457b84b309563b5a57bcec3097241f2578c1812889217e7529035094640c225ac85f096a12b42578eda896b3b5425a909895db36ec6c285411b512bae75e805c94fb12e42518f14921b43ac9cc8aac8b7b2434749415982b23dba1c5c5bd071528ee0d682ea8b7b57ec2de49f9a00205847ab49dfb04a28840648f0c936326c434b869920a126c67fd8695200d24e63f09334921b3fec2518ffe90fb1674377485fa10241ec25d8ec0906f3a3c7f484a31fcd1fae06591768f6f3f4c78082c71fe11b5e36b909c8e97034c17d833110fa200442f97ba85a70b4cb0e46e786fa3a7a351c9df0d4516f637385cb0b7a2d3a373cb630b8a3822351ceb520ba128c827465d8a7e5aaa29ec53d1be5195e2af90588af703b42b244f1a0a2401c34c906887bf15e477f43918722373c2f98dd8872b2b742fa8ad88707173c2e18b46867b04a419e40f98f065b3c66340638aea1d2c21f85f08083018c02080f9196a17d4bb98ccc824f08ec167406380c603e4093817fa27a05fa031c0f90706018c02080f9196217d4bb98cc880c7049c9da8062863b0c6c133c31d0f91018e093804101f2019c53e8063128a240451d9416843f08ec341412db0625272093c04101f2047e09493231e5d)) (q (ReplayFast.packedGroup 6 0x17dc5c34137804a19cc07e8b1b0e06303c09b81a700ba48ac32541a78f0a4ed436a87a1128a19f44a1888f12961fd4462890108021154a3c959f034e14fc9f88ab712be130c28e82ff194601c438b88790661069e1ae867315ca2f4c5fb8f77225d04de01287a1128a19f44a587f5171a48ac5be85f5143a2e144db8b8881fb00943d08945122a24043eb8b1b026e0d1437d8c650caa4f4ca0b823b034e311c5ff80fd07ea0b9417582990db625fc3829691188503f63c28451008a08ec58d86fb05821d844a1888f128a1f5c1ed8c1106c25bac2b584350b1604a457784e108520f8c588839301fa214a270c11503d206b40b582eb1dfe30ea0d3c0250f4225144808b1b026e1bec632941708a24f4c11d8655068a245433996b300ba2cb495d8327034e138417282eb053213ec36f44e18f42251448094170caa250c447894b0fea24543eb8bb907a260a469a87050bee2bd46268c631e724e02193c2110cfe0fdc5b84137963600941ed86730e0604dc270874b17fe303c5778b1b0f42250c44787d71822586435b8d9b18764e041f18659064d13865ff8c0f0f42250c447922b15de4ed461d82110fae0f6c608864b27020f8c373867e826f2c6c01286730e060f6c09b84e10e970fd442f44e1804a1e8409b81a71286223c58d8c0f0ce61c0c69a87d72c3217dc35b8d9b15ea31349c083e309c219661a8903704c62f52270caf51636366c62683278fae0f6c21481e92b1605aa09bd22b004a1e844c293b52c86084458d86730e061b543b08943111e252c3fa88c5128a24043eb8401123a192c02e845308aa504ca3c853f27e212fc261959f0ed619644af851d01a600dc191867f07c64efc1c9832705fe04dc3a54327928a233c19390f90e2e17d4284892111961382325c2110fae192c4ea909b0c3615640b9491d8bea24746014985963619cc381922b18164ed46298c0f15f6250c4478c1727424e0435b898507c640dc33f49b59e9201724b9c05d2bd624d24a9c55d143a38ea3aac75502aa2cb412b49078bee30f242fc74f2c3120de2b992bb1a06117c7bd8fc68eab19ccb1c8af50ae6173c2c3805d06ca1144b7b474f833625cc09896812649183eb1c836515f1147ebad814b06d62862271d2371d9606da251c1e125d90ed62ba84e282e7113430781a0804b1f841a98755004a297c2518fdb311a020cb6b87210f8a1f041da92ff0ae605cc2da44a394be2c6c3a783db12721f842148ce72d2a15d42c481a300c6161a012c67307b6292c49c83530eaa37ec7c4805d004a147c41b84a32bf61e5496989b4906f0d4c6fd87e107b6496c3908b9d0eba5cc40718da9284606f409091e28a3f15d42c38f99120e340c7c187c32365128e79787850f36251448096190cfa2f1cb598bc5143a2e4a012c05d16361d3c1ed893914960d4c6fd8f890fc2100444a95f308521cb467395fb23b22fd428f9731269e3e64962920d21ea217c01282bd14fa3c1c25182fd106e00f44a94bf586a61f841ed88952ae257cc214872d03fa339c8ec9731269e499475e475586a6084433f875528c20fdc1fc83df14963e025e3cbf528f22f1a7c0cc871509298653086a09efb194c8154f7b856a3f927bbc3e30c213a7e5f28b87179e3a7c5eb4f358dee3cd2091c35f02452fde7088bf70cfa25143d085c30b8e01745058b6a9ed73e647b24ae98b9a2ba27b0c6f706a648fa7afc45115012c063e98b009eb31c6c8c84f55a612454474d4f498e0a4fc26cbc41f1b2d27f64fe8e7a9e7f3c6c74d4f358e3600a274fc6532f3d39ae37b93e29cab297403343b1a85e0ec2709d3251a352bf61a987211b5a2e74b6f4487977615cc911848702162bf26dbc6f70fcd30ce10b83a30fc602146194da58e564642604d3b503f127263ea8c088cd719ac4e444e58cda13926c1d15926751aa696d86a883b315cc0ec4d818a663fba6bfd2db2b992e765ce88949af74b6c92a439b86160e6a6b9c6fb1b0535c606c91f89a8f10cc6c04ce78e4e35fa4e4c369139133163f1939a9977117c6b94c8781c64694226801f2ead2d7eaab94fc8c231cac4bc44e389c618425a5d85131c213aa445cb5f0b7e17345a542ed8df60bb21f9c44d07e6222a10ac55901020852597c31f08512c2ebcb943693b31f544ec8a1295cf033c8eb4a2b824a36da4c2c60d09ce178a49ad51d1b4901b600f813100d9222ebab860fa1220f7a226c21107b63d7a1efc211151e3ea218bc88b0b9e35ea12bce9f227a594457a4005800a0104a498a2b04ae3cbc51592db000a095c73283172f8a183c2ba8255214a161c3d08063128a062444c83df0899183e89e85ba87bf0f7c2fb8cb521de2e021efccd721de2e1a0acc77307bd001651592db1cca610c0ac80050c1e2b9c797460f88d6118c232844d062e183c3d090a51cd644f466f460f928a221488284c1ab163cba1ddc5f719010016c21846b08c6198470982b5000a609a18bcbff034f17dc6024159b086118c23284510cc21be451592db1cca1e644c2817f249e0ea43ea923307764ed41d0943b197607e46a3879d12961fd40ac81a71be20c5c55687050e661cc43a28a071269069e37c9233249e183c2ba81a682b307e46058ca7161633146738b2f190e11cc0ac84c088d30a644bf446188d211847e34a2b9ae21c0451590fd008128aec218d710cc2) (q (ReplayFast.packedGroup 6 0x10202aceb30bc239f2028c9b5070a012c02c86591ea226d41c2805500a226dc4b383d50096016432c822913160acc24492bb1582162cae08fd50ee61deca8797250dd65a840ea8daf099d122637b87e1091206d49a58193212636bc38e875889131f840fe820d091126de38f89b5070a015400f87af2b0e30024dac6a70cb326d43ef871f07aa4f9c32c49b58452262c4da82b7016a030c2b09794936b0f5495c865984524b6c32c498b84aa5d7238fc229056e4e5cbae871f0dee1d6a1c2c22925b609a20fdc71b0fa61bdc4f98185034e03bc290838513161a843b881fb29ad262e45e862514b10e164f986f7034e14840c280ef0e3643246b4802f061a22f415b83fd07aa0e124a9c24312a52616121929692c32584245497382520ef410581bc92a74b6c606494980ce1e72493c5a90b5e08b2174c051275a469c17490d49243140c86e9248923b0334b8b41f78a1a13d40fb487987820db242fc0db243e456a429c8af1e8d146e41588b90b3e146cbf2838e906f00e403a955101a23ec2173c2e71c691db67338f1d0eda25240b28e6c8edb3c7472d8e5c8eab0aa4179474f931643ac734474b9b525cc2300c1bd0c0206ea38bc0b52525195e1c586568dcf4d3c9cc87c68d6f2eacb568be28caf0ce432b468d8a664882340c02b003e09a232cc2691eca2952325cffb0a36400a307c7832a610aae155933c8c030754c5645b3a3520baa29ed215159e615a298c6f9249d12266d78530816339a4058898b09123c921ddc5570fbe0eea298c6f7210a1d621ddc3bb2615138633681970b3a46a404f987689872d545fd444f8f5a1ec4216443582625a042c543f3ac02390a1f8c1311ad50f5eb018e4487a34c9409881210b3a113a1ddd0e92a7d0ed66818714876331e435e8c76872714fcb06433995da391429e8dba84af095c2e6964c8663015413442e58df65704bb9913b08ce1ddc7208ace80fb027c036405b813e096403e84670262016a0ecc7730eee29820d3c7d30c0105ae4428899034d009696d802500ce0764a0d8673004a1b340ec82110fc6019c1ed805d29d227542928559089a0784614816b1d520c7c1f883f3022206642f486f51a0616720ecc02503b24f2403341d9804a019c52e802500ce1afc36686c90ce6017460781d9090e34fc5b341d9804a1b245dc86c903b255bc3b641d98662184a0d7c7950ae6378a0b5d037085105768598e1a826f1f5c1ed83f52c2a405cb058b310f9103fe29785310f99018e3118735283d00960318025026e1f5c1a2832701fa057458d86fb02d603fc2e68aff167a2c3c3c289e081ff19cc07f839282bb1f5c1a2832701fa2c6c37d816b0bee05720b5d4612c0a41da0aec67301fe1e744a2815d02d503feabf8ed501fe0d9402e415dae0224040ae87850f3a16cc4a1416b8ce6349c4b989531115057648086731902335c50e89e12d663354797957f29ca017209bc673004a018c07e879925e6303c56d87950ae64bfc2c38d033156114421e8e7b08da157434640fd81fa04be1a2812e804b018c3eb8025068a0c9c09796390eaa15cc2e6858704ae5bfc307412f842253a433f812f28c206ba012c06301fa04dc3c2879d128a018c07e80251202303c3aa96390b9a15cc12b8afb0c1e32f42c34137980a303c57440fd842253a44ea812f0c32186c81b867f28c2321c1ef406381fa00943d08943224a223c4a28899110a24043eb8137068a018c0ec832716361bec19c83f528c20b940f483b10f0a0d740ae83b50b662cf46e2967f02d6374408a8966876b30e46ed43b1922a240465b8cb527a608ec17582992d7e25fc382969119650ce63d08945110a0ce43c28393076244144f081152646570a1d8c7a1128a22144808c391a1d0e4e68489e11bb50ce6442890118fa32d48829417022a3a1c797432787b60e8c7eb41d9868a0f6c10883d70cfe51841f181a7161e31f41ae912f276a3412031c137068a03f401287a11286223c4a587f5128a245444c8885120219cc1938b1b0df6018c1fa82e507261a0c89a823b022a0bac4b382992b8a0ce427d92ee82bb0d14a3081fd0fae0fd4af98b1b05ca1becb31815d03b2470c4e897a90d010e4e3eb8f0f0bee335c32a941707a260a479e8cd480c72c6c37d87a1128a240444288991286223c19383450fae0f6c1c9878506ba17dc1da8a1d239a44144f0823b022a571471d8575264a1e4c58c8063160e06240d283b0876b1e144a18945120216cc6934393910a24041dd9105022a17dc79793252e32335a1b0c263145d0c9e1a283db0ce608441eb867f28c20f8c0d393b528360c9c02e94132d661dac58b8a09225e34620d3d10518b624fa09bc0250f42251407e867d07b619cc09b81a717822c6c381836107ea1d3c3d54361910a2e4c882811526463c620d3cb8106ba1e145e487a1128644944478b1b181e4ed43818ad9177a44bc09f83e3072e19fc308832306a20cfc5e2909f076a1a7c5df856d0b4904de01286730f42251407e867d1286252c3fa87d707b62c6c3818137034e0d841fa874f066217dc1c9918b1d3d0e4e1fa83db106e26d48e1436186ba1e143398b1b0e061b543d089450cfa250c4478899110a1f5c1ed836107c60e4cbb48a1d124e49d21b0c5f72bc62e5c89a85751b36287408a858b17ca5a0c09a847913010cc62fb8be8834f) (ReplayFast.packedGroup 6 0x1d1e09490ca8bab12644f188bf11d21752386c047256e4eb486a46d18182158476292868d47149463d469598ce1af463045678bee2bd2213c7d90dfa4ca2210cc2118ce0cac5bb4353876231c2137cc490bee31a211bc799004a0ea2092c08d252900460088345046d004621083a306a6004424a86a30a4a39bc54c856680230e8c1a88353002214947378a990ac90046008812504120e8c1a98e851f76021415c8fc10e7a109c7e14011824a0e8c008826f08423aaa137c01107460d4c04282b9084e0e8c137852f1d2e079c81b426fa092413c39e9050802309bc09283a3086e109c008828188de1a54140828713623f84802895520d11a5675b86951d6900461d1826f084e11bc092815508024b1c45f88c1109e459405186d10c763ac431d8281050e0042368ceaf20be0a041438fff28923f72213c7c51d2d108610483a307b60d141a8833f0a5e108481b426f824a1b441d183451d5a08de90e9060824b1b4410483a302aa100438691ef1006213c13780a3024a414c31d9054824b05541d18209084e1c348f78803109e100413780a303de07043ff880b0ffa22e4092806f0e8e26fc2c782368e8f01bc1d182370b5a412403793750c763c54ba48faa84df0e8c10486d11f72109c13787470a6640da3a3c20907463f0a137c3a30412109c386826f1f6e14bc81b426f82aa47bc3fe88b904120e8c21b98411f8108de940826e824b01bc10483a3068a0d440be8125046e034406480d501423bda11bc209074601bc0be84270da205541a891ef0ffa1ffc45c880b0f1e1e9411b81a9206e39cc3a3852f1f721e249ba8fba8f133bd421b98411df108de3d2878f02aa47bc3ff880b0ffa1b441048345067e237cab387c5121e244411b878892233e7c9ba8eec846f1d1c41e805f03924dbc97583ab060a08dc7da93751de5243e10483a31f71237e10483a300de05f4092834506a202823d2c15523de200c42783a3080207bc8dd81c11e8a05548f78803109e10048dd878f0ffe202c3fe88b904120e8c037817d084e1b441a881a9206e39cc2978f710f4a3bac772843730823ba23d2c033012a13e47b9478f87463a5a3c4cf4f26ea3b8a388c71109bd1d1e7e68efb00664dcc7e7442780de08241d183db068a0d4419f80c10843079c0f081e5084e35f405084208e1b034406a8fba8da308241d183db068a0d44295903703ce078421392ad084115a6942847d208e1a7c7fc43d99b6a3cda1cfc79529f90d3655690d920f10ae615c936d1b76017403386f92f26445c94d8059049e3e0a15cc05d26da36ec002936d25b630dc6dd823b2362329a142d4fb220902e697f806b8ad2326c0358d3b1412362c05c8d8d06ba1e241428cf7069a2ecc15c8d9115061c1438d8d8f0cb60a6c09686db022a245c4f5891e857301ac69d82b921c6364a15cc0b91b1a282415c8d8a869b01ac69d87d71412362c1ec9490850b0a146c8806b1a760f3c1fa87d71412362c05c8d8d069a10943a383231b260e7c4d38d8e869b02e46c682851b2201ac69d8a091b160e946c982b98d8628648d8428580d634ec1fa828515225f2c1a6897b01da2b42142ca091b1601ac69d86fd07ea1f5c1a98a832656565ca28818505722aba035c06b17660a143e98a090742362a096c29b28524412035c12d1b1e0b045048d8b050a1bf405c8d8d0cb6100464d804106ba364c72c870500d65edc67b4285825a363c05c8d8d1b221b445d9832b073e364c3c682848da328246c5825b0da228246c58701065b1f44862412d8e1a364405c8d8d065a364c361812d0f021e744a587f512562ecc5048d8b0e3f096c002470d8e361c7a196ca091b160cb46c8871b1cb10cb65048d8b065a0cac487432d9412362c3c7829924f61f443c686f90cc2445c94d87a52b2e51fc64d870d14e20cb41448b2311be557cb93888512b657523c7ca091b161e3c487c95917651e3e38690a310e64484aaf8c9a8e1b28246c582cd8476445a096ca091b161be405c8d8d14a6293c382890b05321c7c6c8870f0e1a1e3c5d9832b025a364c3e8912b07c6101445387b311320ee493a8cf6825b0cac3c086c30f3a1fcc4af89451296253c43887f5115a0b34b78895d01961414096478f941225646c5471f9412362c48586610fa61e3cb1a8a091b161c7c88b478f9412362c485987300a2445a368c0051b2515a696d8c2a850b0a146bb40b981720172142c5f70ad2362205cca2f1b26613c5d989e11b22326c33980b90e0a1a4c96d93ff185634ec14286d1125624b4442955f04761e3a142d84f176627846c88a2f1b264ffc69d8c9b0d260a143c7c65f0d1628bc6c9878f2cf90a164888807121e45fc19592db185608ecaaf888910ea437c85182d1051209ec1428ecf29463a42517cc9b01724b6c0028c2b047646c4395806693c31c8405cc0b91b221c8c05c8d911de2364c4b38d8a81733bc46c992db185602e45d989e112fa362a50cc23b000927864f08aad21d61e4c83c49e1a5b630ac7788d9300ce27848d88c9a941319cc02e49e19de2364c11d89b7800a0172132c26504a600c20a1c0f5028526d69cb875a8eb31bf43e989b5245e1c6c295929b0eb21d6c4228625201526d6ac184ed2cf214b48ec498b80ca023c28a919e92cf2aec159471da64616242c685791a711bae12a82ba891344e42c542b3804a)))) (q (q (ReplayFast.packedGroup 6 0x3fcc0048e93200229d45048fff091a4acc9dc880705820b2416288dd1fa63fc48ca9303200e1ba426e850d1ff912362d380b7000602d42a78faf1d920024749900114123ffc059815513f2059c795801d020216bc2d685a9239210ec2468ffa8b4f28242828ffe8a9f002474980332002000c53a8a091ffe18ecc1a81690ffe200c405884f08723e842a78ff911ea13e4419454f80123a4c800803314ea60d43ff880b073b28249398ffe801303747808a091ffe00247fc8503200203947d7863b01ce3fcc53a80c724e6204c46e870f0a9d00260048ffb01ce3fcc0018a7514123ffc05b843d098e064424585a7200a1aac3a1875d0571002606e8f01011203947d780e71fe640040018a091ffe031c1ce8ff9009a002427c8ffd087e1794b2993fb307e17647d081c1103626540c78f2b01e603ec3238f570b5e05c4c09481b8a1e019431d8847230620f446e881b109259bc19481f4801328247ff850f01ca3ebc06e8f01200229d40598c7511ae23548cd880b0c7e3cac48e800908ee163c2cb8f5702e2007248ec0dd1e0223d60638094873b03947d780dd1e0229d45048fff0a0600fc63a88d711660e72246cff31fa612348ef864291933e84419d4011ff9187606f8faf01c23fcc06e8e9314123ffc7fd850f00ca29d406380b7016a00e497180750d261ff44038801115e237430e873b0e82401c3e287391fee1b540e298152aee3fc43748ffc8c3b28247ff88b929b2163c06f8faf01c23fcc287806514ea031c30e854d1ffa18b423c8fa10116070466088c9103f3fdc388c7c5200d000e5048fff2006000c352c62f2001137653a8a091ffe031c80294a30e864d9a001d00300063fec47a8f0109ba3ebc072860901063ff2304c0e51d2600cc3048a091ffe144453a925301d63fcc0728e93011201945048fff0a2229d406380b70166140c1cc8ff91fe210fc17c84ed0daa1a9443491ab10da20048f39439256607347ab81552eb23e82352c2c505f2019414f9355043a3f4c5388955123a07340e88fa102123d5a26ec08900ca28247ff851114ea031c0e384dd1ae2467c3528e9301ce3fcc387c743200913763048a091ffe144453a870f1d26039c7f982fd05f23fdc7f8881f11ae23548cd88cb10161c447fe843709f226fc9b884dd0b3e3e842ec8f5707864572388ca091ffe031c05a86e90732190c7e99303058202621ccc503073210fc7fc470f94123ffc2888a75018e1a9446b85050a911a960198a7510021a92304c06514123ffc2888a75018e401c52b8ff301d6039c7d78e930c123ff421b84f90a9248f446b88d51522232c3884609a00e295c7f980e71d2603ac7d7806514ea28247ff80b314fa1c3c41988d711a6200447792b30c120554c5281630b1e256a387ca571fe603ac7d781c701ce3a4c5048fff0a2229d406380b70e1e24847fc8a9111e6181c2ec8844952329d4059919b100263d4b3a92b30b1e3d5c0aa816312b529f674980331f5e02245048fff14ea32a43fe86a494af02240328a091ffe144453a80c701660bfc3a08deb1ae2235c4698faf100223f48cc80e503a23e847498f57256604240aa814a94a7164c80048f581c2037414a448d9d26354c7e94003a006000c2468ffd088a23d478080e114a523d68018003091a3ff422288f51d26039c529cff305fe0be4529900691eb28247ff851114ae3fcc07588f494af29d440f88d712ab2004a5148f5891a3ff40548a091ffe144447a87fd11de43642ec860691eb3ebc0198a750d4912365048fff0a2229d447a88d711aa2004405848d1fe6038407580e71e023ebc74980330d4b60d4800448d94ea28247ff82fd05fe0be47fb90071fe2295c78084f90c863f4c11492731ff20164a518e9301ca12344aa8fae891b02dc21e84c70062123487b86a52e4d295e53a80dd01be3a4c7d7957931220554c5291e91e5523d653a8a091ffe031c2a484f91e02038447a8ff2800728247ff90030a2229d40068f0101ba038406f8ff311ea3a4c7d78a091ffe29d406389e100be235c46988011952000c03a481f94ea282447a8ffe801b28247ff90030a2229d40638089001a3d5c03081d111fa207c46988f90a9213e47fe90d90bb2181403bc595200100365048fff2006144453a80c7016e02d40068faf01ca60847498ff3006601dc4038a5591ba23d6c07900481073a4c0198a091ffe144453a954e801b02245048fff2006144453a80b511ea163c52a88af1952017c000800d1d26039c7f980831ffa13e457384df05820b2416286d51fa64c0c7f8408380be3a4c04190ea94ab29d45048fff018e1ff446985490a0613e47fc8ffd21d640042638e93006660ca47ad003038e02245048fff0a2229d40638a5711fa23d446985d90a9213e452a4a5783d229d4504805f1d26020c3248a5694eb28247ff900114c312dc8024a5f80c23d5a52ad0d91ff9294e1cc8ff0949f4004517c4bd2009282607480ef052927860b4900092f750d47fe495b803a3caa4aac63f1e5524967d78e93314a058c9208f2a923f090c53a934292232864a994637aeee4f5c4394635833625da136c6370c7218d41364637a20e18dc902490f84763992460c7ad07c20274aae98048f4b23043d248df8ada5b1a460d09b17dd1e9671685f51bd91e3e0689178896b249425a45d58b2617523c4d0cb0302) (q (ReplayFast.packedGroup 6 0x3605980b5016e39dc780808901ca3a4c01980eb1fe628247ff80072006144453a80c71fa6528c4ef82c90ffe0bfc17c880b200e3fc4494809707323ff2004c5d914123ffc00390030d4a00e47d780e500123c04003900300ee02a400680831ff618247fe407794123ffc53a8007200614440048f0100723ebc0728e9301d63fcc03d80030c0a163c03b8f572ea63fdc17e848c80f72554479403994123ffc00390030a22000c06380b30c66071c03d8ff700723d5c03b860511f221440f8815f200101de0038077200501ee003900314123ffc03d8c6f08063fcc0738e9312ca400203dc0072006071c5048fff0c66144442488ef0c0d00265048fff000e400c2888003018e02cc06e80e101be3a4c7f98faf00be18cc00480391fee108c20182fd18de2124c268649147100e608581c72ea6163c0a5860502aa23e442881f0801328247ff80072006037c7d7863301ba031c7ab98a5312a21344008168800f01ec7fc8003001202b47d785a914ea28247ff80c7000e039c06e8ff31e02140c939880f1026213c46e8a23200e1f147fb840303ea18ec8004007800e3e8403d8ff9000600240568faf0b5229d45048fff018e3a4c10a883700724a943fe8803154e3c0441e884f01c207c47f9862d080636a47fb85d92ea6063c07d8f56800f01ec7fc8003001202b47d785a90ef21dd43bd8a7514123ffc06380b5000e3a4c10a805f106e4a944008f0101c2187404e8ff3320e50d47f88ffd0a1a5c5a003c07b1ff2000c00480ad1f5e16a43bc877514ea28247ff80c70166039c06e8ff31e0200fc28192730102203c4088813109e220446e8a23200e1f147fb840305fa07d40f7833502aa14ec0038a5f12a101ee80084dd00f63a4c06e8f01000600240568faf0b5228247ff911b10a223742a78105087a10fc7fd8ffd09f231d22a7ca091ffe13740568faf000600242d4911b1096202c31d807b1d26037478080e71fe6031c96b80950a9e13e421f8ffc8b5307140e18ff72ea63d5a082c0dd1e02000c3ba877b007a00ec7e98f2b020a476a26ec0ad1f5e002400187790eea02cc0aa815f000e3d5a03dc0ad1f5e28247ff806f042a13747ab81c300f6400226ec003001202cc0858152842b02b400480030ef21dd40598155000e6292056c00900061de43ba80b301ca3a4c05682151ff202dc05a8ec91fe602cc73b8f0101ca3a4c53a8a091ffe137427c8ffd087e24ec2a7c003016a0b0416482c51fa63fc411580591e660ada26eca7525661ffc40580030eea1dec05a93b90c860b041628fd31fe208ac02c8d7b056e118c7994215816e02d40598e771e0203947498a091ffe4a9405980e51d26002400187790eea02b60aa800713f1020600187790eea1dec05a82c1058a153a004ca091ffe163c0048ff9010202b474995510ffa200c45c882b109e53647fd85ad20023d5c26e83331fee3e84ae581cf1e5608541cec1a31f5d085631d9230815b02040048ff90b1e29d45048fff01ba03947808faf200218ec1ce880d11ce1742040c08101ca3ebc0568ffb0b5a0646800815f1ead02b60048ff901ba3c0401f8a091ffe140c2c794d91176202c48e40818b1e00247fc8a091ffe3a4c0408ffb007233f2040c5ad13f100262c78a091ffe002405680ab0a1e3fec2d6900520023d5c04081911d2627e410a41919fee10f453a8a091ffe039c07284c71fe6108c7d7819108061d0c44a8d44842b401400187790eea1dec53a8a091ffe031c05b80b3016a3a4c10a8faf1cee3b247808ff300661d0c8b88f9501f60b041628fa10a9f641c7f842159d2628247ff807b8c7601ec0b4ce9314ea47c2040ca091ffe002428987108013400400480811d2608540b489f902ce3ebc1d3d1751e55020600187750ef629d45048fff01ce03947f98faf0c7602042db843d098e064434987c5074e401a040c0dd1e02039c7f9804d0b1e000c3ba877b14ea28247ff80b5021616b489f8ffb010205c4795803b292a3ff421f8f9b23b608d467482eb150a2eda10ac0090b1e29d45048fff1d2608547d7863b0a9e3d5c2d68ffb275223a42e8454f842a3ebc53a84dd1062200c8f844dd8b1e000c19992d91f4108562c7800314ea02dc05980b51cee3c0495987fd105608547ab833326ba3e8210ac0030216081c95040098b1e29d45048fff016e02d47fb80091e0208547d780e51d923a4c7f982fd200212340e581cf1f423d5c2d68ffb09ba4acc3fe88b9110e26fc217983f1ff913760b381a31e5512367498033011229d40638a20842b3fdc0f4848d1d26039c2119001091a3a4c0738ff308060bf40e280091e0229d45048fff016618ec10a815502ca057c79592411ead085604487eb146a289c10a896c891b07140048f0114ea28247ff8033200218ec19bd83500f7200c4279230801328247ff80dd01c2037c7498ff31f5e100c0e2807b2001000e80080091d26123478080df1f5e05a45048fff0c7603847f9800314ea40143a19579100a201c44088dd066e37ac40f448d80123a4c800800314123ffc059848d1ff213740aa89f902ce3a047958ffb0b5a007226ec48d1ff2169c05b8003016a153c7d78ec91fe60024749900114ea28247ff92b327721ff440382c105920b1445788dd1fa63fc48ca9303200e1b5437495771ff912362d380b7000602d42a78faf1d92) (ReplayFast.packedGroup 6 0x18bc7d7900303b6086ca3a8793241d07d65ad8b630d92259c5dd4009a00a4004001925d1c4a00240609003003a16547ab41d5a00a400400d8fff00063fec0ea8b33168a15045a69185169e002440b806683ab164c2cb900326b23d5a05dd3cd00360634232900520023ffc001812103aa134cb39819101763ff427c8f01035a3ebc31d8b5b16ba1afc5b140bba1b218840a580ba83ab04849e6858f0036063422f846500ae401424a90011ffe000c2638f7f1ff606440ea8ffd211a13ac79180c1248216e20eac003137e13e445f8f0111d206b42e881cd8c763eba0c8cb3916821afc59d418da0023ffc0018ff9266e133486c8ffd09ea2cdc31d862f1f5e400c0ed852f257618aa082c10529f22da2082c6bf16dd039e8758ffc803704a400d80e71ffa4aec99b90011ff2000c08290df031a064478084fd166e16fc5a041918006039c7fe801b266e4aec082818d2002000402791a50b0e292c2b296930a46633c7ab418dac4e2d0a0b4c4c91d25041680090df00060004802929b13e60dfc2b280090a4a148c80185931ff5039e290801b266e5d2c2c3401b8002161424d90011ff6039c24a84cb08be401400d90cf24da14842b2810502ba5d0c0df8e93200260fc7d081db03ca3ebc7ab80d115ed057639d86d51ff60004062908505ee401c4d8851d2d7504162c780df8b2e164c7ab900303ca4a0200dc0e709963a4c24a800109363fec8008ffd01be006c801852513e6159200dc4370006164cc44801b1f5e03ae0d68f0081bf000424d8ffb1ffa10dc073900509963a4c24a90010006019c06f85650a4a149c80190070b266104b7485d281bf51c406f40e78002126c02b969b0e2e157c2b0907f0a4e110c06fd005230a1ad44d880dd80ce1e9200dc4a7003500e625385970037481c9594009969229045a7400380123ebc0018e93200227e40b383a68007000c7ff81552196037479597b1009213247fd80091f5e068c7d08ff90862019480080391e0200fc04480031ffe1c5495d9337043a180c0b790031eae278c07d801a81bb000c7ff815521962a0201cc0091f5e06b4795803900123ebc0d680031ffe055493140978a5a3ff2001c00300123ebc0d68f2b012e3d5c0ad9000818f4d2420d40ada00a3ebc7fd850f00ca3fcc0d28fa1011606c40d68743015a10547fb81cb05fa217a056c2e7051d025e00180091f5e06b497f80ac80ef3a8414a4003800601dc4fc8e9280ef00247d7809703b6400c0ea8fa10182000c7ab80771ff23c040aa8001009a021c8008495098e16547fd906b108a3ff427c8a4c812f000c7ab809700ee3fe4780853500123ebc0aa900113f2056c7498f2b21ea401424a84c701ba031c7fb40dd9ff6165c0418061019e02240e780dd20063f2480389b13072466cc7a40dd9ff6033c044862f01ba60dc7fe84f92ccd037680389b10e7a0e6a063c31108262a14c564003800602b60aa8009028e3eba001c0091f5e075c03b8ff902aa00040a59241003e3cac001900102ce3a4c263808680073c040048faf03ae05549208f2b0076025c0a58083003e163c067853500023fec03280031ffa525424a80870b79000e0048faf03ae05549208f2b00765d6c7d0814b01e600ac00080ad1fee072c8be8ff1061a147c00140ad86223a8481187950faa0572054c3130a5a489201cc0391d25025e7f9815500020a54b84828f012e3d5c0048faf00ee3fe4800815b1e56131c7fd850f00ca40143a18f0103463e840e48d751fe208a465d409782aa00247d780771ff20a540009709051e025c0eb92ff029a00ac65d4099819e5fa404a4097898e05bca9789271975020625c900080ef01dc03dc4ad200901de78080771d26604404087fe80ef3c0403b804b1fa601ec8024077a00a01dc78082871fa601ee33c8503007e01ec40692728107144c28890071f92400a03dc8b308b901de8028f010a06033c7f9828f0e8601dc7d0807b0a962354040c80b24e501ee287850d0a223fec7fe9435200501de3a18503019e00247d7800100ee606c511854b1ffa401c2858511207a400c7fb90b3063206347f840778a0600fc06788d711aa22cc405809705820b147f883850ce61172004c009032100f6281916e801b401cc1b8ffc801300247958165200100260aa8101254205544f08e93000201240438101001200342c28ed1029d003608081552576053a004c4c7000f161c95d96928007022415b97890582401c049830b231100060008f0101c23fcc003900300063ebc5048fff0c66144453a800914aa2142004c0011e020374003900300063ebc0e38a091ffe18cc06380b303e205544924001800e400c0018faf14123ffc319851114ea031c04485a70a92235446988d91016213c6378095000200f40198ca91fa63a4c1438ff3064a0262001c0072006000c05b80b3016a39dc0758f011fe6003479580771082002416082c501023fc47d081cd046a0adc07b9256801301dc40680b3016a02dc73b8f0101ca3a4c0048a091ffe4b244948ff9108a3ff203bc00d1e5602cc05a80b71cee3c040728e9314ea2004959803982ce4002006c0072006068c7d081cd0006003411580b3016a02dc73b8f0101120394749803301d63fcc5048fff000e400c2888a752946277c3ff82fd05fe0be44058ff7200e3fc46ce83bf056e1ba416089291ff9))) (q (ReplayFast.packedGroup 6 0x203400b91f48133400439d8fff000e3cac01d82e91ffa13e42868a6101310ba6174800705f34c8c86c42e9a0021cec7ff80cf000e3cac01d8ffb093e143c04c84f91ffa10fc1748faf05b60be42f2858885f33ffc7fd850f2002127c39d8003200618bcbf5854d1d26234c28d828d1ead0ba628780071e5600ec24f809909f23ff406780030c7659bc46c884f03e210e40e382e885df394c72b401b8c66006a174cfa1307e400a173c49521d60b6e00392fe851b075c0ba8150846b1f649f7422b800e3cacbdf882d101613fc31f4215a1b23fea0fbc00306260c7c7f98ff703eb035c90541b393c65a149b0418da67e17b424987730d6505c67d080f70bc2063a004c0092fd505a6000854d301e1cf47f982ef200d03ae00181e503b63d5cc4a8fae819355448fb81f6809f023c28684f521b50116258900480674004007c4a52009002639e9004800f00240038f01001e06b473f400f801e3fe40038f01035a3ebc0d48fa103820024316800300663a4c06881f1109a200443090048067001c780804f00120004019852309920284762856280673fec0078ff90862400424c80071e0206b47d781a91f4207040d9804f0012000c00080a100664adc86a9889200500ce160862d00063fcc06b81f1109a466c42b89e320060ba486a8fd305be01147f8900504424982007c0071e0206b47d781a91f4207040d9804f00120004007809700661d1c74940339ff618b400180d103e22134427880100663f4c7b4803f894e4002019ce15300e0b6c1748ff31fe2192cac6400f800e3c040d68faf03523e840e080090c5a000c7ff80d903e22134400800f00663a4c2de91f080673ffc0078ffb0a1e001c78081ad1f5e06a47d081c1001218b400180d903e2213447390010c92127c0ea8f5702e2079400e858f0ba1003e0038f01009e000400781691d25003e0038f01035a3ebc0d48fa10382002431680031ffe03640f8884d100247c40408ffe800f002431680071ff2003c74980331f5e00fc7ff80810037032400192b30036200c801884f139500fe01f8fa1035600cc7d7800f1d26001c7fc805700124004064862d0006000404b8ffb094e4acc3ff88031016213c0f88965038a400c7fb8525223e39bc7f8828d1fe5025e262852323024ae42b1403f80663ebc0078e93001218b40018439109a200452792b28067003c0038ff90012068c7d0803322ea3d5a019c003039200cc320900320024e9c416883f289617642f090cf1ff900ce749862d1ffe40140e480330192000c25d80e7256613e43fe88071ffa20f446e944b0bb22114729850b200e1cf42a6400f800e3fe40048003200200fc0758fff031a3ebc0d190f51f42125426390051ff6143c8ba8f570b2e072407d800f21e6602c17b94951362025c503418d81d63ffc00480071ff200fc0009001012218b400181e90c92193c3d781b903c206347fd849f0a1e07547ab8171248107560e198950b2e0124424418d80ae05a6263822a81d7001c3a38ff8812b401c17f8ff2807f033c0658fff1f5e082c86540078122002431680030002001c06780c9019a032c7ff8e931fe63ebc10581ff0c8243d480082872006154426490051fa622f47fd86790f6e175478d800515c1001e800845101d63d5c01f80951d2605c400340959f420024316800309664acc401884f087207d201fc0eb1eae1144004862d000607740d181ab1f5e00fc7fd8499086245bc28184fd1ffe3ff404a8e93237a4acc80187fd100643542f488b9109e1fbc0f886e1015615a42c79280812b05c495d9040807f068c7d7803f001218b4001800102d20254404880f115e213c0f880ab038e07148018ff70a5e50d488f8e731ffa500cc0e41698a0613f47ff81691ff903ae01f80090c5a000c07585970b2a3fec801818d03463ebcc4a884b1016025427e897a831b3e8407d81c9007e141c04a8809107a063c2ec90d90bbe3ff2075c009075e00fc001818d117e203c0759273012a3fec7ff84fd1ffa43642ec81691f4207248f64169aa72148c0048001286a068c0d590031f5e62148de81690ac50636004862d000620c44278333312a0e747d040eb8862126401f862d000627744f1847b08ee26fc7ff90030d2602ac28e8ffd0c82401c7d792d7058241cc7f982c5212a3fc2073d2b301924a8a06fc2f70189012645c882b08ee005c0a2401b81b2000c95987ff1006202c427937508722322004c00300363ffc800800914c2012410a40bb8b1e1654245852f2005012606f8ffb017610f400d8fff00923a4c8008009031a3d5c53080030c7618bc7d790030a5e122c2c781a31f420ccc4188803256603aa05dc0491d26006c7ff90010012037c7fd818d1eae29840018ff9266e55443fe882b01ce18ec05d8faf0b1e0752073c0032aa2201c46e880311d217440fb858f01cd01260048001009208ae0948086831b400400d8fff14c2400400d8fff0012037c7fd818d200618bc001821582522c9a0c6d2cb266e43fa06fd00100363ffc06f818d0c7607d68ba8fae81bf037c2b9846f2201075619981a31f41063606f858f2002006c7ff849f0012000c59385d102e223a49d48e9281bf400400d8fff093e002406f806a817718ec3178faf200614bc872400982524014800801b1ffe000c000818d08ca02ec0ea84c721be002424281f50c76) (q (ReplayFast.packedGroup 6 0x1c79580352006079c00080a90a4a3aa480098350ffe202c00a8f0101261edc00bc017200900563ff916b0ffa46fc40080d1000e3cac01a805f03ce00042928ea91fe20f8c0238ffd0006385473986a31cde0b04803940305ee3fccba6812505424d5400a81c1236d02a68009003008e3ff40038f2b000600047ff800d0c763c04739900701523a4c01a80c9097260d4bf58ff90ffa1d0402991bf1fe602849d1928d05823fc47e982212e9902a68008fff0002400c0068f011ce6401c0f480e701b218ec0548ffb008e3ff421b90050e7a4d4c8cd88d72cdd02a60008e73200e079c0238ffd0a5e02a40628ea905ee0c447f88ff31bd61d0446d8d4711ee3fe4389843d098e49fa073d001000e1254255849f288a3fe47fd80cfa5960602054c047000241bc0f38ea92805026600087430e7a3fcc60c9006810702fc7ff8e9301aa017c00080771fee073c14a8083117a60547f84047800e0be404c900320023fec2c9864b000e3cac0238fa101ee000c0d98ff905b63a547ff862f11e217648028e5313621ad45a48acd1c0502662f28073800e1622023c0cf1ffe400403990030a5617a44228ff9000e3cac00180471eae03d49b088211172277410a404780e6400c04c8f01000e04240d292cd01323c040238073200617a48ae81090a560784000921d09de029e1318a8880e7033c7ff80991e02400426b80071e56000c3178073034a3ebc0e380a701b207c4426918d11ce27d47ab81dd02120b9c0548001018a039c27640739d26035403940cf819e001c99140e78daa0bdc023921d00620b04154821d31b63fc414f969f03ed029e3188003085e10fc2228ff91ff612642c980a6819f000404c8f01019e400c29090010006211486c84eb034a3fe47fd842f1f5e1264c4440cf8bd20784c1f87ef005a008c33681a10142098c98640a3800e00040eb8175010e007c02694ac8133001c0068e950b1901ce8008ffd000e3cac7498035000601cc7ff84b900ea1ff440188b911d202a40518098815318bc7fe80030a523fec2c985d08147001c991884480e717e480080071e563a4c01a80030002148403985610aca125403a87fd117220ac4fa8f57014649b424d8ffb0c9640142c9815d08fa06fc0f189b1102a3fdc37483028147400400380999ff2278c17c8ffa80e718b429085f92002001c7958e93006a000c00080730ffa200c45c882b11d227d47ab80991ff212cc4f185d11ff6163ca9c90d9088a00642ec866726a23e840c685ed2f160e34b4982031f5d02660038e948103001c7958035000614842918ffd1ff6129c2c9920700e901667cc9110807b12f4800401b807a006c802403d9fa60b247f980910f6e001c000803d00b246b498d4059861a0b04bc38358807b0204006401b800e3cac01d80171fa6401c00d8ff3001a024402c803d0103132c149403d8f6e157c18682c1007901660038f2b0076005c7e9900700363fcc006800312763a4c265808106920d0402c8305007a3fc2040c00d000624ec74984cb0abd0166006800312763a4c2658fd3000e3cac01d8349068200f47f8805d0ce6445c8b0926d280500f637591170eae3e64123401b85920bfc39f887a802f00340038f2b0076016400b8e9309960a1c7f9801b200e0bfc39f887b05720b041628dad1fe24ae41c2401b801a149c00b8e93050e432c26580010036158400685271fe603340038f2b00760004316803d018a48440ee8faf118e3d5a01ec62d06320c7c7f88ff7058a20bc1058fae8037005c74982871fe603340038f2b0076006c160803d0125006e006801700363a4a01ec0071e563e84001880d104a3d0a00dd2db2196132c02c8f6b049e14f200bc00d000e3cac01d800300de4acc49d87fd0ffe200c45088b9105645ac4278e1d002e3d0c7d040179fe60b0402c80071e56000c00d803d200e02048c08ffb3082005c08d4081a00e1a14485926d1ffa02047fd84c5087a148c89190cc810310dcc20403d80060004293875306262ebc9d59211080218b40518fae80373fcc16080590476001c795800305320e149cb82d304524d2c18686870d0a0eac7fb8e61200600f408c82cb10e64484aaf814307de3d5c00d9006807b001c79580f301ea3e6c7ab86ed00370774832400d839a0a540e68e931ffe02040e6829d05823a4c01e800d00b2001c79582e901ee3e8407a8f57001603cc04c8fff019e00ec001800101ce4acc27c88011ffa10fc7cd983f0452400c7f8851100363ebc0548db9200e3fdc0e98124839b00340038f2b05d203d47ab80f71f4203cc04c8fff200a0a1c7f98743039a0ae425b9000839b0774124400d800e3cac17480f51eae03dc7d081dd01e600f404c8fff012200047e98293039a0b043db82c91fe60c341ac8401001a0926042814a801b40140038f2b00064c6c0ba90011f5e12dc31d82b924fa1cf427c800c839b40141498fd3000e3cac17480f71f4203d47ab8015002e00f404c8fff019e00ec0018093101a466c42b88e704920c9498d9001096e0ae43648175039a175a192c495098e02147fd90410b1e221a14ece9300060a72174cfff0a0a3ffc06780071e5600ec001936885cf127c1738ffa807b3ffc7fc807b1ffe3fe400180071e5649cc4068825019e4d8400b803c81333ffc06780071e5600ec001900101323fe42559273007a) (ReplayFast.packedGroup 6 0x3ff40019755106a230c00789be8037011c7fe80030072400200bcf57002a3ffc0238ffd1ff614540058faf000e3cac00181a51f42072400b8ff300363a4c01a80d32002129c2cb807500921ff200dc441051d005e0d88053256e106c3ab90d70abe5a3c2658182802b001c79580f5008e3ff47fd843700ca002c7d7808f0006000427c84f51e023fe496281a51f42072400a80db1fe60b5c17090011fe23f4c2cb90f3044249aa00ac1c9000e3cac07a8ffb00163ebc0238ffd002a20b48c6883f1316063c17b85e12006076c73b8533200e0bfc1828ff305ae3fc200ac1c9000e3cac7fd800314625d52005c0030016071c00b8fff01b218cc0f8884d0036002c0e380171ffe18cc00180d9001a3c0402f8ff9000207c4426918d00a6028400a85f903d2011c0038f2b087a11b42f1986d00f63d5cbdf858f309e5c3203dd15d02123ccc7c182650555006e00b8fff1ff6006c24f90008037011c7fe84372336005c7ff801b110d017e00b800b1ffe18cc0238ffd0a2e071c00184f500f603642a48ea711b1005600580171ffe18cc06c80471ffa145c0038f2b092a00547fc8043086613d44d7401580be3fec24a801700163ffc31981c7000e3cac2639001002a3a4a02fc495002e002c7ff81c7008e3ff400184372002164c44388bf109e446a022c523008a1fec9344045b0ba469201dc11b1f8a265200dca530015005e049803b1eae001c795800b00365efc8c6884d0006011405298950c5a005c24a80471ffa00041158f011c2a157c2b083490a4e0252022c00b00763d5c00d80071e5603d40238ffd0a2e071c0f4808f0006206406887891d25006e2c7859f003500ee01d8e93008a3e840ee900101a2017c0238ffd0016145c0e3808f00060004318808101be1e3a022ce93000e3cac0238ffd04fe002a01dd0cb00763fec89e8fca80774004007801680373f2c7fd4017a002002c0e381e9000e3cac00180010c620054749804d0996432c0c0801703e2032c06b8f011fe6110470a83490da2006c2af810931d5005e00581c7008e3ff40038f2b109620fc0b8884b1016005c00080071e56002c0e38631002a3a4c2658e150da2013422081e921960604084801b808e401414790651e364adc9d1852310fa500cada89b11b65005e0f480071e56002c0e38631002a3a4c86581811e0206d40ee8017000e3cac9b18fd30036398c8328ff2802b00d419b400b83d2011c7fe80071e56400c800800b0a2a14347fd8fff007600547498035306a1ff441580451ff21314965843d1eae02ecbdf404583d2400c0238ffd001614547fd850d1ffe1464803803b2002001c79580151d2600d4c1a8803109e1ffc45880ab0a160004219845709b228547d081e103ee031200ac1e92006011c7fe800b0a2a3fec2868fff000e132400a8ff9008a16b40d94045800e3cac0f480471ffa000c7ab818101ea511408c8f00807740040038495145e3a4c00a80451ff1005606790ca8017400480181e9001628bc74980151ffe00340738f00802b40040058a2f1d26125480181e9000e03cc0ae8ff8801700ec80380151fee07148009003008e3ff404780071e5600040058e93006a0344c1a81a10ffe200c17e83031016213c7f989d1012e03ac0f08f010c763e8416b8fff104638547fc400b8076401c00a8ff72002400c0f480471ffa001c7958001031a002c05482fd06063fcc4e8828703c207947e98fa1030203dc09290cb200a3fe433c84333126116c45b8828824b001c79590030076401c00080151fee063400580a9060627440f08fa101ee07947ab81c5200207a40018fff001a18ec8b68f0103aa3fe40a18ffa8017400c0f480471ffa001c00580651ff606fc7ff800d1e02050c7fc84f5024906fe0328ffb00c23d5c2d68007137613240d9d44324e10636801853301b2032c06b8fff1e023fcc3a9870d275502a601d9007002a3fdc80081c5008e3ff404791e7101623f442480971e02467c459800322f207d488d862d1fe63ffcab184cb200a02a47fc4097838a001c7958003001a4d8c0fa81ef05823fcc2009072807700547fb81c52002400c0f480471ffa023c0038f2b00061c1418580f31ff2025c780803b019600340c681a11d26432c0c089bb1ff6019421b919d25d60a0442481f51fe5068602f81a0831b001c79580971e02032c0798ff9002a3fdc18581c52002400c0238ffd011e12540c68e9300be129c8cf8ffb1a824b2c7ab418d892a025c780800d000e03cc7fc9001200607a40aec001009a021c0c089bb001e3fea04bc0f31ff2400480181e90002057424a80971d26039c7ff8525031a385204bc053000212e42538fff1ff638541f0809682bb00547fb830b038a40040238ffd011e001c795815d1d26017c01a80d1034324c4c1a415d81e63fe400a8ff70616400480181e9000e00040a18ffb00ca05747ff85251c2a132c0c6c3e130ba43542b0415d838a011c7fe808f0006036431d91788287131c9658af0824b011c7fe8433000e3cac021800308ae22d4413811a823313f481740f3800e5bba054c0471ffa10cc0038f2b08b619e49468fd2802b0054049c0070b19005680181e7000202a42928ea91fe240040f480471ffa001c00a8e93219606044dd8ffb086e40142528e731cde401ca018ff513623fcc9a9873f1f7d00568008a2f01a2))))) (q (q (q (ReplayFast.packedGroup 6 0x22648e5802518422ddc06a87d3158202544d18c0481ab318c630954112961fd473d86bf18ce42bc2808c3e818f003c631878116ee031c37c8005163608ec61080c918ce0346361879d128a252c43880cf8fea428c1c3892a81931a9c32c8eda818f003c6318b7718ca095404a829b12fe319cbb28040801f031c63082b31576031c6308025184230fc15986d5180a1e145bb869313a6275c63384210d925b6c4af909f07ce0fa429b85431145002639587930012003a063c0c70df20d9c14c872318ce2ddc00287e5163608ec12b94f51842428ca758872818f1e4c12a8005018e368c127826106da0c52063cb77012a01041ed82b318c2319414d80c718c625fc95c8c66818f31545bb8095056631840338c6505360014bae901b04f6514c88796e5204d02ee1ed87d72be610a40ed8b28817330bc12b8f3b282502b62b983b481571c6c76d8aad05323b043ac4043848619541af829b239a537c99388891106010c43a8919236a246cbbb86db0dbe49d406684fd061614640e591a0814b5e5c54b40a3a1665a6434640998d724fccbb04095814a026469492db18265c046408097012a1f94691936d1a561b2401280a32ade34242288b9729de17d473d86fb07c202f41728f410476346c69283a9022a15d43c9827506ae23046ae80c48147029464092db182634242fa8f41022a384a04ac097012a028c69140a5814a02ac691809585660252055c0a5012e028e0518c8125b6304c3c280670f3a251444280a9aa960012052c097014a1f9469140a5812a026469492db1826320404b86c929a64bcc08a8b9725fe0b94187409999024b6c60980991a464db469589671a4a1afc73d8f5f29a5028e6c18d2a81331a9c04bd36d1a56025c0498c8125b624446094097812a024c67d85cf0b862c5468a8573000a4bfc2c3811d0035024e0498095a6da34aa049cd2325b6304c67d867319020acc3668d0929a6115408a8e7b0bea3494bb58e1301071e4c3338db1241a3e641b640818d861b1c15c407b8c4614b42f1403f807e2e3a03cc5f7161d01de2328e0480eb46ccace406ba9261f5c86186f900d6048403a8f21026201dcab3940f113e4d240598da92bbe113cbbe87950ae63ae43e285871f1a0db4bcb983a80ef426ca7489d50c3646941ef40758fae0fd412a93772efa01ce19f8cea80d70f6c2c6871d198a0952032caef0ace2bbc2fa909b15e5017e032805f0ea1019630d86fd28a2017c3ef8e750c9d017e37e87df00be1904874405faa16017c63986fd2a16017c2aa87df1d421d6a02fccff03fe2b448ec40498cc61a3a023c6f7136a242a022c9b131a100fe4a98ce2807b08641028b1928de031201ac99f2d26044a007cb19001d005e6238017255500ce033938a8037118c9224017a672426c62e40158296042c2bf400f8cbe1be471f93950d150036017802304d1002eb04835280131f5c8ff4007958a0e7a001c00f146e13c2000c003000e3cac0238ffd00163ebc006800f1d2600d4000849501e63fe42628fff01aa01d43ff916b001213e478081a5257e3e82004c003001e3a4c0008495000e3cac01a800d01e63fe42628fff01aa01d440388dd008e3ff428690052002002c7d785490a9618bc80181db013100060048001000e4c62004c00d0012122c2238072801300047fc800f1d2600340238ffd0006148c2978fff200612bcaa880c900d61ff42fd88528003001c795800f1d2600d40068003087a00042c78fcb091657b47ff850b0a5e401c80190010c5e0022000c00f1d2600340009005002a3ffc00b8f5700363c0401e80071e5603d40078e9300064acc3fe882b028a572c0e88ff7200639bc14a401b80a6011200bc00d0a4610f40038f2b001e3a4c01a800b1f5e011c7fe808f000600040eb92cb244a400c17b8517002e3fdc0e9801b20ca3fcc06991728037003487b87ce802f0034291800f001601dc7d74015a00a001c795800f1d2600d4006800b1f5e011c7fe80030a1a035425d8075100e237400a8f5703ae4b2c0b486a520050056001800f1d26401425d80071e5600d406a80750ffa20ac4008535001a002c7d780012eaa0ccc0e88fa1200614bc0419210801f003c7ff9001200a12dc800800d0126131c21e800b1f5e0004026808702ea3d5c05d80070171003e006800701264bfc7e5400d80163ebc003800f001a00540ba9262802b3a4c00a80071e5600d400b80471ffa3fec0018078801b011c7fe80171ff6006c4df88bf11d2003431680030ba2400200dc00b1f5e003c24a80a30b7900360058faf001a3c040d281b11ffe003c00d80d501b63a4c7f9885b018e44c200dc0471ffa005c7fd89bf1186201c0058faf001a3c040d881a51ffe003c0038f2b00060004b1b8e9310b644c405083450159005e2c7800b1f5e003c0eb810d00e5003e7fd8f571462003c7ab80471ffa3fec00b8033137d005e0038f2b01ea011c7fe84370a2a002c7d78003000222ec45f88cb1062137c1c783332b961b548018fa11fee39cca01987b269a0f0c20a87c3057d005601f8ffa801f3d5c0238ffd1ff6003c7fc84fd1e02001c79580f5008e3ff428a800b1f5e000c0d28fa12002072424c859726c20124410400f9eae00547ff8ffb00163ebc00080171e02006c74984cb0072400c0e8800e80731904b98400fa002165c0038f2b008e) (q (ReplayFast.packedGroup 6 0x2af41e58779321101a6003938703ce00549da8a4b0abe02b420f8eef1b6a44f498886fb218a4b6c160975b032603c43bc818316964c34c288361087e1ee486c809d00d103c6003857309c254b2003c007015b1f441f0801529221e42003c3e101e201043ca8573227a16ec003811d068a007c0118435013e01f42d983c5026d001e07880410fae0e84525913d0b762c6c00a82e3015a44f4020820d03fa4e4c9da855f00ba01040038b290969047608e87d7227a1e5400a8345015a08340fe8007010e2ca41338290823b1f5c1d08795002a15cc11693b11f32162c1a28a3b015903c689e85bb1b9d02b63eb913d07c25df421684e329261f5c3ca92db002a15cca30977d00fa47ec2c5812103e237bc7ed80c3035d005689e836502964aec22f8015015a079412582ec802b052c1a2814b0fae1e5495d8465227a0f842b981f7023a18a431380150b6e131426381ad2efa03c404e8fda835b15cc2c48121227a4aec232814b19be1f5c3ca845f20ee06b415f82eb045a078a0fbc14b0fae1bfc9828efc83eb47ac17a41f1aefe45020a5d3b5227a0f842b981f1008216240568121017a636c0f387b90c42052cc0041f181aa44f466f95b683df0d7436188a522a5079e01781e58df619bc156818083c719c40edd2db06d9075e0188f331f39075602b96a483a704c47f641d19d9206e20c0cde90ddd01b637d83e1218a027c03695871182060468041cf94d25d5a0e6c72103e5072e3eb83512be506c60d887952042001c3998ea283931e5c2054179a70205ac44840f9891e12440178ca4818f3a848e2406b80ba17240e54059a5b6005a019c03321360acc03585f50066031c18b95c104160ef40948a2b00b205e400240c780d617d403380c7000a0d8caf293150476045407c91b106f622344a7879d0f0632aa07cc0f91875031e03585f5006637042e38737167101ae01980410566240c035928b039101aea7489d50a4a084496d806b018d07266fb85c716a503e62e38064818f01742e18df68067019c0b2803326463b9c99b81150252003c22895fb11161194a6a885c80670594033879903920e2c49a8155227604a496d856b0ee61ddc3bd85770af21634063845101f200cc0e5800504ca612412a95ef012a5cd41c841cbab4601720e4c1650392583c2e38df50bea2c220e4d5e52b82571407c8451006656aa0b6d105012905962e685f70be616fc6de9773166501be08a806f02ca162488585751aa905963d286bd0b12442c2ba893280df0594082811525fe072c0e4806f027b2aac3648cdc80df4bfc0e6806f17e21b0c705406fa5fe073496d800b06ba04140e581f90b8e04f4361879f1286253444787f7072e05b4135806f07124c4410887e8827b4bfc0e68105027a4c441088b0d1c6d073608292db0d9208dc09e8bf08397073436481cb155507360e68cdd027e382a0e6c6bf0d8633740e5c13f17e1072608a8105039e05940e4806f2ea1072696d8f4b046e4bfc0fc8e6d039621740e4858c839704140b6883b27bd05960828db5022a07a40b2815702c6072c0e881cf1eea4c8c0e692db046e294471941cfa5fe073a0e8cdb5039a1e920e7d75b02a25a4c0da986d01661fb20e6d2ff0b121634b498e791eea0a0c0e641cba5fe072c2c641cd9cf23d7426386991f0d072e96d8c271cf23dd40e4c7db234504160828b6b16ca071e36487a4837f3d6c34f8f8483670fd4a30811382261f220d8c0b70e62001a0d3c3e1017906963c281a1a242251caaf890f0f3901e60d080790129068684d8b12833f1b2c22a8392831f4f6c4c2418d87aa15d4b588a77033610fcb3c89772d05060e0878878816302c43a741818df61d5203ec3e100f905d684d87a88217042c0a7403981da00e20b8c1c9289505a6367860e82bb1bdc0d34143849619aa0a0c495092d04ee35e98e2824b1abc354411d89060e7a08dc661027504663b88ce0822708446c0410d8df63a92084c6cb0cb903de37b8ba481e71e2c0a040eb8bee0252073d78101b5011e023911681b71984c28819f14e1003e9b68c690172036c00740c78172031c6338f8915e9037e3c088cc818f02e400780c718d2036e012871f18c1031e06380f318c9031e05c800f018e318406d8c69309e54dc2348c6281b7003c0638c6101720d14a9b825b1541031e05c802501b502e69b680b9008231a205cc00f018e318c073800f0df6431407580f70fa230fc617845501be319c3658ed3001e0f8463482570172441c3b2832314ce4e3207bcc3f01d630bc22a80df18ce1b2c769800f0df6031c631809101e631a412b85fd0f42135c4a288cf0a1103ce00786fb065903ae00786fb218a1f44610800f05ca1bec0638c6318d21cac1b3841f31b60a6404a80ad2c7244a460240e7b09e3182063c0c7001e039c63486c300ce279c63340e7818e003c07597c301ce319c3628465185d03ae3c6914d0d29039e12d8426818f031c63380df9496003a063c0df18c2039c06340df81be30bc0078653187e51e474c89050e0e252c63283e1017a1f446288c6881cf1c7c00740dfa6da31a400780df1cf655044a2894b0fea30fc228850131c658643a28c65264a0fc438286fb31b604843a640df98c2119463097c3001f003c06340dba1c631a206ac7d110cd031e9b68c68801f003c63180c718c255044a788ad128a) (ReplayFast.packedGroup 6 0x24549808a3d03e24b6c0e041e5812e019c0f287a112e244f401941f5812e07d40fbc093147907d60d6808b011a537c50881f187aa4ae20f2c097218e27c20f1c089011a5bb20edd1af2abd07064e089e9142105b611d94de812f4db40b6936d012d060e044808d030506be55e82af06d60f2c1fe80a6835b4b6c4e0407d80fa16220c8d70b1371060e98b96dd12b905b684d8aa30bea29fa0b2cac913d1052e04780891e263c0a04bcab90bee29fa049c0970bee19cc08f80250566024c0d3800707c201f42c38f99241a052c02e86cd08a239ec37d957f012a1e744a2894f120222644569853047605946b3929119a9059604b8673023e0acc04981a7000e01f42c38f99241a052c02e86cd2afe1e744a28901282619443c981db0ef9024e04b811b004a0acc08f86d50ce605945d48b87176e1e1436684550f3a39ec4a28943110a226444798bf01264b6c00785f5226a2f5c08a811c82cb17dc04bc11b004a0acc36a8097023e2ec45c08bc10c261e143ce89451132250c447816507aa19cc2f98bbf0aea2fe40cd8587086a11b20b2c5c90f0a2e8c5c991292f9a5c2ca8d8ce50602070407d886b2306496204bc11f056619cc0d3807d0b0e48347cc814b012e01720a5c14b08fe29c4c3b414b855e1bec4ba87bb0de1025e159807d1a06047c0128673000e0acc03e858708a2025c2e48f99241a1bec7cd859d0dda1bcc382829902963df40b2816d1a1a44a4659416d85661bec2fe41658e5635420a5cd491a0a44a4655407d8eee15e42ba857703ce2d2c03e8030812f39ec08d802505661b34003957f0f3a250c4478945113232bc6a6811f0daa3764c5f841f012d047e0b6811f0566009408d814b0b7e171c5d482e51639052e0128165023e0acc3cc9213128a2214ad6814b2ee64c441c081830bee562c0564183804a047c3cc95ad2ee64c441c0935b04ba32320b6c02502ca047c65f8d58823f0acc08f814b1e5e0acc08f814b023605b4af1819102ca060c9a8811f032e05b401282b302961e6417282af04a24c4400781ad1b962cdc2b685c7027e261ca9986510cee35cc7b641ad83260acc2fa8b510b8e1384a9998e104763cfa0c8c11f02da0acc0a5816530a9060e0b682b3023e052c0c8818302364ba20c1c2af030506460b6811f07aa0594159811b178236fc17282af157a2cdc1e5835b0b8e0c1a0b6c025023e0acc0c885f70566047c0a5816502da17cc6de416d823e065c2fb87850566052c0b2811b0ce61e64c4f85f3128a253c5df8885115a0b941288c3d226a107c565806f02d906460c182b50e2a04c447584670ef65704b03418387aa0f340c1877b11d5060e1ea83cd06d21c520a5c3d50295047e0b2811f10b2047c0c1816518d6060c1f285f7023e060c0b282b3004a046c3cc8bcf0df60b949888381001e287470185f512ce37d470385750d920d9c6ae9307207d047e0c1811b032217dc08f81a9035a2b7cbb992e8835b0acc012879905ca4c441c0800f143a5aa20d4c5c7027e339208fc783004a1e6408f9311160a0e042e398f7001e13048aa419181d6060e0b282b3004a046c3cc81830d7e06a40c88c7d17260b941f09311006a31b45874191aa82250c44789450d7e194c3c082b30daa046c0c892db143a2ffa0c8c89907ca42b4b8597cd2dd62c44180856d108605c20c1c1650566046c0c18191035336fc6558bbd1a0a0b941f29421166506460c182b30daa046c3c1879d128a250c44c888f03222e04c5f8b9283230acc0c18165004a1e641f082e5262200d40c88c7d161e04fc7bc419185661bec96d811b03061e0c3ce8943111e251444c86d5317e32bc7978bff196616fc1f885750d361e4c1b393b1022a44420c1c1650566046c33987990d92184c17281830322259c6888cb71bba0b5459f41919a1a32cc6ec82d50321060e6e189671b8d05b6159821f055e0f5474d98771eaa0c8c070809f06d61fcc05383e32c590166364805882cb005415990b102ca05b408d8bc52a82250c4a2865317021e1496d8b730f5639ec9c3845103031fe45c9416d856642c42fb81658236182c5f2414b87e204de5fc819b1a863ccc1e6411d831a4c9208dc025023a046c9798067058207ec33986cd00ba1b243cc85f7221632dc2ae81652add047601292db0582047403386c903f6005a08ec11b25b604743d0894b129e1fd445685f7026e5bc400b8967166a27f46214137804a4b6c9ad411da5b6046c2e68065227a059408dc02525b6003c339811b25e655d403386c90d9a38f466c805d06fe55bc6ee8273090e17d45c58e1e82370b040fd8040821f2a6484d83f902e503c6032910500f102b60b6800e814b10f4ace406d808256da034cb2b1c6d001e00a83e1276a001c37d8069014a44f458d80ad01e25d6c087860100da0b5c08d836719e20602087c0f1000e1bec03480a50f2a15cc0988121035200c421d82ad1b5503c61f080070df62c6c03480a50ae610d484380f10242079401840f1a27a4ed407840ad87c244f49da80070df62c6c03480a50ae602b421a908703ce00c409080f1941e5c6cc0040ad800e1bec03480a507c215cc07880ad0b1503c60988121035207d401840ad87c2001c03480a50f2a4b6c00a806d023647ecaef810f06da09941569242814b4b6c0524069800e1bec58d8007055e1bec1f090c500d2))) (q (ReplayFast.packedGroup 6 0x9ac13981e32cae2b0c1f186f9000a098455694f71f8d02a655d808e8117025c004808b13da01f44a287850f3a229c04780a9080a0f8c06f8a250fa61c6c44a80470766550450d40df812e002404589ed00fa25143c2879d011e100436486c314360eccc2788e48153023c004809706460614512832b0d92265c4ac8a1a811701f44a28891011e025c004808d01521e14be688970f3a09ac191808b25b606141bf89e50d860eca045c08d012e0024054808b29be08ec856889b034a01f44a287850f3a225c19188912f9a09ac04784010f3206141bf8d7f1b6902a603e8945011e025c045808d25b626e4a6f823b01521e743c1878113f60ecc6d28093000a2812054d2db137227a444e8875011a022ca6f823b012e02247328a0501261b2448d87d5141a63144c9407da5b6023c093823b015201f4c3b8eef01be025c3cc8635013e05a40f3879d083e1b8c38a8db480fb2264004808b021a02a444c8885011e27a44f69135022a01f2093c14b011e02a437d888507a63bbc919812682d302a404b87850f06001c4fd414b91322214004808b029502a696d81910152037c438809702d206b44d989ab0d921e743c28992835b0024044808d262e27941218ac282d321c40b4419190e2025c002823b25b605a60fb88851322557c4c9414b82965c2c4f48168829726f4aaf89ec8153032406f8899011e052c05483d514b5052e04b954112ce0eca064c08f012e03240024127812e024c10f40dfa5b6052c09380df10e20024044808d0ec2264498b89e52eea264404b811b03e2276a0a5c12701be023c004840125b6052c05c863510ed052e1e98989011d049e06f88990012022c96d810d832226f206fc89913d2037c50b810d132e023c1f085f713120252086c36f113221c404b8089011a246c0fb8a190431037e06f809710e20224046810d000a049c48d89a10bea07d44d2412790e2023c0048089011a26ac539931715861bdcbba85f71551043644288710476557c0fb899281bf023c31a8009129e22b4442808f01be08ec7aa877b06b61de41bb810d2b1d037e0478885012e3bbc1e986fb06ea557c3b587670406538c06f8a6b14f617cc9878a6c81bf17d44ff40a9a5b60862047c097001210040204009811e025c0d68025140a1e1400480a91caa1e72004c009012e06b4093808f812e286496d8009011e279404b80df2362283206fd2db13ca025c7328a0d0476096c0b289b2811f037c0d6809714022a0c38f81c1011e019c7028db7219e433470a83b30e4a052a047c1ad1402025c38f81c11506023c044808d234e3c2483a8f168013025c0d6802501be00241014165811202340ed4009812e02a40b2879d0d860eccc27800883cb01dc3ce4169a5b626e20b2c0970f0a037c4ff85f513ed037e04b81ad004a07940548165079e037c5618a0d0f0a07e4869816915660eccc4f80050cbe2a3412782610d12118c74541f9812e068637c894882d3025c0f280df141a1e140d68025158605941e780a921a62acc863879d131a475404040df812e02a40b480df076505a60b281ad1e1a025c0d680250152068454390b702d2627c4c1805d18662aa20d0c1ad02ca426cc2781a10df209520d0c3cf15c505960d692db02ca1d8458d416d8fca27120b2c097035a00940b68165143505b60f280970e3e05b43c28009144a27a40d0889a801302a40d680970f3a019c3618009076505b604b808b011a05b44f64165ab1605920f2c1ad2eca025c0d6802503f202a402e8a050f0a079403386c70dee1f9c1d941f9815206b404b80252eca28143c281e500ce3d846db8aa90afa431c4c141e58f3a025a054c1ad128a079405481f9042a4b6c48a8899011e02344e1822104320f3c49c8abf0dba1b7c382865b07665ac4b7395392f7908860128096843f2814aaf89da84334aa44ed4215812e0094101ca950bea29ca0fcc097024f009456140a9a5b6049c4a2888528ee025c4f280a91419049e4a281f9144a1f8437e90fb012e00144cb88710112023409341f9a5b6251444c89e9002e251444c89e90fc21d8486141e5835a25140f281f9012e00941018abf28362aa42fb8a728407025c38f81e483f32454047808d0dbe59141a7876b07661c1404b80251132022c04687d70f261f241f183f5076e0e8450d41e5812e00944a289151132022c04681e52c8a0d3c1d9870503f228144d5855b0fae1e4c8ff8a1a83f3025c002823b25b624541a78705011a59141d9889903f226443eb879313d21f241fa899683f321c40fbc089011a0b3a0f2c097004a07944d588d1132600144a28885047607dc4d281f90fc617cc4d441f9a5e2557c4c841f7934207d62fb909b135107960fa92db03c907d604b8025128a21c4044808d059e08ec0fa81f710e2023404482cf047622644f48097004a221400283db140a286c5399135033617dc08a81b704222aa20fbc097000a2a520fac0970bea001453941e5812e00944a28871011202344ed81270383001404b41ad835a27c404b8089011a07044cc81e3147a06944398a19059d07061b789f1012e01040f28a3d034a226c77781c082db05b400241e5812e27c43c2804103ca291c364879d145a251444c81c10c6a17d451941e583ca017c51e92db138227c40f189991d8a079604b81f503ca0b340fb41e59472290c0f289451132) (q (ReplayFast.packedGroup 6 0x472c22c8e2a8053010437b871b005207ea065cc5d17be4bcc71340bb8176034404980410dc6389a05dc00504a608ec96d804101b61b8c7028c5d2362333a047d5f51c3d013e027808f0e3e013c04780bb0306032a068c3d313120102065c14b023e017205dc12f0e3e0246012814a811f013c047812f2c35023e027936d1b3e023cadb805b0e2a0a945428b710aa2281a047d36d02ca367c6b195b70faa4ed46ff83e100b61c54668808f1a42284c1f2807d31862244449816b11525442047c02f1e6647ccbf183fb186102061f08d84809f4db405d80811b3e4a2c9b68be11ac60cac54f816902ca38a41218cd106ba5584ae798b5111222141f183e907ce1e94482887512321fd445390a305a2257414c80cb011e1c1439587491c5e19549c286d90c72013a047c7930f9225e43d6836704a9020605d816902ca06840408091011e25f46af804119921b5439580d90d86388a047c0050476010494d872b1be20a64047409192fa010436a80d11abe332419580d90d86388c858926706fe37dc242848104d60a640d283e312f2024470c93172b8e627a0d2d29f2cad0246048879313020c244bc87c908f243943d781b881b300243c2832b12fa2a4c1d591b10fe6534c3ce909f12be08f418583e9022a25144a7851310e222b44ae81e901b2207443682a3262e0244c0440d180820014556890b0476436414c9267011f023c6488ccb035a0342047c1a5236221cc36190a31ac102060b2873b00ba34f419581c100ce02047328c9d0df219846cc823b049e098493787930e5617f493383e30f9e53dc04790ea838334f4195805d04da36543ea80410df250ea0d6c7830f021f746fc41a182ca2ed40d68bd90342019c3618bdb0f261cac1a641a1800a0984127823b03421e744a2888503820dea0d6c0bb26da024c5c293b5179a27649888a6315b906863c28b8482d34db40b281a1035a05a45f08e291a42358c121832b138e33420d6d36d02ca06840b481ad12fa357c68e835f038a019c36188e51c4507164be814b30d21f543ce915316ae045481941ad97b22e540d68a1d135a2f6a0d6c6c917ba2efc32a85f7198e105a0b4d209047606b45f08d211ac60cac31b81691c5d06b60b48040834305945da8d3d19f20cac0d0823b138e32720d0d36d136e367a05dc16526da02ec6cf81ad19f20d7c02e87d707b635e4002823b06ea22342fb894f0f66331c0d041ad80ba4db46cf87d707ea0f3c3d986f9000a4ddcb1d40bb8fae02ec0d683f5079e4824127963b08c24a6c9bb41ad81760714002823b049e05a40d691b1199a31fc5c280050476093c0d691b102d20af41ed87d705361ecc343901f239a222443a95591959071690481691c5e08ec690835f17c2473431b8883064646d4bb083e30cfe56da0b4c24f0df219840b4929a838304542329218835b019c70286f90cc205a61778dfc817702ec7148169035a07045a98a0b029505a603386c302d2388a0e0ccc906ba1e143eb94d30f3a04544a1888f224a4bfc6fb85c7027e44bc1f187cb0bf227ac2d141ad8ee61dfc3c98cc903de388a05dc02519a20d745f082430fae5584a12888911061e9448c91b50f2605a471780991a420fd4b0588630f9214cc0f09037017505a63c987d70e560dfc93387c909020fd485f4165a6da4b6c62f8c2d02ca4a2c0128c5682cb4b6c9b68c5f02d2307c0b2832b16ea1c7c62b81918126060e4b180408173241c05c416d8126365c0204169a5b6019c36486c302d2315c62c8793069905969b692db18be05943c28c0282cb002496d936d18be1e744a788ad185a257c84f85130e0a307c4e681650812101406c81c5061618e486d41658a6a15040b24169a5b6019c361872b18b1059666392db001e464462581651152251c3ce90b70d92019450f846518ad059696d957d183d052e70c85f71b99049e7828ce9058e3f62086c445098a49b402b80a510aa489c88b40e78fae0cec1a58739018a18943e640c98c465c143e640a98f9a419432640638fae2c6403180c4812f1494747408f8b563a0a046d09b1c71022e10887e32846128c1ef40899b4e04b2021c009008501f603e8b58808f1c6c3e9804680fb426cbce400980fa25140478097011602a406487850f3a1b0c36783b30012022420f87e51339022600480a9012e032403e89450f0a1e7436183b30d92022c047841f1355002605480970012032403e89450f0a1e7436183b30d9e1b24453808f065610141f1808900ba18448588aa9313e2a1a044c097001201f406480a9128a4b6c044808d262e21cc3c2879d0d9e023c0d2816c8193022c04780c9140a3bbc4c9809700fa25140738a03313e27ec0548009030607b489e896881cf023c0648a050df2022c06fc3d52465032696d89b9015201f44a2808f012e002420080932a821b241d992f31b2e264a054c08b011e025c0548a0d0dee03245029775012503260548a0d00fa2514047809700be280cc4f89fb01920f8cc4140c9815201f4506808f0012229c2028323030902a604b800900fa25143c2879d011e100405483b30d8e037c064805d030a3cd41a481fa8193025c03e89450f0a1e74045808f1cca381407380c881bf025c03e894501520eccaa0808f25b62b0c00b8959000a26cc11d81648153025c03e808b1122023c05492db083e1cac1bf80171366) (ReplayFast.packedGroup 6 0xae8168297051e3f8490e90bf1e22478480d400d8016437c01287d706a20cfc209800d1fc229140d8803f0ee61dd405e90ab04ee6354010802b006602841d6947b173d02f6149828d1909003696d800d04f2104c1a8802521be1e943eb81b1018e02f4022400b804a437c3d28a5d25b636d40058351082606c4061800d04f20a1c00086990192030410282011c8e124c03784cf28663cc2064c3510fae098c81b80ff1361030e0058413067e0d4486f80250f4a1f5c06190ab052602f400187cd01fe3b22061ca450ee2104c3eb8085017b07f413140858f9a42cc37a4033a4220324bbf400b804a297486f98cd1226002c14b828f243a42fc782812705863c2a005ca5d21be00cc037810525b60094489800b04760dec441888f010a34cc1af80250fae0f6c106842519c606c41f1912f1c1d021686f92db00160094489806f04760dec441888f1112241408298cd0f4a1f5c35e89851a6e11441af83db2576109467698c11c2d00ce52e90df1b6a4b6c10b8213010a06c414a8297044e5fec06191fd001a3d942498aea804b0094002824f16361a1c0a54025804a02f4019811682931f2c29987c882331f243e6969509ca0462073c52f307902f609780bd0c3653a205ec03301520fd41ef817301c62752054c2110fae19fc0a48619015101ee293842a80cf0c4c5974063a39a54cc6414033a5b60574012815900f6187c031803300ce154c3cd8945110a426cac580e680230044193406387b6018c04dc7d70179018e03d909b0c46297404d856507b6189430f81590fae3f6c0a48263018a40dc3e484250ee61ecc0b2806309d211e4372801906420a0c138843507a250cc91d4165a82217c20a4d0372ef9026e03d83db0c3e05740ac909b0fae4b6c05a820d06a25df43e280250aa62c6c3e186fb313221743cf8945110a05249e785e70332501437a859d013604c40de414988f206dc08a80e7aa562b4c056407ba5b60574012815900f6039c0a4820d0166426c1ed87d7026a135481b98992efa0f8c889906b0f6606246cd885d0f3e251444c816b02d1052607387d71fb640843e687731aba098a073c4e7263a62c203dc72f030605740b68159004a019c03d87730efe1e543c980330f36251448a88990fae05942f589c309ae052449f83e30192039c96881a32ef901ee0c1816d00ce1f5c3e594fd0e0a01ec1f1802502ba056484d8fdb041a0274c02811510fe02546418d0b0f0a0d743ce8945129622143fa837930ea08ec4918d30830700940ac909b02fb4b6c645416d82b21f5c0b68703218505b60ac802502ba4b6c2ba85eb02ca065492d84d502da4fac2968ce709da1f04bcb8db082db05640ae816503124b6c012806721361f5c1cf87cd00660f8c3cd9113128a226449f8169a48e301a0b2c5ed16be17bc2c0923882bb426c0ae825507ea1f5c0b2816907ea1f5c39890372be6098a0b4c625033a55120aec3f50fae05740b2c96b0f9105761a28f0d0fae270c94187bf036505663eb80050aea430c3438586829334c469694071a5d047e3e9875b0f9236843e340c781fe124a036c11f018e01b43e986fd0292565ca28815d06aa1d8c074966a8093118c0244149aeca031c036872300be1f4c37e94512f26219c922815d06aa1d6c3b1825f01d21284988815902910576a2d872d1d465ffc062411f8fba031e35380c7023e1f4c37e97932a9205742ba87b30be215d40d5858882bb031c37e87d30ec6017cb9980e90eb61ca40ae8c970cca59aa0aec05f018e1bf43e987630e965ccc059806d2f265d94bc79597159e255c7998bc282b35e4c8c786650d12489c34540c78dfa01b4bc980c70262048444f8c97244e1a22063c0c70dfa05740ac81b482bb4a3407092c50d21056608f806d0dfa0574bc984ed0fa650ec0ac8588818f1f4c37e806d018e05763e98727226e4ad2036c11f2eca05743c6805f00d905763b886fd2f261a2c08f8da32489047e38d8a83023d02fe05f80c307ee1ca4b4a414b83a61632004c00922f104e6004813881a300248bd40af801202ba05dccf5012902ae793817d00f90246add8c58811f61e492d40778a7e30f2027c04f00ee023c9b68e30811f013c03b8091011e01749b686f71d121e9438d815d13e6061436990cf21b235a4855804505161342048c04f00ee023c02e809126da1bfc3e98e2f1c522f8405595b70aae160c985953f01761864063875d0e422b44072925c81774b6c62f87730b0e16246688451022a0d74aa940ab89e656da048c04f00ee023c02e936d077656da047c05f0d4e392c6ca407780ee023cbb2809100be17fc02e4077811e0ae401280771c4d023e96d80bb0156317468f82b901a2023cc34814b1c4e0594121818317bd05968e58e2b02da23920a5c00504764734446894f03c903466e980db00ce4b6c68f80d10306032a068cdd325b63174002823b239a036c4469869276502ae0b292db02d202ac62b805f2c3102ae0b480ab1a3a017cbb540ab81a205a4055823b000a052a055c169239a220c44691b5129e06846638e190f3a02ac03341a1a39a220c8da8169008202acadc41698126034679a8040817702ec06882b902cb01746bc805f131d036e2fb8e1e81a3034402080db023f017c0fd40db81a201de002823b25b6317466780772361034696d802918ba2f7c713811b0486)))) (q (q (ReplayFast.packedGroup 6 0x41ae804f15c22f442b6912f00260f8c3088bec809f01749da802500821f540d389d9070654cc3c2879f129e22b44a288991286426c00089a3009e014468b88e50ada004c6964051804a1e6402e93b500821f540d389d92622426c00083d514b600d42fa8dc11bca04fc3678f78809f426cbfa403b8d9e596a01bc5f30001009e362805c8033172c02e4001a6da009c98f80011992013c00c80370d8e1e0496d879d128a2404a3c8c3d006e013c00c87810d8e1e744a2890128f2009c52592f3177d00de013801914964b6c02780370d9a259c5ed92f318b100de0008027263e3322000c02700324c7c01b8041000200ec55d8e2280770004013801914964b6c02786cd12ce02448d88c588003009c00c80370082296c1ea871b1496013c24a86930d8e03dc01d809319de27643b893110d420a648558051000228a4038889b00ee39ec85684551a0d01de0138a4b25b600dcbee8ba680e3006402786c72b6200ee0138019006e010452d83d50f0a292c98f92db18ae357c5ec8d1d06be46c41f28b1122a609044a08a8b02ae03d401d4027804e006401b8040804f006496d8081004e389c03880cb0d9a013a038c02707c21bec6e9923301b5009e045801901024b6c01b804f004e307c0388b7501860cacc34807712bd01c601b92db07c21bec91980b8804f0064054808b006e4bcc01380c7174d009e00c80a901164bcc0428245047e031c038804f092a0064c3489d90faa4ed43ce8add179a57645df89451296250c4a780270a7e115448088c50fea449445696cb322a19ec25f845303d60ca45ed87690a3a04e4b4e8134818f0f8437d9233012502a60458019010200dc6af80a91a3a031c1f086fb2466045a063cbd9065633243c283e50fe502a696d8c57006e357c36a8019007a2f6406c8cc881170064367804e810b006404091b10d063322040c085003101c6b608bd6806f009400cd2db18be00647148dd52b6e00dc02793b508aa37fc0388be113b2090c03e85c5068638c4365853f033e527c1918d6304225182038d5b7276a37fc6ea80191c52013c22a84950faa00dc1ea923325b6317cadf833d0df638c403e8e2f0d961954a0b8e9911fe1c14383888f0f4a25e466883e314dd00de04080071bfe33443c583e125b6317c690835f2b6e375400c8e29153e013c52592330faa115471886fb14261b2c717807d09b61954a0b85c50ade15c474c810911fe2db4385870900e200dc447823f07da0342040c04f1baa0064714845525b6317c5f082431a420d7cadb8b6d264e1b2c3608e2f1c621c643d2401980321c040404019a5b6317c5f080191a420324718808b1ac6031c668408b809e125400c80c91c6256dc298808b01524a1c071817281532f846908e2f0536487410887d71baa013c29f92db18be458c4e48173016a038415d867f1d3a3ed41f1828502c6004403e40198192013c24a801907ea000c06780a91d760952054c9c90151033e2af928701510066668804f07aa006412a93b502fe37fc01a807d262204fc2e28f748033375400c85f71c41032602f95b6818f0cac1f297a7112e271cae784051c5e0a6411d8e291156242cae98e65222e38ba061cb750236315a05ece3302362f92053c69901b9028e35e81c680bb4db402e40a1911221d4067405d80ba002c050405d80ba0284042c6f92b2e021437c81de81434d7c84d8ab0813f0554724409b85121a2a042c2610009012e1b4990c807f002c01ec2af07aa1bec01f82f305e20d1c12c803c807f0f5404e809f007b06bc0cb8193014d00ce0079275012900ae5cc8d31065633ca00cc6f901bd004e892888f06ba5e7c09f83970d3a1692006c8832abd002e012804080070844001800b00260fd43eb81132c15002e00382548007000c9ff8003001a084c012800b00f900363c987d70e561f24208840d07ea04d43338b190146483a005c0030f261f5c39587c9082210345228135163224f4580803d041a05543c987d70e561f241fa8135004a06c490786bb0cad000e01287d700060e94208800d041a08440fe82630f92002cb6c90e08017000c1d280250422002c6618cda802725ac83b400b80060e9401287a504221f5c52e801906ba002c6f990c30df21bec6f398b51795002e00183a5004a0e8c03e813f03d21e94006821108221f5c10681fd04c61f342fc8a5d0032051c20c841d0016188c4d3809b0af6004c7b38f9300561cfc7c8402b9c8a393c5fd85c128be5582009c35d30ce00cc1eb400b80060e9401283a300fa04fc3d2800d042210443eb820d03fa098c3e487cd14ba00641ae8771028e439400593470c0603fc37c86fb010a42ac0159867002600ce2a098b51c7100ae0df8f928033009496d826e801b000c1d2802508221f5c2ee92a72b6d002e3eb81188007000c88b800b001a1f949c9400d80061be4acb97f108360a52005c0030df2565cbf887d71d7e084c556800b052a0cfc20990b30f99002e0018ebf1216085c88b86612c6a0a1c0bb89132646352a001c02521be1e943eb800b068a1bec97c83f707f2128407281b11fb6098cc6d827700060064073400b804a437c3d28a5d0daa4b6c200800b001a244c816802b00660a5490e804b1e2209a41c280cd043a406c9fa8864806708ec816827d044e42fc75a92e12036034c9fa886516f62fcc5fd82252849) (q (ReplayFast.packedGroup 6 0x2002c005001600244b18028801300a41f08a3f002a002401281170126444cbb9885d00161bec2a9879f128a253c4428899115a022c031823b25224e92012c029147e002408b8025005218d4020402980124a2c0058085022e0fc401483d5026d00a694580850012045cbb9802900d2002c012808d0d8602442fb88e51bc10246004928b0052021403481172ee60234361911301262d6c66980bd03521574700408d8012444c89681170aea02344a2894b129e22143fa88ad114a0242049c02500123282048c02525b6002488280ad2de2308a046c0090f421e7442e836509a90226119808880530094014408b801205f2042c085007502262638292810b17d494589d9004a00243cc8b39262232c43ea93b5188231b46e040798e36047a028c11501010026028800880cb4c94000405989121df2004c025001100d62f58000805717cc040400980f2046c0048035056600ac121897d2aea048c1ba888d129e27649da806511ca42dc708402b8012016403c811b0f324b6c4ec909b276a1f540329311000231040154083a0d60002040d323000101e604987990012276484d93b50faa000403293111882020a004c0350ce60024159809321362e0c0ec953f0a5621142c3403581260f543cc80790ce64b6c919909b276a000401a800905664c4437b8065010200ac97980838bea2e046368bbc8057590c3ce89450bea00ac6368c3a81034ed433986c908b204f46368bf080cb19cc96d8009213601941ca92f312fa11645b3407993b204a408e8001023617ccaf040779b92344c65c81791891000e0018fac80d72a6c6f385f5011a0002030d0870001013e121818e807f17d401dd09b000100de3c598a880271954882888910ea0d7c121808927f90016004800b000a118c2358f832fb60022002c00924f20014004d2db0012024c0128041002604a4027402b97fe19f45c040138012024c84d8001004a01043ea81a7276a004c02e86cd0bea0c5c01587a112ce0d0c4a289431812076444280370ca639ec228858b022a03c401d8c1117fe06a461d403b8cfa060201bcbc525e6310a015c00901264ed401d87b1006a00dc0048093276a1f543cc80252622017436680411ef200ac333813524ce1844395879321d649dc223953b164100ae02e80090d9a1e640128093276a0c5c3d089430faa4c44604802b0ca639ec8e58451047600fc1ec858b0ad61dcc3f886e706e23834827403f80ba04c40a080f9268100de0048093276a0c5c01280410faa069c3cc9311006d00ee0048799004a024c9da831700821f540d39311287600de472981e8057370c59d813f1965004e004809321360004004809300ba1b3401280410f3200fc0998131024204a4988806100d601dc647899f0f362514442802b08aa004c01d8585014a00da009cc8f0f3625144428901012601041a1801280ef4aec5818b9108923e647cd866d0f2e607c1a18b9a80d74ed45bc4037801200943cc931100ba1b34c0f98b3191e00da01dc12902661b3495d803a80c30024028c025032100fe96d803e809f44ec4b9820b2b820ef419e8ed90eee11fc0298e15036e1bcc8888649056a044201fc05d004a002401f80008077323c01d403f81264bfc64786cd00821f540d389d900772de401bc79b128a22142fa802b991a306cab08ba2802752844728c25175a558464a4009804a017496d80091926308c3c2835d002635942e4802b1e9a356a015c0250012324c3c2805d002635942e492db0f3e252c462804100562c7c09485f3000204749928451010635bc36390a91a9d00ae2c7879902aa4c447264013804a002464992db18460d74020805d0056426c9da89d90002356c58f8b79027e004c6b796f50c21004e2b687850d8e004c203402b804a00246498799000e0f8419e8d5b006a4c446368b1e80130024015909b193100ae9d28009804a1e6402086d500ba1e14027800900560f9401b806b0f3e44a4672951b128a250c4a7829900c2070c44c888f115a491cbe6840501f609ac17d82230602035c058886910d647048c6918302e200ec0aa8145015e11c42d0403ba6221adc525981e806f001c89e86b72a464df2015c009009e00ac0038be317324e1c01b402b8012013c3c280250f324b6c035879f128a22140158115024204a489a814f2622313c63680648057444c01f811d093900260278785004a010402e82c100a244f4094806b0f3e25144a58899118a00243e98ac115762e0c0ec858708a211fc0158d17012a34b436390a91a1500ae1f2951b2cc2491a004c785004a4b6c0278051227a01ac3cf894f115a251444c88850252055402e800907560f944d1803b081e005a004c05d0f0a01ac3cf894b0fea250c447894f115a0b0400485f30002047405d802b2bae34c2004ce01001e2a9471b835d0d9e587c857895d01e60f9c29c854700110146027878525b6548c3cf8945129e2264456805100ca2d6c7a09533022a268c2c68079031a00da028c785004a013ca91879f0082017402882c100ee1f4c560812a80ef252c3fa80771bae38dc29f967680ef253c45685f72cca3792038d5851af501460128799009e548c988805118da3112028d03b013d013e01292db00821f549da81a713b2013c62780650352014460a404f8f0a009402e93b500821f540d389d907061e7c4a1888f2136) (ReplayFast.packedGroup 6 0x3a40368031242a2a3c02a406d849e2f9a02ac06f26220152033c00d002e1194027806f28de158a00bc08500d6005c07b84c508be01bc2ac84cb009e3e0c4ec82730d6a031c10883db0fc601b4a748067012d031e9888ba0810b01ac00b808501ed005e00b804f0b3201ba042c04f098a0f74265806f076a44ec097827304964c441494017801a4a1c9069181002e0034042806f000e0cf4063815300fa432c07f4017a5b64604035800d01a6005c0278451010a0d749939267005101be006855f098a119c02783dd00dd035e2fb80ae80df013c233845f098a039c2c4806f24ce49b2037c0df02061e4cb38803080bf00342af404fa6da013c006805f00d6028c06e405f88ca157a027d0cd08a2017c2ab8465020a4db406d806b25b6035c051835d009e559406c8007018e0434613807d00de4c4409f83771eea3dbc44185912be1043688585f5001244ea027c90325b601ac06b80db00de013c09780d8820b017c232855726da01ac051808480bf4db402f40ff81f604fc7c381111cf1017e06d8063004e017c07ac03f0151018e06d806300d5015686580ed221201f402a8eb10222412c291843d1f9643dc97f92c30ae603d4bfc85ad0202041c21d82332635015686580ed221201f407f810f1d56148c21e8fcb21ee4bfc2b980f52ff216b4080810d006a3ab4bad805481eb19043228c3481db442403e80ed21963ad48318113168e059c0b0904f0c823cdc7bc8523087a43dc8338585020204340d19057006a17847d340eda0ba03b475a810520c503b682e910900fa327c07280ed20c6192460e81170b5a413a076d05d01da413c08b906281db5c34a379846803b00740048577023603b408c80f520ad046e290863c8233570409484cb030d03d6076801d0af2002403e80f52082307207acfa70bc2419cc098c1c81db046c076801d001215e407a807d0416039a07ac155029a3cdc7bc815b20c503b600e8577001204a40d18fa7023603b42a886410c7a419c2f09056803b162489d807d003a05bc7bc858720c6132c0b08eb481db03b410d80f50a4a046207acfa70106419c2f090570a4215ec52e80f4823703040ff8119801a15ea00ed13b00fa16240908c1d2082604c00e80830182419c7d385e120ae434431e40698f2653f401a873500d1017625f805c822f127c02e4113894e0172088c4a900b9043e252805c8213151402e41058972017207fc4bd00b903ee2e2805c81f311cc02e40f78d96017207ac5d909dd00062f7800081bf17c400040cf832a0002066c4e9000103263068000817f189400040ab8c46000204cc19b0001022e2c0800080f3003423a406d825e1132023c0b10bea17dc000909b001d00e62fa80b0806f0234058891f017100be22a805c801b00bc0068ad6805f4db401b80290dee292c01780390ee201e201cc6a100725d8c0c240398dee1c6c37684e70d42011c3e982b1007248bc31290bd1ce2566201cc6a105621bdc38d86ed00721f0c2f294048073297452c402f949600dc014871b0dee1f4c0958cef0ee21a84376803900da00bc8648f2309d61d7c91780c126d501b600682b7065e4d1c9174039801a3e2c05f8f29219100de96d80ab1496037c0648f89149601b40358243011600e406d800d0fa601f49fe8375264e222444188751232223c07a829b0132404c35c891b0f2a13f434b80af006e02ea04cc243239a22244418919236a0d7c04c40c9801a032404885f70175032607b80cf263e292c01c80db001a1cec047806b01f20324035865b01f60004ac080f904860a6c1af88731136245c48d97770ab65d84b5f9013019a062c1f591b881f7090c1af85752b22226c48b855b2452404a07cca651d9903de00680f481170d7c1ae808a81eb03ac04640df801a023a067d2db0157003406f408f812a17dc05c40758c3e000201cd235158e225405580cf011e2c640e683f50fa61c8407a879324b600e457e875d173a14944e788fb00fa4b6c4b0815106fa01d43b640ab8fa61c8406780ab0dfe1d6a07ac6fd0eb502ae0678895011e1c843ae80ab03e60c6cb708675098a5e32055c00d019e1f4c73588950e421d7438b808f04aa0ffa01cc721019e1d7444a808f24b6003496d823501ee00e407a8297052a1a041138331259a02aa07bc75d03e60c6c7a996e081eb1c5c4e740cf811e496c06786232179033e0069235019d003684d800126da00fc9da80af0ada3b1405c92db0162017c035800d00521954b6680ba801b279c38d8f590dee00fc84d800126da017c03592db261e02c405780b90ada02ec121800d2fde535c67783b91ad100369b6879301b657c400640f38f161dba078c0b1048602e2073c5d9019d038e0cc800080ef21bc0004005800a01da035c00500d50386002865681570014055407d800a01f206fc00504dd037600283d681b700143d240d9800a130a06bc0050761034e002964681a3001419c40cf800a56da065c005156903260028a48818f001470b40c3800a382205ec0051ad902ee0028cb8817300145e540b1800a3122057c0051b9102b60028d56815300146f9409f800a377a04ac00517d5024e0028e448123001466d408d800a344a045c005191102160028cec80d32c2c27640638d820172020d88d021d00a6014800521362a72014c00507e500962f68000801752d400040098aea))) (q (ReplayFast.packedGroup 6 0x5c11d80a12399005e3ea80010756284c003984308d601f4057931101763944ac94015804600ea001c03b00020eac96d806b11ca036c05185f5006d000600a80010076000a000d2db0072006c00a8007003a0134001803d07aa00a400080db0e0e196c2fa8055251602b40138073125e24aa000c01f0bf2006c00a80010006005c022801d07aa00f400385f5003202bc107856d13b20154945807d2622054405680fb01760cac356813f022a47447b1401f802a013400f80db0f26014a00fc01b002a005c02680290002000c02283d5000e17d405780bb0ada0d7402589d900aa176c03e931102a24fb200dc00d009d00663ea879328de2ca406283fb0f9100163ea8005008100060008015811a00fc075400b81be59e4012400587460012003c00b002a03540038063227a072400d4007800e0064005801525764b6c7b54019a5b6035400a801f001a14d400c89d501a1006689e800725fe5f4406a93110016003403e801f00d6005408a8019276a019a00cc1090032034c7ef401f803e4ed400a805e803f002c00a8feb0092007c97f92bb21320294845811302f63b5a00fc0d5001601ac00a857300fa417498892db000a006c016801f00ae00bc01a92a11f22426400c815b000e019a02bc0d5001601ac00a843f003e00bc83e4049a27a035482e9311000a039a00fc0d525b6002c035800701e1006e00580151721002e97f92bb0242006c005913d001a007c37c8b1b01aa01f400a9311276a012200fc0d5227a01f400a800d00164ed400f93110093157c00680d100ad007e06a8015001a4ed409081310092001c068855f113e44f403e800b0ae6161c231803100ae007c03082312bbd01861488351067e5d9c99e8ea31e3d007e0438283016a007c37587752679015e7b9905902c2057c75790f51f7501260038ec68017015c3d8804900c244f43d78101002a0354bad92412542030430b80830c7a0034005406180ae0354a53405780ae44f49204057a2ea02cc0ee8007281900569da87dd0ae6161c97f80d5002a15cc3ca807101ce1e5422f80570ae6018403a85b50b62041c96a808880cf025476f800e80ab2384002405380022dfc12a404d807a1be400b404b8cb65324a03403d807a000a022c0b303fe064ca07403da5b6003401d804f00020f5401e80fd00d60074023803f015a02ecae796c507c6013201ec00d1071007600080b90bea000400e803d0132002404180df0b0e0324aff401d87aa0264004843507aa026400e804b164a48ea01ec001011d007604580cd01bd005e1ea92330007000412a80e707aa026400480df009610d40668f828003000c1fe83fb07ea00341ea80170f7a007400390c5000200f412681b9310e61b498882df1d1a048407083cd0a5614bc0eb845f1f4900f600e80528003001c00e801700060ff401e88ed0132000201ec0e7015500061fd893d000e0ff401e86d5000223b4062800901ca037cb29953915d50076001801707f6007430c8a06803b000c1fa800107f60ff400b87bd003a4c4430a8e5f00fa18643e183d515aa031404e9805281206e409883c103aa01540a18b60803b082c56a833c802f01143ea9391000e011400183f5002e007202ac06b00c63de4822802f017604fc057401d8b0e1dcc5bf4017a6224e2400b801d01d9011607380768007000c1ea8055054e011416c82d7246601b403383d501ce026405581d080db015402282d907aa48cc3ba80530791019e3e5806d0f9d011602a82a7053200f496d8047000201ac1ea806f000e011404c83c90ef60d6c3ba802501be1f2405580bf09ae1eb406292ef013a245c17a81bb22420dca022c04500ce1f32022c0e712f21f5430d8619140e2b5406d90ab067a4d3c988804480df015414c800100d600f432a92db008e1c1436d891700de026400385f500e702ec46f80ae80df01b401e8055054e1b541ea83c90eea1f2c0a4807900de02fc3d98b2905be0b74ab3820701ca4c4414b406f81ce1ecc50382df2acd01b61ea87d50f7201b41e4877b01ce0092036c7d500a50156000806b007a195496d804707aa0f2c1e391f301321dec3ba805500cf1f5407340558f9617e42fa80bb000e02bc89d83b50ada1e2c49b807d01f6238c88c405381ce026201ec03d0051013e2fa80a8804317d4056400187aa1c0491980e70001002e2af80d10042414a000d2db008e3bbc01483d50132524400080ab017e1ef43dc87b507960f2414c82a70ef60d6c3bc80c501be027426b95392ca606ec83c985b022a036c11d83790cb65532000c09907aa000400580250eee112c38081d704ca5a04347400181320002002d4e921c601cc96d807d0076185410883db0cfe51841f18004809b184406d40058bea0012011c5f50171007e2328c9f01ca02cca22846308d6007c01181b5037a62743d8877d2b2e3b0a011c46508c611ac2c2922726ae1e9a00fd63508ca327c07280b7016a11ac973944521960a0c144809b222e1eb43d895ff057608e43d18029262210a4ab3944d1336073c0ba87c5003e0e2c36b4021a0b617847d1401f993e02dcc23838b01c2034414182892112403c97b9117014d005e9b6804f001a01bc00b8021003e008c233804d00ae014c9618fcb00ce5e1c02a4067a50e361c33487732fb201ec3584017802e013cc278e1508ca118c037806701de) (q (ReplayFast.packedGroup 5 0x4b6c058835f001a000c31680a9001e045488280e71112220c0048905111e161c2288465017601ac897991507c6006c06d400580024b6c00880b1001a000c31680a900fa1704003855f01a2002c004808100a2340c2c38121220a114444488c5000a036c3c98ee102163e3c09f80ba802317dc001400f800617dc0038003000202b4057800b001202ec16a913b00f9002e31680e6800b03e4013805c8007000c00680f50125000e00580052926000c014800500164b6c00b800100d6004458c8793001e0d141af87d70756002403482bf017e02ac062809d05d608ec8044011800600a4002800b00d604bc04f801501b5003e002800b025e039a005c005000600a4005803b266201ac2fa865500761f5496d8001075602c4056835f000e284c057807d0ada03cc05d400b800e030c04f85f50012000496d800f075600140018029001a0044035801501b61e4c0098705003e002c01794171212223400e400b8012016c00c845f0016038c9b282330061007e38280f700b6006422f8f8317fa08cc35940198b16016409097bd024a60b2009c00300524b6c00083ab013e0034002800701860044035801501b619542fa800f06be004c07b805b00321b6448b9121003b014488240198f2617d400484d709f6037c01a9327019e038c055823b201a423c78d822f05d627bc746831d0ce9004e32a80130e8a29e449684fb1db9005638386bd027624b44b780138a0213da008ca3f309e034406d87070cb61e1c07c80270b3625ba002c003005200040028011017a0254195829b112e0242008c03b004600a4000829b007617d405697d7017500163eb80030052000496d8005001e02541af80190026036c04883db00360f8cbb0889b1126005403e83a30022082403f4015a25e005200dc7930fae492c3e480bf03962ca2009c0190006004c00280290002025496d800f06be1c1c32d812d278e04540c480092eda002a00cc00501cd005600380c2800b00041d580048027000496d8003005200340358703249e003c06580950086004a001c001002a000c05e80190102001c06192db001e0454094910500fa220c44798c30121006607380038faa069c0014017825e003a00ad3c9000700041d592db00061f5c00a835f01fa025400b806b316a090c06d91cd0f261cac333941f11061f24048888f236a0f8c01982990dea0d9c5858f2d0a561ec40618fdb2702626403e401780061f5c37c90c28007000c00ad2db008d000e0008003012a02f4195801700d6090c00a4017812a0cac88b8001047600564e38090800700ec0108003002a00ec00083ab11ca036c2fa80070fca02bc486802701f2) (ReplayFast.packedGroup 1 0x9b68003000e035c00787d700020f6c58d820902524184002806514564d2419340058be6000a000c011000601f4002802b0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40370 : (runProg 6 (evenMask 217) (s40370,get4 s40370 0) p40370).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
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
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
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
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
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
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h64 h69 h78 h84 h91 h102 h106 h108 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s40370 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3353,(R (R Z7593 u28 28) u108 108),(R u1 Z3 1)⟩,⟨Z790,(R Z4342 u91 91),Z790,Z790⟩,⟨Z1606,(R Z5318 u91 91),Z1606,Z1606⟩,⟨Z2408,Z5796,Z2408,Z2408⟩⟩,⟨⟨Z185,Z3550,(R (R Z7813 u108 108) u116 116),Z185⟩,⟨(R u84 Z1002 84),Z4590,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1794,(R Z5424 u91 91),Z1794,Z1794⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6775 u108 108),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u65 Z415 65),Z3776,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1141 7),(R Z4804 u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u46 Z1935 46),Z5529,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u126 Z2816 126),(R Z6961 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z595 u108 108),Z4026,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R Z1337 u122 122),(R (R Z5211 u91 91) u102 102),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u121 Z2126 121),(R Z5659 u102 102),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3020 57),(R Z7263 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3412,(R Z7669 u108 108),(R u65 Z22 65)⟩,⟨(R u1 Z817 1),Z4406,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1652,Z5345,Z1652,Z1652⟩,⟨Z2440,Z5821,Z2440,Z2440⟩⟩,⟨⟨(R (R Z296 u69 69) u102 102),Z3606,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨Z1047,Z4642,Z1047,Z1047⟩,⟨Z1824,(R Z5448 u91 91),Z1824,Z1824⟩,⟨Z2634,(R Z6827 u116 116),Z2634,Z2634⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z3820,(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨Z1177,(R Z4838 u102 102),Z1177,Z1177⟩,⟨(R u71 Z2007 71),Z5564,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u127 Z2856 127),(R Z7043 u28 28),(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R Z651 u69 69),(R Z4211 u102 102),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u84 Z1435 84),Z5235,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2210,Z5687,Z2210,Z2210⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7322 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3445,(R Z7740 u28 28),(R u1 Z43 1)⟩,⟨Z881,Z4451,Z881,Z881⟩,⟨(R u65 Z1694 65),(R Z5367 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2489,Z5847,Z2489,Z2489⟩⟩,⟨⟨(R u71 Z331 71),Z3649,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1076,Z4682,Z1076,Z1076⟩,⟨Z1842,(R Z5476 u91 91),Z1842,Z1842⟩,⟨Z2669,(R Z6859 u108 108),Z2669,Z2669⟩⟩,⟨⟨Z512,Z3854,Z512,Z512⟩,⟨(R u84 Z1215 84),(R Z4857 u102 102),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2044,Z5592,Z2044,Z2044⟩,⟨Z2888,(R Z7167 u108 108),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z707 7),Z4263,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1485,(R Z5261 u102 102),Z1485,Z1485⟩,⟨Z2249,(R Z5719 u102 102),Z2249,Z2249⟩,⟨(R u127 Z3255 127),(R (R Z7451 u28 28) u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3505,(R (R Z7763 u28 28) u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z906 84),Z4498,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1741,Z5397,Z1741,Z1741⟩,⟨(R u121 Z2538 121),(R Z6738 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z363 71),Z3718,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1114,Z4778,Z1114,Z1114⟩,⟨Z1897,(R Z5496 u91 91),Z1897,Z1897⟩,⟨Z2748,(R Z6883 u116 116),Z2748,Z2748⟩⟩,⟨⟨Z555,Z3955,Z555,Z555⟩,⟨(R u57 Z1248 57),Z4886,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2078 u102 102),Z5627,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R Z2929 u116 116),Z7231,(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R u71 Z746 71),Z4299,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5290,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2310,(R Z5738 u102 102),Z2310,Z2310⟩,⟨(R u126 Z3305 126),(R (R Z7529 u28 28) u116 116),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3372,(R Z7608 u108 108),(R u1 Z7 1)⟩,⟨(R u78 Z796 78),(R Z4354 u91 91),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5323 u91 91),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2426 u63 63),Z5800,(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3568,(R Z7823 u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1010 84),Z4602,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1805,(R Z5429 u91 91),Z1805,Z1805⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z6789 u108 108),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z424 65),Z3783,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1148 7),(R Z4809 u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z1947 u54 54),(R Z5535 u102 102),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨Z2828,(R Z6980 u116 116),Z2828,Z2828⟩⟩,⟨⟨Z599,Z4034,Z599,Z599⟩,⟨Z1352,(R Z5217 u91 91),Z1352,Z1352⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),Z5673,(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨(R u57 Z3033 57),Z7275,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3420,(R (R Z7683 u108 108) u116 116),(R u65 Z27 65)⟩,⟨(R u65 Z843 65),Z4422,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1656,(R Z5352 u102 102),Z1656,Z1656⟩,⟨(R u127 Z2446 127),Z5826,(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨(R u7 Z314 7),Z3616,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1053,Z4651,Z1053,Z1053⟩,⟨Z1828,(R Z5452 u91 91),Z1828,Z1828⟩,⟨Z2655,(R Z6839 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z3825,(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨Z1191,Z4843,Z1191,Z1191⟩,⟨(R u71 Z2016 71),Z5569,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u127 Z2860 127),(R Z7078 u108 108),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u78 Z683 78),Z4227,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1443 u91 91),Z5240,(R Z1443 u91 91),(R Z1443 u91 91)⟩,⟨Z2228,Z5691,Z2228,Z2228⟩,⟨(R (R (R Z3121 u108 108) u116 116) u122 122),(R Z7373 u108 108),(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R (R Z3121 u108 108) u116 116) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3469,(R Z7749 u28 28),(R u65 Z63 65)⟩,⟨(R Z887 u20 20),Z4461,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1701 65),(R Z5371 u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2502 u108 108) u110 110),Z5854,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩⟩,⟨⟨(R u7 Z335 7),Z3661,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1088,Z4695,Z1088,Z1088⟩,⟨Z1851,(R Z5482 u91 91),Z1851,Z1851⟩,⟨Z2677,(R Z6865 u108 108),Z2677,Z2677⟩⟩,⟨⟨Z523,Z3861,Z523,Z523⟩,⟨(R u84 Z1221 84),Z4871,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2052,(R Z5599 u102 102),Z2052,Z2052⟩,⟨(R (R Z2902 u54 54) u64 64),Z7188,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4271 u102 102),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1496 u125 125),(R Z5265 u102 102),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2259,(R Z5723 u102 102),Z2259,Z2259⟩,⟨(R u127 (R Z3259 u125 125) 127),(R Z7470 u108 108),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3521,(R (R Z7768 u28 28) u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨Z915,(R Z4522 u102 102),Z915,Z915⟩,⟨Z1754,Z5401,Z1754,Z1754⟩,⟨(R u121 Z2547 121),Z6745,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z367 71),Z3729,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1121,(R Z4784 u91 91),Z1121,Z1121⟩,⟨Z1914,(R Z5503 u91 91),Z1914,Z1914⟩,⟨Z2761,(R Z6915 u116 116),Z2761,Z2761⟩⟩,⟨⟨Z564,(R Z3991 u91 91),Z564,Z564⟩,⟨(R u121 Z1279 121),Z4892,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2082 u102 102),Z5634,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u57 Z2945 57),(R Z7244 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z758,Z4307,Z758,Z758⟩,⟨Z1559,Z5295,Z1559,Z1559⟩,⟨Z2336,(R Z5743 u102 102),Z2336,Z2336⟩,⟨Z3319,(R Z7557 u108 108),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3378,(R Z7627 u108 108),(R u1 Z13 1)⟩,⟨(R u78 Z800 78),Z4371,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1638,(R Z5329 u102 102),Z1638,Z1638⟩,⟨Z2431,Z5808,Z2431,Z2431⟩⟩,⟨⟨Z247,Z3574,(R Z7829 u108 108),Z247⟩,⟨(R (R u84 Z1019 84) u116 116),Z4622,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1816,(R Z5435 u91 91),Z1816,Z1816⟩,⟨(R (R Z2612 u116 116) u122 122),Z6807,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z431 65),Z3800,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1163 71),Z4817,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1986 7),(R Z5539 u102 102),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2838,(R (R Z6999 u28 28) u116 116),Z2838,Z2838⟩⟩,⟨⟨(R u78 Z626 78),Z4191,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R Z1362 u28 28),Z5223,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2191,Z5677,Z2191,Z2191⟩,⟨(R u121 Z3047 121),(R Z7285 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3427,(R Z7714 u108 108),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z851 65),Z4438,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1663 1),Z5357,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2461,Z5835,Z2461,Z2461⟩⟩,⟨⟨(R u71 Z319 71),Z3633,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1062,Z4662,Z1062,Z1062⟩,⟨Z1832,(R (R Z5458 u91 91) u102 102),Z1832,Z1832⟩,⟨(R Z2660 u116 116),(R (R Z6844 u28 28) u108 108),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u106 (R u78 Z484 78) 106),Z3829,(R u106 (R u78 Z484 78) 106),(R u106 (R u78 Z484 78) 106)⟩,⟨(R Z1203 u20 20),Z4847,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2022 71),Z5574,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u127 Z2865 127),(R Z7130 u28 28),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u78 Z692 78),Z4239,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5247 u102 102),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2236 u108 108),Z5696,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u126 Z3208 126),Z7418,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3475,(R Z7753 u28 28),(R u65 Z67 65)⟩,⟨Z895,Z4478,Z895,Z895⟩,⟨Z1712,Z5386,Z1712,Z1712⟩,⟨Z2507,Z5863,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z339 7),Z3677,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z4703,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z5486 u91 91),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R Z2690 u20 20),(R Z6870 u108 108),(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨(R Z544 u91 91),Z3866,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u84 Z1225 84),Z4876,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2061,(R Z5603 u102 102),Z2061,Z2061⟩,⟨Z2913,(R Z7198 u108 108),Z2913,Z2913⟩⟩,⟨⟨(R u7 Z723 7),Z4283,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 Z1533 126),Z5279,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R Z2264 u42 42),(R Z5728 u102 102),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R (R Z7484 u108 108) u116 116),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩⟩,⟨⟨⟨Z159,Z3528,(R Z7787 u108 108),Z159⟩,⟨(R u84 Z944 84),(R Z4530 u102 102),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1770,Z5406,Z1770,Z1770⟩,⟨Z2556,Z6752,Z2556,Z2556⟩⟩,⟨⟨Z386,Z3752,Z386,Z386⟩,⟨Z1126,Z4790,Z1126,Z1126⟩,⟨(R (R Z1922 u69 69) u102 102),Z5514,(R (R Z1922 u69 69) u102 102),(R (R Z1922 u69 69) u102 102)⟩,⟨(R Z2769 u125 125),(R Z6930 u116 116),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z574,Z3999,Z574,Z574⟩,⟨Z1296,Z5196,Z1296,Z1296⟩,⟨(R u57 Z2099 57),Z5639,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2955 121),(R Z7251 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z780 u14 14),(R Z4319 u91 91),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1581,Z5300,Z1581,Z1581⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5748 u102 102),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3327,(R Z7568 u28 28),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3385,(R (R Z7648 u28 28) u108 108),(R u1 Z17 1)⟩,⟨Z804,Z4398,Z804,Z804⟩,⟨Z1644,Z5340,Z1644,Z1644⟩,⟨(R u127 Z2435 127),Z5817,(R u127 Z2435 127),(R u127 Z2435 127)⟩⟩,⟨⟨(R Z271 u14 14),Z3591,(R (R Z7844 u108 108) u116 116),(R Z271 u14 14)⟩,⟨Z1023,Z4631,Z1023,Z1023⟩,⟨Z1820,(R (R Z5443 u91 91) u102 102),Z1820,Z1820⟩,⟨Z2623,(R Z6816 u116 116),Z2623,Z2623⟩⟩,⟨⟨(R Z461 u14 14),Z3806,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u71 Z1171 71),Z4826,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1993 7),Z5555,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2852,(R Z7027 u108 108),Z2852,Z2852⟩⟩,⟨⟨(R u78 Z632 78),Z4203,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1366 u28 28),Z5229,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2200,Z5682,Z2200,Z2200⟩,⟨Z3071,(R Z7289 u108 108),Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3437,(R Z7734 u28 28),(R u1 Z39 1)⟩,⟨Z859,Z4443,Z859,Z859⟩,⟨(R u1 Z1674 1),Z5361,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u46 Z2469 46),Z5841,(R u46 Z2469 46),(R u46 Z2469 46)⟩⟩,⟨⟨(R u71 Z327 71),Z3642,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1072 u69 69),Z4667,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1836,(R (R Z5462 u91 91) u102 102),Z1836,Z1836⟩,⟨(R Z2664 u116 116),Z6849,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z497,Z3835,Z497,Z497⟩,⟨(R u84 Z1209 84),(R Z4853 u102 102),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2036,(R Z5587 u102 102),Z2036,Z2036⟩,⟨Z2874,(R Z7141 u108 108),Z2874,Z2874⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z4255 u91 91),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1475,Z5252,Z1475,Z1475⟩,⟨(R Z2240 u108 108),Z5703,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3245 127),(R Z7447 u28 28),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3493,(R (R Z7759 u28 28) u108 108),(R u65 Z71 65)⟩,⟨(R u84 Z902 84),Z4486,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1735,Z5392,Z1735,Z1735⟩,⟨(R u57 Z2516 57),(R Z6729 u116 116),(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u7 Z343 7),Z3692,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1106,(R Z4773 u102 102),Z1106,Z1106⟩,⟨Z1873,(R Z5491 u91 91),Z1873,Z1873⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6878 u108 108),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z548,Z3911,Z548,Z548⟩,⟨Z1232,Z4881,Z1232,Z1232⟩,⟨Z2074,Z5618,Z2074,Z2074⟩,⟨(R Z2925 u116 116),Z7220,(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R u71 Z739 71),Z4290,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u126 Z1541 126),Z5286,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2295,(R Z5733 u102 102),Z2295,Z2295⟩,⟨(R u126 Z3301 126),(R Z7512 u28 28),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3545,(R Z7801 u116 116),(R Z165 u20 20)⟩,⟨(R u84 Z997 84),(R Z4538 u102 102),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1788,Z5415,Z1788,Z1788⟩,⟨Z2576,(R Z6760 u108 108),Z2576,Z2576⟩⟩,⟨⟨(R u1 Z396 1),Z3757,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1132 7),Z4794,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1928,Z5524,Z1928,Z1928⟩,⟨(R u126 Z2803 126),(R Z6944 u116 116),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z584,Z4018,Z584,Z584⟩,⟨(R (R Z1312 u28 28) u58 58),Z5205,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5655 u102 102),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2962 121),(R (R Z7255 u28 28) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z784 u14 14),(R Z4334 u91 91),(R Z784 u14 14),(R Z784 u14 14)⟩,⟨(R u127 Z1589 127),Z5305,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2401,Z5791,Z2401,Z2401⟩,⟨Z3339,(R Z7589 u28 28),Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3355,(R Z7594 u28 28),(R u1 Z4 1)⟩,⟨Z791,(R Z4343 u91 91),Z791,Z791⟩,⟨Z1614,(R Z5319 u91 91),Z1614,Z1614⟩,⟨Z2412,Z5797,Z2412,Z2412⟩⟩,⟨⟨(R u84 Z186 84),Z3563,(R Z7814 u108 108),(R u84 Z186 84)⟩,⟨(R u84 Z1004 84),Z4594,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1796,(R Z5425 u91 91),Z1796,Z1796⟩,⟨Z2592,(R Z6777 u116 116),Z2592,Z2592⟩⟩,⟨⟨(R u65 Z418 65),Z3778,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1143 7),(R Z4805 u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1937,Z5530,Z1937,Z1937⟩,⟨(R Z2821 u102 102),Z6965,(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨(R Z596 u108 108),Z4027,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R Z1338 u122 122),(R Z5213 u91 91),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u121 Z2128 121),(R Z5660 u102 102),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3021 57),(R Z7268 u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3413,(R Z7671 u116 116),(R u65 Z23 65)⟩,⟨(R u1 Z823 1),Z4410,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1653,Z5346,Z1653,Z1653⟩,⟨(R u127 Z2441 127),Z5823,(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨(R u7 Z304 7),Z3613,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1049,Z4643,Z1049,Z1049⟩,⟨Z1825,(R Z5449 u91 91),Z1825,Z1825⟩,⟨Z2635,Z6832,Z2635,Z2635⟩⟩,⟨⟨(R u106 Z476 106),Z3821,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1182,Z4840,Z1182,Z1182⟩,⟨(R u71 Z2010 71),Z5566,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2857,Z7046,Z2857,Z2857⟩⟩,⟨⟨(R u78 Z679 78),Z4218,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u84 Z1437 84),(R Z5236 u102 102),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2212,Z5688,Z2212,Z2212⟩,⟨(R (R (R Z3118 u108 108) u116 116) u122 122),(R Z7357 u28 28),(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3446,(R (R Z7744 u28 28) u108 108),(R u1 Z44 1)⟩,⟨Z882,Z4455,Z882,Z882⟩,⟨(R u65 Z1695 65),(R Z5368 u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2490,Z5848,Z2490,Z2490⟩⟩,⟨⟨(R u71 Z332 71),Z3651,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1077,Z4683,Z1077,Z1077⟩,⟨Z1844,(R Z5477 u91 91),Z1844,Z1844⟩,⟨Z2671,(R Z6861 u116 116),Z2671,Z2671⟩⟩,⟨⟨Z514,Z3858,Z514,Z514⟩,⟨Z1217,Z4868,Z1217,Z1217⟩,⟨Z2046,Z5593,Z2046,Z2046⟩,⟨Z2897,(R (R Z7168 u108 108) u116 116),Z2897,Z2897⟩⟩,⟨⟨(R u7 Z710 7),Z4266,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1487,(R Z5262 u102 102),Z1487,Z1487⟩,⟨Z2250,(R Z5720 u102 102),Z2250,Z2250⟩,⟨(R u127 Z3256 127),(R Z7452 u28 28),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3506,(R (R (R Z7764 u28 28) u108 108) u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨Z907,Z4502,Z907,Z907⟩,⟨(R u106 Z1746 106),Z5398,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u121 Z2541 121),Z6741,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z364 71),Z3722,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1115,Z4779,Z1115,Z1115⟩,⟨Z1908,(R Z5497 u91 91),Z1908,Z1908⟩,⟨Z2749,Z6902,Z2749,Z2749⟩⟩,⟨⟨Z557,Z3982,Z557,Z557⟩,⟨(R u121 Z1268 121),Z4887,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2079 u102 102),Z5630,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R Z2930 u116 116),(R Z7238 u28 28),(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R u71 Z748 71),Z4302,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1553,Z5292,Z1553,Z1553⟩,⟨(R Z2321 u61 61),(R Z5739 u102 102),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u126 Z3306 126),(R Z7530 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3373,(R Z7614 u108 108),(R u1 Z9 1)⟩,⟨(R u78 Z797 78),(R Z4358 u91 91),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1633,(R Z5324 u91 91),Z1633,Z1633⟩,⟨Z2428,Z5802,Z2428,Z2428⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3569,(R Z7825 u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1013 84),Z4603,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1813,(R Z5431 u91 91),Z1813,Z1813⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z6791 u116 116),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z427 65),Z3784,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1149 7),(R Z4810 u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1977,(R Z5536 u102 102),Z1977,Z1977⟩,⟨Z2829,(R Z6982 u28 28),Z2829,Z2829⟩⟩,⟨⟨Z615,Z4038,Z615,Z615⟩,⟨Z1355,(R Z5218 u91 91),Z1355,Z1355⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z5674,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨(R u57 Z3034 57),(R Z7276 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3422,(R (R Z7693 u28 28) u108 108),(R u65 Z31 65)⟩,⟨(R u65 Z845 65),(R Z4426 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1657,Z5354,Z1657,Z1657⟩,⟨Z2449,Z5829,Z2449,Z2449⟩⟩,⟨⟨(R u7 Z315 7),Z3617,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1054,Z4654,Z1054,Z1054⟩,⟨Z1829,(R (R Z5455 u91 91) u102 102),Z1829,Z1829⟩,⟨Z2656,(R Z6841 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u106 Z481 106),Z3826,(R u106 Z481 106),(R u106 Z481 106)⟩,⟨Z1197,Z4844,Z1197,Z1197⟩,⟨(R u71 Z2018 71),Z5570,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u127 Z2862 127),(R Z7097 u28 28),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u78 Z684 78),Z4231,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1447,Z5241,Z1447,Z1447⟩,⟨Z2232,Z5693,Z2232,Z2232⟩,⟨(R (R (R Z3123 u108 108) u116 116) u122 122),(R Z7379 u108 108),(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R (R Z3123 u108 108) u116 116) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3470,(R (R Z7750 u28 28) u108 108),(R u65 Z64 65)⟩,⟨(R u84 Z891 84),Z4462,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1703 65),Z5382,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2503 u108 108) u110 110),Z5855,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩⟩,⟨⟨(R u7 Z336 7),Z3663,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4698,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1857,(R Z5483 u91 91),Z1857,Z1857⟩,⟨Z2678,Z6866,Z2678,Z2678⟩⟩,⟨⟨(R Z540 u91 91),Z3862,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1222,Z4872,Z1222,Z1222⟩,⟨Z2053,(R Z5600 u102 102),Z2053,Z2053⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z7192 u28 28),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z719 7),Z4278,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1497 u125 125),(R Z5266 u102 102),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2260,(R Z5725 u102 102),Z2260,Z2260⟩,⟨(R u127 (R Z3260 u125 125) 127),(R Z7472 u116 116),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3522,(R Z7772 u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨Z917,(R Z4523 u102 102),Z917,Z917⟩,⟨(R u106 Z1758 106),Z5403,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u121 Z2548 121),(R Z6746 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z368 71),Z3738,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1123,Z4786,Z1123,Z1123⟩,⟨(R (R Z1919 u69 69) u102 102),(R Z5504 u91 91),(R (R Z1919 u69 69) u102 102),(R (R Z1919 u69 69) u102 102)⟩,⟨Z2764,Z6916,Z2764,Z2764⟩⟩,⟨⟨(R Z569 u28 28),Z3994,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u121 Z1280 121),Z4895,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2083,Z5635,Z2083,Z2083⟩,⟨(R u57 Z2946 57),(R Z7248 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z775,(R Z4314 u91 91),Z775,Z775⟩,⟨Z1564,Z5296,Z1564,Z1564⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5744 u102 102),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3321,(R Z7559 u116 116),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3380,(R (R Z7628 u108 108) u116 116),(R u1 Z14 1)⟩,⟨Z801,Z4374,Z801,Z801⟩,⟨Z1640,Z5333,Z1640,Z1640⟩,⟨Z2432,Z5811,Z2432,Z2432⟩⟩,⟨⟨(R Z268 u14 14),Z3575,(R Z7830 u116 116),(R Z268 u14 14)⟩,⟨(R (R u84 Z1020 84) u116 116),Z4625,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1817,(R Z5437 u91 91),Z1817,Z1817⟩,⟨Z2613,(R Z6808 u28 28),Z2613,Z2613⟩⟩,⟨⟨Z436,Z3801,Z436,Z436⟩,⟨(R u71 Z1165 71),Z4818,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1987 7),(R Z5540 u102 102),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2848,Z7016,Z2848,Z2848⟩⟩,⟨⟨(R u78 Z628 78),(R Z4195 u91 91),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R Z1363 u28 28),(R Z5224 u102 102),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2194,Z5678,Z2194,Z2194⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7286,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3428,(R Z7716 u116 116),(R u1 Z36 1)⟩,⟨(R u65 Z853 65),Z4439,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1666 1),Z5358,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2463,Z5838,Z2463,Z2463⟩⟩,⟨⟨(R u71 Z320 71),Z3635,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1064,Z4663,Z1064,Z1064⟩,⟨Z1833,(R (R Z5459 u91 91) u102 102),Z1833,Z1833⟩,⟨(R Z2661 u116 116),(R Z6845 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z3830,(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨(R Z1205 u20 20),(R Z4850 u102 102),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u71 Z2023 71),Z5575,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u127 Z2866 127),(R Z7132 u28 28),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u78 Z695 78),Z4243,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5249,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2237 u108 108),Z5698,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R Z7419 u108 108),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3488,(R Z7754 u28 28),(R u65 Z68 65)⟩,⟨Z897,Z4479,Z897,Z897⟩,⟨Z1715,Z5387,Z1715,Z1715⟩,⟨(R u57 Z2509 57),Z5866,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z340 7),Z3689,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1103,Z4714,Z1103,Z1103⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z5488 u91 91),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R Z2691 u20 20),(R Z6872 u116 116),(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R Z545 u91 91),Z3868,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u84 Z1226 84),Z4877,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2062,(R Z5604 u102 102),Z2062,Z2062⟩,⟨Z2914,Z7208,Z2914,Z2914⟩⟩,⟨⟨(R u7 Z725 7),Z4285,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 Z1535 126),Z5282,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2266 u42 42),(R Z5729 u102 102),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u127 (R u126 Z3292 126) 127),(R Z7491 u28 28),(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3530,(R (R Z7792 u108 108) u116 116),(R Z162 u20 20)⟩,⟨(R u84 Z947 84),(R Z4531 u102 102),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1773,Z5408,Z1773,Z1773⟩,⟨Z2560,Z6753,Z2560,Z2560⟩⟩,⟨⟨Z387,Z3753,Z387,Z387⟩,⟨Z1127,Z4791,Z1127,Z1127⟩,⟨(R Z1923 u69 69),Z5515,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R Z2770 u125 125),Z6934,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z575,Z4002,Z575,Z575⟩,⟨(R (R Z1309 u28 28) u30 30),(R Z5197 u102 102),(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5640,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2956 121),(R Z7252 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z781 u14 14),(R Z4322 u91 91),(R Z781 u14 14),(R Z781 u14 14)⟩,⟨Z1582,Z5301,Z1582,Z1582⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5750 u102 102),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3333,(R Z7578 u28 28),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3386,(R (R Z7650 u28 28) u116 116),(R u1 Z18 1)⟩,⟨Z809,Z4399,Z809,Z809⟩,⟨Z1646,(R Z5341 u102 102),Z1646,Z1646⟩,⟨(R u127 Z2437 127),Z5818,(R u127 Z2437 127),(R u127 Z2437 127)⟩⟩,⟨⟨(R u78 Z284 78),Z3593,(R (R Z7849 u108 108) u116 116),(R u78 Z284 78)⟩,⟨Z1032,Z4634,Z1032,Z1032⟩,⟨Z1821,(R Z5445 u91 91),Z1821,Z1821⟩,⟨Z2626,Z6822,Z2626,Z2626⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z3808,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u71 Z1172 71),Z4829,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1995 7),Z5559,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u127 Z2853 127),(R (R Z7032 u108 108) u116 116),(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u78 Z635 78),Z4206,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u84 Z1431 84),Z5231,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2202,Z5683,Z2202,Z2202⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7290 u116 116),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3439,(R Z7736 u28 28),(R u1 Z40 1)⟩,⟨Z864,Z4446,Z864,Z864⟩,⟨(R u1 Z1675 1),(R Z5364 u102 102),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2472,Z5843,Z2472,Z2472⟩⟩,⟨⟨(R u71 Z328 71),Z3644,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1073 u69 69),Z4674,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z1837,(R Z5473 u91 91),Z1837,Z1837⟩,⟨Z2665,(R Z6852 u108 108),Z2665,Z2665⟩⟩,⟨⟨Z499,Z3837,Z499,Z499⟩,⟨Z1210,(R Z4854 u102 102),Z1210,Z1210⟩,⟨Z2038,Z5589,Z2038,Z2038⟩,⟨Z2878,(R Z7154 u108 108),Z2878,Z2878⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4258,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1476,Z5256,Z1476,Z1476⟩,⟨Z2241,Z5705,Z2241,Z2241⟩,⟨(R u127 Z3246 127),(R Z7448 u28 28),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨Z87,Z3498,(R Z7760 u28 28),Z87⟩,⟨(R u84 Z903 84),Z4490,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1736 u42 42),Z5393,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u57 Z2518 57),Z6731,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z344 7),Z3694,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1108,Z4775,Z1108,Z1108⟩,⟨Z1879,(R Z5492 u91 91),Z1879,Z1879⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z6879 u108 108) u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z550,Z3927,Z550,Z550⟩,⟨Z1235,Z4883,Z1235,Z1235⟩,⟨Z2075,Z5619,Z2075,Z2075⟩,⟨(R Z2926 u116 116),Z7222,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u71 Z740 71),Z4291,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5287,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u46 Z2297 46),(R Z5734 u102 102),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨(R u126 Z3302 126),(R Z7524 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3546,(R Z7808 u108 108),(R Z166 u20 20)⟩,⟨(R u84 Z998 84),(R Z4543 u102 102),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1789,(R Z5419 u91 91),Z1789,Z1789⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6762 u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u1 Z398 1),Z3762,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1135 7),Z4796,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u46 Z1929 46),Z5525,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u126 Z2807 126),Z6945,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z586,Z4021,Z586,Z586⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5206,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2121 121),(R Z5656 u102 102),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2963 121),(R Z7256 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u78 Z785 78),(R Z4335 u91 91),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u127 Z1594 127),Z5310,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2402,Z5792,Z2402,Z2402⟩,⟨Z3341,(R Z7590 u28 28),Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3357,(R (R Z7595 u28 28) u116 116),(R u1 Z5 1)⟩,⟨Z794,(R Z4347 u91 91),Z794,Z794⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5320 u91 91),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2423,Z5798,Z2423,Z2423⟩⟩,⟨⟨(R u84 Z187 84),Z3564,(R Z7819 u108 108),(R u84 Z187 84)⟩,⟨(R u84 Z1007 84),Z4598,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1797,(R Z5427 u91 91),Z1797,Z1797⟩,⟨Z2596,(R Z6783 u28 28),Z2596,Z2596⟩⟩,⟨⟨(R u65 Z421 65),Z3780,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1145 7),(R Z4806 u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u46 Z1939 46),(R Z5533 u102 102),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z2825,(R Z6972 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R Z597 u108 108),Z4030,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R Z1339 u122 122),(R Z5214 u91 91),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u106 Z2171 106),(R Z5661 u102 102),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z3022 57),Z7273,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3415,(R Z7674 u108 108),(R u65 Z25 65)⟩,⟨(R u1 Z828 1),Z4411,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1654,Z5347,Z1654,Z1654⟩,⟨(R u127 Z2443 127),Z5824,(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨(R u7 Z305 7),Z3614,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1050,Z4649,Z1050,Z1050⟩,⟨Z1826,(R Z5450 u91 91),Z1826,Z1826⟩,⟨Z2651,(R Z6835 u108 108),Z2651,Z2651⟩⟩,⟨⟨(R u78 Z477 78),Z3823,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1184,Z4841,Z1184,Z1184⟩,⟨(R u71 Z2012 71),Z5567,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2858,(R Z7049 u108 108),Z2858,Z2858⟩⟩,⟨⟨(R u78 Z680 78),Z4223,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u84 Z1438 84),Z5238,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2213,Z5689,Z2213,Z2213⟩,⟨(R (R Z3119 u116 116) u122 122),(R (R Z7358 u28 28) u108 108),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3447,(R (R Z7746 u28 28) u116 116),(R u1 Z45 1)⟩,⟨Z884,Z4458,Z884,Z884⟩,⟨(R u65 Z1698 65),(R Z5369 u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2500,Z5850,Z2500,Z2500⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3656,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1079,Z4686,Z1079,Z1079⟩,⟨Z1845,(R Z5478 u91 91),Z1845,Z1845⟩,⟨Z2672,Z6863,Z2672,Z2672⟩⟩,⟨⟨Z515,Z3859,Z515,Z515⟩,⟨(R u84 Z1219 84),Z4869,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2047,Z5595,Z2047,Z2047⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7178 u28 28),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z713 7),Z4267,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1490,(R Z5263 u102 102),Z1490,Z1490⟩,⟨Z2251,(R Z5721 u102 102),Z2251,Z2251⟩,⟨(R u127 Z3257 127),(R Z7464 u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3517,(R (R Z7765 u28 28) u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨Z909,Z4506,Z909,Z909⟩,⟨(R u106 Z1752 106),Z5399,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u121 Z2542 121),Z6743,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z365 71),Z3725,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1118,Z4781,Z1118,Z1118⟩,⟨Z1909,(R Z5499 u91 91),Z1909,Z1909⟩,⟨Z2755,Z6910,Z2755,Z2755⟩⟩,⟨⟨Z559,Z3986,Z559,Z559⟩,⟨(R u121 Z1270 121),Z4889,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2080 u102 102),Z5632,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u57 Z2939 57),Z7241,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z749 71),Z4303,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1554,Z5293,Z1554,Z1554⟩,⟨Z2332,(R Z5740 u102 102),Z2332,Z2332⟩,⟨Z3317,(R Z7542 u108 108),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3375,(R Z7616 u116 116),(R u1 Z11 1)⟩,⟨(R u78 Z798 78),(R Z4359 u91 91),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1635,(R Z5325 u91 91),Z1635,Z1635⟩,⟨Z2429,Z5804,Z2429,Z2429⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3570,(R Z7827 u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1017 84),Z4611,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1814,(R (R Z5432 u91 91) u102 102),Z1814,Z1814⟩,⟨(R (R Z2610 u116 116) u122 122),Z6799,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z428 65),Z3789,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1158 71),Z4814,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1981 7),(R Z5537 u102 102),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2831,(R Z6996 u28 28),Z2831,Z2831⟩⟩,⟨⟨(R Z620 u14 14),Z4039,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1358,(R Z5219 u91 91),Z1358,Z1358⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),Z5675,(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7277,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3424,(R (R Z7695 u28 28) u116 116),(R u65 Z32 65)⟩,⟨(R u65 Z847 65),(R Z4427 u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1658,Z5355,Z1658,Z1658⟩,⟨Z2454,Z5830,Z2454,Z2454⟩⟩,⟨⟨(R u7 Z316 7),Z3619,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1056,Z4655,Z1056,Z1056⟩,⟨Z1830,(R (R Z5456 u91 91) u102 102),Z1830,Z1830⟩,⟨Z2657,(R Z6842 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u106 Z482 106),Z3827,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1198,Z4845,Z1198,Z1198⟩,⟨(R u71 Z2019 71),Z5572,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2863,(R Z7103 u108 108),Z2863,Z2863⟩⟩,⟨⟨(R u78 Z689 78),Z4234,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1461,Z5242,Z1461,Z1461⟩,⟨Z2233,Z5694,Z2233,Z2233⟩,⟨(R u126 Z3201 126),(R (R Z7393 u108 108) u116 116),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3471,(R Z7751 u28 28),(R u65 Z65 65)⟩,⟨(R u84 Z892 84),(R Z4470 u102 102),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1704 65),Z5383,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2504 u110 110),Z5857,(R Z2504 u110 110),(R Z2504 u110 110)⟩⟩,⟨⟨(R u7 Z337 7),Z3671,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4699,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z5484 u91 91),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨Z2680,(R Z6867 u116 116),Z2680,Z2680⟩⟩,⟨⟨Z541,Z3863,Z541,Z541⟩,⟨Z1223,Z4873,Z1223,Z1223⟩,⟨Z2055,(R Z5601 u102 102),Z2055,Z2055⟩,⟨Z2907,Z7195,Z2907,Z2907⟩⟩,⟨⟨(R u7 Z720 7),Z4281,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1498 u125 125),Z5277,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2261,(R Z5726 u102 102),Z2261,Z2261⟩,⟨(R u127 (R Z3261 u125 125) 127),Z7478,(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3524,(R Z7778 u108 108),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z938 u20 20),(R Z4527 u102 102),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1761 u102 102),Z5404,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u121 Z2550 121),Z6749,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z369 71),Z3741,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1124,Z4787,Z1124,Z1124⟩,⟨(R (R Z1920 u69 69) u102 102),(R Z5506 u91 91),(R (R Z1920 u69 69) u102 102),(R (R Z1920 u69 69) u102 102)⟩,⟨(R Z2766 u125 125),Z6917,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R Z571 u28 28),Z3997,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R Z1282 u91 91),Z4899,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u57 Z2095 57),Z5636,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2947 57),(R Z7249 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z777,(R Z4315 u91 91),Z777,Z777⟩,⟨Z1565,Z5298,Z1565,Z1565⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5745 u102 102),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3323,(R Z7561 u108 108),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3382,(R Z7633 u28 28),(R u1 Z15 1)⟩,⟨Z802,(R Z4378 u102 102),Z802,Z802⟩,⟨Z1642,Z5334,Z1642,Z1642⟩,⟨(R u127 Z2433 127),Z5812,(R u127 Z2433 127),(R u127 Z2433 127)⟩⟩,⟨⟨(R Z269 u14 14),Z3579,(R Z7832 u116 116),(R Z269 u14 14)⟩,⟨(R (R u84 Z1021 84) u116 116),Z4627,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1818,(R Z5438 u91 91),Z1818,Z1818⟩,⟨Z2619,Z6811,Z2619,Z2619⟩⟩,⟨⟨Z440,Z3803,Z440,Z440⟩,⟨(R u71 Z1167 71),Z4819,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1990 7),Z5552,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2850 u63 63),(R Z7018 u108 108),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u78 Z629 78),Z4198,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R Z1364 u28 28),Z5227,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2196,Z5680,Z2196,Z2196⟩,⟨(R u127 (R u121 Z3056 121) 127),(R Z7287 u108 108),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3430,(R Z7723 u108 108),(R u1 Z37 1)⟩,⟨(R u65 Z854 65),Z4441,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1668 1),Z5359,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u46 Z2465 46),Z5839,(R u46 Z2465 46),(R u46 Z2465 46)⟩⟩,⟨⟨(R u71 Z321 71),Z3637,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1067,Z4665,Z1067,Z1067⟩,⟨Z1834,(R (R Z5460 u91 91) u102 102),Z1834,Z1834⟩,⟨(R Z2662 u116 116),(R (R Z6846 u28 28) u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z493,Z3832,Z493,Z493⟩,⟨Z1206,(R Z4851 u102 102),Z1206,Z1206⟩,⟨Z2030,Z5578,Z2030,Z2030⟩,⟨(R u127 Z2868 127),(R (R Z7133 u28 28) u108 108),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4246,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5250,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2238 u108 108),Z5699,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3243 127),Z7429,(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3489,(R (R Z7755 u28 28) u108 108),(R u65 Z69 65)⟩,⟨Z899,Z4482,Z899,Z899⟩,⟨Z1724,Z5390,Z1724,Z1724⟩,⟨(R u57 Z2512 57),Z6724,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z341 7),Z3690,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1104,Z4722,Z1104,Z1104⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z5489 u91 91),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨Z2719,(R Z6874 u108 108),Z2719,Z2719⟩⟩,⟨⟨Z546,Z3875,Z546,Z546⟩,⟨(R u84 Z1227 84),Z4879,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2064,(R Z5605 u102 102),Z2064,Z2064⟩,⟨Z2920,(R Z7211 u108 108),Z2920,Z2920⟩⟩,⟨⟨(R u71 Z733 71),Z4286,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u126 (R u78 Z1536 78) 126),Z5283,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨Z2267,(R Z5730 u102 102),Z2267,Z2267⟩,⟨(R u127 (R u126 Z3293 126) 127),(R Z7502 u28 28),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩⟩,⟨⟨⟨Z163,Z3531,Z7798,Z163⟩,⟨(R u84 Z950 84),(R Z4534 u102 102),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1782,Z5409,Z1782,Z1782⟩,⟨Z2564,(R Z6754 u28 28),Z2564,Z2564⟩⟩,⟨⟨(R u1 Z389 1),Z3754,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1128,Z4792,Z1128,Z1128⟩,⟨Z1925,(R Z5521 u102 102),Z1925,Z1925⟩,⟨(R Z2771 u125 125),Z6939,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z577,(R Z4006 u102 102),Z577,Z577⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5200,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5644,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 Z2957 121),(R (R Z7253 u28 28) u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z782 u14 14),(R (R Z4326 u91 91) u102 102),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u127 Z1583 127),Z5303,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z5789,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3335,Z7587,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3388,(R Z7663 u108 108),(R u65 Z19 65)⟩,⟨Z811,Z4402,Z811,Z811⟩,⟨Z1649,Z5343,Z1649,Z1649⟩,⟨Z2438,Z5819,Z2438,Z2438⟩⟩,⟨⟨(R u78 Z287 78),Z3594,(R (R Z7851 u108 108) u116 116),(R u78 Z287 78)⟩,⟨Z1044,Z4638,Z1044,Z1044⟩,⟨Z1822,(R Z5446 u91 91),Z1822,Z1822⟩,⟨Z2629,Z6824,Z2629,Z2629⟩⟩,⟨⟨(R u106 Z470 106),Z3809,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u71 Z1174 71),Z4831,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1996 7),Z5560,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2854,Z7038,Z2854,Z2854⟩⟩,⟨⟨Z641,Z4207,Z641,Z641⟩,⟨Z1432,Z5232,Z1432,Z1432⟩,⟨Z2204,Z5684,Z2204,Z2204⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7292 u116 116),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3441,(R (R Z7737 u28 28) u108 108),(R u1 Z41 1)⟩,⟨Z869,Z4447,Z869,Z869⟩,⟨(R u65 Z1689 65),(R Z5365 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2479 u64 64),Z5844,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z3645,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1074 u69 69),Z4675,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1838,(R Z5474 u91 91),Z1838,Z1838⟩,⟨Z2667,Z6856,Z2667,Z2667⟩⟩,⟨⟨Z500,Z3840,Z500,Z500⟩,⟨Z1212,(R Z4855 u102 102),Z1212,Z1212⟩,⟨Z2041,Z5590,Z2041,Z2041⟩,⟨Z2884,(R Z7156 u116 116),Z2884,Z2884⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4259,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1481,(R Z5259 u102 102),Z1481,Z1481⟩,⟨Z2247,(R Z5717 u102 102),Z2247,Z2247⟩,⟨(R u127 Z3247 127),(R (R Z7449 u28 28) u108 108),(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩⟩,⟨⟨⟨Z88,Z3500,(R (R Z7761 u28 28) u116 116),Z88⟩,⟨(R u84 Z904 84),Z4494,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1738 u42 42),Z5394,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u57 Z2524 57),Z6733,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u71 Z361 71),Z3696,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1109,Z4776,Z1109,Z1109⟩,⟨Z1893,(R Z5494 u91 91),Z1893,Z1893⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6880 u108 108),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z551,Z3939,Z551,Z551⟩,⟨(R u57 Z1239 57),Z4884,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2076,Z5625,Z2076,Z2076⟩,⟨(R Z2927 u116 116),(R Z7223 u108 108),(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R u71 Z742 71),Z4294,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 Z1544 126),Z5288,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u46 Z2299 46),(R Z5735 u102 102),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R u126 Z3303 126),(R Z7526 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3547,(R Z7810 u116 116),(R u84 Z183 84)⟩,⟨(R u84 Z999 84),(R Z4546 u102 102),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1790,(R (R Z5420 u91 91) u102 102),Z1790,Z1790⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6769 u28 28),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u1 Z402 1),Z3763,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u7 Z1137 7),(R Z4801 u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1931,Z5526,Z1931,Z1931⟩,⟨(R u126 Z2809 126),(R Z6949 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z593,Z4022,Z593,Z593⟩,⟨Z1326,(R Z5208 u91 91),Z1326,Z1326⟩,⟨(R u121 Z2123 121),(R Z5657 u102 102),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7258,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u78 Z787 78),(R Z4338 u91 91),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R u127 Z1595 127),(R Z5315 u91 91),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2403,Z5793,Z2403,Z2403⟩,⟨Z3351,(R Z7591 u28 28),Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3359,(R Z7596 u28 28),(R u1 Z6 1)⟩,⟨(R u78 Z795 78),(R Z4351 u91 91),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5321 u91 91),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2425 u63 63),Z5799,(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨Z189,Z3566,(R Z7821 u116 116),Z189⟩,⟨(R u84 Z1008 84),Z4599,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1799,(R Z5428 u91 91),Z1799,Z1799⟩,⟨Z2605,Z6786,Z2605,Z2605⟩⟩,⟨⟨(R u65 Z422 65),Z3782,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1146 7),(R Z4807 u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u46 Z1942 46),(R Z5534 u102 102),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z2826,(R Z6978 u108 108),Z2826,Z2826⟩⟩,⟨⟨(R Z598 u108 108),Z4031,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R Z1340 u122 122),(R Z5215 u91 91),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),Z5672,(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨(R u57 Z3032 57),(R Z7274 u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3417,(R Z7676 u116 116),(R u65 Z26 65)⟩,⟨(R u65 Z840 65),Z4421,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1655,Z5349,Z1655,Z1655⟩,⟨(R u127 Z2444 127),Z5825,(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨(R u7 Z306 7),Z3615,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1051,Z4650,Z1051,Z1051⟩,⟨Z1827,(R Z5451 u91 91),Z1827,Z1827⟩,⟨Z2652,(R Z6837 u116 116),Z2652,Z2652⟩⟩,⟨⟨(R u78 Z478 78),Z3824,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1186,Z4842,Z1186,Z1186⟩,⟨(R u71 Z2013 71),Z5568,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u127 Z2859 127),(R Z7072 u28 28),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u78 Z681 78),Z4226,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u84 Z1440 84),Z5239,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2226,Z5690,Z2226,Z2226⟩,⟨(R (R Z3120 u108 108) u122 122),(R (R Z7360 u28 28) u116 116),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3449,(R Z7747 u28 28),(R u65 Z62 65)⟩,⟨(R Z885 u20 20),Z4459,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1700 65),(R Z5370 u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2501 u108 108) u110 110),Z5853,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩⟩,⟨⟨Z334,Z3658,Z334,Z334⟩,⟨Z1082,Z4694,Z1082,Z1082⟩,⟨Z1848,(R Z5481 u91 91),Z1848,Z1848⟩,⟨Z2674,Z6864,Z2674,Z2674⟩⟩,⟨⟨Z519,Z3860,Z519,Z519⟩,⟨(R u84 Z1220 84),Z4870,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2049,Z5596,Z2049,Z2049⟩,⟨(R (R Z2900 u54 54) u64 64),Z7181,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4270 u102 102),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1495 u125 125),(R Z5264 u102 102),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2252,(R Z5722 u102 102),Z2252,Z2252⟩,⟨(R u127 (R Z3258 u125 125) 127),Z7465,(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3519,(R (R Z7766 u28 28) u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z910,(R Z4518 u102 102),Z910,Z910⟩,⟨(R u106 Z1753 106),Z5400,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u121 Z2544 121),(R Z6744 u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z366 71),Z3727,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1119,Z4782,Z1119,Z1119⟩,⟨Z1911,(R Z5500 u91 91),Z1911,Z1911⟩,⟨Z2757,(R Z6913 u108 108),Z2757,Z2757⟩⟩,⟨⟨Z561,(R Z3990 u91 91),Z561,Z561⟩,⟨(R u121 Z1271 121),Z4891,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2081,Z5633,Z2081,Z2081⟩,⟨(R u57 Z2941 57),Z7243,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z751 71),Z4306,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1558,Z5294,Z1558,Z1558⟩,⟨Z2334,(R Z5741 u102 102),Z2334,Z2334⟩,⟨Z3318,(R Z7548 u108 108),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3376,(R Z7623 u108 108),(R u1 Z12 1)⟩,⟨(R u78 Z799 78),(R Z4362 u91 91),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1637,Z5328,Z1637,Z1637⟩,⟨(R u127 Z2430 127),Z5805,(R u127 Z2430 127),(R u127 Z2430 127)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3572,(R (R Z7828 u108 108) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u84 Z1018 84) u116 116),Z4614,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1815,(R Z5434 u91 91),Z1815,Z1815⟩,⟨(R Z2611 u122 122),(R Z6802 u108 108),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u65 Z430 65),Z3793,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1161 71),(R Z4815 u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1984 7),(R Z5538 u102 102),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2832,(R (R Z6997 u28 28) u108 108),Z2832,Z2832⟩⟩,⟨⟨(R Z621 u14 14),Z4042,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1361,(R Z5220 u91 91),Z1361,Z1361⟩,⟨Z2189,Z5676,Z2189,Z2189⟩,⟨(R u121 Z3046 121),(R Z7283 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3425,(R Z7708 u108 108),(R u65 Z33 65)⟩,⟨(R u65 Z849 65),Z4434,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1659,Z5356,Z1659,Z1659⟩,⟨Z2459,Z5833,Z2459,Z2459⟩⟩,⟨⟨(R u7 Z317 7),Z3620,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1058,Z4658,Z1058,Z1058⟩,⟨Z1831,(R (R Z5457 u91 91) u102 102),Z1831,Z1831⟩,⟨Z2659,(R Z6843 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u78 Z483 78),Z3828,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1202,Z4846,Z1202,Z1202⟩,⟨(R u71 Z2021 71),Z5573,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2864,(R Z7128 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R u78 Z690 78),Z4235,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5243,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2234,Z5695,Z2234,Z2234⟩,⟨(R u126 Z3203 126),(R Z7413 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3472,(R (R Z7752 u28 28) u116 116),(R u65 Z66 65)⟩,⟨(R u84 Z894 84),Z4477,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1706,Z5384,Z1706,Z1706⟩,⟨(R (R Z2506 u108 108) u110 110),Z5860,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩⟩,⟨⟨(R u7 Z338 7),Z3672,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4702,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z1867 u116 116),(R Z5485 u91 91),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2683,Z6868,Z2683,Z2683⟩⟩,⟨⟨(R Z543 u91 91),Z3864,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1224,Z4874,Z1224,Z1224⟩,⟨Z2056,(R Z5602 u102 102),Z2056,Z2056⟩,⟨Z2908,Z7197,Z2908,Z2908⟩⟩,⟨⟨(R u7 Z722 7),Z4282,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 Z1530 126),Z5278,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2262,(R Z5727 u102 102),Z2262,Z2262⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7482,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨Z141,Z3527,(R Z7780 u116 116),Z141⟩,⟨(R Z940 u20 20),(R Z4529 u102 102),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1765,Z5405,Z1765,Z1765⟩,⟨(R u121 Z2551 121),Z6750,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z370 71),Z3750,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1125,(R Z4788 u102 102),Z1125,Z1125⟩,⟨(R (R Z1921 u69 69) u102 102),(R Z5510 u102 102),(R (R Z1921 u69 69) u102 102),(R (R Z1921 u69 69) u102 102)⟩,⟨(R Z2767 u125 125),Z6926,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z573,Z3998,Z573,Z573⟩,⟨Z1288,Z4901,Z1288,Z1288⟩,⟨(R u57 Z2097 57),Z5638,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7250 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z779 u14 14),(R Z4318 u91 91),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R Z1579 u63 63),Z5299,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5747 u102 102),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3326,(R (R Z7562 u108 108) u116 116),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3384,(R Z7641 u116 116),(R u1 Z16 1)⟩,⟨Z803,(R Z4379 u102 102),Z803,Z803⟩,⟨Z1643,Z5337,Z1643,Z1643⟩,⟨Z2434,Z5814,Z2434,Z2434⟩⟩,⟨⟨Z270,Z3589,(R (R Z7838 u108 108) u116 116),Z270⟩,⟨(R (R u84 Z1022 84) u116 116),Z4630,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1819,(R Z5439 u91 91),Z1819,Z1819⟩,⟨Z2620,(R Z6814 u108 108),Z2620,Z2620⟩⟩,⟨⟨Z443,Z3805,Z443,Z443⟩,⟨(R u71 Z1169 71),Z4822,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1992 7),Z5553,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2851 u63 63),(R Z7025 u116 116),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u78 Z631 78),Z4199,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1365 u28 28),Z5228,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2198,Z5681,Z2198,Z2198⟩,⟨(R u121 Z3058 121),(R (R Z7288 u108 108) u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3433,(R (R Z7728 u108 108) u116 116),(R u1 Z38 1)⟩,⟨(R u65 Z856 65),Z4442,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1672 1),Z5360,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u46 Z2467 46),Z5840,(R u46 Z2467 46),(R u46 Z2467 46)⟩⟩,⟨⟨(R u71 Z322 71),Z3641,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1070 u69 69),Z4666,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1835,(R (R Z5461 u91 91) u102 102),Z1835,Z1835⟩,⟨(R Z2663 u116 116),(R Z6847 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z496,Z3833,Z496,Z496⟩,⟨(R Z1207 u20 20),(R Z4852 u102 102),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2033,Z5584,Z2033,Z2033⟩,⟨(R u127 Z2869 127),(R (R Z7135 u28 28) u116 116),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z4254 u91 91),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R Z1473 u61 61),Z5251,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2239 u108 108),Z5700,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u127 Z3244 127),(R Z7446 u28 28),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3491,(R (R Z7757 u28 28) u116 116),(R u65 Z70 65)⟩,⟨(R u84 Z901 84),Z4485,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1734 u42 42),Z5391,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u57 Z2515 57),(R Z6727 u108 108),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u7 Z342 7),Z3691,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1105,Z4772,Z1105,Z1105⟩,⟨Z1871,(R Z5490 u91 91),Z1871,Z1871⟩,⟨Z2735,(R Z6876 u116 116),Z2735,Z2735⟩⟩,⟨⟨Z547,Z3881,Z547,Z547⟩,⟨Z1228,Z4880,Z1228,Z1228⟩,⟨Z2073,(R Z5606 u102 102),Z2073,Z2073⟩,⟨Z2924,(R Z7217 u28 28),Z2924,Z2924⟩⟩,⟨⟨(R u71 Z736 71),Z4287,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u126 Z1539 126),Z5285,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2268 u42 42),(R Z5732 u102 102),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7508 u108 108),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3534,(R Z7799 u108 108),(R Z164 u20 20)⟩,⟨(R Z969 u91 91),(R Z4535 u102 102),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1787,Z5410,Z1787,Z1787⟩,⟨Z2570,Z6757,Z2570,Z2570⟩⟩,⟨⟨(R u1 Z392 1),Z3756,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1129,Z4793,Z1129,Z1129⟩,⟨(R u46 Z1926 46),Z5523,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u126 Z2800 126),Z6941,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z583,Z4014,Z583,Z583⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5201,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5654 u102 102),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2961 121),(R Z7254 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z783,(R (R Z4327 u91 91) u102 102),Z783,Z783⟩,⟨(R u127 Z1588 127),Z5304,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z5790,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3337,(R Z7588 u28 28),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3390,(R Z7665 u116 116),(R u65 Z21 65)⟩,⟨(R u1 Z814 1),Z4403,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1650,Z5344,Z1650,Z1650⟩,⟨(R u127 Z2439 127),Z5820,(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨(R u78 Z290 78),Z3596,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1046,Z4641,Z1046,Z1046⟩,⟨Z1823,(R Z5447 u91 91),Z1823,Z1823⟩,⟨Z2632,(R Z6825 u108 108),Z2632,Z2632⟩⟩,⟨⟨(R u78 Z472 78),Z3818,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u71 Z1175 71),Z4832,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1997 7),Z5563,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2855,Z7042,Z2855,Z2855⟩⟩,⟨⟨Z644,(R Z4210 u102 102),Z644,Z644⟩,⟨(R u84 Z1434 84),Z5233,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2207,Z5685,Z2207,Z2207⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7302,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3443,(R (R Z7739 u28 28) u116 116),(R u1 Z42 1)⟩,⟨Z873,Z4450,Z873,Z873⟩,⟨(R u65 Z1692 65),(R Z5366 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2488,Z5845,Z2488,Z2488⟩⟩,⟨⟨(R u71 Z330 71),Z3647,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1075 u69 69),Z4679,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1839,(R Z5475 u91 91),Z1839,Z1839⟩,⟨Z2668,Z6858,Z2668,Z2668⟩⟩,⟨⟨Z503,Z3841,Z503,Z503⟩,⟨(R u84 Z1213 84),(R Z4856 u102 102),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2042,Z5591,Z2042,Z2042⟩,⟨Z2885,(R Z7163 u108 108),Z2885,Z2885⟩⟩,⟨⟨Z705,Z4262,Z705,Z705⟩,⟨Z1484,(R Z5260 u102 102),Z1484,Z1484⟩,⟨Z2248,(R Z5718 u102 102),Z2248,Z2248⟩,⟨(R u127 Z3254 127),(R Z7450 u28 28),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3501,(R Z7762 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z905 84),Z4495,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u106 Z1740 106),Z5395,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u121 Z2535 121),Z6737,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z362 71),Z3716,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1112,Z4777,Z1112,Z1112⟩,⟨Z1894,(R Z5495 u91 91),Z1894,Z1894⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6881 u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z553,Z3947,Z553,Z553⟩,⟨(R u57 Z1242 57),Z4885,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2077 u102 102),Z5626,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨Z2928,Z7224,Z2928,Z2928⟩⟩,⟨⟨(R u71 Z745 71),Z4295,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 (R u78 Z1545 78) 126),Z5289,(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨(R u46 Z2304 46),(R Z5736 u102 102),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R u126 Z3304 126),(R (R Z7527 u28 28) u108 108),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3548,(R Z7812 u108 108),(R u84 Z184 84)⟩,⟨(R u84 Z1001 84),(R Z4547 u102 102),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1791,(R Z5423 u91 91),Z1791,Z1791⟩,⟨(R (R Z2585 u54 54) u58 58),Z6772,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u1 Z405 1),Z3775,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u7 Z1139 7),(R (R Z4802 u91 91) u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u46 Z1933 46),Z5528,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u126 Z2813 126),(R Z6955 u108 108),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R Z594 u108 108),Z4023,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R Z1336 u122 122),(R Z5210 u91 91),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u121 Z2125 121),(R Z5658 u102 102),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3018,(R Z7261 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u78 Z788 78),(R Z4339 u91 91),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R Z1600 u91 91),(R (R Z5316 u91 91) u102 102),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2405,Z5794,Z2405,Z2405⟩,⟨Z3352,(R Z7592 u28 28),Z3352,Z3352⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40370 ok40370)
