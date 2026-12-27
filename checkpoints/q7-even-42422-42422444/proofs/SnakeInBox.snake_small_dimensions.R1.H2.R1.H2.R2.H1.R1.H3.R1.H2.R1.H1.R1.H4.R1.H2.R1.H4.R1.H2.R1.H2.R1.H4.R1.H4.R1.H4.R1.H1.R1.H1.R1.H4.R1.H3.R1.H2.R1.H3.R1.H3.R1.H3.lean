import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def s39048 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309863) (lf 57349) (lf 57349)) (node (lf 53330676293663) (lf 918817892639277080) (lf 53330676293663) (lf 53330676293663)) (node (lf 1613961) (lf 1117015860944044118) (lf 1613961) (lf 1613961)) (node (lf 131407143297191) (lf 828750302298767380) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1155085) (lf 3440993) (lf 1155085) (lf 1155085)) (node (lf 12416508069) (lf 1116978477548437532) (lf 12416508069) (lf 12416508069)) (node (lf 13893198023) (lf 1103478675124649996) (lf 13893198023) (lf 13893198023)) (node (lf 69826572574827) (lf 7453277323980437848090) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10134659219) (lf 85765396856843) (lf 10134659219) (lf 10134659219)) (node (lf 12819226791) (lf 1053962166686400564) (lf 12819226791) (lf 12819226791)) (node (lf 15101239449) (lf 1103496269055787046) (lf 15101239449) (lf 15101239449)) (node (lf 974931) (lf 1071978769453793374) (lf 974931) (lf 974931))) (node (node (lf 6789122479188201341064) (lf 1080980466318344203) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4765294659) (lf 1144037459110920256) (lf 4765294659) (lf 4765294659)) (node (lf 1843297) (lf 999900281473581064) (lf 1843297) (lf 1843297)) (lf 17249067257))) (node (node (node (lf 1204359) (lf 3309887) (lf 1204359) (lf 1204359)) (node (lf 123705863938201) (lf 1035911484024733720) (lf 123705863938201) (lf 123705863938201)) (node (lf 129206509478091) (lf 9372063002007264231514) (lf 129206509478091) (lf 129206509478091)) (node (lf 132506789404901) (lf 7305604289999667413014) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 385041) (lf 3391851) (lf 385041) (lf 385041)) (node (lf 15637881009) (lf 8855419025868775440412) (lf 15637881009) (lf 15637881009)) (node (lf 14027448525) (lf 1103466581167652886) (lf 14027448525) (lf 14027448525)) (node (lf 132507192090831) (lf 1071957877122252832) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 83418980840616371454885892) (lf 119852807651339) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16174686353) (lf 1080990361923141684) (lf 16174686353) (lf 16174686353)) (node (lf 121510733373595) (lf 134703731900490) (lf 121510733373595) (lf 121510733373595)) (lf 8523817079)) (node (node (lf 18143888236557) (lf 1053962166686400523) (lf 18143888236557) (lf 18143888236557)) (node (lf 55531042086981) (lf 8486457149184428113996) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101206689) (lf 7010429357724455305228) (lf 15101206689) (lf 15101206689)) (lf 3514795))) (node (node (node (lf 9463472261) (lf 3195211) (lf 9463472261) (lf 9463472261)) (node (lf 11476967587) (lf 8634103130781108699160) (lf 11476967587) (lf 11476967587)) (node (lf 1495239061920104516) (lf 9372026978707803340900) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16712081641) (lf 828753600967917590) (lf 16712081641) (lf 16712081641))) (node (node (lf 1433759) (lf 3359091) (lf 1433759) (lf 1433759)) (node (lf 15772016811) (lf 131948912050228) (lf 15772016811) (lf 15772016811)) (node (lf 1728595) (lf 1103472078994309146) (lf 1728595) (lf 1728595)) (node (lf 9372026984762365821102) (lf 1044936279760633894) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 84023517438318590189256710) (lf 112155286831115) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 135252682408102) (lf 1080976068271767616) (lf 135252682408102) (lf 135252682408102)) (node (lf 14832804045) (lf 1103512764549021776) (lf 14832804045) (lf 14832804045)) (lf 25233924200)) (node (node (lf 121506840682645) (lf 7822122132363240767512) (lf 121506840682645) (lf 121506840682645)) (node (lf 15369674949) (lf 9150611993433217990732) (lf 15369674949) (lf 15369674949)) (node (lf 15772475619) (lf 8781325796003048243212) (lf 15772475619) (lf 15772475619)) (lf 3244303))) (node (node (node (lf 1368199) (lf 3473749) (lf 1368199) (lf 1368199)) (node (lf 15369281669) (lf 1008892084880834588) (lf 15369281669) (lf 15369281669)) (node (lf 8707854109071898083468) (lf 1103473177297993736) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1071986469458690250) (lf 8781532967083465801750) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 10805715085) (lf 3408255) (lf 10805715085) (lf 10805715085)) (node (lf 3288719399) (lf 1035944469373550644) (lf 3288719399) (lf 3288719399)) (node (lf 186922681647124) (lf 1103478676735262756) (lf 186922681647124) (lf 186922681647124)) (node (lf 132507192074417) (lf 1071957878195994672) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 88520954929301) (lf 131950455947328) (lf 88520954929301) (lf 88520954929301)) (node (lf 1432179870104141854) (lf 128649974693952) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 69825364418591) (lf 7305586267904576503816) (lf 69825364418591) (lf 69825364418591)) (lf 1720444884563640382)) (node (node (lf 4228112407) (lf 1035911484024455192) (lf 4228112407) (lf 4228112407)) (node (lf 15503777987) (lf 8855464092651374805076) (lf 15503777987) (lf 15503777987)) (node (lf 9003074083391570215076) (lf 909828289194442764) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3244315)))) (node (node (node (node (lf 548869) (lf 3244331) (lf 548869) (lf 548869)) (node (lf 35736342700049) (lf 8633995044390051610648) (lf 35736342700049) (lf 35736342700049)) (node (lf 15638077577) (lf 1117019159478976598) (lf 15638077577) (lf 15638077577)) (node (lf 8781695141208057757862) (lf 7305658332095684329492) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 9887797112474236461066) (lf 3391845) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 11879637129) (lf 9371864809538799108124) (lf 11879637129) (lf 11879637129)) (node (lf 16040714439) (lf 1103464382010146836) (lf 16040714439) (lf 16040714439)) (node (lf 69826572574767) (lf 828752502127362080) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14161207443) (lf 981870486713761803) (lf 14161207443) (lf 14161207443)) (node (lf 62126769446959) (lf 1026943867054456884) (lf 62126769446959) (lf 62126769446959)) (node (lf 1843353) (lf 134702523826218) (lf 1843353) (lf 1843353)) (node (lf 1666396739890462770) (lf 8560289158177139441734) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10404368998033204142090) (lf 123151745466379) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 13624713411) (lf 1117018059967332416) (lf 13624713411) (lf 13624713411)) (node (lf 193520556703776) (lf 8191246156226359771144) (lf 193520556703776) (lf 193520556703776)) (lf 17249018081))) (node (node (node (lf 1597603) (lf 3547567) (lf 1597603) (lf 1597603)) (node (lf 8264866511433774596240) (lf 8265123213309972791320) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 129207314800843) (lf 8634112177562782056544) (lf 129207314800843) (lf 129207314800843)) (node (lf 136905372803303) (lf 828750302432985110) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 385031) (lf 3539307) (lf 385031) (lf 385031)) (node (lf 1044936280432230564) (lf 8855446047466539712540) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 16174948559) (lf 1103475377260806166) (lf 16174948559) (lf 16174948559)) (node (lf 140203907735759) (lf 828753601907441700) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 117108525703317) (lf 126452897726516) (lf 117108525703317) (lf 117108525703317)) (node (lf 3557187605) (lf 1117021358502264884) (lf 3557187605) (lf 3557187605)) (node (lf 120410684874907) (lf 134706147819630) (lf 120410684874907) (lf 120410684874907)) (lf 8523800663)) (node (node (lf 1946378253) (lf 1080987063388209163) (lf 1946378253) (lf 1946378253)) (node (lf 11953940561512599404548) (lf 9371900864724097204300) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1859683) (lf 7674512144379207122956) (lf 1859683) (lf 1859683)) (lf 3227913))) (node (node (node (lf 13221601413) (lf 3391821) (lf 13221601413) (lf 13221601413)) (node (lf 1017906985415508131) (lf 8634112137980363456536) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 121510062301387) (lf 9150666050922397696102) (lf 121510062301387) (lf 121510062301387)) (node (lf 1925227) (lf 8781397859094644441110) (lf 1925227) (lf 1925227))) (node (node (lf 1187857) (lf 3375481) (lf 1187857) (lf 1187857)) (node (lf 15906250923) (lf 112155958018100) (lf 15906250923) (lf 15906250923)) (node (lf 6107619411) (lf 1103490770692259866) (lf 6107619411) (lf 6107619411)) (node (lf 62129856913489) (lf 8191246172719034187814) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10671562903) (lf 5771886599) (lf 10671562903) (lf 10671562903)) (node (lf 1515673) (lf 981901273039798336) (lf 1515673) (lf 1515673)) (node (lf 53332690034775) (lf 5460866824533992112136) (lf 53332690034775) (lf 53332690034775)) (lf 17249018041)) (node (node (lf 990879889489084564) (lf 8486204919017992585240) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 117111747289221) (lf 9372062994310682837068) (lf 117111747289221) (lf 117111747289221)) (node (lf 15772442787) (lf 6272613637970259607564) (lf 15772442787) (lf 15772442787)) (lf 3178773))) (node (node (node (lf 9739988966106397196292) (lf 3490135) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1324083581831888902) (lf 1080949679992504348) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 6376005711) (lf 1103489669972656136) (lf 6376005711) (lf 6376005711)) (node (lf 16175177963) (lf 8191264178321450680342) (lf 16175177963) (lf 16175177963))) (node (node (lf 11879456905) (lf 9060122635) (lf 11879456905) (lf 11879456905)) (node (lf 4228243499) (lf 1144030862041055284) (lf 4228243499) (lf 4228243499)) (node (lf 14295916693) (lf 1103490771363348516) (lf 14295916693) (lf 14295916693)) (node (lf 132507057856721) (lf 936856486981271620) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 101715631349911) (lf 139647037456448) (lf 101715631349911) (lf 101715631349911)) (node (lf 1564831) (lf 1008926169741606976) (lf 1564831) (lf 1564831)) (node (lf 140202833862875) (lf 6125039683181291503624) (lf 140202833862875) (lf 140202833862875)) (lf 141304358953183)) (node (node (lf 10805829783) (lf 1143997876691959832) (lf 10805829783) (lf 10805829783)) (node (lf 1630405) (lf 9150621005030519259220) (lf 1630405) (lf 1630405)) (node (lf 61029942616103) (lf 7453340366678639755276) (lf 61029942616103) (lf 61029942616103)) (lf 3178785)))) (node (node (node (node (lf 286739) (lf 3244337) (lf 286739) (lf 286739)) (node (lf 87045020344130017658339344) (lf 8412670144302153367576) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 58829979623499) (lf 1144046255204073558) (lf 58829979623499) (lf 58829979623499)) (node (lf 1908841) (lf 999900282278887444) (lf 1908841) (lf 1908841))) (node (node (lf 13758505101) (lf 3359079) (lf 13758505101) (lf 13758505101)) (node (lf 15637733513) (lf 9150539909450900865052) (lf 15637733513) (lf 15637733513)) (node (lf 62128917192783) (lf 1103478675661520916) (lf 62128917192783) (lf 62128917192783)) (node (lf 69826438291503) (lf 7674593220167616217120) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 46730922074131) (lf 9060220980) (lf 46730922074131) (lf 46730922074131)) (node (lf 11216124835161333678096) (lf 1117015860944044084) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 52232909840411) (lf 1103489672657010736) (lf 52232909840411) (lf 52232909840411)) (lf 2023651)) (node (node (lf 120407060603027) (lf 128649974693899) (lf 120407060603027) (lf 120407060603027)) (node (lf 14161600707) (lf 1117019159478976576) (lf 14161600707) (lf 14161600707)) (node (lf 17248821471) (lf 5534689831825006821388) (lf 17248821471) (lf 17248821471)) (lf 3187075))) (node (node (node (lf 1409359877) (lf 3342661) (lf 1409359877) (lf 1409359877)) (node (lf 1008894837687255184) (lf 9150566928849641881624) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1053962173398221003) (lf 9150639026026098540640) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16712016103) (lf 7674566193072293806102) (lf 16712016103) (lf 16712016103))) (node (node (lf 81605370723245044590002182) (lf 3309935) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1044936280432214152) (lf 112155286831156) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 132506252353741) (lf 1103489670912180246) (lf 132506252353741) (lf 132506252353741)) (node (lf 131407411994799) (lf 828755801064947750) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 954848893111279762) (lf 128649974415371) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12819308711) (lf 1144050653250650164) (lf 12819308711) (lf 12819308711)) (node (lf 990912328639266970) (lf 1103509464806129726) (lf 990912328639266970) (lf 990912328639266970)) (lf 2040055)) (node (node (lf 1946329101) (lf 1144039658134208523) (lf 1946329101) (lf 1946329101)) (node (lf 14295802051) (lf 1080976068271849548) (lf 14295802051) (lf 14295802051)) (node (lf 6778806307) (lf 6051207673089068548108) (lf 6778806307) (lf 6778806307)) (lf 3178765))) (node (node (node (lf 7231862348606289805445) (lf 3211601) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1315106070263537698) (lf 9150666008041444212760) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 130305886871693) (lf 9372063010803357253738) (lf 130305886871693) (lf 130305886871693)) (node (lf 1630363545428901930) (lf 7674638250666331865110) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 5435957261) (lf 3473785) (lf 5435957261) (lf 5435957261)) (node (lf 15906250893) (lf 1053954470104891444) (lf 15906250893) (lf 15906250893)) (node (lf 14295916739) (lf 1103478676466827296) (lf 14295916739) (lf 14295916739)) (node (lf 1657386792662138960) (lf 8560289140584953397286) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 18143619768341) (lf 123154362794048) (lf 18143619768341) (lf 18143619768341)) (node (lf 1556634) (lf 1053958868151468096) (lf 1556634) (lf 1556634)) (node (lf 69825498701911) (lf 7305577260705321746440) (lf 69825498701911) (lf 69825498701911)) (lf 2105565)) (node (node (lf 1302559) (lf 9371648634557661675544) (lf 1302559) (lf 1302559)) (node (lf 1630279) (lf 1080980466318360660) (lf 1630279) (lf 1630279)) (node (lf 1603338648727339076) (lf 7305658327697637818380) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3211543))) (node (node (node (lf 1122437) (lf 3473755) (lf 1122437) (lf 1122437)) (node (lf 10847144907794593103878) (lf 954848888547180572) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7449731147) (lf 1103503963624030216) (lf 7449731147) (lf 7449731147)) (node (lf 16175177957) (lf 8560289131788860375062) (lf 16175177957) (lf 16175177957))) (node (node (lf 14027202705) (lf 83568655269895) (lf 14027202705) (lf 14027202705)) (node (lf 7449600047) (lf 126450683002932) (lf 7449600047) (lf 7449600047)) (node (lf 9003002017000365523092) (lf 1103509463061299236) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303419117745) (lf 999907981276201030) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 101715631349909) (lf 1026932871938015243) (lf 101715631349909) (lf 101715631349909)) (node (lf 17114325167) (lf 1080983764853276736) (lf 17114325167) (lf 17114325167)) (node (lf 140202699612367) (lf 828752500516749320) (lf 140202699612367) (lf 140202699612367)) (lf 140204310388927)) (node (node (lf 12819095707) (lf 981868287690801176) (lf 12819095707) (lf 12819095707)) (node (lf 15638077639) (lf 9150666041026793046100) (lf 15638077639) (lf 15638077639)) (node (lf 108203214782563847118798918) (lf 8781559983183671934988) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3326241)))) (node (node (node (node (lf 1106053) (lf 3195187) (lf 1106053) (lf 1106053)) (node (lf 88521357631641) (lf 9371900836136794882072) (lf 88521357631641) (lf 88521357631641)) (node (lf 99740291233317385855918090) (lf 9150593986731289870426) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 66528037642341) (lf 7674755343157132083220) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13758603405) (lf 3211625) (lf 13758603405) (lf 13758603405)) (node (lf 12416491657) (lf 1026906483659030556) (lf 12416491657) (lf 12416491657)) (node (lf 12396644407632502292496) (lf 1103496267847827476) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 110621361578709332299202606) (lf 882806692772347936) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 46732801155093) (lf 116553870114827) (lf 46732801155093) (lf 46732801155093)) (node (lf 16174686383) (lf 1080989262411497524) (lf 16174686383) (lf 16174686383)) (node (lf 1558295504352788506) (lf 1103509463866605616) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 2040053)) (node (node (lf 14698111123) (lf 139647037456470) (lf 14698111123) (lf 14698111123)) (node (lf 8338874188302428700867) (lf 1144042956669141056) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 141302345490593) (lf 6124985642184786214924) (lf 141302345490593) (lf 141302345490593)) (lf 3318163))) (node (node (node (lf 2483134469) (lf 3260743) (lf 2483134469) (lf 2483134469)) (node (lf 2886000675) (lf 8855446045267516456984) (lf 2886000675) (lf 2886000675)) (node (lf 44535388921925) (lf 9150621013826612281444) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175145189) (lf 828752501456273430) (lf 16175145189) (lf 16175145189))) (node (node (lf 1695889) (lf 3441009) (lf 1695889) (lf 1695889)) (node (lf 1433771) (lf 123151745286196) (lf 1433771) (lf 1433771)) (node (lf 15101206673) (lf 1103503964563554326) (lf 15101206673) (lf 15101206673)) (node (lf 140203773452463) (lf 891813892429758502) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1237015) (lf 139647037456436) (lf 1237015) (lf 1237015)) (node (lf 16577405095) (lf 1008918473160097856) (lf 16577405095) (lf 16577405095)) (node (lf 14832853149) (lf 1103509465343000646) (lf 14832853149) (lf 14832853149)) (lf 2039929)) (node (node (lf 86322065875085) (lf 1144046255204073483) (lf 86322065875085) (lf 86322065875085)) (node (lf 125908377182403) (lf 8855446073854818779212) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504023779) (lf 7305586270103599759372) (lf 15504023779) (lf 15504023779)) (lf 3293453))) (node (node (node (lf 319495) (lf 3342673) (lf 319495) (lf 319495)) (node (lf 15369281699) (lf 918820090991247388) (lf 15369281699) (lf 15369281699)) (node (lf 121509793800333) (lf 1103464381204840456) (lf 121509793800333) (lf 121509793800333)) (node (lf 131407411962059) (lf 1044936278686892054) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 3288604689) (lf 3219847) (lf 3288604689) (lf 3288604689)) (node (lf 129753781928076) (lf 116554004594740) (lf 129753781928076) (lf 129753781928076)) (node (lf 981901281160872082) (lf 1103503965234642976) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 132507192107217) (lf 882806693846089776) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1261025489527685140) (lf 126452897726528) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 532509) (lf 119852807929920) (lf 532509) (lf 532509)) (node (lf 52232909938767) (lf 6124994647185017716744) (lf 52232909938767) (lf 52232909938767)) (lf 140753864851676)) (node (node (lf 6375612447) (lf 83568655499288) (lf 6375612447) (lf 6375612447)) (node (lf 12027736546106338197510) (lf 8634058127770183745620) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1603338648727093284) (lf 7674611223571009454092) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3326231))) (node (node (node (lf 106507) (lf 3277151) (lf 106507) (lf 106507)) (node (lf 1892519) (lf 1026906483658850332) (lf 1892519) (lf 1892519)) (node (lf 14027448523) (lf 1103464381473275916) (lf 14027448523) (lf 14027448523)) (node (lf 1941733) (lf 828753601236353050) (lf 1941733) (lf 1941733))) (node (node (lf 1812111379) (lf 1035911484024225799) (lf 1812111379) (lf 1812111379)) (node (lf 16040468655) (lf 139646433148980) (lf 16040468655) (lf 16040468655)) (node (lf 12618104422856248672278) (lf 1103486373450989606) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9445818464107209818288) (lf 999913478834339920) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 101715631349897) (lf 116557292945492) (lf 101715631349897) (lf 101715631349897)) (node (lf 35738356162593) (lf 1035951066443415616) (lf 35738356162593) (lf 35738356162593)) (node (lf 1144037465621479582) (lf 8191102041038283653128) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 1153061708850118846)) (node (node (lf 14966841503) (lf 1053925882802470936) (lf 14966841503) (lf 14966841503)) (node (lf 1712325) (lf 1053962166686400598) (lf 1712325) (lf 1712325)) (node (lf 131407277777095) (lf 7305586274501646270484) (lf 131407277777095) (lf 131407277777095)) (lf 3162407))))) (node (node (node (node (node (lf 90117) (lf 3326247) (lf 90117) (lf 90117)) (node (lf 35736342732825) (lf 8043699234030272217112) (lf 35736342732825) (lf 35736342732825)) (node (lf 15637979273) (lf 1053967664244621398) (lf 15637979273) (lf 15637979273)) (node (lf 135805189808295) (lf 8191075026037589147668) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 9887580933094851559428) (lf 3490145) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11208532105) (lf 1144000075715313692) (lf 11208532105) (lf 11208532105)) (node (lf 14966972619) (lf 134702523580428) (lf 14966972619) (lf 14966972619)) (node (lf 69826572574823) (lf 882806692369694746) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10403094675) (lf 85770967187484) (lf 10403094675) (lf 10403094675)) (node (lf 16040452263) (lf 1080983764853276724) (lf 16040452263) (lf 16040452263)) (node (lf 2040021) (lf 1103503965637296166) (lf 2040021) (lf 2040021)) (node (lf 811091) (lf 1071984267011932264) (lf 811091) (lf 811091))) (node (node (lf 1269787) (lf 1144030862041055239) (lf 1269787) (lf 1269787)) (node (lf 5033730115) (lf 1035953265466703936) (lf 5033730115) (lf 5033730115)) (node (lf 53332689952801) (lf 1044936277747367944) (lf 53332689952801) (lf 53332689952801)) (lf 17249067249))) (node (node (node (lf 1597575) (lf 3350935) (lf 1597575) (lf 1597575)) (node (lf 123705863938193) (lf 1053925882802651160) (lf 123705863938193) (lf 123705863938193)) (node (lf 120410282221763) (lf 8486529217773582450784) (lf 120410282221763) (lf 120410282221763)) (node (lf 136904835916005) (lf 7453178242589612261398) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 647185) (lf 3441003) (lf 647185) (lf 647185)) (node (lf 15637815433) (lf 9371927859933582409756) (lf 15637815433) (lf 15637815433)) (node (lf 123709085573325) (lf 1103469879702585366) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507192090799) (lf 8560145022098342395936) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 86321931657363) (lf 123154362794036) (lf 86321931657363) (lf 86321931657363)) (node (lf 3557187619) (lf 1117019159478976564) (lf 3557187619) (lf 3557187619)) (node (lf 122610245066955) (lf 134704134553680) (lf 122610245066955) (lf 122610245066955)) (lf 8121147495)) (node (node (lf 2214830107) (lf 1080983764853276683) (lf 2214830107) (lf 2214830107)) (node (lf 46734412128261) (lf 8634031101774372962380) (lf 46734412128261) (lf 46734412128261)) (node (lf 17248821409) (lf 7231790286609372577804) (lf 17248821409) (lf 17248821409)) (lf 3383707))) (node (node (node (lf 10000343173) (lf 3244363) (lf 10000343173) (lf 10000343173)) (node (lf 15235063971) (lf 8855464059666025971736) (lf 15235063971) (lf 15235063971)) (node (lf 1495239061920104460) (lf 9372063007504822370404) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16712081641) (lf 7305658333195195957270) (lf 16712081641) (lf 16712081641))) (node (node (lf 1695903) (lf 3391859) (lf 1695903) (lf 1695903)) (node (lf 15771984035) (lf 136347495432244) (lf 15771984035) (lf 15771984035)) (node (lf 5839167571) (lf 1103473178505953306) (lf 5839167571) (lf 5839167571)) (node (lf 9372026984762097385646) (lf 1071957877524906022) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10256777031044749778950) (lf 116553870213127) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 135252682408086) (lf 1117004865827602496) (lf 135252682408086) (lf 135252682408086)) (node (lf 14832803997) (lf 1103509466953613406) (lf 14832803997) (lf 14832803997)) (lf 141303956300009)) (node (node (lf 121506840682637) (lf 702645110525100056) (lf 121506840682637) (lf 121506840682637)) (node (lf 14295801989) (lf 8855473095452583051340) (lf 14295801989) (lf 14295801989)) (node (lf 15504007363) (lf 6272586616372495335436) (lf 15504007363) (lf 15504007363)) (lf 3260687))) (node (node (node (lf 1630343) (lf 3490133) (lf 1630343) (lf 1630343)) (node (lf 15369281669) (lf 1026906483658752028) (lf 15369281669) (lf 15369281669)) (node (lf 1695823) (lf 1103478674856214536) (lf 1695823) (lf 1695823)) (node (lf 1071986469458690218) (lf 7674737329858134196246) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 11879456909) (lf 3441023) (lf 11879456909) (lf 11879456909)) (node (lf 4228259887) (lf 1053958868151468084) (lf 4228259887) (lf 4228259887)) (node (lf 1531270608053633044) (lf 134702523777060) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 141303419363537) (lf 8560145030894435418160) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 84122774184073) (lf 131948912050187) (lf 84122774184073) (lf 84122774184073)) (node (lf 11732696719620923834398) (lf 131948912230464) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 105784551419033653416149022) (lf 8191029983444245594120) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 1720444884563509310)) (node (node (lf 6375596055) (lf 1053925882802372632) (lf 6375596055) (lf 6375596055)) (node (lf 15503843527) (lf 9150611997831264501844) (lf 15503843527) (lf 15503843527)) (node (lf 9003074085041038983332) (lf 936849886958714892) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3277083)))) (node (node (node (node (lf 155659) (lf 3309867) (lf 155659) (lf 155659)) (node (lf 53328528744465) (lf 9150503878454858579992) (lf 53328528744465) (lf 53328528744465)) (node (lf 1908873) (lf 1144040757645852758) (lf 1908873) (lf 1908873)) (node (lf 9076843046387410583718) (lf 8191102047635353419796) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 112709673787525) (lf 3424613) (lf 112709673787525) (lf 112709673787525)) (node (lf 15637815463) (lf 8412670146501176623132) (lf 15637815463) (lf 15637815463)) (node (lf 16040845519) (lf 1103469879568367636) (lf 16040845519) (lf 16040845519)) (node (lf 69826438324327) (lf 828753601639006240) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14161240211) (lf 1053928081825431563) (lf 14161240211) (lf 14161240211)) (node (lf 1369129474381430800) (lf 1035951066443415604) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 2039961) (lf 1103509463463952426) (lf 2039961) (lf 2039961)) (node (lf 2023669) (lf 8781650087062056714310) (lf 2023669) (lf 2023669))) (node (node (lf 10404368998033136959498) (lf 125353386082390) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 14161584323) (lf 1144039658134208576) (lf 14161584323) (lf 14161584323)) (node (lf 15101321437) (lf 8560181037701221892104) (lf 15101321437) (lf 15101321437)) (lf 17248952545))) (node (node (node (lf 873787397950718084) (lf 3178821) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1008894837821505688) (lf 8412697165899917639704) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 129207314768067) (lf 8855473106447699329120) (lf 129207314768067) (lf 129207314768067)) (node (lf 16175145191) (lf 7231844335302459260950) (lf 16175145191) (lf 16175145191))) (node (node (lf 385055) (lf 3162479) (lf 385055) (lf 385055)) (node (lf 1044931881714614408) (lf 9150593952646429409308) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 15101206733) (lf 1103478675795738646) (lf 15101206733) (lf 15101206733)) (node (lf 140203907735727) (lf 828759099465662500) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 117108525670533) (lf 126450682724363) (lf 117108525670533) (lf 117108525670533)) (node (lf 29140480991253) (lf 1144042956669141044) (lf 29140480991253) (lf 29140480991253)) (node (lf 999920078253867210) (lf 1103490773108179006) (lf 999920078253867210) (lf 999920078253867210)) (lf 7986798679)) (node (node (lf 18143888187405) (lf 1144037459110920203) (lf 18143888187405) (lf 18143888187405)) (node (lf 11953940565910645915652) (lf 1008918473160179788) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 6913040483) (lf 8191020978444014092300) (lf 6913040483) (lf 6913040483)) (lf 3260681))) (node (node (node (lf 11074183301) (lf 3457357) (lf 11074183301) (lf 11074183301)) (node (lf 1351717) (lf 8855473066865280729112) (lf 1351717) (lf 1351717)) (node (lf 114912724082829) (lf 9372026979807314968678) (lf 114912724082829) (lf 114912724082829)) (node (lf 61030076604459) (lf 7305676347593705472022) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1140957193) (lf 3408249) (lf 1140957193) (lf 1140957193)) (node (lf 11476967565) (lf 981896874993221684) (lf 11476967565) (lf 11476967565)) (node (lf 5839151123) (lf 1103509462390210586) (lf 5839151123) (lf 5839151123)) (node (lf 62129856913457) (lf 8781541983078813581350) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10671546515) (lf 9060401216) (lf 10671546515) (lf 10671546515)) (node (lf 2039993) (lf 1008922871206674496) (lf 2039993) (lf 2039993)) (node (lf 69825498701915) (lf 6124985639985762959368) (lf 69825498701915) (lf 69825498701915)) (lf 9445854497302812360888)) (node (node (lf 990879889489084556) (lf 8633778871607937433624) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125907840311429) (lf 1026937269984608340) (lf 125907840311429) (lf 125907840311429)) (node (lf 8634112179769926238370) (lf 7453205258689818394636) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3195157))) (node (node (node (lf 1188959098322862084) (lf 3359067) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 10847144907794593103878) (lf 1116978477548339228) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7449747535) (lf 1103490769484300296) (lf 7449747535) (lf 7449747535)) (node (lf 15906726117) (lf 8191291199919214952470) (lf 15906726117) (lf 15906726117))) (node (node (lf 14026940553) (lf 9060220939) (lf 14026940553) (lf 14026940553)) (node (lf 7449468971) (lf 119852807929908) (lf 7449468971) (lf 7449468971)) (node (lf 117112149942421) (lf 1103492970386636836) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507057660081) (lf 999906881764573252) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10805780631) (lf 139646432968715) (lf 10805780631) (lf 10805780631)) (node (lf 2089151) (lf 1026940568519524416) (lf 2089151) (lf 2089151)) (node (lf 123710025195679) (lf 828750301493461000) (lf 123710025195679) (lf 123710025195679)) (lf 141304358887647)) (node (node (lf 12819112095) (lf 918817891968090136) (lf 12819112095) (lf 12819112095)) (node (lf 15637995717) (lf 9371981933915436531796) (lf 15637995717) (lf 15637995717)) (node (lf 57731273252903) (lf 7674755338759085572108) (lf 57731273252903) (lf 57731273252903)) (lf 3211553)))) (node (node (node (node (lf 548883) (lf 3260721) (lf 548883) (lf 548883)) (node (lf 87046200935750735069642768) (lf 8486457120597125791768) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 58829979639883) (lf 1144050653250650198) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129454243941) (lf 1044936278552674324) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10537246853) (lf 3424615) (lf 10537246853) (lf 10537246853)) (node (lf 12416589989) (lf 9371900838335818137628) (lf 12416589989) (lf 12416589989)) (node (lf 62128917192781) (lf 134702523645972) (lf 62128917192781) (lf 62128917192781)) (node (lf 110621361578709332567834702) (lf 8191102054232423186464) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 29139004497941) (lf 4295393291) (lf 29139004497941) (lf 29139004497941)) (node (lf 1369155863667154960) (lf 1144037459110920244) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 1558297154224275530) (lf 1103490772168654896) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 2023635)) (node (node (lf 14698127515) (lf 131950455947350) (lf 14698127515) (lf 14698127515)) (node (lf 15235342531) (lf 1144040757645852736) (lf 15235342531) (lf 15235342531)) (node (lf 15101321377) (lf 5682263784414951669772) (lf 15101321377) (lf 15101321377)) (lf 3195139))) (node (node (node (lf 2483101701) (lf 3162439) (lf 2483101701) (lf 2483101701)) (node (lf 1335331) (lf 9371927857734559154200) (lf 1335331) (lf 1335331)) (node (lf 1053962173263995074) (lf 9371999954911015813216) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1908967) (lf 8191075027137100775446) (lf 1908967) (lf 1908967))) (node (node (lf 1187975) (lf 3342703) (lf 1187975) (lf 1187975)) (node (lf 1400875) (lf 116553870213172) (lf 1400875) (lf 1400875)) (node (lf 123709085556881) (lf 1103490770423824406) (lf 123709085556881) (lf 123709085556881)) (node (lf 140203773485263) (lf 828759099599880230) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 954846693886673028) (lf 131948911951883) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12819308695) (lf 954875276826345536) (lf 12819308695) (lf 12819308695)) (node (lf 15101305051) (lf 1103503967650562116) (lf 15101305051) (lf 15101305051)) (lf 17114783975)) (node (node (lf 88521223397525) (lf 1080992560946429963) (lf 88521223397525) (lf 88521223397525)) (node (lf 15369543875) (lf 1117004865827684428) (lf 15369543875) (lf 15369543875)) (node (lf 7181492323) (lf 6124994649384040972300) (lf 7181492323) (lf 7181492323)) (lf 3195149))) (node (node (node (lf 1105927) (lf 3244369) (lf 1105927) (lf 1105927)) (node (lf 1315106069256880132) (lf 9372026936926361485336) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 114912724033677) (lf 9372063014101892137072) (lf 114912724033677) (lf 114912724033677)) (node (lf 1630361895557480490) (lf 882806692101259286) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 2214731785) (lf 3506553) (lf 2214731785) (lf 2214731785)) (node (lf 15906152589) (lf 1080976068271767604) (lf 15906152589) (lf 15906152589)) (node (lf 14295916691) (lf 134702523744288) (lf 14295916691) (lf 14295916691)) (node (lf 1657386792662138928) (lf 8781650069469870669862) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 13745439023113) (lf 123151745286155) (lf 13745439023113) (lf 13745439023113)) (node (lf 12752076954) (lf 1080980466318344256) (lf 12752076954) (lf 12752076954)) (node (lf 53332690001951) (lf 8191020976244990836744) (lf 53332690001951) (lf 53332690001951)) (lf 2007277)) (node (node (lf 2214846491) (lf 83567179104280) (lf 2214846491) (lf 2214846491)) (node (lf 56630687883331) (lf 1117009263874195540) (lf 56630687883331) (lf 56630687883331)) (node (lf 1603338648727339044) (lf 8191102043237306908684) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3227927))) (node (node (node (lf 10268844169) (lf 3490139) (lf 10268844169) (lf 10268844169)) (node (lf 1368227) (lf 85767678853148) (lf 1368227) (lf 1368227)) (node (lf 6375989319) (lf 1103509461182251016) (lf 6375989319) (lf 6375989319)) (node (lf 16175177933) (lf 8781695096670051434518) (lf 16175177933) (lf 16175177933))) (node (node (lf 7674638256168252833928) (lf 83571944112152) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11879702699) (lf 128649974693940) (lf 11879702699) (lf 11879702699)) (node (lf 52232641470535) (lf 1103512761596231716) (lf 52232641470535) (lf 52232641470535)) (node (lf 9445818464107210014928) (lf 1071965575314260038) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10805780629) (lf 1053954470104891403) (lf 10805780629) (lf 10805780629)) (node (lf 17114325151) (lf 1117012562409111616) (lf 17114325151) (lf 17114325151)) (node (lf 140202699612319) (lf 828753600028393480) (lf 140202699612319) (lf 140202699612319)) (lf 140204310257855)) (node (node (lf 14966579355) (lf 1008889885857677336) (lf 14966579355) (lf 14966579355)) (node (lf 14027382921) (lf 9372026969911710318676) (lf 14027382921) (lf 14027382921)) (node (lf 108203214782563847118798886) (lf 6124994653782087483412) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3178789)))) (node (node (node (node (lf 1204357) (lf 3391797) (lf 1204357) (lf 1204357)) (node (lf 123705863954589) (lf 981868287690981400) (lf 123705863954589) (lf 123705863954589)) (node (lf 99740291233317385788735498) (lf 8634103167064992415834) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1621357445551800420) (lf 8191264177221939052564) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 918820095555379332) (lf 3309929) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 15637880997) (lf 1080949679992782876) (lf 15637880997) (lf 15637880997)) (node (lf 12396716465226540220432) (lf 1103503964429336596) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 110621361574202983892762670) (lf 936849888300892192) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 46732801187861) (lf 9060401204) (lf 46732801187861) (lf 46732801187861)) (node (lf 1450129) (lf 1117018059967332404) (lf 1450129) (lf 1450129)) (node (lf 12765570287405265141786) (lf 134702926594110) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 2007269)) (node (node (lf 981871590655615122) (lf 139646433148939) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1613893) (lf 1117024657037197376) (lf 1613893) (lf 1613893)) (node (lf 15101304993) (lf 6272559594774731063308) (lf 15101304993) (lf 15101304993)) (lf 3326211))) (node (node (node (lf 4630618117) (lf 3293511) (lf 4630618117) (lf 4630618117)) (node (lf 3422871587) (lf 9150593950447406153752) (lf 3422871587) (lf 3422871587)) (node (lf 44535388921869) (lf 9371981942711529554020) (lf 44535388921869) (lf 44535388921869)) (node (lf 16712016101) (lf 7305649325995941199894) (lf 16712016101) (lf 16712016101))) (node (node (lf 1302663) (lf 3457393) (lf 1302663) (lf 1302663)) (node (lf 1400995) (lf 125351036977204) (lf 1400995) (lf 1400995)) (node (lf 16174948497) (lf 1103509462121775126) (lf 16174948497) (lf 16174948497)) (node (lf 9372026984762366017742) (lf 909828290939273254) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 47830433718291) (lf 139646432870411) (lf 47830433718291) (lf 47830433718291)) (node (lf 12819161239) (lf 1026932871938015296) (lf 12819161239) (lf 12819161239)) (node (lf 15101305045) (lf 1103512763877933126) (lf 15101305045) (lf 15101305045)) (lf 206716307161192)) (node (node (lf 121506572230805) (lf 1144050653854679160) (lf 121506572230805) (lf 121506572230805)) (node (lf 14295867589) (lf 9150593979034708475980) (lf 14295867589) (lf 14295867589)) (node (lf 15772459235) (lf 7453160222693544607756) (lf 15772459235) (lf 15772459235)) (lf 3326221))) (node (node (node (lf 581639) (lf 3375445) (lf 581639) (lf 581639)) (node (lf 15369281699) (lf 954848888547082268) (lf 15369281699) (lf 15369281699)) (node (lf 8707854109071898132676) (lf 1103466580228128776) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 131407411962027) (lf 1071957876451164182) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 5436088337) (lf 3416479) (lf 5436088337) (lf 5436088337)) (node (lf 129754184581260) (lf 981901273039798324) (lf 129754184581260) (lf 129754184581260)) (node (lf 1744981) (lf 1103509462792863776) (lf 1744981) (lf 1744981)) (node (lf 132507192107185) (lf 936849889374634032) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1261021641035644936) (lf 126450682822667) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 434205) (lf 123151745466432) (lf 434205) (lf 434205)) (node (lf 69825364451415) (lf 6493929528659879837704) (lf 69825364451415) (lf 69825364451415)) (lf 2089087)) (node (node (lf 2080595991) (lf 981868287690702872) (lf 2080595991) (lf 2080595991)) (node (lf 12027736550504854511622) (lf 8855419056655101018196) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 9003074085041039229124) (lf 8191120057635816423436) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3490073))) (node (node (node (lf 221195) (lf 3318163) (lf 221195) (lf 221195)) (node (lf 15503515811) (lf 1035913683047809052) (lf 15503515811) (lf 15503515811)) (node (lf 14027448519) (lf 1103469879031496716) (lf 14027448519) (lf 14027448519)) (node (lf 1941709) (lf 7305658335394219212826) (lf 1941709) (lf 1941709))) (node (node (lf 3422724115) (lf 1116976279532273688) (lf 3422724115) (lf 3422724115)) (node (lf 11745452199) (lf 1008926169741606964) (lf 11745452199) (lf 11745452199)) (node (lf 12618104422856248573974) (lf 1103489671985922086) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 9445818464106941382832) (lf 1044949475108126800) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10805780617) (lf 981901276059746388) (lf 10805780617) (lf 10805780617)) (node (lf 4362477601) (lf 1053965465221333056) (lf 4362477601) (lf 4362477601)) (node (lf 9371954918371161129118) (lf 8560036922513145774088) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 1153061708849987774)) (node (node (lf 8191210140627843104918) (lf 1080947480969347096) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15638077637) (lf 1117012562409111638) (lf 15638077637) (lf 15638077637)) (node (lf 131407143526599) (lf 8191029990041315360788) (lf 131407143526599) (lf 131407143526599)) (lf 3211559))))) (node (node (node (node (node (lf 155653) (lf 3162411) (lf 155653) (lf 155653)) (node (lf 53328528777241) (lf 8412634115505134338072) (lf 53328528777241) (lf 53328528777241)) (node (lf 1908945) (lf 1080989262411497558) (lf 1908945) (lf 1908945)) (node (lf 9076870068535266394310) (lf 8560009907512451268628) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 81000833945388945089052676) (lf 3514795) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 15637733541) (lf 8633995046589074866204) (lf 15637733541) (lf 15637733541)) (node (lf 16040714443) (lf 1103496267310956556) (lf 16040714443) (lf 16040714443)) (node (lf 62129856897071) (lf 936849887898239002) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14161191059) (lf 85766202163211) (lf 14161191059) (lf 14161191059)) (node (lf 16040583343) (lf 1117012562409111604) (lf 16040583343) (lf 16040583343)) (node (lf 1745049) (lf 1103509463195516966) (lf 1745049) (lf 1745049)) (node (lf 811059) (lf 8781541999571487998020) (lf 811059) (lf 811059))) (node (node (lf 10404098780955983101962) (lf 1144030862645379156) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 5033746499) (lf 1053967664244621376) (lf 5033746499) (lf 5033746499)) (node (lf 193520556818512) (lf 8560145008904202862600) (lf 193520556818512) (lf 193520556818512)) (lf 17249067233))) (node (node (node (lf 1335443) (lf 3440961) (lf 1335443) (lf 1335443)) (node (lf 123705863905425) (lf 1116976278525362200) (lf 123705863905425) (lf 123705863905425)) (node (lf 129207314784459) (lf 8855464099248444571744) (lf 129207314784459) (lf 129207314784459)) (node (lf 15638257893) (lf 7674539171474529533974) (lf 15638257893) (lf 15638257893))) (node (node (lf 253963) (lf 3457387) (lf 253963) (lf 253963)) (node (lf 15637880969) (lf 8412724189696705167388) (lf 15637880969) (lf 15637880969)) (node (lf 132505178595533) (lf 1103472078725873686) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203907735783) (lf 8191246169420499304480) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 117108525670547) (lf 123151745187851) (lf 117108525670547) (lf 117108525670547)) (node (lf 1378130076700524562) (lf 1144040757645852724) (lf 1378130076700524562) (lf 1378130076700524562)) (node (lf 122610245066907) (lf 134705074077790) (lf 122610245066907) (lf 122610245066907)) (lf 8121147479)) (node (node (lf 15944730714125) (lf 1144034160575987723) (lf 15944730714125) (lf 15944730714125)) (node (lf 55530505150469) (lf 8855392030659290234956) (lf 55530505150469) (lf 55530505150469)) (node (lf 141302345375905) (lf 7305577262904345001996) (lf 141302345375905) (lf 141302345375905)) (lf 3178761))) (node (node (node (lf 10000375941) (lf 3342667) (lf 10000375941) (lf 10000375941)) (node (lf 11476983971) (lf 9150611964845915668504) (lf 11476983971) (lf 11476983971)) (node (lf 1495237412451287052) (lf 9150639029324633423974) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1974505) (lf 7674593214670058078230) (lf 1974505) (lf 1974505))) (node (node (lf 1695919) (lf 3424627) (lf 1695919) (lf 1695919)) (node (lf 11879669925) (lf 139646432968756) (lf 11879669925) (lf 11879669925)) (node (lf 6107603027) (lf 1103478676064174106) (lf 6107603027) (lf 6107603027)) (node (lf 9372022478413690945710) (lf 7453376409769309945894) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10256777031044682629126) (lf 116557292929088) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 135252279607446) (lf 1144026463994478656) (lf 135252279607446) (lf 135252279607446)) (node (lf 14832738461) (lf 1103512765488545886) (lf 14832738461) (lf 14832738461)) (lf 17249018103)) (node (node (lf 121506572181645) (lf 8264843990133075312664) (lf 121506572181645) (lf 121506572181645)) (node (lf 15369543813) (lf 9150621000632472748108) (lf 15369543813) (lf 15369543813)) (node (lf 15504007331) (lf 828747003226963980) (lf 15504007331) (lf 15504007331)) (lf 3293455))) (node (node (node (lf 1122313) (lf 3359063) (lf 1122313) (lf 1122313)) (node (lf 1368103) (lf 1035913683047710748) (lf 1368103) (lf 1368103)) (node (lf 5436465227) (lf 134702523547656) (lf 5436465227) (lf 5436465227)) (node (lf 1071986469458493610) (lf 8191246163922941165590) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 14026940557) (lf 3473791) (lf 14026940557) (lf 14026940557)) (node (lf 7449485359) (lf 1080980466318344244) (lf 7449485359) (lf 7449485359)) (node (lf 1531270608053633044) (lf 1103486373316771876) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 141303419363505) (lf 936853188446388286) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10268893333) (lf 136348502523968) (lf 10268893333) (lf 10268893333)) (node (lf 1432213954964602910) (lf 136347495612480) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 105785658228184424664121374) (lf 8559964864919107715080) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 1720444884026638398)) (node (node (lf 6375858207) (lf 1080947480969248792) (lf 6375858207) (lf 6375858207)) (node (lf 1035941177349128326) (lf 8634112170965712289876) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1892455) (lf 999900281742016524) (lf 1892455) (lf 1892455)) (lf 3293467)))) (node (node (node (node (lf 286731) (lf 3178801) (lf 286731) (lf 286731)) (node (lf 53330676293657) (lf 9371864807339775852568) (lf 53330676293657) (lf 53330676293657)) (node (lf 1044949476048404616) (lf 1080992560946430038) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 9076870068535266164902) (lf 891813891221798932) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10537279629) (lf 3457381) (lf 10537279629) (lf 10537279629)) (node (lf 12416508041) (lf 8486457122796149047324) (lf 12416508041) (lf 12416508041)) (node (lf 8781650092566125297862) (lf 1103472078591655956) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 61030076833839) (lf 7305658338692754096160) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 945840594210685075) (lf 1080949679992307723) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 1369155862660497424) (lf 1053965465221333044) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 136354475966616) (lf 134702523875376) (lf 136354475966616) (lf 136354475966616)) (node (lf 2007267) (lf 8781695123058330501190) (lf 2007267) (lf 2007267))) (node (node (lf 10671595675) (lf 125351037157387) (lf 10671595675) (lf 10671595675)) (node (lf 15235326147) (lf 1053968763756265536) (lf 15235326147) (lf 15235326147)) (node (lf 123710025212113) (lf 8781541966586139164680) (lf 123710025212113) (lf 123710025212113)) (lf 1157564758855909600))) (node (node (node (lf 1089541) (lf 3195205) (lf 1089541) (lf 1089541)) (node (lf 1008894837821505680) (lf 8486484142194890063896) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 981897982156300482) (lf 9371981940512506298464) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 16175145191) (lf 7305631311597431685142) (lf 16175145191) (lf 16175145191))) (node (node (lf 647199) (lf 3244399) (lf 647199) (lf 647199)) (node (lf 1044936279761125512) (lf 9371954881531346681884) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 16174948557) (lf 134702523662358) (lf 16174948557) (lf 16174948557)) (node (lf 140203773485287) (lf 936849888569327652) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 702645114753925252) (lf 128649974415367) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 3557072917) (lf 1117024657037197364) (lf 3557072917) (lf 3557072917)) (node (lf 999920078253867162) (lf 1103496270666399806) (lf 999920078253867162) (lf 999920078253867162)) (lf 17114800375)) (node (node (lf 2214830101) (lf 1053967664244621323) (lf 2214830101) (lf 2214830101)) (node (lf 11953940565911115702276) (lf 1026932871938097228) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 7181475939) (lf 8559955859918876213260) (lf 7181475939) (lf 7181475939)) (lf 3293449))) (node (node (node (lf 13221666949) (lf 3490125) (lf 13221666949) (lf 13221666949)) (node (lf 55528894275619) (lf 9371981900930087698456) (lf 55528894275619) (lf 55528894275619)) (node (lf 112713566560397) (lf 9372063008604333998182) (lf 112713566560397) (lf 112713566560397)) (node (lf 1630363545429098570) (lf 8781415873493153955862) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 2214731789) (lf 3424633) (lf 2214731789) (lf 2214731789)) (node (lf 15906201741) (lf 1008918473160097844) (lf 15906201741) (lf 15906201741)) (node (lf 6107586579) (lf 1103472079396962336) (lf 6107586579) (lf 6107586579)) (node (lf 62129856716849) (lf 8191264187117543702566) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 711652314142883974) (lf 119855827861568) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12819194011) (lf 1026937269984591936) (lf 12819194011) (lf 12819194011)) (node (lf 53332690034719) (lf 6493920521460625080328) (lf 53332690034719) (lf 53332690034719)) (lf 2105589)) (node (node (lf 990878240020267148) (lf 8855139800492854706200) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125908377182341) (lf 1035944469373567060) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876069) (lf 8560009903114404757516) (lf 1876069) (lf 1876069)) (lf 3227925))) (node (node (node (lf 1188963496369373188) (lf 3391835) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1324114368157466630) (lf 1144000075715215388) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 5302214727) (lf 1103492968507588616) (lf 5302214727) (lf 5302214727)) (node (lf 15906726093) (lf 8560226081394077073430) (lf 15906726093) (lf 15906726093))) (node (node (lf 11879587985) (lf 83571943833624) (lf 11879587985) (lf 11879587985)) (node (lf 4228243495) (lf 123151745466420) (lf 4228243495) (lf 4228243495)) (node (lf 14832803989) (lf 1103496268921569316) (lf 14832803989) (lf 14832803989)) (node (lf 141303419314385) (lf 1071964475802632260) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10268893321) (lf 981896874993221643) (lf 10268893321) (lf 10268893321)) (node (lf 17114325167) (lf 1035947767908483136) (lf 17114325167) (lf 17114325167)) (node (lf 140202833862863) (lf 8191075019440519381000) (lf 140202833862863) (lf 140202833862863)) (lf 141304358756543)) (node (node (lf 14966595743) (lf 954846689523925016) (lf 14966595743) (lf 14966595743)) (node (lf 13356277897) (lf 8855491114249139077204) (lf 13356277897) (lf 13356277897)) (node (lf 56631493189671) (lf 8191264172823892541452) (lf 56631493189671) (lf 56631493189671)) (lf 3244321)))) (node (node (node (node (lf 548899) (lf 3309873) (lf 548899) (lf 548899)) (node (lf 87046201075363972919820304) (lf 8855392002071987912728) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 99739700883462732043010058) (lf 8486511200076538052698) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66527500755045) (lf 8560145015501272629268) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 112710479093893) (lf 3457383) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879620745) (lf 981870486714236956) (lf 11879620745) (lf 11879620745)) (node (lf 53331750395921) (lf 1103486372243030036) (lf 53331750395921) (lf 53331750395921)) (node (lf 110621361578709332567834670) (lf 828759099197227040) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 46731190542357) (lf 112155286732811) (lf 46731190542357) (lf 46731190542357)) (node (lf 1450159) (lf 1035953265466703924) (lf 1450159) (lf 1450159)) (node (lf 1558297154224275482) (lf 1103496269726875696) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 1859795)) (node (node (lf 10671579283) (lf 131948912230411) (lf 10671579283) (lf 10671579283)) (node (lf 14161633475) (lf 1080992560946430016) (lf 14161633475) (lf 14161633475)) (node (lf 141302345490641) (lf 5903624713299868942348) (lf 141302345490641) (lf 141302345490641)) (lf 3227907))) (node (node (node (lf 4630585349) (lf 3211591) (lf 4630585349) (lf 4630585349)) (node (lf 2617548835) (lf 8412724187497681911832) (lf 2617548835) (lf 2617548835)) (node (lf 1053962173398212802) (lf 9372026976508780085344) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 136905372803301) (lf 8560009908611962896406) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1302673) (lf 3375473) (lf 1302673) (lf 1302673)) (node (lf 1342097980609806346) (lf 5771886644) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 132505178579089) (lf 1103492969447112726) (lf 132505178579089) (lf 132505178579089)) (node (lf 140203773485231) (lf 855785095410728998) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 954848892909928580) (lf 136348502523956) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16577454265) (lf 112155958018112) (lf 16577454265) (lf 16577454265)) (node (lf 14832853205) (lf 1103509465208782916) (lf 14832853205) (lf 14832853205)) (lf 2089207)) (node (node (lf 88521223397517) (lf 1117024657037197319) (lf 88521223397517) (lf 88521223397517)) (node (lf 117111747289283) (lf 8634058123372137234508) (lf 117111747289283) (lf 117111747289283)) (node (lf 6913024067) (lf 6272568601973985820684) (lf 6913024067) (lf 6913024067)) (lf 3244301))) (node (node (node (lf 73735) (lf 3260753) (lf 73735) (lf 73735)) (node (lf 1315106070263537668) (lf 9372062965723380514840) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 121510062301325) (lf 1103458883646619656) (lf 121510062301325) (lf 121510062301325)) (node (lf 13355938164155175485482) (lf 936849887629803542) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 3288473609) (lf 3539321) (lf 3288473609) (lf 3288473609)) (node (lf 129754184630436) (lf 1117004865827602484) (lf 129754184630436) (lf 129754184630436)) (node (lf 14698569923) (lf 1103490771094913056) (lf 14698569923) (lf 14698569923)) (node (lf 1657386792259289136) (lf 936849888971980842) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 18143619768329) (lf 125351036977159) (lf 18143619768329) (lf 18143619768329)) (node (lf 1392794) (lf 1117009263874179136) (lf 1392794) (lf 1392794)) (node (lf 69825498701903) (lf 8559955857719852957704) (lf 69825498701903) (lf 69825498701903)) (lf 2007261)) (node (node (lf 2214846487) (lf 918817891967991832) (lf 2214846487) (lf 2214846487)) (node (lf 56630687948871) (lf 8412697198885266473044) (lf 56630687948871) (lf 56630687948871)) (node (lf 13134550210374361710628) (lf 828755799320117260) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3277079))) (node (node (node (lf 1187977) (lf 3162463) (lf 1187977) (lf 1187977)) (node (lf 15503515811) (lf 981870486714056732) (lf 15503515811) (lf 15503515811)) (node (lf 7449731143) (lf 1103512759717183496) (lf 7449731143) (lf 7449731143)) (node (lf 1974509) (lf 7453205266386399789082) (lf 1974509) (lf 1974509))) (node (node (lf 1204243) (lf 83568655269899) (lf 1204243) (lf 1204243)) (node (lf 11879702695) (lf 131948912230452) (lf 11879702695) (lf 11879702695)) (node (lf 52232641372183) (lf 1103478676869480486) (lf 52232641372183) (lf 52232641372183)) (node (lf 9445818464107210014896) (lf 936859785516154954) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10268876937) (lf 1080976068271767563) (lf 10268876937) (lf 10268876937)) (node (lf 4362592305) (lf 1144034160575987776) (lf 4362592305) (lf 4362592305)) (node (lf 1144037465621479630) (lf 7305658325498614562824) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 140203773386943)) (node (node (lf 12819095703) (lf 1026904284635594776) (lf 12819095703) (lf 12819095703)) (node (lf 1908935) (lf 9372062998708729348180) (lf 1908935) (lf 1908935)) (node (lf 131407277777123) (lf 6493929535256949604372) (lf 131407277777123) (lf 131407277777123)) (lf 3195173)))) (node (node (node (node (lf 1335429) (lf 3244351) (lf 1335429) (lf 1335429)) (node (lf 123705863954585) (lf 1008889885857857560) (lf 123705863954585) (lf 123705863954585)) (node (lf 113813212455107) (lf 8855464095949909688410) (lf 113813212455107) (lf 113813212455107)) (node (lf 1621361843598311524) (lf 8191291198819703324692) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 139275) (lf 3342697) (lf 139275) (lf 139275)) (node (lf 15637717129) (lf 1144000075715493916) (lf 15637717129) (lf 15637717129)) (node (lf 12396716473473078771728) (lf 1103509461987557396) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 132507192090855) (lf 999900283084193824) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 83417800140907063963435012) (lf 5771788299) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1974449) (lf 1144039658134208564) (lf 1974449) (lf 1974449)) (node (lf 122610379350219) (lf 134703329247300) (lf 122610379350219) (lf 122610379350219)) (lf 2007253)) (node (node (lf 1286173) (lf 1008926169741606923) (lf 1286173) (lf 1286173)) (node (lf 55530505150531) (lf 1144046255204073536) (lf 55530505150531) (lf 55530505150531)) (node (lf 123709890896033) (lf 6493920523659648335884) (lf 123709890896033) (lf 123709890896033)) (lf 3350935))) (node (node (node (lf 4630683653) (lf 3342663) (lf 4630683653) (lf 4630683653)) (node (lf 6644097059) (lf 9371954879332323426328) (lf 6644097059) (lf 6644097059)) (node (lf 42336231399437) (lf 8855491123045232099428) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712016101) (lf 7674584207470803320854) (lf 16712016101) (lf 16712016101))) (node (node (lf 1433735) (lf 3482023) (lf 1433735) (lf 1433735)) (node (lf 15771984035) (lf 126450682822708) (lf 15771984035) (lf 15771984035)) (node (lf 132506252353681) (lf 1103512760656707606) (lf 132506252353681) (lf 132506252353681)) (node (lf 9372026984762366017710) (lf 936849888703545382) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 47830836387863) (lf 112155286831111) (lf 47830836387863) (lf 47830836387863)) (node (lf 16577454231) (lf 1035940071326974016) (lf 16577454231) (lf 16577454231)) (node (lf 15101305037) (lf 1103509465611436106) (lf 15101305037) (lf 15101305037)) (lf 206716307161192)) (node (node (lf 121506572230797) (lf 702645108243398680) (lf 121506572230797) (lf 121506572230797)) (node (lf 15369609413) (lf 8486529206778466173004) (lf 15369609413) (lf 15369609413)) (node (lf 15369789635) (lf 7674521151578461880332) (lf 15369789635) (lf 15369789635)) (lf 3162383))) (node (node (node (lf 1122439) (lf 3391829) (lf 1122439) (lf 1122439)) (node (lf 1351813) (lf 85767678754844) (lf 1351813) (lf 1351813)) (node (lf 8707854109071898132620) (lf 1103469878763061256) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131407411765419) (lf 7453367393773962166294) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 5436219409) (lf 3359103) (lf 5436219409) (lf 5436219409)) (node (lf 1433647) (lf 1008922871206674484) (lf 1433647) (lf 1433647)) (node (lf 46734814781461) (lf 1103473179177041956) (lf 46734814781461) (lf 46734814781461)) (node (lf 141303419363561) (lf 999900284157935664) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1261025489527685128) (lf 128651921014848) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1564735) (lf 125351037157440) (lf 1564735) (lf 1564735)) (node (lf 52232909938719) (lf 828744803935240200) (lf 52232909938719) (lf 52232909938719)) (lf 69826438225983)) (node (node (lf 4228112411) (lf 1008889885857579032) (lf 4228112411) (lf 4228112411)) (node (lf 98531217821735768159698950) (lf 9150566961834990714964) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9003074085041039229092) (lf 8560054939110678544396) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3162395))) (node (node (node (lf 352267) (lf 3375457) (lf 352267) (lf 352267)) (node (lf 15503581351) (lf 1053928081825726492) (lf 15503581351) (lf 15503581351)) (node (lf 14966989007) (lf 1103472078054785036) (lf 14966989007) (lf 14966989007)) (node (lf 1957999) (lf 8191102050933888303130) (lf 1957999) (lf 1957999))) (node (node (lf 1812127763) (lf 1143997877296545816) (lf 1812127763) (lf 1812127763)) (node (lf 12819226795) (lf 1026940568519524404) (lf 12819226795) (lf 12819226795)) (node (lf 1843413) (lf 1103490771497566246) (lf 1843413) (lf 1843413)) (node (lf 9445818463007429755056) (lf 1071971072872398928) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 12416458905) (lf 1035944471588290644) (lf 12416458905) (lf 12416458905)) (node (lf 1441187619047604256) (lf 1080987063388209216) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1144037465621381278) (lf 882806691161735176) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 1153061708313116862)) (node (node (lf 1318945) (lf 1116976278525181976) (lf 1318945) (lf 1318945)) (node (lf 14027366537) (lf 1035951066443415638) (lf 14027366537) (lf 14027366537)) (node (lf 127008828350631) (lf 8559964871516177481748) (lf 127008828350631) (lf 127008828350631)) (lf 3227943))))) (node (node (node (node (node (lf 286725) (lf 3195179) (lf 286725) (lf 286725)) (node (lf 53330676293661) (lf 8486421091800106762264) (lf 53330676293661) (lf 53330676293661)) (node (lf 1712265) (lf 1117018059967332438) (lf 1712265) (lf 1712265)) (node (lf 9076870068535266394278) (lf 828753600833699860) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 9887797105876965343236) (lf 3375461) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12416589991) (lf 8855355975473992138780) (lf 12416589991) (lf 12416589991)) (node (lf 14966972615) (lf 1103509461450686476) (lf 14966972615) (lf 14966972615)) (node (lf 69826572574799) (lf 6125057710773940551712) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10403111059) (lf 918820090991050763) (lf 10403111059) (lf 10403111059)) (node (lf 1450033) (lf 1144034160575987764) (lf 1450033) (lf 1450033)) (node (lf 2040033) (lf 1103512761730449446) (lf 2040033) (lf 2040033)) (node (lf 679987) (lf 8781587036667273412678) (lf 679987) (lf 679987))) (node (node (lf 85232590831888008332066826) (lf 119855827861590) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13356277955) (lf 1080989262411497536) (lf 13356277955) (lf 13356277955)) (node (lf 193520556818464) (lf 8560172030501967134728) (lf 193520556818464) (lf 193520556818464)) (lf 17249018097))) (node (node (node (lf 1597587) (lf 3522881) (lf 1597587) (lf 1597587)) (node (lf 725166411895472272) (lf 1143997876692238360) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 120410416439491) (lf 9150612004428334268512) (lf 120410416439491) (lf 120410416439491)) (node (lf 15638257893) (lf 6125039690877872898070) (lf 15638257893) (lf 15638257893))) (node (node (lf 385035) (lf 3506539) (lf 385035) (lf 385035)) (node (lf 828759099600830600) (lf 8486511165991677591580) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 15101206735) (lf 1103473178237517846) (lf 15101206735) (lf 15101206735)) (node (lf 132507192058063) (lf 8560226086891635212320) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 86321931657349) (lf 125351036878859) (lf 86321931657349) (lf 86321931657349)) (node (lf 3557187621) (lf 1080992560946430004) (lf 3557187621) (lf 3557187621)) (node (lf 122610245001371) (lf 134705745166440) (lf 122610245001371) (lf 122610245001371)) (lf 8523800679)) (node (node (lf 1946378261) (lf 1053965465221333003) (lf 1946378261) (lf 1946378261)) (node (lf 11953868503918561476612) (lf 9150539935839179931724) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 9445746397716005126304) (lf 7453151215494289850380) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3211529))) (node (node (node (lf 11074117765) (lf 3375437) (lf 11074117765) (lf 11074117765)) (node (lf 15235080355) (lf 9371972893730832941080) (lf 15235080355) (lf 15235080355)) (node (lf 114912724082885) (lf 9371999958209550696550) (lf 114912724082885) (lf 114912724082885)) (node (lf 2040041) (lf 8191102048734865047574) (lf 2040041) (lf 2040041))) (node (node (lf 927837191354318982) (lf 3252619) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879669901) (lf 954875276826345524) (lf 11879669901) (lf 11879669901)) (node (lf 5704933443) (lf 134702523695130) (lf 5704933443) (lf 5704933443)) (node (lf 1974385) (lf 7674737338654227218470) (lf 1974385) (lf 1974385))) (node (node (lf 10268893331) (lf 116553870213131) (lf 10268893331) (lf 10268893331)) (node (lf 135252682260630) (lf 116554004594752) (lf 135252682260630) (lf 135252682260630)) (node (lf 1826911) (lf 1103512766159634536) (lf 1826911) (lf 1826911)) (lf 17249018089)) (node (node (lf 720662262378037388) (lf 8412417942723020161048) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 125908377247941) (lf 9150666036628746534988) (lf 125908377247941) (lf 125908377247941)) (node (lf 15772442819) (lf 7453178237092054122508) (lf 15772442819) (lf 15772442819)) (lf 3326223))) (node (node (node (lf 9739988966106397196292) (lf 3424599) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 56628003266595) (lf 1053928081825628188) (lf 56628003266595) (lf 56628003266595)) (node (lf 5436465223) (lf 1103486371437723656) (lf 5436465223) (lf 5436465223)) (node (lf 1062978719843958954) (lf 7674755344256643710998) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 10805715081) (lf 3506559) (lf 10805715081) (lf 10805715081)) (node (lf 3154468903) (lf 1117009263874179124) (lf 3154468903) (lf 3154468903)) (node (lf 186922681532436) (lf 1103489671851704356) (lf 186922681532436) (lf 186922681532436)) (node (lf 132507191877809) (lf 909834889216999492) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 88520954929289) (lf 136347495432203) (lf 88520954929289) (lf 88520954929289)) (node (lf 1564847) (lf 139646433148992) (lf 1564847) (lf 1564847)) (node (lf 123710025195727) (lf 8781325793804024987656) (lf 123710025195727) (lf 123710025195727)) (lf 141304358953199)) (node (node (lf 10805829787) (lf 1116976278525083672) (lf 10805829787) (lf 10805829787)) (node (lf 14027382981) (lf 8855473099850629562452) (lf 14027382981) (lf 14027382981)) (node (lf 61029942616135) (lf 1044936278015803404) (lf 61029942616135) (lf 61029942616135)) (lf 3326235)))) (node (node (node (node (lf 548875) (lf 3211569) (lf 548875) (lf 548875)) (node (lf 53330676293649) (lf 8265096191712208519192) (lf 53330676293649) (lf 53330676293649)) (node (lf 1663051) (lf 1117021358502264918) (lf 1663051) (lf 1663051)) (node (lf 9076870067985174806694) (lf 936849887495585812) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 112710479126669) (lf 3506533) (lf 112710479126669) (lf 112710479126669)) (node (lf 15637880999) (lf 8855392004271011168284) (lf 15637880999) (lf 15637880999)) (node (lf 1712209) (lf 1103473178103300116) (lf 1712209) (lf 1712209)) (node (lf 69826438291535) (lf 7453232291282698944544) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1220629) (lf 4295393287) (lf 1220629) (lf 1220629)) (node (lf 11216124835161333678096) (lf 1080987063388209204) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1794139) (lf 1103486374122078256) (lf 1794139) (lf 1794139)) (node (lf 2007251) (lf 8781695136252470034526) (lf 2007251) (lf 2007251))) (node (node (lf 10537361555) (lf 126452897726550) (lf 10537361555) (lf 10537361555)) (node (lf 13624729795) (lf 1080990361923141696) (lf 13624729795) (lf 13624729795)) (node (lf 15101321425) (lf 8560226073697495678984) (lf 15101321425) (lf 15101321425)) (lf 3162371))) (node (node (node (lf 872488965) (lf 3227973) (lf 872488965) (lf 872488965)) (node (lf 1008894837821472912) (lf 8634058094784834912280) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1053955576194228418) (lf 8855491120846208843872) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 16712016103) (lf 7453205264187376533526) (lf 16712016103) (lf 16712016103))) (node (node (lf 647215) (lf 3285391) (lf 647215) (lf 647215)) (node (lf 1044936280432230536) (lf 8855464061865049227292) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 14027432081) (lf 1103486372377247766) (lf 14027432081) (lf 14027432081)) (node (lf 131407411994831) (lf 1071957877390688292) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 7822122132367603810436) (lf 128651921014836) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1387137825643986964) (lf 1144046255204073524) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 999920078253801626) (lf 1103503967247908926) (lf 999920078253801626) (lf 999920078253801626)) (lf 16712130791)) (node (node (lf 2214830093) (lf 1080989262411497483) (lf 2214830093) (lf 2214830093)) (node (lf 13758931139) (lf 1053954470104973388) (lf 13758931139) (lf 13758931139)) (node (lf 6778806339) (lf 8781316788803793485836) (lf 6778806339) (lf 6778806339)) (lf 3326217))) (node (node (node (lf 13221798021) (lf 3178833) (lf 13221798021) (lf 13221798021)) (node (lf 1315079680977813508) (lf 9150638986443679940632) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 121509793849485) (lf 9150666053121420951658) (lf 121509793849485) (lf 121509793849485)) (node (lf 1630363545429098538) (lf 7305703369191469744150) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 3288473613) (lf 3449251) (lf 3288473613) (lf 3288473613)) (node (lf 11879620749) (lf 1026932871938015284) (lf 11879620749) (lf 11879620749)) (node (lf 14698586323) (lf 1103473178908606496) (lf 14698586323) (lf 14698586323)) (node (lf 62129454063665) (lf 8191291208715307974694) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1253401) (lf 119852807749643) (lf 1253401) (lf 1253401)) (node (lf 1556650) (lf 1035944469373550656) (lf 1556650) (lf 1556650)) (node (lf 53332690001999) (lf 828743704423596040) (lf 53332690001999) (lf 53332690001999)) (lf 2105581)) (node (node (lf 990879889489035404) (lf 9150287705672744402968) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 8412670172895966150788) (lf 1053958868151484500) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731139018789) (lf 828753600296828940) (lf 57731139018789) (lf 57731139018789)) (lf 3162391))) (node (node (node (lf 1188963496839159814) (lf 3440987) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 1324114368627269638) (lf 918820090991345692) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 6375989323) (lf 1103496267042521096) (lf 6375989323) (lf 6375989323)) (node (lf 1941739) (lf 8781587010278994346006) (lf 1941739) (lf 1941739))) (node (node (lf 14027071633) (lf 83571943931928) (lf 14027071633) (lf 14027071633)) (node (lf 7449468967) (lf 125351037157428) (lf 7449468967) (lf 7449468967)) (node (lf 14295802005) (lf 1103503965503078436) (lf 14295802005) (lf 14295802005)) (node (lf 141303419314353) (lf 936857586492899398) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 12416393367) (lf 1008918473160097803) (lf 12416393367) (lf 12416393367)) (node (lf 17114325151) (lf 1053962166686400576) (lf 17114325151) (lf 17114325151)) (node (lf 140202833862815) (lf 8560009900915381501960) (lf 140202833862815) (lf 140202833862815)) (lf 140204310388959)) (node (node (lf 10671579287) (lf 83568655597592) (lf 10671579287) (lf 10671579287)) (node (lf 1712327) (lf 9371999948313946046548) (lf 1712327) (lf 1712327)) (node (lf 61029808136231) (lf 8560199054298754662412) (lf 61029808136231) (lf 61029808136231)) (lf 3277089)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326257) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 87046201075363972919787536) (lf 9150539907251877609496) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 99740291179273090748661770) (lf 8634085152666482901082) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66528037642343) (lf 8191237155624174780436) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 13758472325) (lf 3178857) (lf 13758472325) (lf 13758472325)) (node (lf 15637815461) (lf 1008892084881113116) (lf 15637815461) (lf 15637815461)) (node (lf 62128917192721) (lf 1103490770289606676) (lf 62128917192721) (lf 62128917192721)) (node (lf 110620845065368920025317422) (lf 8560081971703559094304) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 46730922074117) (lf 116557292929076) (lf 46730922074117) (lf 46730922074117)) (node (lf 16174686383) (lf 1053967664244621364) (lf 16174686383) (lf 16174686383)) (node (lf 1558297154224209946) (lf 1103503966308384816) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 135256306630866)) (node (node (lf 14698143899) (lf 136348502523990) (lf 14698143899) (lf 14698143899)) (node (lf 15235375299) (lf 1117021358502264896) (lf 15235375299) (lf 15235375299)) (node (lf 123710025113761) (lf 6051198665889813790732) (lf 123710025113761) (lf 123710025113761)) (lf 3252619))) (node (node (node (lf 1409392645) (lf 3227975) (lf 1409392645) (lf 1409392645)) (node (lf 2885984291) (lf 8486511163792654336024) (lf 2885984291) (lf 2885984291)) (node (lf 1679437) (lf 9372063005305799114848) (lf 1679437) (lf 1679437)) (node (lf 16175145189) (lf 8781370837496880168982) (lf 16175145189) (lf 16175145189))) (node (node (lf 1433745) (lf 3408241) (lf 1433745) (lf 1433745)) (node (lf 10994736874783047434250) (lf 119852807749684) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16175079633) (lf 1103496267982045206) (lf 16175079633) (lf 16175079633)) (node (lf 140203773452495) (lf 882806693175001126) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 954848893111279748) (lf 136347495333899) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 12416508055) (lf 981896874993221696) (lf 12416508055) (lf 12416508055)) (node (lf 14832853197) (lf 1103496271203270726) (lf 14832853197) (lf 14832853197)) (lf 2023655)) (node (node (lf 121506840682651) (lf 1117024657037197323) (lf 121506840682651) (lf 121506840682651)) (node (lf 125907840311491) (lf 8634085144969901506636) (lf 125907840311491) (lf 125907840311491)) (node (lf 6913024035) (lf 7231799293808627335180) (lf 6913024035) (lf 6913024035)) (lf 3260685))) (node (node (node (lf 188423) (lf 3293521) (lf 188423) (lf 188423)) (node (lf 1351843) (lf 85766202359836) (lf 1351843) (lf 1351843)) (node (lf 130306155323533) (lf 1103463281693196296) (lf 130306155323533) (lf 130306155323533)) (node (lf 131407546245323) (lf 999900282413105174) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 5435957257) (lf 3187075) (lf 5435957257) (lf 5435957257)) (node (lf 129754184630412) (lf 1144026463994478644) (lf 129754184630412) (lf 129754184630412)) (node (lf 14698569875) (lf 1103496268653133856) (lf 14698569875) (lf 14698569875)) (node (lf 132507192107241) (lf 8560199070791429079082) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 18143619751945) (lf 125351036977163) (lf 18143619751945) (lf 18143619751945)) (node (lf 532533) (lf 1144030862041055296) (lf 532533) (lf 532533)) (node (lf 69825498701855) (lf 5903633718300100444168) (lf 69825498701855) (lf 69825498701855)) (lf 1941725)) (node (node (lf 4228128799) (lf 954846689523826712) (lf 4228128799) (lf 4228128799)) (node (lf 12027664488512300269574) (lf 8486484175180238897236) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1603336999258325028) (lf 7453250294686092181516) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3293463))) (node (node (node (lf 1253513) (lf 3244383) (lf 1253513) (lf 1253513)) (node (lf 1433767) (lf 1008892084880932892) (lf 1433767) (lf 1433767)) (node (lf 7449862223) (lf 1103463281961631756) (lf 7449862223) (lf 7449862223)) (node (lf 15906676941) (lf 7453223280784909303834) (lf 15906676941) (lf 15906676941))) (node (node (lf 1543675923) (lf 1008889885857349643) (lf 1543675923) (lf 1543675923)) (node (lf 12819243183) (lf 136347495612468) (lf 12819243183) (lf 12819243183)) (node (lf 12618104422856248672326) (lf 134702523793446) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8892402629997261095088) (lf 999910180299456586) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12416393365) (lf 1144026463994478603) (lf 12416393365) (lf 12416393365)) (node (lf 4362592289) (lf 1026943867054456896) (lf 4362592289) (lf 4362592289)) (node (lf 1008928926708908190) (lf 7674593206973476683784) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 1153061708850118878)) (node (node (lf 14966579351) (lf 1035911484024553496) (lf 14966579351) (lf 14966579351)) (node (lf 1630345) (lf 1035947767908483158) (lf 1630345) (lf 1630345)) (node (lf 135805726957799) (lf 828744804740546580) (lf 135805726957799) (lf 135805726957799)) (lf 3227941)))) (node (node (node (node (lf 1597573) (lf 3277119) (lf 1597573) (lf 1597573)) (node (lf 88521223381137) (lf 1026904284635775000) (lf 88521223381137) (lf 88521223381137)) (node (lf 120410416455883) (lf 9371981937213971415130) (lf 120410416455883) (lf 120410416455883)) (node (lf 1621361844068098150) (lf 6125012669280108625942) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 253969) (lf 3359083) (lf 253969) (lf 253969)) (node (lf 12416589961) (lf 8265123215508996046876) (lf 12416589961) (lf 12416589961)) (node (lf 12396716473473078755344) (lf 1103512760522489876) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 140203907735787) (lf 1044936279357980704) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 83418980732527781374738436) (lf 119855827861556) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16174686353) (lf 1053968763756265524) (lf 16174686353) (lf 16174686353)) (node (lf 122610379350171) (lf 134703463465030) (lf 122610379350171) (lf 122610379350171)) (lf 2023543)) (node (node (lf 18143888236565) (lf 1026940568519524363) (lf 18143888236565) (lf 18143888236565)) (node (lf 55531042021443) (lf 1144050653250650176) (lf 55531042021443) (lf 55531042021443)) (node (lf 17248821457) (lf 828743704692031500) (lf 17248821457) (lf 17248821457)) (lf 3482023))) (node (node (node (lf 4630814725) (lf 3162443) (lf 4630814725) (lf 4630814725)) (node (lf 11208532131) (lf 8486529178191163850776) (lf 11208532131) (lf 11208532131)) (node (lf 44535388872717) (lf 9150666049822886068324) (lf 44535388872717) (lf 44535388872717)) (node (lf 1908965) (lf 8560027923010472411158) (lf 1908965) (lf 1908965))) (node (node (lf 1695879) (lf 3506545) (lf 1695879) (lf 1695879)) (node (lf 1925291) (lf 128649974513716) (lf 1925291) (lf 1925291)) (node (lf 8855446076609906966672) (lf 1103469879971020826) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 8855513644349823500462) (lf 999900283486847014) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10256524826167014998022) (lf 112159246352448) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 104465954029718) (lf 1053954470104891456) (lf 104465954029718) (lf 104465954029718)) (node (lf 15101304989) (lf 1103509466014089296) (lf 15101304989) (lf 15101304989)) (lf 25233924214)) (node (node (lf 88521223348365) (lf 702645109048705048) (lf 88521223348365) (lf 88521223348365)) (node (lf 13758931077) (lf 8855464088253328293964) (lf 13758931077) (lf 13758931077)) (node (lf 15369789603) (lf 8559964867118130970636) (lf 15369789603) (lf 15369789603)) (lf 3211535))) (node (node (node (lf 1237127) (lf 3424597) (lf 1237127) (lf 1237127)) (node (lf 1876133) (lf 981870486713958428) (lf 1876133) (lf 1876133)) (node (lf 8707854107422429315212) (lf 1103472077786349576) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 129207851638955) (lf 7674728322658879438870) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 9731940489) (lf 3383707) (lf 9731940489) (lf 9731940489)) (node (lf 3288719403) (lf 1026937269984591924) (lf 3288719403) (lf 3288719403)) (node (lf 186922681647172) (lf 1103475378200330276) (lf 186922681647172) (lf 186922681647172)) (node (lf 132507192074449) (lf 1044936280431722544) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1261025489527668744) (lf 128649974513675) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 69823350956079) (lf 126450683002944) (lf 69823350956079) (lf 69823350956079)) (node (lf 69825364418639) (lf 7010438362724686807048) (lf 69825364418639) (lf 69825364418639)) (lf 1720444884563640414)) (node (node (lf 6375596059) (lf 1026904284635496472) (lf 6375596059) (lf 6375596059)) (node (lf 13893165251) (lf 8486529211176512684116) (lf 13893165251) (lf 13893165251)) (node (lf 9003056068993060733092) (lf 7453277316283856453644) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3195163))) (node (node (node (lf 614411) (lf 3408225) (lf 614411) (lf 614411)) (node (lf 11879637157) (lf 1080949679992602652) (lf 11879637157) (lf 11879637157)) (node (lf 16040730831) (lf 1103473177566429196) (lf 16040730831) (lf 16040730831)) (node (lf 62129856929895) (lf 7453250302382673575962) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 3422740499) (lf 85770967089180) (lf 3422740499) (lf 3422740499)) (node (lf 16040452267) (lf 1035947767908483124) (lf 16040452267) (lf 16040452267)) (node (lf 16711950549) (lf 1103492970520854566) (lf 16711950549) (lf 16711950549)) (node (lf 974947) (lf 1044957171689521246) (lf 974947) (lf 974947))) (node (node (lf 12416393353) (lf 1053958868151468043) (lf 12416393353) (lf 12416393353)) (node (lf 1597507) (lf 1117015860944044096) (lf 1597507) (lf 1597507)) (node (lf 1144036915530023070) (lf 936849886690279432) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 1148553160883421374)) (node (node (lf 35736342749209) (lf 1143997876692058136) (lf 35736342749209) (lf 35736342749209)) (node (lf 1908933) (lf 1053965465221333078) (lf 1908933) (lf 1908933)) (node (lf 135805726941383) (lf 6125039689778361270292) (lf 135805726941383) (lf 135805726941383)) (lf 3260711))))))
set_option maxRecDepth 524288 in
private def p39048 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c6c2f044f18e3a13c23a5c7190e95422e3198606a1131e143ac4ff7860a3f62033cff700cd421e03d80f9033e0612842c5c70055420e3c68758a10319ec16a4fb985c603641bc830a900f3ee4403507f8cf6116a79bc5971e6d01be06a806ea0fb164c11543e580c60f9283dc7d3103941e633782d6904321ec41048459046211283bc4ad08b51f7646b87dca0eb01e40678039010541ce07b8151027d41c601383cea0df07a4063506d828e0432835c2ff0d8905e60bc8fc0a0d31b3c24e426b80b209aa3e1c5a1045102c63e180b0a0cf213c24c506581e2418e23d80c6a0c303c482fc47d018d417624480c6a0b703a406350598d9a126a82bc3790421415632286fca0a70c6c063505190661e92827c7df106941360ce8226a0970d241a047bf816221043df501f870a407a3fcc7f901613e3e1738f8ea09303c4823484191b22102823c2f3018d411603d82ed0f7b015405887bd11ae1e9403580071f21410e18f80c6a0831914379503f8092026a81ec16b017208ba7dac0b11f6a050281dc06105ea031a81bc1dd00f640da81cc47d0afd40de07e8fd0a06b12bc0635033805e021a818c0d508da1e5a7e4c46500aa3f22817c05507b140b606a84730bd61e5a815c0b10f7a235c427849aa05312d4063502780aa002403447c78f8e02c280ac055202940963158604a0471d741b2502180aa05540a0501f8c96106a80ec5831e59406e3d488528f2f01543cb50198f320f6a80bc7bd0161405605887bd11ae1e940354f919f2209aa461c8db11861c22804c0552011404e3d48810a02322ec037500f82aa4036069900b80aa01ba804c03300cd401e0aa80d305c220027d6c0551f59401602a803500d13ef61bc83109f3f160c24e480180aa3ef443d880104d200440038f9e9f7b01543d687d71f791fe63fc826e903f22bc40f480b90f6202a801c2f90d81400617c86c49fff017c0fb814c905f231c4174ffd84820b5a41ec82310793fee3df80b09f4b02c47d281849e5b02c424e8f2d0f793fe617c86f29fef3f541084ff580aa032c04180691fe71ea43da4ff18992152428a42b580fa0ad27f7c85910461eea3dcc80b10f61ee27f6c8cd10493fae2628f849fd33d4c2c34fe78e421cf27f2c8e110db236c43648cd919e23323e2c7c501613f8e434888511cd217646d885c9fc31ca42a887629fbf0fe437e4fdd8c2a3c9a46ec8df11ba3e027edc62d0c153f6623f80c69faf122c2bd480591ae2012138c2390bde09c23fec8c70ff93f563f687a9918e1ea27e9c15504213f4602b80b11f6a05127e5c0c308693ece4038fb906191ece46c87b29f173e2c1864faf8c8a1bd27ccc5d30e123e64443483791b2201a3fccfb30ff91e7602c8fca8f3320f4058879d0f8d1e463fc88010f221e643d2883b1f5d1f063e080b08f2f02c43de87c10f221e5c3d288371f5f3ebc0354fcf918e20da7e6c80110f620ea7e5c23904d53f261c283d89f8f06fc1134fc5870a13d41ee4fc381de16841174fc18b2608ba7dfc0fd1f613ef60338005027d0c3e18780b09f77020c18587b31f7323644074fb788f2031a7d8cfb101611f4e46387d29f6b1f4c7d9c8c70f813ec63e18f45027d0c3e3e2830f102b1e6440a4faf80120f623e7c8d70f9d3eb603388bb816222ec3d247e3915e1f8a7a4cf4906153e6e7cd87f89f57076c09f4fa991ae1fe23efc8d90fbd20ce46b88329f4f061c0588fa58fbe23643df4fa38fd2084a7d0c0d9042202c445d87e88fab1f5445787fe9f3f04fc0338f9d8f9e3e6e46b87a48f9723643e54f9991be23027cbc79910013e5647088a191b622827c9c0db04213e4640080b10f321f127c7c23904d13e361858f8b8162203445dc8d70f791e7e3cf88ba9e3b3c7439d4f89891e116a790c7211e413e1e3c186a50ef1091e12387169f0b13843d0c8630e7e1e8446947a38f4623727c1c08f08c13e0639087629037236c40d47a38f46232439f4f7f818a15f27bec7190f0e190c3a54f7b9eda161a7bcc7210e7d090e121802a9eef08342c34f758b0e130c4408f7390be13827b8c6410de53dbe2c28f6d90ba236c43f4f6b89921452462c8c50e11217e467885e9ed31cb43bc47db8f421f6a7b3c85b10d7237c4354f6590d6237c4644f638e1221bc46788c49ec313dc42d886591be21927afc7171ebb009401385ca9eb71514047822303953d662a08677078e116a7abc73b1eab16147a9c8cd119e22027a8c7810e953d3e26184de9e9b121c79a4bc38a7a08aa2cec38f0b392f06240838f08692ef65de8bc10c2618645e24bc1978e18545e14bbd97822efc30b8bbc8003001c00082e104d63d2e1868f498ff2235c4064f4790723d1645787d49e8702fc015424384861c5a7a0c48308693cfe07381e902ce089a79ec6f30dfa0be479dc48b018d3ce629e845c9e6f11f479ac1ed0aed21d646b88749e670584080812e846314f4230422b846202d41154f318cf61d62797c49910663cb646b884e8b4b0be4361459d890210b22cac5a50b3a1d622c6c5950b1a1d622bcc1ed044d15d62bc80c30ae93cae23c842c9e5315143ac4f278e7a174c792c8cb1113236c4444f238a7a1d6225cc4110a31129e25384b9018d3c8639e8f1f8ec23c764648f1b91be237278cc7250e7d3c5e085819a9e2b1344269802a9e271524788c4c90a25) (ReplayFast.packedGroup 6 0x1bfc3af51c78a8a02640e751c5a37a15448e1c85b23833c6c3af51bf8b56174a8dec4c309c146ee2f98891110d46ce26191b29ef7130c2a88f7b09c13e662d58f98a37315447f091b78b0e46d644188e6a3673f84270885f11c546c629d8758826f1c847f54131826e006c09851af8d021d828d6c6690eb146ae24586c2a353039425f51a78ba2222c45151a58f0e1d628d1c6710df94686438884b0889467e1dd84f0a33b217444485d10e06137a8cdc3a1088946662ad851aa32f130c42e84dea32b133c27851938c6e176a8b4c09922d1464629b8099231f064c0e6517fa2fe46128c6c78b0eb1462e42f84dea31322743295187857e0d528c2c6810ca1460e1ae8350a30314dc212852aa2ff226c423517d90fe16128bdc54b0a2d45e6469873ea2ef13147b9cf7310dd45d6465873ea2e714e40c9852ca2e308342c4516f8b7e16f4015516d891e16128b5c4e109be043c1cd9169839e11840fe848f0b11459e267852aa2cb01fc03e8650a0870c5c82151638e161d628b0c6ab0d52031c8ae84bd0b4d457e35580c6a2bb088c10d80c6a2b70afc33151598b7617724adc2bf069d24ae495835712b5455e4258870a2ab01fc03c914aa2a701fc03e9140a2a3194c8a7c73b229b2334451514b8926110a8a4cff1228f21bc8a2c8cd0e7d450e23e84bd018d45062d68652a27f131428c513d80b220ec7e78f970f820034135513b81c2031a89cc5370a6144de2188435071208c289ac38522670f64898d05100d5444624381e7222214941118576a25f07b4077905ea25b015c27a88cf1e8e0512895c1ab010544a6171837906c1449e01a912581aa01aa891c5c10cc144861718379223f1f1488ec82106c1446e01a83d92233414403451178082026a88ac2f90dce11fc35f51138cf6117a888c5251e2d443e05c80b72152170436046978d92179c34b510d86f2075c033510b83c204fa85ec66b21793ece11b8fb2a21307a41175107837e0114168822b026e1c742ca510583d608ba842c5c92109440e013810507ca44062fd85ff0e2d43fe2a18758a1fb0f9420650fb83d6089a1c8c39307221c5a7d2c07d05d23e9287cc53d08b543de7cd826aa12700140364f3fa1263cfa44fc89f10de144a87ac6a90eed43ce2628512a1e3152410950ef9f3609a27e6cfcd04d943b624383e48423068410850eb88d22212874c05f03ea031a873c02f087e01a4872cff30109438e3d78859093943860f48169044d437e3368666a1bb1acc3bb50db8b76176a86cc6690d3e19927e3c1611f8d41be02f906e8dd71bc43758758a1af032c0178068a1ab0bac3e050d38a1e062a868c5410eb1433e0ee8184a19b1ea403650cb85ee07e483050c983f23cea863c6c30d82170433350c587020f5a861c6a1018d3fde0fa805f1fed4306135801507b142d624590b4a17f0b842f486cb0d2d3cee1828f3aa17b16ec3334fcd9f9a0f6a85dc5c10c1542e63348666a16f3f5410950b58eea42a2859c43f01091bb63d2806a8dd31bb43748758a1630b4c3ac50af81ca071422a809aa15b00241eb4f4b85c217a43658f4b04d542ae27a81449f4722147d150a9860a1b0a853c38707c942962f283e4a14701ac7cd8f8ea14300cc035509f8bd6401c3ce509d8bd6426e1c083d8a13316ac7935097896e1bf284ac30520b9424e117853f0399424625686fc9f670b7c7d982b6a11f19b43ac4fab8f9e3eaa846c7a9201541ce7ce8068a0cb0e341c58716a0b3077c442503780d23e747d550338f0a3c8a818c8830b093eee06780391f7540be0418ff50f6940b67fa8810a04305547d5501f9f2e1eb4035501784de401e7e683d89feb1ea4035406f80aa01ba7ddc0791f753e4602c8f908ff301643fc4fc581ba41627dec07f20613e7e170902c8f23016c3c84bc381ae126246fc4691f3d236e1718fbc91b301fc80f48d785da40da138c05b04e1233e2378fc4918f01e47fa48c58a8a2f0a460c1d520e522f603190649167075481048b183aa401a457c467205d22ae03c903280d70154035406d80aa01b2034c05500d1061603d818484d30164134408780f2021a0c3c07b030d062e03d818a87b3016c1ec408380f2020a20bc07f082d0f5e02d83d687bb016c1ee43db80b60f6a0c4c07b031109b602c826c84df0164137414580ae05120a0c0570281050e02b8142827f015c09f441580fe105220cc07f0831021603c8084811301e404448a58926110215bc07d056d106e03f841a913f233c4624893919e224a433c8cf10cd222e467888a9093236c4244795918e1e523fbc8c70fed1f3646387cc910b235c80b478f91ae1e3a41fc8d7115520a646b883e904f20a44134883910a220a439c88510e521a6442886890c72214431484d910a213244ec8bd1149225645e8894909722f4425488d917a2232384c8df0e11226e46f889e9123237c4484823904622ca43dc8231139216641188589063208c418487990f622c2416c87b1135206645788788fdf22bc3f7432591b20c923c9c8d90f251fd646c882c8f3723643fa470991821c22192c8190649005e3cd80168f2b1e5400b47938f26005a3c7c78f002d019e069805500cd3e3e02c8f8e9f5703f402b8faaa10f074c8434f518e323d427a6c5931e99177638d85dc829b017c0a645db8e36176a2f1c71b0bc5177e38d85de8bc3)) (q (ReplayFast.packedGroup 6 0x4d46308874f0c26186449589370e5e4d3e1a5874a917f124c8aa86d5109a22fa9a6c445074213f448c534b914222dc3695349a29a1cfa9a3d13304d94d162dd866b0bb94d0e0aa860ca6831b549018740a67f03543c8510d82ae00c4886533d890a0bfc32e86be8f2344cc3c8533b891607e43ba857aa673012c09a53378742482299ac72b0e4a1ca462653338e6e16e43025331858a0d52463c02f118d3cee02e80df1e754cbe11a932d85da09a288bc0df222d4cae267852ca65317140154f1d8e423c743af5327870610e420a4fc783d203847e35325807e173c1d453238906149c2bd53218a7e1af63c592ec8d771aec06286bca63f0afc16a51bb8b5646fc34191ba9e5b0b8c06e86cf1e594c763cd87faa4e31c8c2d592710e794a562f79294a6371e243ac53198a8213c298bc1b501354c5626284dea6271e8c3af5311835a084a987c7fb04d14c362c7850f0aed4c2e34e8608a613149c0cd5223856a202c911530783c64c1627a8140a607078c09f51798a6e1172434c72509ee21a48bc52f983aa034c97c52ff83564bfa980c07d04721e4a97fc0cd01094bf638a84f0a5f7480c36852f982aa4bde85b8068a5eb08d413445f18d0617c2979c94b06ae246a978c2391f211e76173879ca5df23747f352ed8cea1d62975c35d25d3064c1a852a98e6a4aa2973d0b7201108f611e823b0e114b9639d870911914b8e42087fa8c1b0bb440046098c1a1c4430452e1817602cc96952df8dd21bac15752dd8f061d6296dd2710e814b66390875ea5af109433052d58cf6026423052ad8e664ab2969c17d045d4b467f48740a59f02fc01192c6a59b0e1420a52cb8a6a1d62964c8830b0d38a605d80b3029e08bc71452c78ce619a421752c5a3c601a2899c015000e44ca7a8c72d1ea14b0e0fe8180a58300d403492bf87524af63fa87a6a57716ac2e84e2980be017471452b38f4a20cc1eb51c18cf21d6288dc11909cd3c3e1c0911a9e17404c1864f0986ba0d1a769c7f5074d38a66b68e291a9e017c02e8d5d82a23572714c05f1ada01746b54d6d9ada05540ab8df69adb38040a98e289ac709ac3ea81449aa7017c02e8d631aa635b26fdd1c1029e4a9c05f80bb0166140c2be8dfb045e3c226fdc0bb017e15f40a78021003204cc02f805d1bf6358c6a9c1511aa537ee02f8ed302ae37ea784c05f00ba35b47198ed3829e02ec05980210032054c0aa822f0266380a768cf091da23b242f38ed29e133c3c78485e91e153c3e2f585ef1e1d470628592b290fb470443e52b98ec640c681888e6a56f018402f873106894ad629c819303914a9e1a592a6a56723bc958c35711d94abe1ab8928a55b018c03086a50c194aae29c8758a553018402f836b068d4a9e39686471ea14a9633c85e2a547018c03092a18b72182a94fc1192379409e3d58839204e0f5a894c1d722514a761708f908f231e44135529b83de4a660b6814ca52f08d494ac2ef04d54a4e24c8ff59fea214a948c465087210541d3882f108543d63c190f4a07b030c81e528f8d5e1704302528d817202dc3ba86c4a5170e2421652898e6a1de23f2c2e5019e1f023dcc7e5030a001400887b88fcb1f943f1880b0f6e0ad40038082a50f14440c5502383ca0bc481147b985be1ee2942c1db01fa0512941c05703c61f12940c3970e2d05860b0814ca4ff149c2ce46fb809a13bc1e746f78dee1d3c37d527d890a19641cb842ea4f745749335279913a21c293ad27524ee271c08c8a8aa4ef044c08d8a10a4eb277c531811515bd49ce02f80c6a4e3232c44485d0a4df1a94936c7330eed49ae391873a8e0b1c1419752698b5a1742933c53f0b4d49960f591ea8e03152c93287030e0219347ca875ea4cb152c8e4925ea49716e49255263909a223a930c681234f16b48d3864ca4bf152c289525d8cfe16cc326525b8cf6026416b525987660f140155071803641c292bceb11d76192c7615255911622e287bd0f700d5494e03b82b0a4a3216c927c86509f1493608a91bca49718942ed4f878e663e1a6dbd24b1b7a10e46db524b887610f472f52498e5e1d2a923c86309bd49162a2845ca48719f43b052418d3221e43e2523f8b5a174a91ec4110c9948ee2088512a473131427052378822194a91ac4cf0a6117d62fa8716a46722342e8513588da44d2918c54b0a2948be01780691fe622aa916c69f0df148ae7ce813ea4533c4c913c549244b21b443f8586a44701f416f87c4a443164c2be521f81e212fa90ec059046a1e3a90dc07f08de221290cc2ed03ca1f0290bc235049d48563938760a42703b48f0521181da483e0f680c691bb2374464520d898a1452905cf250e7948262d685d6a40f10ec21c8da2a40b1b4c901c79f11a1480642f88a2a23344641eb51ff9fca14528fec0ef01c236a28fdc64b1f6547e6017843b010947de2888414a3eb012c09947b981061ee415a51f38fc61edc04251f183b603f40c251efa036126a8f6c581093147ae17e80c6a3d319b433151e78f5601a28f2c0f701fa364a22bc4570cea12fa8f1c7930f4d47860f580c6a3bf00c40344fb580ae3ed28eec04f0055476e2e191d98e6e1c5a8ebc0b9016e1dd4360480785be0c2c40382b4a3ab19e42f051d385be08dc15b51d188ea179c1ec51cf8c9e47361ae91cb85660d3a8e4c87311ce21c444e86810c9a) (q (ReplayFast.packedGroup 6 0x506e340868b16414ff638c872d0f021ddc2428435072a0e5c9fe5189a82a46227b2cb7b172e2d445cc8f6516dd50664399417898a497a7b2c4c524be1c847b25415890a1294a09c31d2801504678d8fe0a81f2c045868b2b281b131492f8f6709bd458e87a878322c52ff62ad8bfca8171c8439d8f2111961a2c4368af11e262bfaa04c35b15022a0c53d868b1e41501e8ce88caa80b046c08c89bea807152c97754018c8a1bda8c4c31d23114ffe4398f12a7fb1cb438b53ef8dd211828c4d37923120b2c9f753fb895a11829fcc36f276546269bc84350046462416d82b90122031c9fbc36906a14fd69328350a7e7037481553f186b229828c4c31d26f246249f753c589864f129f7c435071212b49f751a58e3246929f7c4610ea241529efd3e9156546269bc8435004e066c0f3834d03060e241cb82b3081e0b2c225844f23aa4f7c9d993ed26fe0d6c1ab93b714ea2a0c53c918922f54fb63c585a6a7d744fc7b2cf650e794ece3c193b2a7bf0acc9ca939727d20d6452f93df14c54fa655b8abb27bf44fc8c4c5ad231221c29bcd3df26f13e162618f848f431e8427353df813214dc20f842303260aec8c881cb0a5a04140b0871306a24fa400c806127be04ca9f4c02b24264f9e02582daa7cb030411753e38b124f867a98740a7bf05c41a2537b8cfe2faa46ec8dd0e7d4de69bc937aa7bb16cc3458654a7b715442c353d990c6234c7f353c582363e129ddc6270bb94dee29b852d09ae1c5438782bb06a21d641ae937b27761e2c3c2878908464dfc9ba802b278a0d6c1ab8a7915062a0453f861927af1a047904f858e4a3e129ddc2b327760dac1ab835b14fa103c53b835d150629fc5398fe11f2a46129eac3bf08c14eee1ae87830f0e0d6c1ab8a8114ee2a0c53987a38e421e8c7f0537b8a6e14b4387875906a20d74159840f27760dac9bd8789272a4f1c9e991850d02227447287610e421ca457b53d394d24f461ac8ac0a6f70dac1ae9397081e4e549e393c906b24ed49bd8a5d113a23947f053cfa30a1a049e6c89d279723943b0515195762b0c5608ab50b5a18643929150a77714dc296835105760ae426b841f08464eec9ba8369018d4f2655c8a57156a46cc0d691b8a78f29b41ac8ac4a78b0f2c9e1c2630bc14f064668fe6993f326c64a875d193d4eee0598091277600aa9dfc68324294ef60f380c6a77712d418f8461009e0b6a9dcd3b5276f0d6c1ab8a76a76b29841ac8ab8a767458c3bd538586ae2dea4e2c119023627129bcd37927094ec62f58f1ca75f097c2f053ad8e421a2c2d993490ca94eae4658fe6a753453493553a78c764e6612f85e2a70b0aec0cc9399083e108c9ba9383270a00aa9d2c7211e4d4e8e12f85dca743232c39d539f840a27d29ced14d23094e6e55d835914c54e6615d81990a6e118421183bf26ea00aa9cbd39706b60d5c538539794b60d64559539594ce4e061ac8abea6eb4e049ba53938c6618229c8c6390bc54e3e10689bca71b18fc2f1538b880a4e2a3bec77d0ef61ccc99e538b87de18229c4c72d0ef54e1e3229090a70b03c412e82daa317462c4515379883e108c04b809126f14e0e15c8197018d4de69bc82b9032e031c9c0c35b06ae240a9bfc35706b629f29bec2ff0d814de60cc9378a6f729a48c28a6ca6f34dd415d802aa6ef079c116537591fe0d64488529381ae4a4a3dcc2e30f713e960ee8fa4a377184c8dd52718c2a49c22f8c7270be1409e06b9026a5230e0c94847e580f21f9290cc0592431471639491c4a25b078c896469788ea1a5a881c48922054dce2358fc4a63f19bc98f537181da442201cc039010d4c0602c93008e031a04380528783be4a1a22bc0e508ad485e0199216a1670344859521385ee484a910c1ed244144ae01b912aa33313248cc50978f16425a848c6732121439e06890e691bf036c46f48db81b2236a46cc46d11b109c61758270919f016c46753678a724d9a9adc53526b54c9e2329326a64707cc991536f83e64c22970c5a325c14bfe01b92fea5ab151496a416183d2058294dc10725354db630991bea1c303b487048c180ae2302455c0cb115549be3c1926ea15f01148574f698f023da24dbc09b009226da45fc66f117d4dae2f78790a6d31c0c28c5367832614ba9b2c19306a94d56322840c936f007c0229195086522fe9aa89b7117d4d8e245934d85fe031a4dbd363269a01fc03c86790cea26bc8a988a3114e233442684450742260428189951e3226da9b1c67513654d862498584a6ab22fc337935506ae257a9afc07f13223c4c4d0535d8e4a1e8494f53598cf219bc4d653558cf20d5c9a6807f00f201f49aa8653114e21348aa844512ae4d644a9535b83264caa9acc3a109fa251a9aac5ad12ad4d46311874b0c0e18141f482810bbd4d3633d8357128122fe9aa88bf0cf2249c03f80790886211c44d9350924b18643a048bf8cf2249c33a893300fe01e433d89150926249445f884b26994d5e44585d2917f234445f867512661b3c2838937123a4d4e392873aa6a3454c3378930a697451c78948bf917e19d449948bf8cde24c445f915326a522fe9a5892b26a219bc498874f00f601fc45388a110e622dc369867d0d0224ec93685470a2e24842b48925117e4d5633d8914a6974d44337893100fe19fc9a5925ca6a34d449a9c679124d) (ReplayFast.packedGroup 6 0xd5c5b585ad28534d2432953ef86ae2dd2999c545234a30ce1ab8b7298634de43b382b90a8a02649d9813722d2511ca198bc127de13142a28099081e30c4619872128fd30ce04c8c3328f21cfc3a087230c2251bc6234c31898a15148d2840f1862314492fc54b24be21bc436885f10fe161c27081fd021e471a8b4c137155f0d5c5b7462f863a0b6a09bc2bb05722f04159840f0c5e0edca14943d155e04dc8b4944115ca2ba457391850e42228c466873d0c22185c9998ae0a883103ca4286530b6651048c29460a883517c5905169960a2c0c58391850e42228c466873d0c22185c9998afe826f02642a2840f160224bc5718b2b22d22ca41de92d5026e506623c84b328e12abe1db943d0a8a1c6c3ac8bc1081e2abc3c49419288251dca4286510ca6506c2d98b24a8ef151438d87590f12026448f83cb274d50a6317947727d145ae1e592d508f210d41cb93ae8c5f0ae4159840f22d652243179429291652344509485116e2b7c5728ae915ce18649f5548d8ca616b458e91851631522e57e8b0516062c1ca40c619230a4fac44d88b4a85350f42a28bc1081e1c643ac878928325204a4286530b5a2c24a148b18a90b131404c8545081e228c453885f10e644fc0c181cd021e13941cd92d508f210d40118027003e5212a40cafd16062c1c8c288a1116e4fac308861329014fae34092610da20e6c24792d48c5f02642a2840f162e2c045718b27165618bc59487210c3204dc0c193ea826f073408781368c5f2c0457184c516562c9ca1e8bc1081e1c643ac878928822c3492f886f10e2222c3cf862f28dd52268b59487a7d21df615c80990a8a121499e84350e66008c013801f072a0e5c1c492d5290a0d3438b874d0ef952160e681cb026603bc8bbc219018d45ae15c80990a8a2f04159840f234a4ecc8bb943322d62b7c56d8ae915ce16b432988a3114e2274445887311ca521456e84b10f164b54379839b0c2249a2a42c54b290745ec7c0d42d1f0145ae8b593ef89621e2c96a83ff0de545ae2a28099081e520c262916b28e62c242d686531146229c42f887327dd45ae2a28b1d162616b432988a3114e217c8b554838a8a46942078afd160a2c1c2d68653114623347f386110c2a520657f946f84f21822a19c0990a8a121421a802307124b5425a80c7031a072c0f58350a2ef2c04571946f22ed4ece9d9916327f20d3421a9433039a072c013801f043e04caa3fc73f1196217443693ef89c244fc087818303990ede2a2871b0eb202643c593ef076e0f2ca3ec0bf08694fbe38d80990a8a4b549f784790bb651ee1cb8434a2d32c048b48ae2a8f31514a3c43cb8a8a0edc1e58435005602e4061818f039a072c091822ea8f3232c469885d22d7220c8b554778a8a1c6c3ac878328be4cf2a3ac4b10f1618b43795473898a1514a0b886f10da217c43f916aa4db1e14936540f87364b528bbc40f22d212c43c59040a2d32cac2a28b0d281e505c8bb839b10da043c43f9168a8e30634063546f890a1b0421a838928db12b496a546b8f0a40cc3858776a72b410c37c52e58b661c8c972518990c6223a307c7330c1d2a861cb83890bb51d9e9bc82b3081e46243b38aa1272a4e5aa0ccadb28322b8a9cad39506b60d5c9bf942314ea4f2ca2f8a7aa8d31c8c9a4925ca8cf1c848a3d147282d4e569ca93c728c64f2ca2f946594ca0d6455e5463a872297aa30d45f16495086a2b9450a783185ca1f93c111c54f7630b926aa7971c9c34593dd284222741ae93caa8434f744538873284244faa2fc3bd2495517634186171e41516e0f78107033551661cd924aa7d30dac39a877e8e0f1c1c270514f9e263d9c8de4aa18e6a4f7c38d8485267a10d42dc83950e2d1d9e550918926f20acc2078767287650ac9f4945706b60d5ca11914f14f1515e1ad945586ae2a029f4d397278e4614340889d1142239445b94510e421d841ae93e906b20dd453194538c321b4a9f4d42127d151465358359158550aea1593d2a87b12143605419a8322ba28a7c619230a1c848a7542995fa1c0458e47678566103ca1e876726fe0d6ca148357150229e42d686190ca6513e45188cd0e81480646587408ecf103c9cb93950ece4f4c9008a6b14c616b430c86531146233439d871f27bf0dac3bf520186b22aec55b93df0b5a13140d38653240213823b3c74d090a1d9ca26c43525030e54940543d86d61df2a19c435004647aa550d18926f250f4a198aa0a8970e6c2725449a8464f1aa19c3bd274d50b61ae942183060d42557c6230b7250ca550c78927fa0acc207943b28424edc9cb9423285a2a841ad8aaea87b4de49fe87192312103c3ac853d287945de8bb9416a88f0d5c5a854459142510e45b86d0a8832c345938b2b15c62c0458f854b282e3f94a1fc7270d061d7aa0ccae50e022b72550c5ad0ca60d6c45394191541509ea138bec8c5f1844a1f830705b6092c8df862ea87f184436986830c5f18bc58f543da86250ee9bf9394a86350c4a10d3b5278e4f4ca10870128730d6455b543786d20d0aa1ac2af058a0ab2a19c72f0c0950c69db942306b60d5c53a870114fd50be5ca8683171950b6380942586b65092a15c35b28530d5c53f54278d062f92a12c35714e9508e1ad83571505508652f870114d130ae340868b1855507e340868b17cd507608d811913a1)))) (q (q (ReplayFast.packedGroup 6 0x3c947f3486390c6139a9e4d3c914c629b41a7835d29122974a08885aa7930d649e48ac4a4c70c7416a82d70496020499b9263088952ae99b831d04960b529e4c34f06ba4f229d5d19d275550a61cb85caa31751fc8c59429063a1e0c15d9499085e008ca54c02728a952461ad8a8ca85351fc15d918b292250a2a53d481272d52463c386352952524416285dd072e49f421784790de550a6a3f9429292f5204a1d54558c6e49642ed85e3072e098c0155429a3160aeca3f9481292e529c1ad942928a952a6a5194a1004e0b14a4c842ea853103c159835b29520b14a509428a953103c1ad9499285210bc01394a2a94f0aec1599481081e1d44a4a94a306b65154a14d429294b0d5c53d54298b661c8ca1454a38b7218842ee85db04c60e247a1842ea92f103ca3f82b323165204a4b93c728a20b149d69465294316e431085dca93f29641ac8ab0a93b1e2c2998758a92f462ca3f9481292e5264217949b872e0e248c9549988f2121437c549785760acc2078751292a4dd49e39451275a51942dc862124b2176aa4ac4d7033214b2a49c479085d524637e86f508f241aaa47c36b0e6a1dea8c5d47f29024e5c8c582b328fe5204207943b06ae0d6c53c8a6f22820e8445188a71116213499b844504960204317548d863a1bf28c5c2b328fe5204207918b272d522652c8a5d290f0e847a7518ba876521c1ac8ab11576462c55a548794b2298c52e918b87424504261918aa90b0e3c240842ea90314e40c9852d06aa1c3c26b839505761d64217878b0172030c7a18093039a072c093822ea8ff0f2c9b2940aa8fb097c16a547387124ebaa38c19b06a9502ea0583cb28df0da41a7540b87960d54a05819b004e505421a546b86aa51861a781f1033550f618e82d6a863112c37582d6a8170f2c211841f06aa065c0cc93752813410c16a82d7012e095c01553ff92020d6448953fd86ae24129bfd37f1261467e05a919ea7eb0f1c1e5538d919621b47894fcb840e080c51a49259e2628aa1e3c925078e150499994090576026461892d508f20ae425780c7031a4fd40e54c31871213bc015818f03990f1e4928fcb05764ccca048f150a820f1c6188027086a11e423082cb27193f2e27e8fcaa2a3156c2894fcba8760aec492933328123c54159840f1f964ff48a88357276e0d6c53c8a7314ea450493c8f12a2a34ed49cd915122820d64a3188a727fe29729fec2bb124a4ccca048f151f9650ec20793fd286150262a0801f0792025c9f3c43508f211827e5cfcb0a821c743ac8925081e1e0c8d2937928760eec2568c3108c2009c163843506a212141ae86f70c2218ac9f3835728114f9ea2893c728164ed29e5c611273f0c7437b5383a73e29e29bcc541003e0f2404b8435094a11828b4c5871ea61cea7e5c2bb124a4ccc7e58f15124a3f2c8b4525f96de3c4c5b0519f833602e401384349f97006c00f8fcb033545f6451888b24d145a62a09168924b133c2a089250a5945a66188103233d249620f8423099e064c0cc8925003230c62a083bb09e21414096492583320aec2678541270600ac04883c908c213c407893e68efb21b48be4767804e007c099459fa4d62c921e5c76726f20acc2078137186245a41e5859f290e1df43a1835716ae461445188cd1fce185ca2f8b4e8efb1d0c1ab8b4d29022d5a3a1c35716a5167e1e59169026e0aec15c854526660acc207877d124a1c6c3a187590b3e497ca4293cb230a194c37f947728330d5c4ff53cba8de1c849e5947728be292a92fcb7124be228c46683571ef22dd292fd18527dd249604c840f124a52148a0925f230a51d292fc40f0a8a497ca37492596e20d5c5ba948116d51df61e59169026e0ae404c85450566103c3be946b0e862494a4286530dfe51e2492cb712832228c4668357124a2daaa0cd14127d70d5c5b54b7186ae2dc21e5d169026e151420783cb27d60d5c5a98b5516922d5c98d870116954fae1e5813727fa51821e5d169026e0ae4159840f27d61c6c3a183cb206630cca429441230a50629f5d169026e0ae45e082b3081e51cca1e93eb290a51c48c2835722822e1aa3ac357171551be1ab8b9ca7d70d5c5b88b6b16ea461445088b727d61844309946f16d951ce15c82b3081e4ff461994850ca616b45c4c357171150661ab8b9aa2d304dc8b49446a4bf1c84a3c516b877a4b528b4c13724be0aec15c80990a8a4ccc2079169290e45ac9c293b30e4251dca3982210b3e072ca0c9266a8e70d5c4fc516ba8e64eca2cfc221238e049c091859f00560e2496a474385760264999916a8797151438d875905760264999931b07964b5423c8435072a0e5c2ed87430e2d4cce011947ca4bf04dc9998aaf288e1514207925f270a30e498dc7192635497e262925f27670d5c5cc5333a7fa30e61ab8b9698634de43b3813705760ae404c85450566103c1db93b3286630c49998c3928ea51fca44948b86ae2d32a44c2b30b5a194c1ab88a3114e222c4399489169612c43c592d50de60e6c30885d0a9133c4c5a3547f8e420264207854528f31314a3f547782323faaa3ad47506ae2d5aa3ac40f290a51c61ab86530b5a2e2a61cc545234a510461c946186ae2d5261cd433081e52149e591410a8a46942078c3928c251d46135461898a497aa20c357173d4cce15d83b726664fbc39082b3081e) (ReplayFast.packedGroup 6 0x50822dfc5bf04b21772488c911136d4d2633885b90c42176a4dbc9b7281650cc09a935b0a6a5254338871d081e1d64a04878314f64d24541543386ae04d429a935b292a19c438e840f0eb250243c18a6514da4d263919348a8170d6c09a8535292a26dc338871d081e0d643ac8783158a1c84a048abd26934d24a5a54098ce2528412d94a2936f26dc488c41f084619d409a8535099e14b40cb949526b60f1c488835706b6240ca04517586ce0d3a488c41f084619d48ba8911281145d620f84230cea0d6447f9408936f04d49ad940b28ae502c09a935b0cea14d438e875906ae103c3c194230e4250cc1ad946714f618b418e91750b5a19d420788a122821934159867d05ae1bdc25d89b6a88f121437b543386b629e2a05c13526b6514409a935b0e3a19d429a87590f064f1c33a81350a6a1c74267949526b6103c9cd937528ce519439b91db0e2e10bc2e280b9005626dc317934b8a6a133c027804b09e104de2a5886f11c6520a09ac135026e1486a238ae2826f148433981370e321e1c7948135272d3e5634594b51f2a4852557c671297114862908431026e1e1c55750258e321cc438b4137a90204da7b2c54b248d04de812878b0a42526c09a8f650ce64e5c09b94b7062e50cc3794f658f163d92812c135204a14849a553cb9eaa3f9a9c6c64d1f2a4b62905d20b24d14d2e207835716922d5c5aa8b4b0e424d2c5a35025826a1484573940b0f1640949c6813524de2b842908adb081e498c46588a122820acc56c84c928c64f2c5635463a4c6232c43684b903060d52812d40b0f1604d4290938d28c604d4574852115ce2f042078431086612141cb9467204a2b82a33d4b5275318549d4540b826a2b9c2908adb081e2b74a05878324de2b84a33938da71a2b7aa33d263119621b47898ad8a81704d456e852115b62ba42a5840f248e2b84a0594638cea538aa05c521178210c42198485072e409639b9024a48f52d47ca83b6911f491c44753f989862fea9c6c67128c504d609a93cb27193e0e2a28f82a79719cc290933329ca04dc9fc916320854e3633a8521026a1e0ca544f6588622abe33a947e88934e3439d41358cea148409a87870e321d64a7294a8826b148409a8f6508922abc9e58c3916514f2e290840f0e4252ac29e940b013251e2557caaf1601462e3af94bf0b093d96290813529c6103c2188479090a11248c593cb06ae3d928c5cb011652519c5864449a7662caa09ac1350a42462ca7384492349539e3c38bc10c861bcc37e8ff9090a1b1421a872f072e1d2c143860aa317462c21854e58a8a502aa4dc479293504d609a878b0a4252ac2589041090a44dc04c940aa96f502c1ff92d4a9571e2ca54c43128ff0c74a4c43cb86ae2e421dbc68b0e4e1d7a09ac1350a424ccc1db8433005252a21dbd40b0a420edc1e5809904b60b62a08c3a12339451e13c947e826f502c1e5925a826b148409a813729c6103c2188479090a451ca08941786ae2dfaa08cb891866505c4378871111622748a08357056652ac5a15147a28e504426294e106ae52dc59c54e186ae2ddaa08c35716d1451e390914727d616b41ab9411166d04de09a852129c6103c2188479090a538458d8ad5026e2c12a70d4e116122b3409b8afaa9c31c84a7085ad228e2b2ca08c3a127965042a70c721228e2bf209ac521026a5384a71d40b0796537aa70c40f28ea0d5c5ba8b45026f1314a5b4135826a14842078a6d163a2c1c26294b715ae04dca6fc31d24b552de1d084df10c22234425889d266e11148a0824b01020acc16c549b896210c209ac19d026a50eaa31d49b296e10d209ac35b0269515608a89e883531c2c3868604826b06742909455281606742078431086602e40618027003e0e2404d813503520acca3841a9833a4504453946306b221cc89f8ab1034e06a41d08da2a8ab0674290940b033a10cc0138029266651549cd54dd891e19f437b45218cea1482416c82d1075218e431888ea9b715443af54d98c225352a6bc19706de14b4389877a912322444644fdd8b561c8c7ee54d586421bf27fccff90df9534e31c86fca003400437e54d18e6e0d12a57c737295d14a62948716a99f030411354cd86ae298aa62c7872989532e25885a6a9930bfc1a753b9a7722b12a63c4ad1ee153163988643269d530e13c904aa9831cb43bb54bf891e19f437954bd9e9e2bcaa5dc62b0dee1824144840ca9731e1c31a86f2a96f11e424286390de552d62d9868b0c99529e3a582870de952763878758a92f064c3ac870f0a5951fe39b8340a3171e1c23c84851ee12966023809a8a43462c52c91a50a420d5252cca5928fe529aa44c31d05a9296652c94818f06523a931c61524d5296652c947f292d2966931947f2902462ca42948914b22a0c5408a6f14ee5274385870d0e3629e42d683a12822184430a8a7b295f09e43054a59a95e1e2ca4e871b06ae29645355489a8fe52048c58359296a1e2ca4e871b06b6522456154b586b24f24931d18b0b0252c493154b3803e026aa58c31d28f94ee63458abca4c751fca409263277152be53b94ad86ae29829e4c35b1571498ea3f948124c650ea52cca6314da4f2452c5489958a2aec55893c98b5a0e84a088611063a0b5416b86fd04ba12ec04d5263a31651fca40840f27920d6c1ab8a7914de0e8493154118ba2)) (q (ReplayFast.packedGroup 6 0x55764328f1b0992156c27c876302723c227c0c55b1f01556e1da84f09fc73f8c27c5559898a3e0646588c910da3c6c7c08514aaaf036c81548dd8e422372aaac1832291493e92788c8986730cc58255538e6e09e42e183e10c1555461f1860aaa9f19cc23053378742218c99b554d9fde1262aa5c7830d4a49bc37a90cb0de55526435920caa8f20a43d855458d6e12328bed17d2a613c967928740aa87151c33e877ea4470b7c911554181ba1b341728f8aaa7f0acc33e864e86430c8425d86f6aa7b1aa42bb552b8e763c96792923eaa3b54749044c31899230c428a54fb8e5213242ad91ff0ec52eae2ad8baaa7131e049c4952b0aed30d61ab8b0e985730aca7d8c34a79b1a049e651b7a36e1d8a7b2c5451ec954ee7f083770b0d54e61ab8acaa8ff51fc5cc55378e521a0443ec87d0b0d54d65c5953386ae2c7250dc54b0aa2286aa1ec54b28794f369e695318b5a193aa97d41b0cfe2c92a96c357170d54ae3c08f6909164e22618cc3109f154a62418576a89b1214a265035894240d2a93d13f2a4b49e4326505d80c6417291ac543032648d2a91c411088154860c994a8aa3f15242c3551d90d6221aa8dc6fd052a1032a8cc39107c9545e0e481cb2a2b0114099525189864942a89c0b90af93c7e78f873ea2931c948a453518b724d42a88c67d0a8e2e42a87c48b0aed543639987789f13103c7c4518b90fe23848c5550b890610c2a84c6812815541e207913eaa0b103c1cd845aaa073dbc98a518b8e5215448c555018aa250faa7fc049039953f6140860aa9f719fc61654f985e60d3aa7bc483085d480ea04920327b953d646888950be553ce2a38584a667060c99954f1823248e2a77c6a909521bca15ac2370f2a202415a54ed8b72177aa75c2b306a9528633894a0a9d319c42f154e7909621827aacf550e7d539626284b8a9c71c6c2dc91d8a463131491854df84c2178aa61cb5506ae2b9aa60c47d083e116aa5fc4830af91df67f885490ef952ee21894b9890612145c854b78b6619fc32754b5a96a2c1c2a48af8a96b15442a58aeaa9572b2c2a48ac8a70b10449c254a9a9020d44a51c1eb0391167e7f3859ea90702e42bb548183920734070822ea8ff124c2089456a7cf4f9c22f547985fe1de21ccc399005551ae0628576a8cf0e2421754638d024b62a2fc4110e01515e2a4877d1e253efe02b8fbea5f74bec7f354518b661a2c8e79214a8831cdc13c85b90c4e181aa1ec55116b150ce39b94c2a863060c25c54138ab64b62a05d2051fcd502634186170da14ece33b945ea75b1c6c33b8f28a71b154478e53858992156c8e48512a6f3060c28c515189924542999c1fd0391497e1b58350a2c70acc7b8c36b069d30e61c484329863219c4374b918f02530235ec1350e3a1af461883c7172210c423c8485187219d48b18b290f0e3dc28b1c3c7172230e461884310cea2c34580843307120e5409a925f16564ccc8b1525f957e1c842a5943b0a8613c4094941313c530e61e381350cea497c61c91a52667150ca1d525f98622e442188675078e4e1492f878328fd497e1e393b318620f1c207872106ae1cfc465886d24bd2e465c880990ce604d461893aca4534b54a1d4f658ce64692618c13526b62e461e3943a92230c6415346ef86ae2e0a1e3c1350a0604d438e86bd290224441e38433072a48a409a871d081e1bbc5828b111662152c92391db16451bbe4889229078e10cc1c48431090a11e45e0840f18665104a5d835716fe3d945c843c7a45204d438e8673271a0f1c3c18f2928a10f1e9148911271a2c1458881350a8219cc9998bc10e3a103c598854b26f21d641e3943128a2026492d92d505b21b943778c31047e491c3048b22a7f719cc38e878321a14e369c680990ce604d448893ada6f2150499984ad28664b529d4c7370b8a1c5a9c6d22928ad4b762ad854b180148a6488813525ba4fec21893ad0f0649bc9c68433004e10c438e92292752150c97653a98186103c0cd8355056645049d49464a4530e241ca871d081e50242a184f10eb204a433889df16122bf455d8aef041a48a2a04c389072e009c061819b0cea0d54a4c82c50bc24e6a9d6c1350e3a1af496e891127f610cc1c483950862121423c81350e3a103c9d694090a8613c4094940b28ce50f43908abd16162bfc4f0854b282708344db540b958a2c1c58989e9041a48a457c540988660e5420793c728ce476ca3253ada5ba24449fd843307120e5c1ca8135275a150c27881292812464c57e8abb1612277c2a5820d0b0e3d4e7a98f78a32719d48c954098cea464c58e53ad92224b749fd84310866009c0619471278e19d4219802700524eb4a51939aa75b0acc20793ad28c94fee48893fb004a00a421a80c30576537ca3853fb826a24442a0867326664de4a04809918624feaa04c13512224ccc33993791e2a15041e3940909e24fd6a35810306a94e3629d867522c51af629d86bca5bb244496e8431090a11e4a0952dd826a1c74339854125ba4fd409a89110ce60d6ca05938ca86730c415d94dea71b16b409a94330a8219cc38e840f078e50c41ab8a77150629d4a33854b14f64e3433e943d8c5a4e7aa19c5410ce61c748c653f5826a19cc1ad8357281619cc9fa8a78a8170f1ca6f53f5a7ea52c2a04c673089a50f24dbcfe90e7d244609a935b1222) (q (ReplayFast.packedGroup 6 0x126a270c4c327b21382b1ec7150a5a14c41cb94f6ac7714e48d25639890610b292ac6d124aa1742b1bc681241655ecb1ac4390da158ce2a08460ac6309e4b17c7372c5b17043035499a9321a84330562b912a2392b00c647055122362d6888d113a58042e95445a88a1932b14c04f2b8946a622591a8a9cf2294a738f4eabff57fc7bc56278a2239e299fc2e1267d5896444885d0bb20cb4272562383ce03bc7db562183861d62b0fc1b90335587606e830d0936216440b561b806203e40cf80d32c33061cae78068ac2f03ac02e81f920bd5856236838507ad4dbe083936ea157078c85556138cba4df2b08c0e508f2112c04d801f0859583e0ab81551be94566335863f22b14e8e337863f0b764e8aaaac5bb0cc54cae34f86f4a23f1a7c3314d538a6a4caa4ddc32d26d923fe44185470b0d1c7e95483b7876e248c030805f0e3e4bcc78c88c91e3623fc4dd893891ff1c7c97983b71246354c47f4f09878238ce33c924a9aa73c644648f1b00c2017c4ddcf091fc1257606988c1006241ca49fc06300c24e4a47fc35712d123ee2e0915a8e3f23ec38f80bf017615f449188ff1376053c49180bb0166017c11789651aa6083470181531c6523fe1a58e2891f71c7c0a789230042006409988fb0a0626ea47dcdfb11e51c7e38f850b11e724d41ab89648e3f248c47d88f31bf50ede39883b7126a0d5c49189651bf61cb44b4855112950ede47f83b70a8e1c4c38f8923129a15244a548ff86ae0edc2a389230e26246c2a4891f0e3f45cc9ba43b792461c7c38880bf0176014c39f88cb1192234c4368f1b11064bcc39b87350afa23fc475895912d20edca1f88dd262625744b0867d05e21a3c3348661081e3c4c4a68425127e16142c3849503ae447a47fc73506ae1c7c39f88d311065784389893911fe23741ae917306a2555448f44cb81ee132c27c55218a725482b06c65d085d582e39c850cac1302fc05e86570d7d581e26184f6a76317bc9d848f391fa154447949bb937615444cb4d6f82a605446b749518e220d12376c033243a1bb2491c95106ae248a8f1d1e300d55816031805d09ea05546a856038f064a22b00d53104960acc16a55ffa32e232aafec06100be57ee39b8346a5fb19e497e85e0a2b719bc8ad55f98736123c20655f78ce20f04925549b886219cca4d9136a3771c9c8dd502788ce409a88cc1512231573633495ccab370264acd551d8a725472aa9c6332aa541de2a09076a74f19e49d34f3b83f23cea01cc0cf007144ae066912aab2714e4ac955f58cf216fa0b0c10102c13ec602b8fb0a243075c89052e781a64b9a9a8c72f26a1401e2f79007252944660ea95c2916705548138f451166004c0029118abc71e1429995e2abe71ccc35c8778abe349bc3528f870c42432c37a55efaa963e1aaf6c5db0b7e4962af5c0ef1fb157a63ef91f0abcf0ae41a9515f8d52457aaf2c2f92421578e2b485a6abc3081c2c35001a0021bcaaefc0c101861b02aeec34305020d1aaedc71302195766047845c877316f41dc85da8f73033c3dc4d5b82ae05446ad55d7850e0d1aaeac33f04fe1774ae9c711068557460f3822eab9f1f7c3d34c098e423022adcc4c509c956b639b860aab23150c78a95b900554cd608281cca5bb02dc9f2506d839e072c08191f49fdb01340994c19a5ba56b460c4d6d8056063c1a84123824641b26b5d3352b2135767f6837c9a9f35b46b58d5d1a9d573634e8662ab6356c437b55cb83f20d42a23c4a5288d572623e857cab270644ac955c785e60be4331557983de0532859c04f0bb5303e01d90b297f72fecabc8c0eab8b0e2401555c381ee0502ae0c395085956fe1a2834103ea0532ac7c5bb2b1d559e05a956698134cd460455bda97e14c2addc3050d89565e211845aa7f314e426b819127f253dc29853f98a72565c296842f03223d0a5eed56327f22f72adcc125031e04340e4816b295156de2679596ab6b0d14ad9c1090e2d56c605b80b90d89563eac78662ab5f1b1437b4f1f8e423c7a989c72126255676ace9480ab5b15445fd53b9a7722afa8c6c53f231956ae04c92449453276c2ad89d89437286c514855b143928ce51995a98a92289aad3cb730a962dfaad2c53f2635568e08287169ef704647bd55a18172030c117559f83da15f28bbc21f22ed56760f681c8ab37151488955998ea20722acbc5390a55563e2dd866f2b1e4e8aacacf65234a14e4216558f8b7619bc333848504be0b54370958eab27135c29655918e46302aac7c5dd05aa189c2d2558d857e4d94a39866f057e026412f82d8ab17023416b5473857e16ec33786670cc61214a39842cab1345cc9b384d5085d55deabb91aeab0f103c79c432b86561392ac2d50b078d304639087251821560e30a8619164156061599580aa3b064c29844b9aa3a12e2604c727181156062078652aaff09cc1a2557d88724a4aabdc5ad0c995576394955caaf310445d95577a39a54c2abac7370c0d55ce1ab8b2eaae313142618b58aadf2d5cab6c35715d145f6159917ca8872224a21556b8e523f8c3af5569908221428ffc7290ab613248ff875eaacf02e42bf556586de06341a851618f0a14fc8b08776aac713142648bd2a8f30db4a3c834e896712cc25180c6aac349e425c555f8c9a49e428b53298d9e3e2a2e1c5c3265141de33983bb20ed) (ReplayFast.packedGroup 6 0x1a5604f85e90f3a200c41186950c92192c6d3885717811a561ae86cb0bd20b8485f869508ee09bc401887b11ba187ab89c07d00f659de6cd834d1b25215e0e88857091e5c4c8fe8d9503a60764b3b57138902018c8f58d9b04723d2ab88cd491f8b0a646cf4857815a36a434b8da510ae5c447e28da0ae2307940ee96779b56149c6c94857871e1204365859d086a10dc324849b217e21e442b4fc59b521a5c6d286cb0bd202b41708c772cee364c0ef8dab0a461474b2991d904de1704401963d10b210dc7e256778bd202b42938dab069a366c3ce880310b2208c24e85570d3117ee6d485e505c243dc032830718ee1ef4233846b08d236946d78dab00c61ae46ca80f3219236844588d9103ee17ea87bc003001a43da35cc1ed090e018c35c9677018d5c3e03f84650f7959de0738d490c0236642f2970f1b420fa46d196771f36449a2fdc5fb0bca59dc7d487a52016053c0a6810923b15c3e2438f918eea488235cc5f91b5a18046cc82e10bca0bfc35c86b11b3601f411c879d1f22200c42c81ed090e15f42c085971b521b3c232849f1b4e10dca42570da0163522b85c75b0af91a5e34b82e50d9a037418646978bce0b9436680dd08ce204440688171f9e20fc42c91d107b61a5c34c8fc5093a0dfc1c285510c9210dc6d394f71b5558fe6ce82e501ba4dac6cc963f2e130a046cf563f9b3a0b9436680dd1b2e00ccb1f570785ca03749b58d992e0b0a3c6cf510f88ce11d46d48daf21921dd493e84b5221d5c0e1528d9e842b3ee41bc81d7042917d62fb85f4ae0302340e750f58f06031c8af90f508fa1be2b7fc9d306b626fa7e9c0d31fa55bf6631837918cd5bee5368a18adf31324a9256f78a8a116a70cd6f71c3210f46d456f7887e10e46d356f5806a3fd2b79c2e320293fd606b8ff521e1050e0aa8142ade30e048e856ef8ada43d2b58cd471a7217bc682404f809e0f3a917c0cb245d4f66024871b0e3a0e24b5850f188724f6269dc1db1e8a1f8c3f7814121e2061a67eccfd0bd217ac69d4cfd9a0e179c67e56ed82ee31927f7cfef093558b639794558d3a58b2a0ec01307ad2a364e48a8d02322992536d41d28aa29b27b9c24b263d3da62628f730a2537ee33487870d3e3da45c886f30a8e163c6fd56eb84f20abab74c4930b115b9e29f9088aa4b1044a928512adcb0c7437a4f298cf63ca2828c02f20a259ca863d0c70cc95b8e146860aadc3365c2e78da2adbf15f4b6ec5330a615b6e0d08212a09f233c8279286adb3191c9a751a58cea4692930c46108ba0e6c2079260adaf00ac0cc8350a17b16ec01382bf22b642f41aa8485033210b29e1c679079a4f0ab6ac2bf263e5b4e16c80e301355b461d09268a153121485456cdad9a2b9a519c7190e3a2cb45198bf0a0ab1d343a99054ad9f560c58a861716315b361d08ad4ad97149c79a56c981ae035468a56c7a076181ab62c23504d95b0e241848b0cc15b06226903ead7f22242ec56bd86ae27f2b5dc0dd06155ae6322831d21215ade63996b585363192b59d05100d9505ea0b8b10a9c3538458456b1889a0f3ab57c453207d5ab60f095c2ad572bb41ab8b5aad53035c80256a7848258a2b52c43b2525535632294d49e7b030c3a6875308fa3cf25f4c61714852a46548811914d52f8e5f18bf10c262fa2377c6ef16290c4640a835706215a8e35586f4ad432e2458d54d58e9a1d4c25d94d4ad3f0d5c57b4a338232294250dca1b146628f2aafc4112abd5a7633796358b82198a7b4c6690d3e1e047b486f2955f18d43388781155e3da67b486f4a4bb19fcb1a925cad37023416d5699860e223287fc71d21fd5a5e1ca852308694e868ce93a093e727cc1ab89dcad2b0aec1aa56938c660ab2b48c25f2d1f19e42ee53518f024d42af8c7830d4a188433895f10de5579624595e4a69f1cc49a7568d884a4d9aae5c1f32b955a2e39986ad0c0d5a2638d86792c415a1e27e83ce9aaf076c0e98d56ad0b015406a82df01613eee1bc82e31f75404e8099008a5971c749654f699722432c7b44f578e4a15247ab4fe38e523f8c3b1568389861ca47f085511fc53d867a784c31ec148ee264923aad031a0432745298a520d52ae6c5c12b9959fe33b85e2acfb040c082852ca1f3150c27844b1896243e2b3dc2ff2bd559e63aa81c8a75f19ac9d7567785da09bab3ac5eb2ca1405e2f582ed202d4dae23a936aa57f00d41c1843d257e59ce065806aace31aec35f848b0ef542ee36090bb0d85401e23a82350702401a409c3050d81085610a87ef102559be0178082acdb03f40a0566b81fa061ab34c4830a4e4a2ab33c50f09064a2ab32c1d502aa019a809d0130615583e2f58790a8cf0e1423683d89ab711e4a334d4dac1e356c6a6566380fa01ec6e14807846e201ab30c1511b3d597e41887ba954f2a9c4e4820d14f559764ee89d90aa227a2b2dc0e722115966a4081e9039155e60839578acaf010c099565581ce08bab29c481071e0f9294bc5e9252e200c43d861aaca344f41ec964f801e593600a8f90ac97592c10682071385592e4f7820514e55926b248b8113fe08145415649ac922ab41018a3cac93083410389d0ac8f11dc2358584aaab19acaaa53bb8b724eeab22c74f05a9590e33a82d48d0f109489c45558d0e15543af50998e464262b20c0d52c7f3c2c03553d988ca))))) (q (q (q (ReplayFast.packedGroup 6 0x76480e426b8bd20bbc135880310b2208cba847d585de13d42f787d4a06f11ac23a8da9117a369240ec75b1b2a07540648d9d002201940aa80f31b3e0cc46d0974906f20d8c40e87a905025d4a7e6c5eb054a36b26b1c2f91fb1235e4018fa9107a1e941ec800900d91ef60b58fc280233f346d49019002211a46d587bd26863522008c0111a921ef646b909e802300446ca8fcd1b5240643de807b0006002c6c981ef03e236446d0815520e6442a3dec0111b2a3f346d490191ac640dc6cc81d126861ef46d582ed1b4207d40f897631b22364c8f2900b0f56068c69d40119f9a36a480c8d63206e36640e8801103ce07ac6a48d93208a368280cc0d701b65c6a6b1c8d71b4a358c1fb8d489ac7358c81b8d9905da3684bb197692eb1358e2f288d71b4a07441f48da3006a405403f96531b4d235e81b8d9911ae36440fa8da105da3f346d481e91b2a036c6b18d4908ce1e442f78daf1f9a36a446b8d9103d2365406d846703de364c03d81d1206e366402c81f51b420bb4442884f03ee36ac2c18d631a92126421b901d0d8e02c440c80c301821794361875b0aca143c2888da7202a4a2c01a8da29ac73f346d4846711ae36440f78d9300f6074481b8d9900b207a46ca80db03ea368417687c11f9e406246bcfcd1b52119c81b8d9900b2074446b8d9501b6358c27a8dab03f207cc6d08d9323ca0bb403d87c11f623f3c0aa8d492033102c2008dad213a368a6b1cfcd1b52235c6ca80db08ce40dc6cc805903a2358c6d081f11b2601ecb999019206e36641708d9d1f9a36a446b8d9508ce036c459971eae673f346d488d71b2a119c06d88b31a9240dcb998d989ac73f346d488d71b2a119c06d88b31a9240dc6cc82ed1ac65cce2f5973291af3f346d48467206e366400881e703da07ac6a48d931b56368406b84f511ad5c7eb8f8d489f9b3f342038d48aeb75c0c6a44fcd9f9a4c162028daca02f1eac0364fcda06e3664bad930501a636540f48d9103da36ac0f58da12ec217ac27a9017002a3f32982d75b206e36640e883ef1b4a17acb2882ed1b425d8c98297699f3a402abb1c1eb03ea36540aa8d90aeb7028c9a18dab08e65d829a1d0371b3207440fb81f903da36449a18da0a1a7434c21a5343a686365281bc1d1206e365494b81e703da07ac6a48d931b56368403d8d9f050e0a046ce8d9701aa0b8c01997632eb540de81b975caeb736a41f78da508e6405281bd03702aa36446cf82811b2e00cc1438d9d03ea3684816c0d3205a3ee2babc0d901aa5c6e6ca92971a914c160e881f503e207e46c891e5260a36aa81bd7091b2e5d6c9428d490066035403487a50f9e5d646cf83371b2240dcbab971b1b255d660f581f503e23654bac8d90aecf5c646d0576581ae5d8e2349014aec30fbc6d243db89ea0f6abafc1552ebb4a146a4575ba53a3672babd29d2ead5d668108d92aeaf5d546ce5129904244a2baacd491b42404e1bc82e301a65c248098d96aea740246cb529d850e367a84ac03507d2368a34ac063018e47ac18082f71b3636646ce807d0472425406a869525395d461778463090e11ec24086991b5636a46d380d72e1e155c24e574f81ae4052ba6c6012e9712241f2574985c60bc46ce8daf01e211fc81d53478bd64d1aba3c14f027e07540be8d94ae8b0d246cf573f81da41bab70c4650706105a30dcda30702186a148c2890522367434b8daca52f0044942c28d1b3d0046008909f87ee3692008d09f1b5610046d192851b325c0c6d680e700ba17ac1c0847307b220ec7e78f9710a61e746cd82ff002236440f4906f2bd612146d48da72e3e3674136c0dd0d9e43c2008cd992e0636b42f584011b460e0484f8dab08e60f6441d8f9710723d14136801121554a1620097031b5a36646d792971f8a4a1294bd7031b5a1b2cb9052859b2e5b8494b482d8542367a30fc82d0c3d42562f585e91b4a42546d74d6383c2015c6b187c11fa21ff4b9f4d63801600346b147d584d61f5494253f38d9a4fcaba1cd910676368280ec46920395d061f78da8adbf07e43ba865d2dbe15fa0a0c83910763d147cb81412e7f004413546e18bca17ac36186e11b59416e02e905aae7b075c1718884ae7701f417487c082d305a46cf46b9814602b4233846508d211ac6d28da71b5636bcb2995e50d723672b9cc16f1b3d3e6e7cd826ea0930b841738d9d2092366ab9bc47f0eea163c2be51dda0ca4772b91cd9f066e364284fc05d01ce10040f68da307ee101c6d28da90702119c2058dad2e46122c06382dd05fe0c0c6cd909f1b315cd6083814cae675c0c6d65731846a0b842428da708ce5cc441d8f9704d15cc61c2840b2e5f0f642f58dacade7367406e803300d61e947d496f31b325cb617092f4ade7367406e803300d61e9441984632c7e36bc24584851b56369c03f961509ea36440b595790676364c6d081dd2de55cae07391fd1a925ca60199724a17f11cc85f8daaae4f0044134572581ae01aab91c4011b460e046d786970d92367414a861aae433674b8fc29f1b3d41a606e9068ae0f1a5c6d697032e0e352230dc5e72dc24744416861aae3b54646d2569789065a5ab8dc1e71b295c661988d9ea5e301f49785711ae2a5c42b8bc5ef08ea3f3c3fe83d9002a4a52b8ac0dd2c2f0bbc9b54d5b888e356a85fc4672c2e36a242bc5271781) (ReplayFast.packedGroup 6 0x369427a82711b2602a407a801105f2475c3ea8fb5209e053c6ca80ed031e089a3eac2711b26009c3ea504f9fae367417c91d7213a36440f184191b4a13d405480f51f6a0554b30903b853e35227ebd7570f2f42746c881e30832369427a82711b2602a401386df0bde36bc3cb87d580fa01fc6cd8da7090a19740cc84348f2f42746c880a903c610646d284f501ea3f4236fd13d2c9e0f72138c4191b4a42746c88057015201ec0ed87971b3241f46ce8fd72eae17941388dab09ea11cc3e3883d213d09c681d8da120fa36740109757209e3f5c1388daf0f2e42740c195db083236943ba87d508da119c6d38da9221e182c36f961306a91f561388daf207636843ba907d1b3a1f5401080112eae413c063909d1b22076c03d8057015203d47fd87df0316143cab3503ba0fa40ec6ce507d84e236bc84e8d9103b601ec20c8da5015203d4010801105f2475c82780c720b603b40788d491b2a36a40aa84671f61413e1388daf213a36440ed807b0832369402b80a908c6121424587c71b4e36ac41e838509ea0f5a7ebcd9d0faa1e5c6cc84191b4a42746c88021002240ec6d0904f08c6119c85f8fd7018d413e6ce903b1b425d5c1388daf213a36440ed807b0832369405480f5004200447e884f51b56122c86490b50eea4a34b9b86690afa488407985912e061bf281dc7d52eae1e5c6cc907d0832369484e8d91004200442318467018e36a40758fd7a3fa35244588d948fab5d5c1388daf0f2e366484e8d9103b610646d280a901ea009c00880c5060a0bfc6d08d9b268641f40c5847308da119c2878dab1b4e36a421a86b50b1e3f5a138c2711b3a5d5c81d4271a09e031420c8da50f2e366484e8d9103b603d400882f31b3608e43ea8271207636ac3fd90190fbe36a4986818aa09f10646d287971b3217bc84e8d9101ea0084008903b019240640638da908fa11e46d5904f1b4d40ee20c8da508ea42746c881db015201ec3cb8d990bde1fe240ec4191b4a42746c880f5004200440649019018e36a423e84791b5644b46d347978832369484e8d9101ea0084008879701924064bab8da91b3a0bd481d8d6320c211e46d78dab0516369c6d685e722591e5e0c1881d213a36440ed807b08323694054971f1b5e367c147828d1b5a35242f38796ae3f01ec84e8d9103b602a402b8183103a02c47a287c51042576c20c8da501ea0044855810d1b56135c2458f470aee1d6c3ba85931b420d0c6ca8363050e0de46ce481d8832369484e8d9100420044231847508e6119c6d78dab1b520c0caf59061018e03ac0868d4909ae2074ab3571b8eea559a83ec4191b4a42746c8807b03b603d40548fd109ea36ac7d8814f00ae3fec3ef90cf033a448483e8d94ae1735240aa9754adbf1c540865285a50a366280bcf45202d479e3d5900a8bfb0d346cd4419a13a364402b80a90832118c243848108f612246d58da71b5236bc0f1807f20321f1c42c83e907ea368c6d686c921e110662fe8f450f560fdc6a491e71b3210646ce83e9214b449c6d15037aeae402a20cc011214a0bd481b8418a3cf0fdc6a485fd1e8a1eac3eb8f970152208c8f38d9d014642928f3c0a922231a540354823a24a1a5600382688bfb42746c88027002231dc8f38da12222027c05681e303aa076c6d58d951b264a5c0858d490bfa36641f28823220236a48fe8daf07e21a546d64823a14a36740548027002231dc1f285e5220209bc6d788030d9a2164411849d0d321604b8545fd860217f2888d1e71b4242746c880a901ea009c010813f07ee0f946a485e502aa0fbc6ca8d9f1b52406435c9111066236628f3d09d1b2202a407a80270042078409f83e50bca0fdc6a4815507de36546d486b92032444413c8d98a22343dc3fc50a5a13a364402b80a9004e444417a82f705e636646d08d9b03c201f485287c120325d02888d09d1b2202a407a80210022031c82d80c901da35246ca815503aa04fc7d88f450006479a2fec0210022031c84e8d91004e31dc0f181d503b636ac6ca8d93222217f41f2564da53a366220cc4191b5d573e0768d9502aa2002852c7fd214a1e729a1c7e10ffa08e413452879e16449a8f2cda70bca594a84ed09d1b420ccc6cf51d7804200440649019018e11fc6d4509fac9a0f7284ec107230541ce01990148c0711d41488d492c7e0a2c3cb85e71b5917f62fe86030e2d4126908963e9e8f0044855813f1b5615f42c9975f1b29106e6d491fd01d636546a48155201502a6054929d1b3a0b8cbb34419804e5d320a2c1451e8e5852054c0a105ba03d401380210022366417782ed05c20b9c6d78da11b3a366c8248da90152484c063905b1b2a35241a68d9308324cc48218d9723ae1b0435f80331b561dc42c1841b0212135c6c8843502aa369c80495cf250d106e2f280af014231dc38b91011b4a44d49498da7086e49f220ccd9905ce366c1768da1069a02a41778daf002210646d587752dbe135c2bf44199b320b9c6cd82ef1b5e19746d3864905da36841a68d93004241246d480af01ea144494387e7108a106c20c8385240e1e561f48da4815336641778daf090a369c2448da5070a122c6d582e71b360b846ce82ed1b4202bc05480a701ea0d346c992870fc23f3c9988d97046a1e540198d4905465cba824c2ef1b5e004423f9048a08b1ddc3888660a03b)) (q (ReplayFast.packedGroup 6 0x186eb908fc50c3636bc6cb92852e0636b4bab82351e95186e02e88d91b5203ac008861b08f6031cbab92971b2a0bfc1828d9b1b420de47e288071b2d186e46c8da901d64a5c6ca805d002236947a3861b1b5e11fc063830305fe0c146cc8d9b1b421e743fe88111f71186e6d288d91b525c0c6d686cb1f8a0ff430d4f4781d65c0c6d6805d002217ac2f38d991b5e0c0c7ec48d9a50a003c00888d9253236426b1c2e108ce17ac83488531f9e1ff486048d985c25d5cb818dad252e36540ea83f71b4a119cb3a460f88ce426a1b1cda51b32183c6cb88d91b5e5c5434b83628c1f0b8402d901908c65c446d784850916369c6d5807f02d259443e288850bd63e5c3d28dad2222183a0b4c1d903c636540b48d9091b30b8418384851b4e122c6d5807f2032118cb988d4900665bcc80a81d91b2920b66ce86cf2eae12242408daf1b4e20b411f82451b2e47ec6cd482d8902369c2438dab091236bcbab800f119e20b4bae48cf83c60794ba1482d80aa01fc172846327e64054903802d070e3d0a40ec3e91b46594c1fa80351b4e36b494e8d9d0d9e3fd2400cd9d2e32368480981552e451f56064806a8bf7123cbab85fa8f8f16ec2f046e182de053236fc82d1b59180e0b5814c8833034c6ca841902fa367a20cd0191b5200440698fc31b290bce1fc8da2852335240698d95052205a60b4800f00220532148c0d31b2a40646d480111b220a440a78fc285235d5c6ce82f51b320be46d785e905e6366c3ce8fa90f4a1ffc7a2809f212604fa138c1d9243505060788d62815336546a48155014602b405780a900c220046cc40a9802202a417c9060815336546a48d9d11623664b858d951a9202a41388011028109c600884a682831dd4231857c81530c0c4588d98801f31dc01384191b4a09c46c9810b001e118c23a847308da119c6d78dab1b4e36a42938435085a196438b876f09564c8a007c2911b32003c6d584191b4a004405490192eae05046d48d9d018a163c17c82f30aee36bc6cd85ef0f3a4b8c36f40a98832369484e8d91052236640078dab04e2364c07a8021015207540f08d951b424a5c2c9881d1a921e5c6d78da70bde0e14301912f1b525c544578d9d107248447a295a12e8e367a301c593016e031479a819126ed0d8ebad8dac8153233c6d084191b4a42746c882911b32003c6d580a901ea008400883630c0636bc3ea848b2e6e20743ba90c91f621f1c6ca86e12cc23f3407948cf8832369484e8d910522366402b80a90c0636bc3ea87c10f521ff43e385eb1b5a4cbc888860f1b2d1f1e05482910ff23662307c29d1a91180e1b182911b3210646d280a90bde1fe420c8da5052236642f7867d001e36ac1388d93004e0084008807d00fe24ac6cd8da70906149c21a80c72ace197c3074363852236640078dab04e2364c20c8da5004e0044062836300fa01fc6cd8da705fe149c21a8daf0afe197c2f7860f12550d8e1488d99213a364402b80a90f821ff41b18daf05fe3e3c6cd43638832369405485ef04dd0a460078dab05220bec6cd83031b5e01f405482f51b3a5d5c84e8d9100ae0c046d081e10f8e211436f87c51042031400886031b2a0de40f0857f0eb60d8a36fc2711b2610646d2850f0a4e23646d3460385220bec6cd807d01520bd46ce9757213a364402b83011b4207843e38845060636bc062800f1b5609c46c984191b4a164c3cb8f351b4e143c46c441b829e3f02148c00f1b5609c46c9909d1b2202a407a80210022050430182911b5e1f5424580c71fa207846d087750332559a148c41b0522352420c8da5253a58fa301c41b001e36ac0a082711b2610646d2909d1b2202a436f813d119e36bc1488d4902aa36542c987971b4e01fc30148cfa13a364436f813d0836123c0078dab028210646d28057015203d401080110faa122c44280b1018e1e947a28f470eea1cd4aee83431b2e0a1c146972b01e51b7e20d800f1b56050484e8d91015203d436f8d49252e36540ea82911b5e1f547d8429188320a446d246dfa13a364420d800f1b56050405480f50dbe3ec40ea81e11b2a368446780b9001e36ac2c980112e8a08ba467c4191b4a20746d78021209120762458f908f2f120cb6546df801e36ac1388d93004e004403f80031b4e01a42418527085a1ebc2bb843710b247b220dc00f1b5605041388d93213a364402b80a9004200446d4912f08fa365406381d50b1e15dc2938da700fe22143d2841a8283008400880c92032031c23e8da8801f05046cc800f060242746c881e30832369427a82711b2602a407a86df1fa201f42fe46df88323694bab91d7103a367436f8dae801f05046cc84191b4a0084008800f01924064bab8da91b3a358c17a8daf103a1b7e2f3828b1b59003e6d0800f0832369407a909d1b22078c27a80a91fa21f546d783430e6a1d744cd400f8832369407a909d1b2242ac3ec883d028236640f184f501520a1c6ce83d72eae003c7e84141828236547eb8d9d083236947da8daf0bde42746c880a91b3e1b7c069903a8dbf078c27a86de82833ed46d78fd71b3a09c46c984191b4a42746c880f5031e050417b8da1204641ec85541419fae367407684191b4a3ed46d785ef213a36440f184f504e2364c054802100221e5c80c8da92c46369c4678227029e05027dacfd71b3a42746c881e30832) (q (ReplayFast.packedGroup 6 0x5a60088d91028a186c6a48da923fa03c46ca88b11b3902a60a2861b1a9202a46d491fd01e220046ca40a98152369430d8d4908d636bc300881c815300446c881450c36119c23a84731b5247f46d780a91b55003e0078d992e3205a2007c00f1b2e08d4877800f1b2e186c6a480330671003e0088d91028a02cc30d8d49001e08fc0aa8d9523fa09143d286df1b4609ac40187fd107a0bcc03e807f1b365a9c6d342f38c3635240a280111b2205546ca91fd0dbe368c06480550f821a5c1f48da5215a5c92135c1450022364430d8d49047e05546ca91fd048a1e94134861b1a92001cb92424582d2186c6a480111b22051406480551f525c4c44281db1f1e59da11fc16900223644b89823f03b6364c12287a51f523e3c2fe4245828a032430d970c847f0514064861b1a9201548084169802236446d081e1028a0324059861b1a92003c0b48d99047e01f403f800b1b36369c122826b1b4658a46cb841b23fa36540aa82f2883701fc6d3814500f6364c00580030022364430d848f253a03cc20d87a50f9e0fa46d290ab1b5617ee2c987968837186c6a483398faa0512179c13f1f3a4022135c23f0016000c0088d9103c20514064861b1a9209ac6ce80ed1b2a0554915806884d708fc00580111b2207840a2861b1a9209ac8fe8d9502aa04fc89487d684d705140648d9f04d61eb440a828f1b5a1b3c186426b8c361b7c6a4423f802236440f081450192186c6a48055110a1e94135823f0dbe368a135c1450192186c6a480551b5247f40788d952242367211fc0111b22078430d8d49028a0324059800f18ee367c19c823f20e6365a11fc23f23b905a60088d911b4207840a280c90c36352430680111b2236840f081450192186c6a481551b2a03b46ce86950006003487791248023003c00886d6828b0bcc6d28791028a121c0b48daa828b1e4400885fb1b22078c0ea8dab1b2a106c1798da504d605146cc87910bf636440f08da100c6078c6d590c91b5e192c6d486cd05c25d5c78587948bf7192c6d485fb05e63694031826b028a3664170861b1a92003c008814d029e1e543d28fa91f1e09a41378d9b000e1794b2990a7018e369c6d182ff11b236ba3cac61b1a9240dc13547918bf60bcc6d2826b028a3664170861b1a925d5c3c88da3006a405487b807f23c91e463ca8d9b0bf60bcc6d2806304d605146cc82e10c363524bab805500221e443e0807f1b4e120406382ff1b5e1e742f290f68f3b0bcc6d281451b320fac49585e91b591e562fd826b028a3664170861b1a925d5c02a807d0f821e4630d8d490c9636a43d486df1b460bcc3ca46df806a5c92325c2f32ec117ee1798da52e82186c6a480ad05e6369413581451b3211946d385fb2ca50bce00780110c9602b417986d7ae720532325c1451b320d8c6d4864b04d60b8430d8d492eae1e4234bc14f001e004409e86968c9717ac98242f386c636a413581451b320b8430d8d492eae36446cf82f30bca192c6d787911f7a11cc6d38dab01520d8c6d485971e6e1e5c28e817d039a15e2325c61b1a9209ac0a28d9905c25d5c9b542f384d605146cc82e12eae0bcc6d785ef08ea24ac3fc42f39b220d8c6d4826b028a3664170861b1a920c1c00893050c2217ac495933f1f7a3e7c6d38dab0152192c6cd879d1f521e9489382f28c9759ec99e865d00461b8c84894f686c70f4413581451b320b8430d8d492eae0044b8a836308ce36bc3c885e50bd636b43258d9b05fe031c02f8d910dae1a5403f8da70c8a4cf234ac0550f8240543fe86948daf078436b8da08c9705146cc861b1a9209ac17084672eae1e442f58dad0bca5c546d783d106c6192c6d083050dbe1b5c8748d908daf003c0088c7703b6078c0ea8d931b56365485a86dd0dae1d640db88cf8a3e066a36fc1451b3208e403e84670c36352413582e12eae015436f464b828a366411c807d08ce186c6a4826b05c25d5c02a864b0dbf1f043fe82688d2f05346c8464b8c36352413581451b320b84bab800f002207846c882691f521e94805814f029905160a283031b5e09ac3258da90c363524b838da504fa2072325c14505f6366c1818daf04d65d5c30d8d492e0a36b436597091b2e3ecc36f86490c9620446d387a91ab642920a2c061002205146d48fb71b4e233c34b8da4919f05146d480610022418a34bc1451b520184008869720be36aa416c437082d1a5e0a28da900c24c14135861b1a920044063847f1b5e179c17281691f790516030826b060e186c6a480112e0a36b4063882d1b4a1a5c6d7848b090a36ac6d388cf2e4613d40a29615000a20f43d797248dbf0b7c186426b9b3a09ac36f48d9891e38647fa83832e4a19fc3d28829082d1066871972484d7593413580110bd217ac6d78da505f24172135c26b0c3635240308d99083220ec6cb82931b3d20eeb628033203d0a462c0871e84d7593441d8daf0c36352400882ef04d6411c0638d9b05221e747d487a511b2369423a879091b3186c6a4909500d509ae177861b1a920044062846311b21e446d288bd090e12046d48dab1b4e1b24b87826b03be079411c8d930bfa368246cc61b0832352241dc61b1a9200440a082f91b52031c80c8463091212142458da51b4e36ac7e4807f10763f3c7cb91350066365c13f8d9924321e746d08d9b069a4cc2403c2e50f81) (ReplayFast.packedGroup 6 0x52143db936716011f5e5938b1f0fae1a0c7904825a8763fe410e878516561e245948721157e04d47ec837d104a23343d0873c9fb307f410e87511ec24004580821d0f122ca43c28fd916554006a4a936726ca064c8b9958905763ecc1ca8f429ff350ec10e878516560d741a887891652064c5808fd99ef21edc5794f61895648a410e874f1e222c5c1cd83bb15c608743c48b29026a2c9c30c878527562caa788c3bd1c3b18fc9cc4e178c7e3f62624d3b315a10876a47821d0a0e385c09a8b2716562ca4390873f1196480c58f860d162e18646248ad11c3a4674a1d839b01322112753d06d05b53876568853d15c61c743ac4c498e7e04d45938619119650446244e17826a2c9c5958b290e421cfc46584fd15c613863ab87531e6219e45688b170c32504210ec48f043a50ec1109266843b31242708ad115e650ec247853d043a2ca438c8f28843b3c64465885d0cf64b54a4b839b04391386a478b2b0a0e2ca457984e10b3657fc1d08b171c071c6c8e044e189b6278c2478135164e523c59585a724ce14cc5338131160204542ad84e11c061b240d191fe9b43141c59447a18f422c9a624c4fd15c51e8630c87d70c1a2c5a09acc490a0e2ca409a926f1b422c7c338867309fa2c5c5688ae315e618542d583a1290e46242e84135826a19c433984fd0f422c5c5688ae311960e8442e94bc826b2cac32284b718921e2c49790970de63fe433e813515e6385c580855b2625385e29985a701da031c242949d0a5536863228c4915e614244f184fd15c6141c59484b70f1624bc7fc94ef24f6299c627c1151f091e867bc8b2a86c71c746d0421da62a2c0209ac13515c614ec624878b043a12dc2d3421d843650ea09ac0c31892136c10e839b06c62b44339813509610d8e1cd878b07422c5c25b86370ce24d24800421d89b6030c05a80c116561c84624878b125e12dc93d8a67043a313c28493ed15a2278c0988533022a2bcc58084310ab6386c70e8f611c2e10ec81f8362843b08744f181150f41313e3c5853d2995312625b878b0cea41042838b290a8e19f486085930a0e2ca433a85470f1624bc2b4856f22be2c045798c4f09921c9457194d91892232c464885d10da21947a791bd1e2213e41cd840f0962142456889e3290e10e40a88b170c6e3a9a860d3131655313e29d871d0cea4222624d35315e531166228c490d16313a622c6810d063112628cc4d18a619fc62850bf8b661a2c2f950b983b2075c97750ad896e1432855c681288649a2853c6670cc2429617f86c2a13f1a0c3f3509d869204c284dc0ed045d425634193bf2c5617ca849ce8b1c8205546b950918822558432647478e8e1d6283ec6831b4d41ee2d58d96a0e721b443f81ad0b0d41ae1258fdc8f8f19ac3e3432b90ba0cac461506388ce126a830c03b074e597c042505f8b521bfc9218662a0bb015c02a815ca09f103cadb479980b61e62824c61b0c0d40ee84290b8873304ac27783988df71bec206502383f21dd481181cb0916064c2bf48b388ce22ca81bc1d50425408e29c853f26751b6e37286db0eb1407e0ab961aa033044c08c8a70a02730542e58f5d003a04b2808c7872dc93fd6399856d0d6e1dda7ecc3bd2cfd39766db8e5c9faf02dca674fd18c624d3a546ca8d1fa2045408d89e09fa3284c0898ae09f9b1a04a9843dd88e613d41ee4fc58e661dea7dec5cf00da4af41d54fbb88de47da7dad72508ce4aca7d9c1cb008a07227d8d1312c293eae83595bb069d3e7e08181e703353e760708f91808a026a7c0cb8106ae2c4a7a5c78b235921f62a5887c9e8f152c9128514986f306461b4f238cda4b5a70cc6292bdd36be30c8f208f335bc423a87989b5b00ec06681a123e6061a6d5c72929b655ac8e288e702a24b226d4c66f057e0b626d3c4930da136961cb84328e0b222440d87050ba5368e339878b1e4536863c591b09b3f19d412e862e9b3b1a7c3bc4d9b8f060c64b514d99abda16fc8b7925929bd05260a494368d471a8c8614d97874217426cac75108c1364e18d82aa9b2309e49c94d5b8e8205643ed88d29a930c7433a909698ef19ec16d4c15804e007c0964bf797ee045408c8a6897ef2a3c0898ae491b3120c9074845895608c240ece551c1e054c6bf480797ee154460a4803804e10b2400c1f32a511fe638983428fcf184c2d592548faf2c7c30b8b268fab0b9c97847b789923e023cec39b081e566a3cbc35d1e3d1e5615f95cc8f230e6caff46d7a2e65474ae594be8d7307e42be46978cde0afc3334695884a437a325c67b2b55186e38883408c1b19e412f93ba8c0311a40f288848bfb0c148f0441b829e04c46a743398206587a179c0d9100d09ae0d58fba848b11a4068843b0a22061c3f387e3108a1edc20a8009010908fe3a881ce82d3036c875414580925712054c6bb0d86121433340118cda448a007c0111b22186c6a480a91b2a05540078145019205a46ce82df05c6366c6d0900b069a1e947d58d9282d359346cf800f05c236741508dad0022364430d8d49015236540aa8145019205a46cb90090f4a3ea41768da1015e02e463b83352d8a4d1c2f2971c82d3003c17082931b3902a6007814501da36741718da105c25c646cc400f801e02b40088d91028a032430d8d4901523664ae7800f015236640b4848f028a02cc30d86b901e5)))) (q (q (ReplayFast.packedGroup 6 0x11e48d44e33890a584a6e6d2cf2c110c8632283209b4319a488f4c098eb63022579c73915e5299e3398a669b331e147fa4d8f8a6a459a6c5c1bf1f39361e0d98f9e9ad719ac86d4c4980f2598a595c0e52d5d2ca69639594964f11acaa04b1f80364fe258bd2ad2a952c3606a9134960314dcacb4af38e4235aa571c53729812b463c194ee8ae715cca6b4abf8cf252c2533c787298d0f1e32483c693c719843338489269924be070903e925b038498b48018a4e2002121c04b0485033606696da91ff076cb3648cf8fa61ff4b93910a90f3015c0f087c48f9307cc08181bb119d1e8638983448d3707943ae92408aa704ac09285c28a9f0ef422d420f87424e82094c129164e154c2a78611041e1f245948da1161a24bc5798f1911a6220ca8f8b010d3649bc58f8615162e19c46cc959328751a6e6d08b0d0f922ca4579820f1e3223fc46945539b422c345958e331656083c6d08b0d0b0e1f247a98b288a9f368458687c916522bcc10787250e76234c441951f160204a4593943b22d2151c27cc6bd26cd083e27c820f162e04a459387c9165224bc2a786110c2a2c7c33a95ee8a9f3684586854f15c6083c58b8abf040e299c0948b270f922ca4875839b074251b4568454f957e3684586820714ce04a4593871d0a86400427cc7c9165236845868abf15e62cac1cfc55106ee2372107cabf1b422c3410689e3041e1414571420f95e604a45938671157e3684586820714ce1f24594892f09b613e42a385491602564c100c6371b3104a6107854f0402154c34d81fd02520e7a2a9c7a10f922ca49008da1161a21e449642019b422c3455f82010d3624b4247849315a2154c2c38d8710fd154e6d08b0d0aa62bca34dc69b1891153e6d08b0d09221a6c2c2854f15e524b63d087c9165236845868abf125a24c61bd93e2841f36845868abf092e083c34d858882532afc1848129125b1e843e48b291b422c343a09341119621e624784931b0e2b42094c12915c621e42618af290f31f24594812915c61e848718b1f0e82232c42e867928b2137a34dc7a10f924f84594439f8f421f24594892d12621f043e28879073e1a6c9f08c49a1c62c7c6d08b0d2dd2312234dc931125a1f047fd87b30f8a21e41cf87a10f922ca46d08b0d162e1a6c247849315a21d044658d87962e1e840948ae3233a503ca1d469ba1c62c7c3d08da1161a04a45718abf0b120d6443f943b282202243198ad1013237321cfd0e3163e1e843e48b291b422c340948ae3157e083487b839f15a2183458b9411116e232c6d38fe70d350e7e4f187a91f9e438c58f87a102522b8c9d98b17201618cc03b8d8f07f20fbc6c38d8b073e0f6287bcda1161a1f2459481290b0613e2875d4070e81438e3e48b290f423684586812915c649ac465885d15e613e48de8f4f0a92043c1cd8b0121c6368458687c916521e8493588d311065ba45688589091e48a2874c3090d0a1b4a871cabf1b422c340fe8207256a299a3d0c6c70f921e845944f478cfa5102094c6c70f922ca43d08af30f922ca46d08b0d157e1c9439d88d111a61e7c441812915a2124c2c4837b0da904a63e48b290e4a4e0453387c916521cec46988831b422c3455f8f470b1207f410691c70252278a7a3c48f1ff13866183848f0da91f2655f943b1b422c3470c8af30f922c9c33a963b0a162c044f184c90a923ddc43f886d1e8e14523e4caf31b421c64a1d8e190f023ca456887c9163e2c34249850315c63c4c58b86790eb214e4580877d1e8f060c92f4f138b56521c30991891b2d386657987c9163e2cac55f8da1161a154470c8b272a02239c28588831eee278a70ccda1161a15443e48b1f0e4e50ec3c38f650cea58ec320918b15a243fc580885d10da2b8c7a78f131fe210e40c1918325711f2655f943b1b422c3449787c9164e1e1c33a963b1c3243fc5808b2b15c613142858af313c608347a3942d23711f263e4850315c5430e29c92eca18319d487f50418fa623027f4cfe91e3138ce2a88af28f931f2428589e28f932bcc6d08b0d1c66151c2a4855116022cac5c886b70f925624a1d4e339b422c348208b1727662b44249858510fe21747a7839b1c6541066d08b0d029e2afc7bb887f10ba46f4a438f4f021e0454568839b14ce151496a8099238e12bcae881cc8f93368458687190a9215445808b2b0a6e1e0479844f995c62bcc26187251b422c3455f873f136e232c464820d040e217443291bd1e9e13e4265803d023a1f243e788c0a0031e0c9764ff987764b526d0c1351b413d8631f8d9889c3493c39d421d84ee09e435f4135a87608742a38f61165615a45808af309921c9409a87a10e7a232c436851503061384571871d0a7642242b6856f125e3fe42c981ca9ff3023416680c706da0d4a270cff915a208747b08b2b0ad22c0457984c90e4a1e1409a8b270a8e1cfc465885d10da48e4a438515162e069c38d8a670a7e13848444ff9843a3d84595856916022bcc2648725026a2c9c2a3853d1ff21d4c38e871b15c62c5c30c873f119621b48ce85130736103c255845a9ff314f43c28f309fb3481439e4f61826a1e8409a8b27043a151c78e8683163e4bbc1ae88258e6e09e482587d7868e55e41a8421d904a2afca1d8375043a1e245948135164e1e145958f610fae183458b86191fce3c8433e8d9115e6) (q (ReplayFast.packedGroup 6 0x23f695488fc92d3018c02e86190ba257e43684965841a3fa247ec8fd12730d74afe48fd80c2018c31986090cfa3c64465885d0e723c7c4a288fd00c2018c30480bf017a017439b8903127242ec856898502324d54261944a92c31c8c33f8fd892b3026463b494d877a3fd2476c8610c2623b24a5c09f00d124fe3c2950c91db16ac91947a1927e1e84476894585221424491493583b2084a3d0d2b7076e02ec059806300be01740108019029e251426d81331a9e38a411385930f4224d44cb81191bee383427a8e108f43017c02e8019029e008426d81331a9e164c1ab805f00c2246c3d08f19255245cc49c87b7123d25161db890311dd24fe1ab83b6920713f438f48ef86ae245a475c5ab29e9158633f86d08abf0f047fa43b7876e4aa44b443b7876e252c4b0850712ca1c8439f88c91e36493c27e894512c2141c4b287210e7e232c42e850911de493448188eb0a8e156c4a6855f12b22584363875b017e02f403180610c6624fc85d871322e5157e2af85610d8e1d6c05f80bd00c2017c02e85e50d06185ca2e86c31b1a13d47398e491ace0ffc20282ed1cc249547374d8d80c6018402e8ecb1e1a363417683ff080a3c147839255806a5d3a927d43f0ebe19f449f8958a48716ac30985d092c3252c4b083b70a0e12dc031805d12ca13f49aa879112890ede3ad83b6858736bc1618354a4830134a7f514d8c9a1b4284cc36b1b392a7e21d88aa952f2a7c54b855b155941ae3a9874d0de5419e387810c9f7f52d48a68afa9d2b3a7c3678e949ee7037406d8e949b8f01e403f8dc69ccf01ec7df4c3d8a46120cae04c1d8b06419a34cc46b05ca1b3434c47d18fa21fd41d44bbf987a30745f094e5177d397678a84f09cb313245a44dbb8f0a57ca6dbc7171b5f135c26a802a94cb36dc72e8dbb087e399a187c379061d298e23586cd0939200e31d8e588ed318f49a7451d8e9e0dac7b8953f0ef1089633782250ed2170428e93d30d3e40447b94769844a0afc8ad8da10d5a14749e94225857e19bc9ba946f069e0d9c112931f1b52038c06386590b8e170428e93d30d46200c33246598d2e12148ad4225857e0d3c1b3946f0cde4dd432c869722b61214063822527a602a46d7825f14c5089615f9375208641e404887690449196612582bf069e0d74a24866f0b7617045318a650a3a1c9c9e986590cca19f43b088e1111246fc30a94c5284119662e0851d27a61964a628f7394ca508428e93d3057e19bc9ba86652aaa456c53185c728de41ac401c2bf0cde4c7c821842108525b5400d88028a3b299415f866f26ea1b1c92192410b76461c1a7946f14c61474a108f730cfa1a0c332944906da4264125931f1b52038c063842108525b5400d819a9ee750843918fd921320c1c7b9451d8d8e29949219241057e51bc1a785c70e1a29943379375249e19f43418665289252e41b687811722031c3ac851d063610b40489078a49f0afc1a79187030616ec531946f0b8e29949ba924f0da60c1c98f824b142e46fc0cc888714be21ac52e8ff10a0e2982927c35d057e19bc9ba88b7116a222478d936d242a092ca24931f06da0c6c06394b90d661992921c6170c26490ca1052418d2e456c242867d14ca0afc33793d326ea493c53192410da622dc444936d04964c7c6d495c701c651bc0635241860e4c7c1258fdd248250826d7c8fb0d5a512433e85c1057e0d3c920835d1b5e5082927c25f263e36a43e380e32d81490e8eb8a62a4831c6434b82bf204a1cc4a3785291e2e461a537d49f06ae29ba401d471018610b23b4c31b263e02cc2158a170332461a112c0b9016a200ca38407380e60894079423984720b9c15b45c98b2202e405a87690af90af633785c9057a198a83cc2bf20f130be6158c2ea4571214b06505980f64162914c2cd2c413e9e03d8fa6a44b00cc949506788ca036c1389066a41f0354943514d9626156c576464d88721932868c71d21a1314e9ee914d296d31365fb89cd02362792621cc4d18a6184c621520788da3bd2902c7792bca1dea580c3af160147f601880d302ae01a28fdc47323ed314603e82df0f8131166228c50a3ef431401a96b2a3e71e0c99542018cf208028f6c2bf2aa9218e1d088631b2d479604c867b27cd425e3229096a25b1c9c2a587629f6b124c36a4e59877a35aa58bc62d162d394e1c08fb48fe71e3c3f9825295270ef43e34a91890a10b2536c25f063a53a48968b2b05b5044e53696fb1526044c5744a1784ae09740154115942e2a4408a811315cd285e50b89cf0236279a71cce591c72173c72951e19e364852702ce051ade38d28ebc5bb238318f4b4851b1851a0d1a174c2ed05d23ac2537c35b14dd414e18a9052947328e44fd8207139946a612f9390a31318e412f94e8a3072e1c1ab8b1888131bd420486f8a2d313242ad84f6a2cf5a7c5b2513d86ae04a2610cc19184103360e980cca17f1c9c85f50118c86404280fc1d3203d44c60fc9736a25b19c4a6943db88e60f6a0a1c1d5028544a639494da9fa707547e9512180fa5a1288fc66929312c7e0128b1e962f2c5c7c347b983ba1ee2888c46d2599443e21c96e09e2319ec78850f788ce43126cec7831b3943ae314962c8f7b07a43de460383d2180a871c5412ab512c633984b0a1b71704b454ff58b764eba7cfc02f2ce53e760b3965a9ea7) (ReplayFast.packedGroup 6 0x24e2011c00b00a605540a8871f09fa008c14888fd128a018c02e8021003202f44be81331aa2581495493b1130902f614888fd0166232c42e800b00a605448de4053876e1c7c27e88ef076e0a4401188fd0166232446588d5104e4bcc0058f85022e0464261813b0e4a014c49488e9017a0df4170823d04d21fec3c983250b6a230a05ec291004623f405988c925e6002c7c2811911d224a408b84c3027604f4392886500a60d7417680bd123e08f499687fb0ffe1e4c40f83d322d20d9205ed2e926e902ee7d487a5224902ce39f8f190e46263a052c46707ad008e011871e80c313bc7f6402380160a4447e89450176018c0308023080a3f0c2c784b7014a055474680fb1d250296031806100ba35d46bd8d7909ea263c30b899280470174030800b004605544a2802109fa05440598d4a80bf185c4b040238016017c9ba853f09fa16041488945076e018401080bd01f6056c0a980a51d2237fc7498ccf01ae47d42c887591d0e00cc9499725086e1e943d7883310b212740118e8f2c2a04f40ff4023817e008c337842e83ff01fca3390150e46185c18486851fb102962c0819d017e018401185931d9e382c0d981bf1cfa374c0ed80fd005e3e7c94987a5086e10ec3ee80a51d990576287842c82b7018402e8d690b2635e207dc00b00be13f42c0829111fa078c27a898f12f21c8c39f88cb10ba03ec08c891a81f748e42b188771f9e43141eb84c709c502f62c0819d017e018c030805d00463b1c6ba8e8d02a6164c7048ec9036606fc0f18e7b1ba203f40178f9f048a4a4c3d28ec5086e1f74052c42d0a1e061a02fc06300c2017402f80a508ce11a46ba8ec902aa164c74640a580c6018402e8d771d8e05542398e910b263b3a02fc9450176018c0308fc30b1e017c0aa8e8d08e63a4a02fc06300c201746bc84731ae9002e030805f00ba002c6ac83b7017a0292059c0190265029614883b7014a1c8c39f88d30fb623443cf806100be01740058d5900c6390c9ba819d128a02ec05980530032389c0ac822f1f86164c01885811c8a391cb9280d708ce1e943d387af25261ecc42c8437093a185c04190e91b6641644968e1e814b018402f805d001635640318e4311fa251405d80b300a624ac07d80a51c4e232c469822f1f86164c42e87db09fa39147238159131e25f406b846709e600c4088913323c60e0426f40fb80c2017c02e800b1ab20edc05ec945004200641068157124637cc27e8132814b23f41488f19131d002e00583b711fa4aba005c3b705224dd447e87a1017e02f4031805f00ba1c8c39f88d30fb6002c0fe820d124602946b0815b0bde17ac0878d671aca101415086451a9a1b0c1bc87851abe42d493340a5876e002c106892309fa07fc10481fd0522055c0528239124613f4148805f02ba03ec23983d5276226644c385692bc6101473840fb928a018c02f8021003203ea11cc7230e7e23244328feb12f20f542ac84fa82bb2514031805f004200642f580fb826637e2052c92309fa4dd40ce89450042006405280fb205e04cc00741218f4e1ecc04140fb928a017c0108033005e003c8fa8db0814b248c27e8291076e1c8c39f88cb10ba029401a835709ce245a052c92309fa02942f5806b0f4a1e9c3d78fa90f36216407d9015001a09a207dc92309fa1e8414883b70e461cfc468879f128a017c01082e104ce0d5c874824f093a03ec8fa82931be903ee71e84051c7d02969ba894500c6017c0108df923ea06e471d8e21006601ec80a82e105ce393c1638e4a80170a441db87230e7e234c3ed88d10f3e4dd40ce8945017602cc031805f00a600640ac815d0062002c716822f1f86164c2c08e631cca035c234972525261e943d387af086e1ecc42c849d0c2e020c8748db920b224b4710400b8f420a44391873f11a61f6c0ac815d00624dd40ce8945017602cc031805f00ba008c00c85ef0bd6240c479822f1f864b842c0800b1cda103406b84672e4a4a4c3d384370f660f3cb4480831b7d002e05d894501661e8414887230e7e234c3ed815d02b200c42f785eb0bda240c479822f0b263f0c46488cb26ea017c02983ff001639ac72f847307020a8472882e1224a03543d2883320b2431471284f3036a08f44618dbd01f601e43c7400b8176251405987a105220edc391873f11a61f6c0ae8159006217bc2f585ed120623cc11785810b264b847e188c910ca23443cf9375033a23f402f801901ae119cb9292930f4a1e9c3d78437100a20cc3d987cb10b21274363808321d208e45329367125a0484ba7823b2c2a0e1400580a48477017c0298e6920b2388a090c07f00f6388a052c03105220edc39f88cb10ba23249ba819d00a602943c7823b06ae048438484dd1e9d002e018800b09960444ba7855d12f508e605f8023085e25a4324823892d3017c4b48cbd1b8248a4726496980be373499e8db519525882479c2910e7223f44a280bf017a017c0118e371c6a10141ff8e311c56035c23397250f5e216428685812526127421b84390d8e38bc36195e308590a4614888f3124524e609992b491fb1c7c47e88f38a0e23ca47ec63311fa25a4956806100c6182433e899912723c7a4b4c06100c6265c399860b0b524a8c4b4898a932f01840318609017e02f439b90ba92d3018403186090cfa264c30c874111962344444879f12d1))) (q (ReplayFast.packedGroup 6 0x9e4a2a8b5717322d9c5c585ad02b6232c1ad88a1150638f433e864f2af60acc2079077168a10449b28b7489f73de446488651e361c843d191290aa20d7433e84fb0c11389613c8e2489f70f44afd813909f5313e39c84db026a14343088a9b869201dc18e96ea939b07e40634135826a2734ac181350c32273430a8e18939b04d430c8e3515ea2a6c27e8e371c6a273409a8619189d38d61ad89cd826a18644e68b630c3238d24e6ca9b026a186471b8e3b14d218644e6935d09fa2a3a71dc279026a18643088e3b1e32232478d87250e6e38843eb8b2f06ba55743b088dd160619f42a386070e2a45ca71dca9b1c7604d271fc35713f538ee27e861906ae27ec9ae8b529c6f142454dc1350c2a186454d8b8f026a0d5cac14e3189160be40634e1986ae2e3a54dca9b026a18641ad93d0989f2b9462789e4953738c409a86191c3238dc5548a9b139a29fc4b2c55112c938de13c87371c7638f433e8e369c7b09e439b86111b22181c38a855307d243e271dc1350c323de446988831c762b045878af513ca15447bb4e3b826a18647bc88cb10ba0d5c4fd8b63253e2d4a71bcf1f06ba1f5a718ce19026a186471847438e862b92718c2790e6e38847184e198692386271ac35715e938c6ab98b9c9c5f156c3928f1b10ca4b642f391689c5b156c2648341068a0d7409c8fe29bff37fc53c4e2786ae4e6a6aec73705ee0be48244135826a460c30b86ee826b460c39b8d5d04f204d42848e2095bf522c56f41359aba389c09a84fd169904d66ae850904f21cdca9987d706ba3c7c1ab867d0d0223ec09a4e2b93be38a61ab89f49c4f389c7148abb26ba2d72714c14f04f21cdca9987211ef2232478d87d706ba3c7c8d783570cfa23ec0944e279aba389c28489f49c4f389c1ab89de9c4f14246aecd5d16ee35741ab8b089c43497c1b59579068d387e38e84cf275243e41e183bb076200ac8ec85c1163d35766ae8b191aba54b26fbc1251b19357630b86ef1c1a184413c8d5d1bee3dc492f95652aa638aa6aece0d1c420d24714953304f2389c6ae820d1c3d38a613c86112aa638a46fb8f7124be5594715c2b9031e285c0638d9380ea364a714c2791c22389e1ae8e2586a2388eabc95fa9c43185c3778e19228e0dac1ae8e111c3e0834a998d5d9e3e3de43658d5c9c3f291c3d18a1e9c3309e439b8345028e1844aa98077142e0ab2708cb8b0f462d72706cdff1c17533453c4e099ef22e2a6ffc3591bf30d6c55d4df787c61adc6c84df5ab6a56fa6f9c5512625374e2a88fe89ba302642a281ca8d631a042b141a78a8a069a357c6af0d62031a6e6c6af251e12048914dc183e60d426dfd45b068d099e3c182669b7b59c43bc4db9910e226ca984db781ae44d26dac0b90186089a28ec7350a3936ce70c92d49b630dc46dd4dafaaf25962161c1f12945002e00582c29b1b002c72e4d7b80164d8a6bcc00b277935de0058db69aeb002c6d742438016090a6b6c00b2409285e0058a169ad3002c8294201801608024f1c00b13c5359e00595ec8aa7002c2a94d61801640ea1ccc00b0731236600588d88b87002c2e146a380161a8a6afc00b1f6d051600581449ab3002c8ee4d51801658a20a0c00b028117f600585fc9a9b002c87a4d4b80165b5a65ec00b22dd32a60058f3c98ef002caf84aaf80162aba532c00b2cf5266600595ea932f002cb1149938016457a4c7c00b2bc9262e0058f60930f002c6b64985801645da4bec00b2b2125ee00595c492f3002c8b044b3801612ca4b4c00b206925860059264928b002c823493980164842494c00b23d5248e0059212923f002c821491b801644ea48bc00b22b9240e005912e91fb002c86440c78016031a253c00b094d00ae005802a91e7002c78a42678d3e0afc13348ef8d3e1e0c8ad82bf0e2243641aa88010eed23a63c1873506d6523c974953d0ef1099e1338776903f064c92f4805a4be1ffeabc83428ff70c948ad47a18a923fa238fc61909951c0e3818d968d2b0e848ce887f116e4d84a888da68bdb002c34f86730f061c2c386831d1b3a1ddc6d0911f0df207e417e9028834f0264acd81cd081e4de20d1c549034e48e47ba885b034655220d3c1a720e648322dac67b01320b622b1c79f2d321b4a2aec27921b5156600587832dde450c9ca454f8cea4042133d0d904ce3682289c411234d091600586690d3e1e0c3798245208a198486587111b3913ce00587352512432c3bb44e388220e84262931510c2216c44e886b2af6544428944cba8224802045c00b0d0e06648c084250cd20d3481d8665219212d4045917887ab0f541a68686898f122c2be43d58cda109434a86650b8242d21dbd1810e2a14dc2128695069a14ba1b2c717064b002c84242918d5a23ea133c5c72c71093e0469078848b19a48f9423d8cde1d6211dc03501a64b1211cc2bb0a8a026411c838b072a444a11cc00b1ada00ac1a693348413002c9b29173057636ba0ffc1e70366089a0adcf19173d045e005809912b20c5c18f8545238e07349de84a5282a192a07dc27b2ae902fe080814c817b56cc0a640b387020e9a031cf45204d0176337866280a719dc2a7402382aa054462b40218e3a14ec84440198a6a4652005c3b7128a4ac4148937511fa002c38f84fd0166232c42e805303fa054401189792472261c4a280210032) (q (ReplayFast.packedGroup 6 0x16ec3358d6b079a1c5c2df88f2828f2f6c09a873f151e051c12c82610bbe23cc27e83b907821cd45708cbd2bba04040a584f100321d446de946b0ef52b8609a873f151e051c12c826111e61cd438d87168bbf16e471a4147826a2a3c1e0873f028e0ee430885df0bc61c543ab84f117b6178c3a794ed0e6a2b843bd84f382023ffa1dcc3c10e6a18443388c770f061aac27994e907725d2ca8d8e3b1c3e57740fb877a951f1cfc39a81350e36184454785bb0cd64d146b585bf17961c5c0848bcc97971c6c6ac4a8f826a097c39f836b0c2204d439f8bd7151e1e145e587351b7a09dc3bc82f9055610045f34bdb86d61cfa5ebc739028e1432547c78502b61cd430886ab2dde2a3c0634b21ae9643b43bb4147826a1cfc590834917a2051c1b595d297a319e44c54bcd86d657725e5c60d02692e4e023804b039d13ce3c186110de613cc37a4af38d521bca578c2b106620aaa570c5e30e9e1cd41a382771b792a3e48f84bd23451aae1b886ab2c051cfe39f813510270f045f3473f826a18445e8873f179604d45798617151e204c5704a8f95e6185c39f8135151e2bc2579c73f17962b9409a8bcb0e7e2cbc5798af495e32bc45928af38f222f9a547cbcb102604d239fc1350c222f445c98a8f0c2e04d45ed8af30e7e232478d8bed17ca2fac5e68681235e504c1ae8bd725d252425f6caf30e7e232c42e911b07362f9e33c8e1c97b7382c5c9ca8f026a18445e883570c2e2f2c09a861110262bcc4fb8349228a238c33c825f131638240a395d5171a0d748d78b9290275104308873704f24a84244881320963932547c1350c222a3c5e8c5bb2d212a3e5e581350c22304472e8a8f06ae38645c74a8f979639745f38bf317da507c5e88f1911923c7c717835d17b62d4c1ac92e9151d39766088e0b829e2f2c09a871b0c221cdc2dc82791c1530465e583571cba30445a94e5d979614244fd4c1186ae2f2c6088135173a184433c969106ae262c4fd834900ee051cae98b7d16c60d746f94e4f9aea14aa70cc7230e7e232c42e811922360cbc1cd824b25492c86308969090373864590470784c20964015432f8e7e232c42e881b0e0e0cba726c5b90e6e1c6c705d2a10c0e0f8c7054e49820a3fb26b3c6791acd384605b80c5097d382e39b95df102602f4afd4bcb8c2235245e54df982060d425e5c1350ce218442df898b003637e41e088f31796049487c4df9826a19c44c58027003618442df8df9179646a418e825f1c12382c1fe86fd0dee1d4433e8987031e52a41ae810f0ce246a41cd8af30e7e232c464885d1e361d84273956e9c17184415582b10662261a704c07706920ac25e5cdf9026a2f2c338861123520c749d1825f05b637065958dc09bf304d4338861124961cdc13c83e92541374eba586f29b8340fc07195b097ab2d641ab8aea97970ef48c44a37954e080c1038a3695c753dc35e4acf94b20b5a54cc549185929ee571857c93eb12d425280c6936f02e4061822c89f73d74ad1415b8e6a0dcc2b7877a826b04d427d815a8ddf0d5c567415b82b604d437789658f060daca478dc111d1220633e960282b7056c70583591bf2056e30a815b1c9a29ea377c88129c22204a9a8881136e1bbc1ab8aef12ca277a377c9b70dde22044fa8b5d1c2238241ae88c925d238bc5b549f593ea29e41028dd316b92a2e18e931e936f141444094e10e721434440953511021bbc7248a9917962a2c78c87a311920d7471789b6951715447278a8a95330d24377872311022a641ab8aef00ee37cc1ae835125d2060c8a48afc95331bbc440835917aa2a62724c3490e462d345ae807715760d6c53c8df306ba0d44974818322922daa6f9c55109863f8c8d991b7021e04e49614bd58aa2130c7248df2936f4ba45ea46ef9102056c3774881910218540ad8b9306ae2c92440c15b110226dc30a8357161526de44087210c2a056c728855111ba0ddc4db4e5186ae2bc2727c2071fd139361ab9464910318540ad813516f22d7c2a887210c22451444088e3063a1614a6e91289c970c7415f925a94f718540ad8a7b0c2a056c1ad8abc9c93179c4344e478c2219d448f86fc9c8b15447aa4e4391e61c5a71ec0b52a2509f639b8341068609f40a592729c770dcc1b88e1e9c6f1c7426787169c6b1c7447991d89c3f12a425d80c6989f465c4704b758a561d5438b4ad986e2031a54dc2bb05a92a0e1b38369018d0efe21983bf012e4f9a432c1f30a611ffe72a81551afd0c863ff835082b704d4190815b09f718446a4432184f21844352926f1f0e0dcc1b88609090e0c84063415b82b621945418ab904f2184427d8ab4950721940ad8ac490cb056c4328aed02b62a6c43293f1189e1cdc13c8add1ef238f4464867d2aba3c7c9758afa90cb313c0ad8a9b1506219456c835914b92b6656c8e3d1c4a1e5e33e879690cb219454dc15b16262be40ad8a83189e3c64469888328921cdc57489e90e3a0834a8f8b07099e387c2a987169507184454d813482b70d5c6278611026a1cdc13c945502b62a0c5ae8b5b16c22d1c7bc835b119629cc4508e3d0cfa4c4cabd8547209e50f2541c15b06ae313c30881350e6e09e4a2a886516ee2dec5a58f791196232445093b704f21cdc71e867d2aba4c4cabd8b690a8e413a432c61104f213ea0adc3570e72313c30881350e6e) (ReplayFast.packedGroup 6 0x1ca46f945598cea156211dc05504750e6609283989c171c7470543bf803e0efa34dc2f10d350f5606d901c876f1cd4710408b81160f541db4e6783b6399a467c2ed119d36b60e98daca177207c36b4c47a4d24aec623501183a215da71fc2bf1c7e42ec808801b003251848c350cb8d2e1964216470391121c0a864c66f057e456ca3786af1ec1393e340914c8e070e84381497b8742176212ac2550c4f1cdc2dc86270c4a09e41f4860a84c325ec727425584c209541e090ca84ab095439c850d04c22f440c781230e2a436212ac25522b243243c2911e84ab13f45f382610cf21c6c29f87590b4643241309159026a2f4401290e306ba063c1aa82b3073614fc0e4810f04aa16a486c50c9a192098288fc7350f8f0dac94494c91b79098609a82610f8e50ec5ed8741119623244508f1b22363dc41598c53285509863e38260a23750eca24945117b532f638a8cbd21f1444e00d8c42a1eb07dc6a950e98566314a871c3c50766261a1dcc54311e600ac27783b8a1b318fcb4750cb8a86475465e92fca19319c438d918c8f8f1f1c85dce3f009236a270ac1f3018d36fe7d58e1489cf36fc1a842558e82232c42e88a109ce09543278f2117dd423e3ac81cf04421e32270c72509c142164b48460a0e70ffc23042498e2e09244795035816a520a5b9d65316e536e66dc923e8ee719d43b987750ab1099e15f903504cd2dceba586648d6b2d0c5cb841116e51ace35a86b3018d0bae33a82eaa0a719fc2089444a09f109429b86870a5e1c543b58f22a09312ac79550478a8a4792822c2bf27e9410e940845e984f1524613503d8a5a07dc6104c1f983e2f1a039c73502b65bbc48f80c7097a01ca81dc4850eed12e61d084b8a06b1c446d050298f0646b2813c6630cca171c2165019a30e06e46d450119c7e01146d44feb93ea116a7f4c6a30cc53586015842b1ac13e262b08f8928d13f8e2d585f29e1b122c8534a818da2123c78649fd831e52a2101c20313fa083455549fd93fa080c5404fcb8ce612b47d0c3bb2c65385648f86f69bfb07d41a84d65891615fa4e7cfa1139d35566fe8d651aa936166c28ea302ae38527e2c541211d3066ad0922084ab3064a0f942684a3094400382549f7b184c2b14db7806636da7dbc0b701721b0a60ccbf326f62fba605cc0b1831310eb6982d48a6714cca4a4beb97d6310a7d8c66d0461080e102820316fd29463098a509f4328ec10389fc9f0f28dc4fb4beb97d6185c30c8c3a986f120c3324c2d88020ffc1574c21ab7a14b260fc3a117e1284e5268a212366284a605c807183e15246054c19900e30b2609cc19186e30842a48c129f0b11fc90f4e058cda3d826fece0502ae05546fe4d6f8cd21bf26b2cd6f1ac93dde232843b082d3bce7bb85e90bd63bca7bbceb90bce3b0a7b0c0a90cc53d5605b80c104513d06018802f001d3cf627a8ef29e63184c2d588629e2b14e4701489191221cf2786c889114249a4a82957a8b87170c8ec4ec78e6a3b1a783c539032658f258bc675162d1c0e38196248dab124c6d396e926c21b54b2382e503b23e82782c24b0ba53b3e3c68f309d9b48e498a81a7821e069a765c60d169d39ae2d6920b1cd648fa53acab706b629d2764c2b3060e51f2763c7830ef50bae48f969b018d0ad68a9957b22820bac15a42618c1a18e41304ec5882211126acd5711ab12a6e33d896908b500a6014831d142e19d454d4e918742144a747d6ff1d1b0d641ab89bc9d0f0d64a564a77a79229da56ec35715b939f61018a7e9cf749d47004e739e821af2738d405203227b265ec12b024a32f2737d2d512f6192a6d9cdb312b13136599841116912fde6268bf7142939b61ab89d89cd7092c1cd8aa49cd3387c37e4e639e5227526aec63929d12dde55a835b14e5271e4e3835b13bd2aa63c190c094ff29fc1068aa894f329e47e5938316ed0bd617a8d5c94c703745314e49819659ba459c0d311652f3631b8bcc89d713ac7244d498c8a352207dc5c501f5398629c918e995302e46544b1f804e2c7a0adc78502b5371e03d8dc69cbf1344871439989d20e6272ec05523c539660198fbc9a7703f469d4e4d806a3ec2411c2e11045390e06c973c82d307640b4421581b2085271fc66f2da938ee337958e954b16d4ac0959a94f329e44e3820d1549295e5308a5713a6081455c4a6186b24e3c53046278c4e53b238fc71f168938be33a83629c3b007c04b804d27cd07ee0fd84a69c3301341e746b19fce1ac44684e0b8e66170c7214dc186de2b626cfc36f2b963f126acce59168d312e31996e3081930d63c692ca875725141a7427584ea0eaa0d3c39b034d304661a8b7c8f4308342c387a10a8e4d6c5814bfd80ca0ab25f6c68122512fae620861518952f964d99153135d0eae15d8248802f005c41883aa97b751941ad94a497af38fc4f24aef95de0d5c5ae46c188fe1b025e6c3c129d12f2e170964095c30eec2304acf8126367a547c60d1e2209820cbc1972b9614ba536c36f032b0d3c1a882b9032a031a4b0c615143d201e403854b17f91a6e23b869a8e7f012c01545df87422d121e6ce1f0ded0ee60c78987039a0d540e4810d011a168c81e896084c319d418e91a904be098416d87831b81098633a8a6c84b32b3c16a414b81ca29620a3c7210ec104d630881350e361cfc39a8a8f028e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40f64fa91789faf1aec7814f87857e4d926dac25f04a929fe6be834b0a1640f2086cdb51fae35e4837810c947329fc51c4a37946e3e1a8b5d16b2532111c5f35299877a566a591d58d25310966ae3825887970f2c5914e6f85720b5a4b4c67b12d202547374fa392d2192a6b0c1991ac132f631b8cbc9e7b034c7d14e5b9e023cf472d41a7898a3c64465885d10da46f40d38f4ea06315448189128a56f2834529849314794ad62939638a5670e0c21e8fbb2a8e0212958c47d139946a68d491a2a13f277c4f4909f13c94abe587861316114a564ef89e10c2627928d4c3f91ab92c6e8d48b1aa43f1c7428650d5957a27841068b0a91d7132490f48d78e4623ac931400788ea17bc46b9295002a001cb5983d8a04701f486a4f3b9e76408a346c68d082d4ab6364849aa553143c2ba52a3aafe00aa5e2cbc5178e50fc5e44f0d9e1a14aa095c12b11e5147e28f8574a53b07e449452998b761c6c04582bf22b61a5c1a790a9230e51bc78b91229ef708347bd5163a2c6314a94bc35d12b54a461a59146a50b04d49d251e5826a54226d8cd9902b636c4063513381ee4c0a7a0cf4100d13ef638895d72ba53b8e23992849d473a8c8c986370b7a16eca49840c9d4752142dd91929d2f016c03f846d0f8136563a78d949cfb184c1d44aa7839e072c0819656946f053c5538a37040a2de25becd6f2b5d29fe53f82051cfa2df2311c6232d1d374e09a85538aa6374c2a98e97159e38d274bc4d30051374e38e91d88aa71c542a1855309e20e6c2d492da989f154c87c47d19ba610322c6c4a923c91096212837b06ea3a8a212ce9706ee3b8a047c5390cda1094899968d032e1c3c38a858d011d13de33f8fbc87a7130c39385512252313cab588e111c6239c42e8867110646f427b8587007a23041e987d09b5715442618daa95570d6c555528f85a61632943c0e50296115c25f878325553cbe21f8f2f0c1d033e0678c50a50b0354170960ea4f7119421c8bc2a4e703747c5526f8f9e20cc27a8473283a4c1a935d5a11f6e4f943615265ac96287292cd2812925489e0e79227039910b6940842c9afb1e047e84d719ae2173c6be525588023632929c7512a2d46de38991b6a49f3ae42398ebea49b2fdc0898683151948ce2d59094997b0f0465e85daa45b246c16d4a758a9629d2914c715278623ca7b7c54b1ede48e2913c1e7213542563939094a14f11fc85352118e32484290fc5492a49484e86f92d4a4231e0479440738d5601ca902c7890ed13e2639d88d10f3e3e22900c5bb1ec147ce345812888bb27d422e51b58b0a46d4a1f51eb8a8e564c7df51e9957608344ef51e58cd21a8c37951e3a44e3fc28d3d2d50c960e6c207940ca1570eec96a959b091e469a3ced0ab0f3a51128f0cb6323662e727f4c31d0cea41e44ad9187057e02341b491dd1fd1093e4ad9195230e0d9c8ee90c90636093a8eec5c7031e0c9450b80931b510f3632283cca35b09e48d691f52cae0ab27aec0bd1eba053272fcc151cbd475694084329cd31914734518388425bda1e1c12b078643e281ec279230655e481e87310e3246de38a8df4a1eb55e487a8c20a35b04048c151a9965a184c5914c4f989e44a23e3d1950f8d469e2079456a33b2e6c1ab8b2ca32f0b3c1564bf597920e845fa4c218a6a30828cac36b12b506565418194a31f00a40154c21899e30828c1c27929a14606b2e89dd26c22752402c73506d620128bbc6af23d145cea0d8128a2df19a47f451698dd611728b0c48b0ded457e15d834e95031a04540512f8f061a7c8978d9d0eee07e44fa515da8a204a2028c09304ba01c41e1812b00a1453601282732b7d450e80d900aa1bf02642a291c72286072a04ac545012a4f52047c66d1e72198486f808f1af545162058d26a09f063c1aa4f0d9e1a19826fbc25704ba37dc50b4ff39fe63e7a263d04f22661c54263504f8cda1514827949d2265379e6c1922f1bcd413e0c9904e9f0712bc7c1503b91b240ea8a1c1031fd944ee3b38fed27cd44ce212951c898f15142128f232d1a065c2634fb38202545a713c24b06ba417c2e94dff91a6220c468879f119621248aa86d48017064c29c91731f66002a343c4fd0d0d2e0633682bf1b5202441a7946f1b821acc556c4210cc92a5633e868311f62f6a53dc67d11f5022e212869712b61c540454687884a19b426783bb1b1e1a1c0f98a7a94ef2e041ac8aac94eb154454a4a61a37e47844434a5d8f0644ba112c22504aa389c12a82251bfd296e3c29132844b29bc09a8a7506ae0d64112943b0b5a2974392820f22763a1c905873b074a232c469914310da2284441944924be3dc40c182b31fe2194c52d929114c2162253ac13516ee1c9410793971c7e50ec2d6913b14ee482c39d83a51196234c43688a11106450ca24925f1ee2060c1598ff10ca629d4207929129e6363a8a1c8c91e36232c45085510f6e3f849e5929106ba472c8a0513b826a083c27e9396a26b156cb7c420f8e4a083a899c15b0e6a1acc3bb92890ada2b62897c669245913961d084e4a1331cd484c45598f161cd40ad869f0ab1448e2e091d88ab31aac2ac8776a23f143c2ce4a5b8a0a296a871c6b322b527464e889e8a1b3232c46888a10f3e45324e8c35b13a1171613c85c4a03b191492945c580ee5a4a13ac5c504e93f1638e8fc49be7) (ReplayFast.packedGroup 6 0x77c0f18e79020e3902044c07900b603ac75e84690192076404483d502d21f0442783ed093235cc21f80e91d6e3acc36784031d8102261ed80eb1d7a11a432d8d7301d23acc17182df1d6a3ac42fb885110821ecc0448ebb070a10ec7dd92d6811303ac75e80c90d1a0d3494c80888d1b10dc21f922b07123ada2fbc0eb1d7a032467b8499093a41a421b843b0d8e3b042fb8eba8cb7032401783ed0f6a17e60d7808287db01940fe80b50e7d0f6e02d80eb1d7a11a40648ec307da3acc07680e91d1635cc2fc8ebb070a10ec24c8c1d10a621441ed88410d1917e676183ed1d6603a46b980ed1d16016c0758ebd016a17e432d88df10a61cfe3d492b88cb70fb475980ed1d1607640748d7301d63af423480c901721a143448f2f1d6e0f6c42988770932159421b850f25150f6e05a8fcf0f520f6c86b8e41029e3eb22fcce8b00f203ac75e80b502d21e9495e43ed80f2016c0758ebd08d2032417286cd14c60f54429884f1d161ea4442905901ce078c73c8d731c82435c1f5c14f2af102f60558eb900b63afc0758ebd01c603847598e8b07d63aec03f80bd1d860b9436683d4817b3aec06f8d7301d63af475f83ed017a3ada1f6c469006a55f205ecebb00fe038474580e31d66016c0758ebd017a3ac416f83d504e31b3c1ff8ec0817b3aec0708e8b01c63acc06f8d7301d63af405e92cc842f35ccb948ea8817b0e1403f81d900b603ac75e8469019202e405a80b719ee1e943d587af106609c472187ef10b23f241eb8eb5093a179427a86c706123edc35f8e41042e1dc432d814f01790fae0708e8b03b2038c759805b01d63af423480c907d61e943d787a91066216462883ed0932298c758837f086e48ac76143eb81c23a2c0ec80e31d66016c0758ebd08d2032467b83eb093212748348a63086e1b1c7608ec30bee3ac462885f91f9e0fb22fbd22b267a17dc94045f987020ffc75b43ed81d63af40718eb314c63b0c23480c9093210dc93e849d0d8e038474581d901be35cc05c8cf7115e179499e8fb71d621d6c89088190aca143cae087350e2d0fae0708e8b01be35cc02d80eb1d7a11a40648853109e3f3c96180e31d66037c6b980eb1d7a02e467b82e305ca0b7c75a8ec31d6219741f5842f06fe4a0445787710bca3eaa1f5c0df1ae603ac39f8ebc815703ac75e8ebf08d20fac1f68ebb071e02ac6e780df01c635cc75982e505be17e47618eb110a648ac3d4873f889a4b1a055cebf07d60fb475d80eb1d7a11a405587b50f761ea442c85f91d6603b40748e8b1ae6435c2fa81571c0d02ae75f83eb07da3aec1c780ab1ae603a40738eb31d160b9416f8ec31d6248ac32e8437178200e497f85371d52381cb3e82410e7d02ae1f68ebb015603ac75e846901924b6475980ed1d164a347038157035642de85b90d6a5b317e442992cf8f523e7a946c0eb1d7a11a406485f50f5e21649465299834239e22fac065016a4b3c86b43ed81d63af423480b50bea214c42887a910821ecc1f68eb301c603b40748dcf1d1635cc21d92ff2532435a967c14f017e424a1f6c0eb1d7a0b8c16f8eb51d624b3c6e792d91d6e3e7c1f68d72a5b34c9c28892d7869a39e2967ceb101d63af406f92cd9ae65ca41658ea8a58f1b7c75b45f581d63af40648499087610e46e78eb701c64b1c75943eb81d63af475f84690bea373c06f80e301c235cc75992cd20d217e47608ebb07d649ec75b52cd9ae6015474580eb1d7a11a4064884f25874b0c82c814f21264b26abc8e78a5870154429884f0f5205a400180688bf303ac75e8a6320d23b0c76085f92ca517d60758ebd1d7e11a406480790bea390402b81e3110a4b0a2fac0eb1d7a3afc23480c9017202dc2fa8e8b01ce5cfc6b98eb3005e01ac94987af087e216475b92c7a0d20fac76052c59ae600bc0758ebd08d25a922fac07901d63af475f8469258a17d40b452c581d63af406492c3909e4a3624c912b887e1f961f48eb68beb015403a8d7288e3381c2388eba82db05b4720429d8cba5a5c2fa928c81e300e414e8ea881d703940758dcf1ae61f9407890d688e306740d08e7902064c22078c4711d8603bc74580e51b9e08448958e0707de03c2895c7a70f6644aa108c1d903ae3afc8988eb481e33ae43d587ef0fca11c476180eb1ae601540778e8b01ca373c0788eb3019202d4961846d249e3aec2c7913110023ad473c837904214b0e3d280791c863ad48988ebf24de3904507c165017d1f960758d7301de3a2c05a926088e303ac6b980e51b9e00bc0778e8b01921f9475f847100d211d60a7909302ae13cc703447187de3ae423a87e51d7e03c475982e501d635cc02a80e51b9e01e40778e8b01921e94238888503a639e23f2ca0f1d6e03c475980eb1ae601540728dcf01de3a2c23b81d90fca1ea489352bd9ae63a2c95cd0d724c3053c8498fad82ae4982238c7a70f661e945078eb701e23acc17280eb1ae601540728dcf005e01e40778e8b019211c444281d51c82021c21e8ebb26de0674724447188ea11c475c8ebb095e49fa507c3e71d7211d40788eb305ca03ac6b9805501ca373c017807901de3a2c06480b5141e1f943d48fad23fa4a660a7909324c302fc7034a0f81de3a2c0ec81d71d7e3ad42c7836b1c79270697f8e06840f283c10389c0993b32743ac479d8b5a0264930848f0f39)) (q (ReplayFast.packedGroup 6 0x4d41d18ebb0cae3bcc30483cb0a0e4dc21d1c43b0745196e05e87e48caf0be4242906e8bef0404030449f81a23fbc0424461817a30b475b43a3805e5c943d387b301a20214949819d0b0208a205ecdcf074602f46b943ed8c0639021d1c40b1d820e8c6e782951d5210fc1f6882f264a0e0407943ed887e00ec06887b5010d0fae23584691d86263c75f43a39d82373c21f839b01a20814745814f01123acc36783a31cf2079c1f5849b10a21ecc8268c0e87d7123c1028e8b029e11ac233846508d23b0c75c8ebb1d7e0e3c95a8857118a195c23043a38d9e10fc06882051d16053c04483a304da4dcc24f849b1d763b0c2c0846308d217f475f8eb511b23d5417f819d0f723ac21d1c43f0076034442887b3010d08160a783eb1ae60fb472081511c0e0fdc2008043080e3ae475b8ebd0702119c20580db1d8217dc73c80fd0746373c0d0843f04e2303c2fa8dad040a160c3dd8f691d66216413643a387da39040a781511c0e0fac6b9804308023adc2038ebd07ee3ae41c080db0bee39e407e807b0816119c0ea8057002e0b7c102c3ed1c82053c0a88e0707d635cc02184011d6e101c75e83f71d720e0406d85f71cf203f42058ec108ce075414a8ea9264a20ac41787dd10a612641028184802f3b0416f8295058e005c7548eb107420e8c11b87f285bf0b7c7604017852a0b1c7548eb1007e173c11b80168c3f3b0475986cf093621443ef81848bef040c0968133033a06e426d8dcf0beb10fc83043ed829e55e41f64523880e3af21f6c3eb1ae6053c73c83ed1c0e067c07c84011d6e101c20583f71d7a3b0475c80db07020cf423aceb900b6119c04481f7026a11d447e8d7b1d6a3e9475844759d723b0c77991d10d92187a19ec52307ee3ae402d84071d7a119c06d840b1d8204242008eb71cf2381c07c819f03a601ec0fe8ebf0b0609c46e784751d6a0cf42fa82df9d660aa4367927305be0b2c75845f588163b042008eb71c0e0a5475485cf0bea445c98c8e1724e917d620590f903921d4429f874b0a1911d603d84748a47100475b8e791c0e03e40cf81d300f63ffc75f840708160fdc75e8ec11d72493c06d858300b609c46e7814d03ea3ad423acf2d1f4a11c67598415858e3ac2201c7df210d0fb60a781011ffe3afc080814f07d635ccb2b8503081613f47608407026a3af42c1941687d701940fe909307d637f403281fd24c10fae03281fd07d6424a1edc38120a20f5a15bc2e3058e3aca138c43f2a9a303a0c4c50f264d03ce1fb8eb881e310046b940eba03e39e205ec43f0179033e8068d728157119475d4089811203ac75e80c901563ae402d8467019e373c07980e901ce3acc74581891d6e10fc01d80f11d6a102c76086cf20c6214c4288fcf10821ecc30782711de6143cb8d40f181ce3a2c0748eb300f203ac75e80c905c6075c721902b0f621b3c0788ec083131004079c0cf1b9e35cc05e8089019e373c0758ebd087e3adc05c80b701563ae40798e8b127230b2079cdcf1ae600bc0758ebd08ce03240fe83ed01e61ed43f087ed1086214c06f8eb703121264066843708760a7673c96691d7506260758ebd0b0240d4287827108763aec2938e790342074c0c44271819202d497f8085222211c206fc1af21cd033e04480df01c235cc74580f3201a03ac75e808901563ae406f80e11d1603cc0678eb701c63acc23380c901721e943d687af107e205442c8271093a16041ff8ec111b63ad435c875b0eea3b0c779869884e3022405580df01c203cc0678eb701c63acc07582711d79033e0708e8b01c63acc06f8d7301d63af475c846700b6032405c80b7006a033c78780690bca1e943d787a91052216414e86c70d9a3b0c85a86bf1d6a19240eb973b221e3ac432e8eba853b03ac75e80e11d16038c759846700b6032467b90f1093a3aec2c088011cf201ec0e98e4305e6314475a8ec3053a3ac2079ce8b08ea35ca055c3f50156373c067c0df01c60aba055ccf7017202241fa8ec107d23adc0758ebd019210fc0558eb301da03a46b980f304663b0c06796532a323aec3b790f10d8e1692119c46b2559033e75b80eb1d7a10fc0408089019233dc88085ff019e3aec23284990b0238f43ba834081e73a2c42988510f521ecc2fa89c0819f148c61e96971f6240d2055c08907d23adc0758ebd087e020467b80b907ea3b0418386cf07ee35cc07982330b263cd4b7a846b1d763b0cb298523220102260758ebd017202d405b8ebf08d202242c18e8b01ce246c0768d731b9e3acc0558eb9019e0fd4119c0eb1d7a03247608f9f0d9e47ba067c08901563ae405a80b7017203ac75e8ebf0b063a2c48d912b1b9d02ae05a80b7017203ac75e8ebf0b063a2c48d8dcf01ce35cc01780ed1d6602ac75d82330926033c76182e52c8108ce05a80b7017203ac75e85831d16246c6e780e71ae602f67f988aa815703ac75e85831d1602d405b80b91236373c0738d7308d20e1421d8a9f0f6a1ec47e788292c2a152420a40899d7e02ac75c80bd1b9e022474580e704664b1475d423381ce35cc01783db01d63af42349293019f03b475980e71ae601e402d80eb1d7a11a406480b9016a10dc21f868d1d6e3ac41c482df085e19240678809106e202c3d48ffb2506435c0ef8e41029e5cd473c40cf85be016c15b91d304663aa46a892cf019e) (q (ReplayFast.packedGroup 6 0x49bc3f4903680c7019c03141c5811210dc21f8f911b9d019e05e82291d6e5aa43d788590f561fbc3d287dd0f9e019474580db0166043c0ce90e71b9e06e40e28e7900f6074c10985831d7e13cc2868e41234a23fcb358067142a43c48a742299d16018c11485f71c8108a61f48eb9080235cc1ff80db016602f445984f50a1a3afc7a891e70aea143c0ea819d0fc659ac0c98e7880c702cc098404d9d7a02cc05e808904523adc026840107d235cc75c827d0af204bc7998ebf01ea390427a8063260d09f675e8d7301ae3ae405e819d037e06cc6e78e79005e435c3d287a70fba1ecc04291f9086e3aec03085f701ea39040ed926f030e599c75f4229816608a46b983f708163ae4760838108ce04c40ce81bf1b9e00ec21f8c0f093e0b7c3da860f105e39f2114c22b017a06740df90e71b9d019e06d80bd19ee35cc02a80352d52019c3d287ab0fde084c248888506123acc16782ad05a21d1a113c3851d2e519c888841705ba1a1428786491d864cecb3841c1940a282c30a8a068167070475e84db017a33dc27784e909da3adc2828503045210dc0598d7307ee102c75c8ec117ce0b7c3078ef305a6089c36d82a8844f136c0e08ebd09d213bc75b8229086e02cc6b983f708163b0475c850505be183c77980bd0a062f9c1699077090a19cc87b951b0f0609f411342df870220d47e787f510a64c9475482951d660374367906285a7090c5f48a448487185452840b3817a33dc06b80352d521e9c3d787f510b202cc1d383ad1d720dfc1c183f51d763b04b2982330b9e3b0c75491030bfe090a122ce6d13dd08a62778eb703823af426d80bd048a3ae41c082d305be35cc01a82292d510b7e05e85030a0a282c20581351d810b4e2778eb7048a3ae4233805b0a06141405e8089087e373c6c58f911d1606740dc81251cf201ec0e982d31ae6102c16f8ec117a20a5475485cf026a2912169c1d301b602f4b5487a50f561f743f782130b063afc27991f11c810916281850509de3adc2748cf707ea3b0412284391d7652148919652848b02f409a8a0a84533b4c3d342059d720fcc6b941c189de3adc1148ebb0706070426d80bd080e13a42768505080a140c6b98ec11cb23aa410282d31ad60912169cebb017a33dc09a8a0b149e10f42088dcf1462363c2b89286848b3b0475d824521b62ef4157843d059e373a102c227040a363a114c4ef038202f40448cf708f212fc20384ed0a0a10141f785031d463b0475c82291e56524c9858217205209f687a8e4109ea3afc35c833e8453101c05e81c1011211e42028ec1097e140c282840f045204d451d8a4f04fa29545128503091e154481892470cfa4e2c1e5427d8f06430460a4229872e10ac11394351b41089e05e857514363afa102c8652b91070621b81c1040a3a2a10bca2112c22892102c4db080e13bc6b98eb701a600d405e83ef00d23ae43d387f50165070621b84db017a0eec75b81611c82101c20283ef1ae63b0475c8035016620ac418883324de1ebcb788ebf00de3b0c4c78eb2817b089c6e782171ae602f475e82051d16053c04485a1038208a42bc81e91d7e39041f783f91d72493c75b84f507b507060ce82051d1602f475e85a1044e373c10b8d73005e032c67b827d03820fe475b92df080a0fbc7cf8ec1055e3ae43d287a7070220cc3d991d1010a3b0c21b8f8484fb081474582171ae6381c0a98e41017a1ef475e4227817a3af41028e8b044e06fc70382171ae6054c3de8e40844f02f475e82051d16053c04487c3042e35cc02a80bd1d7a2cac75b82051d16053c0e881e703da07ac0f48e791d7e3ad4720807b02a6381c8838d8b1d6610dc22580d505c63aec1c1846f0f7e3eea10bc523017b02f41028e8b029e022411382051d1607ac0f4833e817b02f41028e8b029e02240df8e0708c235cc0a98e4103d208bc05e82051d1611846b980d7036a39e40e1827d1d72119c02d8cf70b26168c75f875903be0b4c16882171d660b343d48c511d61118605e82051d16070c13e8eb908ce33dc2308e410802102c75b8ec10cb616042c985a31d7e1d6427a90f71f9e214c83482d11d65196e0a7827d1d7202f41028e8b037e118472084011d6e06d473c81c3033a567475f84f521ee187eaf4883488c3081474580bd037e381c0da8e7901f201ec0e1819d04fa3ae4233805b19ee3e74200840b0b26168c75b8ebf0eb20e040ef801705a23acc06e861e84fb0fdc05e82051d1609f47038fc7017a0814745827d1c0e06fc6b983e91d6e00d406b8055029e0224720857907ea3afc760846903c6089c0f381eb1cf23ad403d84611d660b8c9944461858e0e8e174976484fb35cc1f48eb701ae0814745814f02a639043019579004e39e41fa8ec104fa43b4b29974b1d7e3aec761851108724c9cab4823284fb08147458d7302a6390430183f501120f8c13e81ff92460aba05ec0bd1d6e0ffc6e782051d1607fc0f38e790cb60e8c72080bd1d6e35cc0a98e0709de03f40f58eb508c20fac02b80d1029e04c40ce8fa5286a3ac232dc0bd0593100475b41ff817a3adc23083a31c82053c04482051d16089c84d853f19ee10042d18d730eb2054c70381ff05920d521d1c65b074635ca32dc14f040a3a2c0f4957902c2022479f43a38cb608147458dcf029e11840f483eb017a3adc04483ff1d82) (ReplayFast.packedGroup 6 0x6742008d7300620fe475e80d700d21e9c3e58145079e136c282811f01ee03e49648e40828b0ffcafa814505a20b241ff83f91d7a10041f48eb91ae6035c06f88ad08ce3b040248089089a026c24184851d7e564c7618ef30c1230e436488070c921a4a168c089089a012404d83892b1a10ba164c3ff07f23af420083e91d7235cc06b80df10a6119c76080490112113404d838919ee160429f93212d0e12748348e030d923acc3c28ec3058e38ec2429002849b121c1c784350b3a012c703808921da09340b081f303da1fac73c84031d1509362e080c70aee15fc8bb89291b7503ae0258e0703d207bc0758e8a806f00dc6b980bd118d00de2008ebd1d6e303c3da87cd017a439c6b9804b1c0e00dc16884dd05ea04740798c0f0f6a20bc7e787b1087e01e402d82c9070243dc30783a90f1e1cac126861306463e6217ac04b1c0e03dc07c8e41253639e2168cc0f0f6a1f3406880370bea004c08f42c988ce10fc24f429d9cf235cc05e90d70f4e1ecc0258e07034a392213ec7870c5a4922026c189053a3ae423c804b1c0e02f404480d305921e943d588330fde01340ce81ab1b9e026cb08801f0a4e10bc75f926f1c8207bc6af82bf22e9013623c80bd01120fe475b82d1097e101476096f11d861b9c108827d1d66357c114804c85a302f42c0858f0426076475f42c9809647f4703429d880e35cc069804b1c0e00c473c80bd00d21ea40258e070fc2421a13ec0bd05f20c147598eb50453036482b420589ea058cabc8e4082db14440c3416389ea05b20b0c04b1c0e02f40fb81ed03e639047458e79033e40da097c2f5055d033eb54901b24f5019e243965310ae149c1fa90db0afd01360f88eb48097012c27e804d0a1204c2026c04b0b0202f40ce80671b9e06fc0dc8e8b1cf201ec0e980cf1d6e04bc75e80db04261fb43d496a91ae60fdc0268eb90816390402d838108ce03f4114412f819e3adc0338dcf037e3a2c0dc8e7903a6012c0ce8581017a101c6b9803501a64bda067c0671b9e06fc74581b91cf2074c0ce804b019e0f9c09783fd1ae504be2c080bd01a6084c3f687ef0f5204bc8048ea8825f33dc16782cb251e3acc758924f2241033e0338dcf037e3a2c0dc8e7903a606740258581017a3af406d82130fda1ea420080ce815710dc22680ab0931019e025819d0b0204bc75b81631ae6058474582051d7a032c05e90d700ce1eac75f87ef1269081609783f91d6d05860b1819d036639e410281611c8108160d08d73017a1e9486b41a18fba47c20b1c2c9025f04bc06880cb03123af2097c19d009616040b18e41025e101c1fb8ebd1d72119c138412f833a160405e8d7321ce3af42d08e8b025e40da0b1c04b033a160405e810102ca3ffc75f804d1ae6439c75e85a11d16076485b412f8fda02ce3d490d6809b13f4021404b817a01340b18eb7009602cc0ce812f086e112c6e7803b02e705cc0c4c4071ae505ce86b80cb21c904be026804b08f2022425f812f1b9e02cc0ce80bd080e231c6b9412f8d8e02cc026804b08f2058c75b8cf7215e06fc0dc84571d161ba43ac86eb1cf2074c76086e31d6601ec76180d905ca483c3cc82048167012c02680890166112c7c840b3816604bc6b98077026104be026812f1b9e02f402584790112191425f8437245d04be6e78065009a012c23c80b3011204bc0818e79055e04c40b9831d097d05ce05e90d70f4e1ecc06581631d6e00ec21b8085034205cc745412f81664ce45fe404b82c63adc02680b31d76062408080431ae610140b28ec1053a04bc022804b04fa373a14ec1631d6e02cc0c480431ae600d475d80bd033a0a746e790d7019610f4872429d831204040b280b32a29062602684051c82062475d427d9d52173c95f418982c63adc02680bd080e0fbc6b98eb908da47dc02683ef1d7211b42038d7300ae01fc0b18eb7016613d475f847d031206740e28e8b02e6567c7a8850c838b11f402b80bd0112034c0ea90050f4a1f7444282dd018e07cc8f88e788313013423e83ef1d7211b40b18eb7080e35cc01a8ec1070601fc04481750f4a20cc41494670bca3bcc8988eb503123a2c7218eb3222a1b9c324882d097d06260b9857882eb35cc05e806c82c70fe402640cd8916031a033c0db017a00bc86b87a70f561ecc3f7808523f2033421b829c80c7036c05e91428087040402181630265013675e80bd009a05cc0ba81651d1635cc72080631d720fa475b96a90f4a20a40c48ebf020a019c73c4189817a5aa43d788590f561fbc06d858308d240dc5e1819d03890416243880103e63aec0c4857680cf02f4b5487a50f9e4082031c04d02e63a2c0b28e4103aa05d46b980551d7a036c05e8467116613d475f806307fe019c73c807b01be1f0413e8eb3020a373c0d088c684fb022417982e31d8623f475a4105809a05d403183ff232d037e6b980bd2119019e7608d7300aa02f440081f31d764234233808910a63a5c16e80c709163b0c119902305ca10ec7588eb3058e373a031c04d02ca39040b98e8b1d7a05d46b988b309ea3afc05e80891d6e5aa43d287cf01be373c8108e7903721f24400907f1f21013675e80b3017a013474580631ae60fdc2058eb90262595c0ce8105020239040338ebf0a1a3d4436b85748453036c05e903704e21fc46e78859002e1262033c0db0b06)))) (q (q (ReplayFast.packedGroup 6 0x5c75d804d08de02f403487a507de3ae4787926f1c82101404d809f1d823acc0a08ef2813f005c75d81ef2c4e03aa04dc08905c60b9475a8ff71d85019e0ce80ab207d01360268ebe80c7236c721880c806f012c70381ab006d013603380630096381c0338eb7007a005c75d804d1d720e1423680bd0b02163c28385091d7a036c21c80cf093235cc429840b1f9e20bc760860f075217942e6824309620702033c0171d76013475c838508da016c0258e07017a02241fc840107fe3af46b98ec101b600c403480df0f4a1f8441983d91de623f475a81d72e763ac46bd81f303fd018e00b8ebb009a3ae4236805b00fe012c70380bd01123adc031847d080e10146b98ec101a63c3c8028ef30f4a084444282dd018e07cc0fb8e791c82067c0e240639d6e005c75d804d1d720e1423680bd1d7a036c21c8063081635ccb548f0f0f4a1ebc3d485e5106620a442c9327082e418c28786c70cfe15d4761876f0ed6122c808822680c73adc00b8ebb1d7a10e406d8eb91d82018c73c81f300ce418c42988511f9e210430793271de6143ca87406781121b3c3648eb31c623b0a031c0171d763af421c80db0096381c236805b017a022407c819f006e373c031826d04663acc76188fd1d6a3e9420a4063833e074c07c803d10a621543e687ef023a0d5c7c9404d802e3aec0258e07017a0fa475b83ef1d7a0fdc6b980cf2d5216043d287dd105204140ff40178096381c00b8e8b00c6373c0d5803707de018c6e780171d16012c70381ab006e047c75b803d017a013421b817280c7026c2258ebd002e3a2c0338ebf0b0611a404f8eb901b610dc24c83f700c635ca033c09f1d72005c745809b08963af406d804b1c0e019c1fb83f52ca639e46b9901f0a1e2f04126858121b615d2033c1f300cd027e00b8e8b0136112c75e80db0096381c02d846702c239e403d81d3013e02c43f19086813f03cc04f808905ba031c0fc8eb5056e0ba20b0c0f3013611442278cf70eb2164440040f38136112c75e811f1d6e119c00b8e8b01b610dc0258e07017a3afc07981d90b06084c24c819f10a6018c73c8fcf1ae6081487b409f8136112c75e8467002e3a2c06d84370096381c05e8483083e3afc07981d90b06084c24c819d033e213c73c926f28b6390204dc0171d16047c75b804b1c0e02f4044809f1d7a036c0b080c308c6120424184851d723afc0798ec303b2160c109819d033e445c04d8e791ae6006cb548f0f00c6066c3d288df0a1e21d4341856482c305d400b8e8b0096381c0b08eb90b3a49fc28783f71cf2407c6b9416182ea005c0258cf702c235cc88b829d0b22162c0e4823d0a4e542a14ec1611ae6445c0ce809f1d7a119c02d8175002e3a2c06d804b1c0e200473c81c900f603e40e985390aee10c40fc8eb51f4a3ac432e82c71d863acc17886cd061d058604f8ebd023e3adc0ba80171d16012c70380bd2d521e943ee81610b0220040ffd0871cf1058605e809f1d7a047c75b96a90f561fbc233805b02ea005c74580db0096381c0448161018e0b740ff8e790a4e4ad42bf8431072e438a0ffc07b03a6067c79e4175802e3a2c04f8ebd01b6012c70380bd1d7e07642c1931101e7047c75b80bd0fda1ea4b548d7301e61fa405e811f1d6e1fb43d496a91ae63f3c75f80171d16012c87b820502c649bc097c33d1c81027e00b8e8b07de013200bc04b1c0e047c75b803d011233dc0ba8dcf002e11e422585a107de12fc75c8407080a3b0404f80c103fe3b0c09796f083ff112c23c86e30db21a8cb1094b3085d04be6b980bd2d65027e00b847907de3ae408f8eb70096381c05e808911b2265c8378ebf249e39e472084f501f20b249834017823e3adc05e80891d7a005c6b9805501ae5aa43d287dd0082027c75c8481071e04bc06388d91af207440f58ebf1cf23ad4234905905e20ba4761865d21a504be04480bd1d7a005c04f8eb90902594c1fa812f1c82047c75b8d732d521ea40608ebd1ae6035c02a808903fe3ad40f082af07d62514b9d8eb0825f04bc837409f817a047c75b80171ae65aa43d480d700aa05d46e78089013e39040a281e91cf201ec14e81df03ba3afc75a848311b20dc4910429d88ce02243e082dd018e1214761902305ca11c204fc467008202f408f8eb7002e35ccb5487a50f9e1ea406b805501124c1c75f85931002236473c82dd00f6076c3e040418096381c07a80f707d9005e08f8eb701120fdc2058eb91d820e04233801705be0bd41ec8ef3090a17f40208eb50f9e027c75986cf05c6587204fc0bd0112195c4c78e41260e3afa020c3810096381c01e882b109e4c941d48ea90c260a5483180dd1d65005e04481751b9e01041fb8eb908ce047c75b838100b6102c760804b1c0e10dc04d892d033a39e403d80f9002e027c0ef81db1d7e11d472041758096381c0ba8e79034a00dc203829c82eb047c75b804b1c0e02f40a28e4101ee17ec75f817507de3ae492782d082eb051472085fb1d7e078c0258e0701ee015c03c811f1d6e00f405e80891d7a034419184691d7212046bc83f705ba22ec0ba432388ce0b4698384f505931f6441e90c4823f012c70380bd023e373c1f48eb907f23af401b80d1035606947458e79080235cc7a087a5028a390493785fb1d7d05160838602823f0e240258e07017a022422680490136) (q (ReplayFast.packedGroup 6 0xafc4f387952d3a279433e861901d508ce4f3861514524bba113c08b026a3c7c46e89db1fce19f42a588c911f6456c4ee8f1b13c21c346d193bf13c9084e8ca8f7122fa04a2108d23b025107fe78889d4838342cc2ee41979aca40e437c416582ca17da00dc6730a6e070400d819703fe0c7410882db05aa024415c8d7b13ea1be2108c01b0ce614dc0ff81970382084415c82cb2079084618e867305ae0d3c04888fd0df2129454141ff84221d3400d853703fe065c109809122ea031a109c31d0382129424594008423006c29b874d03fe025c1088199032e19cc15d82b9005627d45804211a2720716b4a8d748037070429b8527083e006c18e95cb06a20d544948091096a0712102c2db2c8a025c15d802a80370704211841f004a006c6a595cb123e4e1c3c1878b0d7107060e08537292a14ac38784d503fe025c8c741ff8a6e065c339917922d239bc4fa41c58ce60b5c16d954f057635420e0c08b0d79069e0c994eb1f99068615d819b857225a20c4c6810a8a19ec3ce417b8aa254da0bac6af11f505ce928929e82d745ac6da416795260952097c12f028e36d20b1c5bb0d2e096c13190bd085600aa0a3c12f22d650aa097c14715ca2c6457a87251e32232c444885d1142521c5698135285604bc0b0ce6b025104be0b08b0f285604bc58c8af5028e2b9478c88cb10ba521c0478ad282c350ac0978b1915ea051c5728f1911962174a438ad3026a16042638160825f2b0458c8af5028e2b9478c88cb10ba521c5698b03034e04ba0b0c14715ca2c643a088cb114222242658ad3025216b491f926904960e6c552942a828f50ac57a8ac109fa2c3c78c88d3110614143d089e4828b04a409a920a825f0d64534412d8cfa36e208fc725026a3d5c224848f081e3d6208ec0f313c9043634092fa808b011408181b90259041674689d281e70c743c1938681d7279c94b8f20819f033c4e987810a06037c4ef85070e321ab435286b713ca03ac078cf291d1903ae09489dd13b2275c4ea8493290e138c42e89db1d1a21fca79958881bf16e48e040cfa6a2277c5c8854713ae1e0438c850713b227747468f29162e27544f294871eda4d8205ec6ab2c0619cc1b98fea816f04d47f388c91e36232c4508889025202f405b923f13be1834a2889e0817b16b42d989df0c1a278205bc1351fce232478d88cb114204a405b867d016502de12581351fce234444a88cb114204a44e980b706ba0d7c1a782b31c4a278434590bf2a624bd498e8250816f04d47f388c91e361c8409491af1e3e2794345831d13c218b413c86f705560fcc30440b3a39e051a055d1a3052a19c48c9951b07261f42052c54503fa437c04c867b2b36484c7c18ea720da072c23c82d9031a2512050c55b16d502262628ecc80d31c8c44885f280cf5b3c58d404d8a7a4c6a025cadd1695010670f891f234500de05b82f92d8d005e0258e07009a35cc0188041006e3a2c00b8ebb00fe02f404483ef07ea0fa475e8ec11d6e035cb5480cf08720e0c96087a50f5e173c41488591d524c9c13682330a1e3acc76182c51e9a12242fe8ebf1d6a15341d1404d87ee010602080371d16013402580890c0605ac084810c808300dc745804d03d2005c75d804b1c0e02f40ce80671ae600c40b58041028a39e403485930b423afc75e81df0a22035cb0c4069806e3a2c044822e80cf00dc745804d002e33dc0b39579236e39e47ce85072dba00dc74580171d7602f42c9840b1d7e3b0428881351461013675c80371d1602247208067009a13d475f81ed02f63f02026c04d1c82005c75d8eb900d2585204dc48b0eea56ea034c04b1c0e03dc00b8ebb070a11b405e8089106a20e44208f45082e4c1c47f96ad1d7e39e475a88fd069a495a033ce411d72005c75d804b1c0e02f46b9803100ce026cb0a4067814a35cc0268e411d7213d475f80371d16164c0f6804b1c0e00c400b8ebb1d720e1423680bd00ce3af406b80690f4a1ebc419882910b2519c88884170142126a033ceb9006e3a2c00b8ebb017a3cdc033850f08a644446e780b3108502960258e071ae600c40268e4101ee005c75d8eb908da00dc74580bd1d6e0b4475f8593014a3af479b850f2222433442140a5806e3a2c0f680171d7611b405e96a901ae1e943d78f0f10522164887932721e2028633f850f2a1e3b0a033c0371d16164c0f68eb9002e3aec044847d1e6e572425f84050a1e3b04888884313263f3c7799466809b012c7038e4101ee005c75d8eb908da00dc74580bd011233dc21b804d1d7a019c75b843d1b9e101c1688ebf03da11f42cb8903097e3cd4ae492871221027e01e90c5013720e441e8f450f5e252cae140679c8201341fc8ebc809b10dc00b8ebb006e3a2c21d84391b9e3adc024892f125a067473c804d01ae03c2026c04b1c0e02f42008d73006201a40d087a4806f013404d8ebd0b06005c75d80bd00ce3ae401b8eb7019e0fdc6b9406780ce00dc75b4067802e3aec1c2804d01363af42c180db08de02f421c80cf093235cc429809f1f9e029201bc09b006e373c0268ebd0b06036c0ec80bd0112100406f87ed10a6019c109409b809a076400b8ebb0096381c05e83f91d6e00f404d840707de35cc75c80d300d21ea474b409b8136062204fc04d0a8e012c10284f502c604ba04dc0a10096381c1fc8eb7007a) (ReplayFast.packedGroup 6 0x141405b8fe92132274205bc4fd0a0a1d6c05b868714364a5c97740b78cd21d0405b80970a0a0914078c8d311061e8c9ed87b706ba0ddc97489f0816f232478d822504961c844ad82bf06ba417c79340978a0a025a008c5050022025e27e89f28023140c2828097016e00442af80f1119622240598e2b26da0d5c4fb40118a0602dc04b85050496059c00880f18e823c6410b4011812e092c0b38505016638a41258505012e004430c80b311a21e7c1ab931f17020c1c7da89ea8023004428280cfa83202ca05bc097016e1c9409a873b11a21e7c2e080110d8e13f42818505019e456c33e878d0da23f1495b40cf8522025a05bc097002214141488a26812f141404b80b7144200441138a26816f141404b8a23026a4f7433f946911a2103c3cf85611b4e123c5008541077641fa04bc5050e4a025c05b80cf01e227e428281350e7623443cf80b30da20d6c24789eb0a0a15041dd867b25aa3e244e440f18a0a03ae1ab80b2819f141404b80b306ae27e433f89f6816f04d4392873b01660d5c4fc88d10f3e369c33f835b11f237fa04bc1350e4a1cec468879f012e3ed405b81350e76234c44193610a8e23443cf8da70cfa1ccc9ef40b7892604d40088505126227fa04bc725002213f428185051e12025c11385410d8e1c7476740978a0a04d439d88cb111228145048a0d247e092c112955300a20dac13a8986802314143ad8721016e04d439d88c91e36004404b80cf17da540450493b31491033e1e085051402288c2a0867727663e24510409780220f0439081350e76232478d875b016e14146b58625012e16ec9c695010cfa281c791811f1459025e3ad84fd0a0a2804510868714364f02008c721026a1cec46988830eb602dc27e85050022025c50088f1019e288c3438a1b25de161c1bb89ee819f1c8439d88c91e36155446588a1111248fc0868fcd28c6542424b82370aae488a04bc721026a1cec4648f1b0eb602dc36384fd0a06141438e8bed2a02025c29a80cf1d9e2822067c75b0a0a1a1c50385c10e6e38da04bc721026a1cec4648f1b271a1a2433e950117da1544465886d0eb602dc28280cf046628bc04b8a2c819f4e3434482331405025e2e0871d0a8219b439b908b04f638d40678405012e2b82067c7370c0a0f4438b84c110d1004639081350e76232478d88cb10da1d6c05b8505140a287c9c68bed2a0219f45208a3f00221a1c2078924816f1c8427e8505092602dc06786191c8a287a067c4930e421cec9e588cb11a2234c2a38a1b0aa221243cf88831b1e23d44788fb52dd2103c4988443035e1b5205bc493240614141e08135279604342a88a2301e22882059c0b3086e07fc28189d3014a02cc08e80f3016e277c07580cf252902de052878101664eb408240b3814a09444ef80b313ce274c05b89e501d64a5428180ce816f029412889df0166279c13680b70f0237ec121824c84db09444ef80a50166279c30880eb0c862792128c25113ca18e41368db513cd09b6052825113ca31dc4f08d4913ba19c43c189d51bf62abc094824d0cfa16cc4ec88eb2596276a128c2511b6a037c4f3425193aa36d44f3825113c2141c4ee80a513a61e044ec8e8d2d22475c78a85a90252276c33f88ea84a336d431e89e6814b02944f380b313be02ae7888db4814b140c05589df016602944f340ab8156279c6da843703fe02ae05589e8814b27a41288507014907fe4f380b303fe277a055c5070155094612889e91a9202aa128c9e90a06279c05989df1a9218dcafb83c12cba35ac4f0813504d9093612680ab13d1093609489dd01e6275412689df18ee2abc4f0867d0b6609444ed88eb13b109463c386710e324aac082424d825203cc4ea87870e32275c27189db13a6430c74640ab93ae27743ad89d92cba130c12682510f0e190405589df053a137c42e867523150a7632087870d8e130c39483a113aa19cc533918b0cfa217489490312ad646f447188e710ce220cb03858708ce036c24d904110a502ae4ec8671231621747a7839b249635746b589e1015604a4247868b206109464ec89e70166277c31b825113c257fc1cd81351ad609b68f98f1c84a3279c05989df13b21e449a4424d84a2277c4f2824d086e07fa128c0b3014a279a126c9d713b21d6cb2e89dd13aa4604249887f236a40c442e89e10d02521c7a7812913be0e6c078c6251ad5029607889d513b227744e98359137a02941ae873106960c82052c0a5237103c64f289dd092617343ad89d70742427c4f080f106ba4a42078c9d913ba3f84470885d290e03c44eb424393a6430474640f18166140c4f340eb8166279c07580b70166279c38c89d30f1203c2075c0b313ce140c08289dd0166279c3c0871913ae1a5473140b38e7202cc075919513d103ae39c80ea84673d5c7f885490992124424b8e6709c102de05b89e113a613fc06740b78b561e144ea850713ce02cc39186151e4e19bc938824b0742089487f89d6816702cc4f080b713d2089e39b82791c4102de05b89e6816704a42d689e724c6232c46488a11e36089c4f4868b0165089e93188d10f3e232c45081290b5a04d43918f2704960514113805f18a6497418382b321022752113c9e5023a275411283a11552275a075c9e7252e089c4ea80eb13c218549388fdd25de0e84125854713ae08949ad823281d7))) (q (ReplayFast.packedGroup 6 0x26416f825912a50b7e8c3807f08de25b43808972838b01ec03f89a91372268c8bd887110e62274473835106aa461c1ae82cb17ca44b416f892a837b14e40ba8093013206f47c382092c7a30f481241bd838a14c20bac19302ea024c0c781bd064a1a5a0dec1bd0f0e1e0403d8475134e26a44d5899d0d0247fc4c44475813211d4248846f0933258c1ab8932892301ec03f8079137226944cd914b22ae3fc20bac09902ea1242219cda508660e548124497892e25aa237c07f00f2452c237884710d64d7a0bac1bd0f021e1c0468093031a063c0ba87fb2152256a24bc3571275124638c81930e62475223ac07f12ea25dc4b98701032625b20dec1bd0e3222fc3ac4471917e5692237c07f00f201f48bf914a88c31c5426784d12195115e226914888a30d5c564444d8306461a225cf87166e152caac444986ae2b5a221c4cf0dad108e36895430b09105e1ac8900882b3ff416d402bad2a00aa201ce991d3e173c74443fd972e2e7c35a924687e7198c54886668407080c4e743ed99261d62066c1ed01990ebe54b8551075d0fae1cd952287a71544a1f8683236a2384249888913760f4a1edc9231ad90f066c98db0875f152455143ab826a0eaa1d6cb8900cd0eae0338b8907530f2c309919c85a70b4c5258a3f074f18641e543a3a9363ce21cbc993018e1de417b86f8840f081c4f643938f0e19d4321948c84b30d5c05e405d8b7601749008fb704b10e168d286bd0a72542a1bfc129026a48fa1b9cc2b18510dc619680b286cb04d439e435fa32a2c8a19ec70511950c8e2a8953a862f1c9439d88d31106232478d93db271a54042a890b90d221a3caab858484f71a7413d410d821a2b8a187c15312b908a60eb822885d30d242e242378c6e08da16fc5b90c450b460ed966a811f023c2634029804a00a213ac25704e90ade0978b2c84e315bc3b94237a7462a3a05dc03301765cb210bd079052e36a2109c25f046d083e2d9923c817b0b7c09482b7161e083c5898681042e2c241748acd15723a1c05e8b0b04e214e41098a7f0c322c42138c2df02520ba45668afb0822083c58982b7161e2bb47df91c92475083e10780bd04e1083e05e8b0b05be04a415b8b0f05d22ae45888135041e0b4217aca8312b5022642e886d01110ba617482b7161e02f4585860d1612186458893b524222c4c2a2872f04f20d2c53f8afb1c5a2bb2174c2e915723a1c0d0cf7124be55940c781a085d32c4c55c82b7161e0b7c0948e8722d6062458442df856e2ae41278e8685bb18c4b1842d18c1a2c2215bc0bd16161e540948675017a2c2c55c8b17042e2c2457682b70a06012c743963b05a22bec7df8acd24763d9ca4342d194ce12b4353864b25aa0ebc59442b7817a2c2c58b8b1315da1ca40948217161216b455c8b11026a3f9c94281451196092c1cd888911420adc5668aa527e10ade21b8d97044a374c0254217817a183458540bd817a04d458886110bca2ae4a62834b255e3d448eb91c1162604a42d491731e222f447438acd15da2c7c89a8afa817b0adc58786750bca085c05e8b110b3e232c4508b1315720b4409492971e3e19f415f91ed22b6461c58487150e1a1c447ee824b05b23a1c0c7809306c90b462d9868b0c9e473479042b78bca085c05e8b110b3e232478d88cb11422c4c9df929722b9085e05e8b130bca2ae4a628b0f056e4efc94b812928a2228445b8375042d0ade05e8b13298a2c3c341872711c2238c472888911261e7c15b8b0926da3f8c369824b04ca0b26183864706960aa215bc8e50f3e238445080bd1626531458786830bca19e48eb81290b66193c7648216817b02f415b94c5161d02f658887230592012c39e88cb111202f4566907b1b6a2c2205ecb110e461cf44658889056e2c3c33a93b522d6151404c8b09063a0b6c2d5824b01790b2615b8b0f15722aa474340bd8d561cd42ea923f073604a434f8d9d225e02f41b98421123d0ade9538b11056e2c241648f1115990b2621b8db4856f4a9c588927124c63f7446588d1049622843cf82b7159a4974162d19502510ade33d8b8109ee04a214ec7810e5a1f1a13dc72f0f0e43ac3348629294d089e7a88fd6841f2b3410782131d0d083e340867f16262c2c6be8681162619fc5858acd16222bb4107804b0a0a089a109c2130a062c4413d872515d909ee2d686490e7a43640a2421380965b441d088870a26226c57d8213034e2c4a138cd7d161509b633a861115e6391a128c3171cdd09360b19158848b35541998d8484872a0c1d542378c6a1e1c18e91a884671a0c30b940a842f54bc36942118692349a0ffc405055d06be2b48785291d0346068827082cf04d40338167079604641694167826a2f8a078cb0501e22bda082c50318660414281816724be060c8f19166820b041400884fd0a0614140b3820d04062e6c5b290ab1686124ca2b91950d69059e28184fd282d047e35987fa820b2aa405b40f184222b5205bc5032841004628285030022025eb5e80b28023025c008850517ad025e09a88130a0a02dc50f80970e82271c0788a470f460d7497487b7145503c628280b71552271a05bc505016e03c483b8105023b397c086c01b1ce5041607880f3895a3fe2078c0b7012e1d0428280f301662aa41ab89ef01e227fa079c74111962224112824b247e272c1ac89f8816f) (q (ReplayFast.packedGroup 6 0x4520b1c1631dc21b3c77e41638d921b2c76d4147841a012a053c47d1c2901fe15f8d61230d01f625e867501220e8a03cc35d0641008693c9236801f02248d3887f22d9000e001800f11960d94391892b014e0a44001800f11960d943928f791335003e0db825900f2232478d80a7001e000c01080bd082e3e1c48e84571241008605382bf0cde000c39c83630042247415b893b0e4a4a5c0e3407b849a51ca03cc14702c621b4053800300f601fc03c807d227e07140de81bb06b60afc48481350132496c6ee82a11ba9071603f807b10da44fc053896d122a0d6c7c38906837b022c0534163837a01fc03d886d028e44fc21b8163014e000c12a82251f0e267a0b1c437001e0d5c43680a7124e058c0dd41bd909208640a3c00f06ae2462053c0a7000604d40a3944f22a5051e89e800e814f029c4d6814722d650ea0a3c003014e36d44d640a7800604d4a2781bd039e24ac0a380a722ca3d1c4d84147801e073c4958147093207140018737026a01fc03c807d0e365284310823923aa3b5c1658dee847319c42dc862103824d24a50871b00061cdc09a807f00fa41946bb8ae304823b5a0a3c003037a073c495873700f601fc11c89af137216e47bc88cb10da051c4d191991329051e001916b1c6e26544868981278a051a11cc003037a073c495807f00fa08e437f8365119621b412d94410cfa194212dc07b00fe26c400d899f2332263211cc07f00fa194a0e7c07f00fa098a0dec36b04b61c6c11c892b036e232c45088490006003c03e81cf18a64d640de9089134e0d648aa890b22d625ca0e7c1cf00fe01f44d982638b66194a0e7cd491d8e580cae5867d11d250ec03f807d039d096e11c892b036e232c450800300fe01f44d68c530b660dac4d788810ca908e60db88cb001e07141b5925f001e538c260886d00f601fc11c85470a4a146c2374239a9c6228443693e90cfa096c0c9915f245208e212dd16526fd09661ab800e8473003c1ab81ba843301fc03c919a839f16cc32a41bb80f601fc0dd41bd90da212403f8079039e26840d785370379073e03d807f0a3213244c841c78ec24efc33e969d125506f64d3914b12e5017615f835f00b906ee48c913f124105c61a283010685003e0078170814f000c03f807d273a3de2007c0a712c6000c03f807d036e232c46488a11e3606ec4b5918512be256c1ae8f1f277e003a0ddc1b71196228443680a712c6000c03d807f232a3dc440f895f22c60aec4a79153125644fc4ab89472452538a053cd490376029c7f489048377257c0db88cb10da22848a989570ce2000c053890500f601fc65e916b128e095489f825b04c6253c6ba90ba836f000c0bac1350e81000e0ba800327fd05d61ad800327f905c648280a786b6244a007ca7b1255000e001800f126d027613387830bda3ca2007c00306ae259a001c4710005003608c804a80070034001800f014e02742a2807b00f201f4061818d1b8637440e682bf043210d42818766814f000c006800f013a151433d807b00f201f40538dc31ba2073415f8e1d047201ec03c90251b8a51ec0b895a0814f003c38c8f29000601e403e80a7069a1d246ea40a7a2be003c05382b9062a496a053c18f12d2003a04ec07f00f201f46eb8dc7057206347d1400f8a16003438c80a7001e1cb4a5c842c801f029c04e800d00061c6403c807d02ea06dc0dd8ddb001e1cc4216400f800601e4007807d08f256846ec81cf1b92160c2a1804b11ee046405e41bb869a0afc0e395a1086106de00680a712b610ca0bac07b00f201f4a859323057e370a053c00300f20274006807f00fa375c6e3834d031a37a49c480a72b42073c6e5849702ea147c6f6417580fe01e43ae8df108fe37ac2c1837712a5029e001807900fe371c03e8dd7069a37a40c682bf001a15ec0538ded234a247c24b81b71bbe372c1bc894f0a96254a053c07900fe01f46eb937d0af637c46f6875d04b1027605380031b8e06ec03f80790e3222fc04e8758814f003400180a708660afc32c91dd1891029e2189079057e31240c68d68801b000c03d807900fa14e40c98e611f0e371c0e58dc305760ae40068b1f02ea568428181931b8e01ec03e80791b860ae40068e610326371c29c81cb00f601f403c8dc305760ae458f8175117e1d9ca7b80a682eb261409384271e85003629c8193039619ec908841f130a0034acf80a78a72064c0e58e612b2647d416d892306a102763a48de0801b14e40e58d5303da3082001c1bd0f0205d404c8719013a003400180a700f601fc03e9187088a52ec73f82cd05960b1c16f96211cee3a042e68e7504a61fdc408837b06150b7e38c8175037a1e04222838505bd111604680930a7215cc9558209059a15c456c8352870b461c3c080990e3201ec03f807d297639fc16690ff2c4201ec03f807d297639fc73a82c71d020dec4a0894f128e138c4af41bd82ea026403d807f037a1e1c33a90c12c76125c1c2844512e225bc4b6917b10e222748a9918712e5111622282de870b1e1c33a809900f601fc03e86352b1a0e1473f82cb058e3f7c952444580f601fc03c8445133a012c89f83a123411116222894f08df0d5c490444580f601fc03c917b10e2212c44e844522a60e848c3897e85bf255c0e2c357124d06f604c81bd038a09664d5849112ed07160ba81bd038a) (ReplayFast.packedGroup 6 0x60c0d08271177e5384211849307271bbc59d427182ea232c450807304e20d7c1ab81290b5a0e4a138c27102ea232c4368135017a132c56594ab241909c60ba88cb10ba04d43ad83570e06017c59f9239065a3c9210ed52d025d056e039896480fb0c7433a958b1a9901ce284821d00fa1aac0ad87352dde14fc1758979122e031c1388b932e0202346fc8073026501f68ca807d0f0a1cd41b5925f28f21de4216967080fb19d435587352dde15640ad8785035e247c063807d097a089437e828506d6139a24dc0ab1c1912661ab82b6892f4fac57e449191da3d3a23dc63f2d2111d6082850c88e31dec2458778875f41948214261ab4241ba11bcd891cca05547524201875e2a5c53a8a9c80a718e402080530cf2572c3069189157e0c7412f82b905b608048b08dbe840311f41758b2a80a718e40299690824752541304053846e014c2de86392bea2b3c4c3405388e2014c06180c50c7219e470f948c80a711c435e87510f0e11d4372847f0e2a02e431c8d490cf2014c100825f0bc60b5416d834d207e048c5e6850c88eb1af4238863908ea11ec9cf447589521232238c5b9008218e47d58369123e1bdc1b38e1e88df304c768441d8036043435e841d2b9615da1e8c8c91e36232c450911a878b16ec85e8d66878339445af4393958e04a491b8ada86bf0a745a7860d067f0e4c5a9833f16660b245aa817511a21e7c46588a1026a0a745a78b4d272e0f040258da70cfa0d7c47d8b5716a23dc440f82b3189a45021e0cb4d067e2ccc1648b5502ea23443cf88cb114204d41c9829d169e2d4c5a38725078a2d44a95963704962d5c319827907810f161e2919516ad0f161e28f8716910f161648b5502ea232478d941306bf0a745a7839316a619f4340846e867f0cfc5a6829d1d950cfe1648b5502ea232c4448135272e026419f839b0bb249a41258da916a10cfe1c98b5305922d540ba88d10f3e232c4448135053a2d3c96a8db3091e092c368923f08e10b2614e8b4f1fa21e246be8b570ea209e41a5873714fe2d1c7168b48853b0e4c5a9829d0d060f445ab429d867e2d54398829d16ae0e4c1648b4d16a619e423a921511c222841af8b51296e0acc1aa93a704be2f4478883c5031e310a1afc5bb06bd11d61ae833f16aa1cc41a5850b06410b1606e846905890cfe14e8b5707262d4c78f835d12b60d3c8748b50853b0a745aa82c901562d32164c39316a616ac309833f16aa05d47ee88d10f3e0b2403494530da20374b9682e11e910b261648b5707262d4c1e8c67f232a2d4219fc2c916ae0a761c985e505390b261c98b530c2616ac3418727062a2d5439882c906ba0cfc3af83d111c50b261c98b53062a2d5434186130b56298490a909504962394132879f05921b4a19fc39316a60c545aa87310e4e1a0c30985ab06ba0cfc36888b907a3224c2f9826506960d0219fc35d07262d4c18a8b550e4e1a0c30985ab1286123c23a86d3116e22e4444889324864db42f885f3073600fc11a83d1070209941768ab305be191cb6c834b0a1603d41ad8507081a1d4419f8a712cae36ba23ac46903ca250c17180dd223a0b1218ac6830c2616ac0ba8069278208cc7ee8f1f11a25cb444a879f0ffa17c4a04846701ba0c52238c67d08df23ec5a843939a9211bc5a683930496531418e86451c121432237c0ab04262d521c9c393298a2d521c9c3931fba2d3a1c9cd49162e0e4c3ca8b5087272d5c559860d169a16b41c98b5508de1c8409a83270e7a4e5c46588c3098242ec6ac439396ae012c1c9854f091e19f48188b4688df4a145aa40b183ae0b8c11487ef0161115e5c593d7170910b613c94331c450d7e38d82bf0cb21a5c1af852908590c5e57c835716cd0b7e16f930e8007000c18b40638006018a11dc00304751116001869a8867000c43c443180061e62179c00305e505a60018168884f000c300441780065d3a1eac00307a90f860018e5c8747000c80a438580061bb21b2c003164d0d8e001921c862b000c90c42df80061e4a058c00301610b1e0018884858b000c3e2429180063e2a133c0031f19098e2dc871b0e6e189431382792b6a4a841f0870684b7353c0c08096833f067c69d40a181422e2a12cd635079509565c585df16ad08663ad805e816b2bfc1ab8b6c80bf073c02f8218808319c431b8d9b15a21e0c1008041016a29b2126c02f1795086610c82399ee20ae41b587830cea580c76386a92b96247c734421996e22c0a02fc1cf047208646da805f22d6509210cc1cf043208e210ec7850e6a0dac8ca948f0fae4a242b6821c8433017c9f5805f232a18647b8925f05760864a12818f06ae2cdc5b784cb22c62d245b680511c1508667b882b90576497c10c94248473073c9538c32843355940c7896880bf4a9c582813500be0c1c09a823901562bf410c8aff24c649c446588d111421e7c1628c5324ba0acc8408aca843304d411c80ab15fa2adc31982e904f2554c2ae80b31b2604a46d880bd041a1d0446588d31112220c93496e907362b2c8238218847302ac57e824b1fba2bfc319855d1e4a04a202fd2a7160a017c3928aea80bf4a9c5828fd90cfa4654094873500be2bfc31982790c0e51042d48afd1e4e092c1748e2084330d6452f41cfa7de2c1a0e3d517026107160f48a64837b041c0f786e0837701c492a41b7826a))))) (q (q (q (ReplayFast.packedGroup 6 0x2c01182a105463192011c00b05161c74098800b0c221d543a687190ea6008c04b803705420fb201bc71d00e60c1c386870b02260c745fb940b0cfa422c926402380ca1c74098800b0e3200dc011850c806f0a846a7402380161d543a680230b4e07dc15080be80471014005c7190e3a05040578037050e0a4c14f8211038e002c09881b7191a323c6458c570066034c0aa806b09be1e941998fa9265e3252005c141015e00dc14f8211038e0a1c3aa874d0e321c743a9819d00163174071957918b2008c08181b90a1a018462a88450b020484634840d18de169c068927f08ca31b2071c037053e0a1c0058c61015e050410881c70eaa1c34385874d0e321c74b3c81cb0ece0c64071850d0242169c074860711fa0d1a074c71921da03a4635412198c21c34385871907de086c635400b833a05040578037053e08440e38293050e1c3438587190016333466781850632328c0908cbf03b6035c66b83ef19aa086e30580e98bd603a20edc0fd03b6086c8504121806606740dc8c7b1f3e032c09041858eaa322c0e481532af2328a005c141015e00dc108875502aa055c00581c92af23222005c141015e00dc108815501a6067414f81c705261c6438e87530ece0c64652850d21421e943d387dd0f66061408181b900c231e44228cb10b9e303c95f8cb7196a163ca49800b209106160ce87550e3a545c65080f503a6061218cc7550e3a55e47d941c78eaa1d3438e875319b631cc270815719763274abc81c684230a7c05982f9075e336c639835b0356160401992f925ce32ec0e99579199500de05787190282349c01b821104c207be6328cd30eaa1d3438e8753097a055c0f783ed038f04040e342119a4e1c343858289002e0fdc68f85eb0c161c64074c135079500de38c81411a4e02bc01b8319017e03a4144801707520f2c1088242875304d4693431982820be638c8260806f02bc38c81411a4e00dc05f8261826a025a01bc0370e1a1c2c144955120b502fe66987550e9a1d4c63284bd02ae02fc1f640af8e1a1c2c07680af03d2090c13085e507c6347c30581a904fe0a2423f848519c631946918db71a41098607680af02821c640f48d27026a090c23180c50796084400b827f0512338c63282551c3e08bc69185812e52035c80d83a884ab1c6c38c83aa84371e943ee8184842317ac2f48d1f091234a20f4c70b03d607a41a140af81da0504386874d0ea60a1c1ef821b015e571c52d8210843703b4385909b25ba09840f58346815f050414383df0e1a1c2c10d80af006e182c1f18916815f0504143870b1c421c6412a83cb02820a1c1ef821b0b020a7c14983190b420eb417c80af18c217ac2f4842318ea247c2d242f999ba17ac2f48ce905f233ca057c0d72e521e943d78fa910b202ba1d6cd010bd617a469b8d4105f30be424486c4815f0ea423180af08d6247c2d292f51a0d0ea638c83cb0e361274363861307590c661d78c73098600cc363891f0632387c2318d3f01ae106212ac141050e0f7c14f81fd060e1c6c38e8073026a05d41d78d0518e6232c46a8889104e06ac2c0821b07523f0c2c98d3f1a8612c423480d7244a0bb4177883b086e0df478f85e504aa311c5c543df81da1c2c87090fb068d0ea638687532b8e05040d5871d00e603b43a68211922e123486441ab8e32487a0b4c14f0eaa1d343a98c7319b6321c69388c702ee06ac64e414982d21e920a0c7550e1a1c2c3a687190ea61c3c0a480c50172030c284814107c612941ef8481090e122459089e30a56084427b41418282084609a821082830524284814107521c343a996c287531d34246870b0ea6373438c84790752350c86e8c12891b030c05c858c88f31c34385870f08522dd20a0c1490e161d343a98141090a120c23c86f303521ddc1d484c28283052438c81411952122c0d483cb0752351c69c85ef095234121d4c71b0e32019c1d48b88828301dc0a48509018603143aa870d0e161c64387852b02821034246839b09d255143058c1309dd13a618e871907961c745ee86bb0eb6017c27684e907524aec44794c287531c641d441418e161d3438c8e1f028206a43bb84f7982631146a24149829235a2277c2871a4913b61a48d2482931c2c1a4814889d31c6c38c8c27180d07e60fc81f10e321c746328cd3195a34946638d2301a640342c187a50f5602f402587cf1a7623fc0ce93c5155512f625e8cac89c3055414f8c72806f1c3438580c5006d137e38c871d197606dc64444dd8d76311469442f785ee53e2263c40507fe0fd468f8d231ca63472261c7190d7631146a344bd98ca055466944b5846a43bc85044b19a4e0ebc14f92f518e63ea401987a52e4912a61438d26894b22f4244906a884731ac2448c74875f33c41498d2680430084918400f8a96003a192c3af208d0176ac6805c86370234049895b1506461c32c818f064909c634088a311c655da039c073232a09c418d85cd02ea232c4508889026a50ecb68815b14dd0c6e039939684e301cc24d425da876458c5ed415ba876383493485ad06d63dc415c839b0566193c8a0867d081e4fa494495cb0ea22a6a08fc2bf0cde056c16c90790636097408f415b811a024c08fd187031e063408f409d9f0e0272039d19502d605d4469888311a21e7c465886d026a01cc39a815b1ee20dac92f881f0566) (ReplayFast.packedGroup 6 0x1eb440a82811a2a1c743a982db15e20d240b38d2d19323ee409881bf19ad035e00380691a4502a61478d2280d301a414780e90016001c01c96c904f21c6c38c871d0ea602a45788349066e035c033813502ce0b4c16d81690d9e03945cd8c8d19ca0de484e81bf199905a6005871d192232ac84e81bf02aa3342072d7290f5a2054367812081af002c00396c900aa34646788d31197600cc17181e106ca351c99e8d3d08ca0e8a054c00b0ea603a416a406981d2002c00380392d9209e4158861104ca09dc67180d721421eb440a87a70f361e94419800b1a1a1c640b4871d00e600cc0058d0d0e1a1d4c3668d290152429471984891a42347c7e4806911ae16dc12940d799c642843d688150f4a20a40058d0d04ee1c343a980e501ae19247b081850d9a34a47198d21221e0ffc68e41858e3205a615b812186ae0c4a072c27701ca002c68686cd1a52338c85087ad102a0484b5d8ce30066002c686870b0e9a1d4c16d82d5267a3484232841703a205a468d847106f2246c6694169867642d465681e31a4904860058d0d05c60dac68d40e980160a046868281050a349c09a86cf01cb1c648ce40d78e32137201cc0390502319201cc03918e604d438c871b0016318c0038c6f0d9e30fc4da80dd0ea60ac409082db27b231b4578833708ca319c62c82e303c20a42068cced0502348a01bc613074d001e003800b0ea6034406b803708fe0c0c16d82d501ca03a415f86c08243317c2e78c6881d31c2c3a68dc10ef500de06b83ef01a200dc308800700161c6c386870b0e9a1c6438e87530c0a1ddc5f582b101d20b6c7048af102ce0cdc64f8131008a14340df81fa81d3002c3a982fb05a9035e2c787190e3a143401b8611000e002c70440d1806e184400380d6806f1014639800707f2038c0058d19224a1e9441980d507de34e401b87190e3a03442c791310a1a351cb0b8d050602240c95880e502d103461f784051a720fe469a83810e321c746a1847307b20f5c27a8cbb03ea034418284a70a1a05bc69340d18676034201bc037080a31ca01cc28f18c900de01b85e500161c34385803907de0fe4202860b1a7206a469a8d1906060e0406a90a10f4a1eb4419881507b211cc6a189030242336a01cc007080a33c201bc007006e10146398cf1006634c42d080e919b500de3a6870b00721dec003800b0ea60b6c7a980370e9a1c2c01c877b0d76001c202800b18e634646788d311a86351c06a803305c6079423b83a2828331a46358c5f200e318206bc00b055500e623e8547000e002c06b80e3080a34d46398d1919e234c406a82e3028203bc2cb84bf086e01ac3d287a70f5220cc41487b30072321c7a98d3d07de34e474b8e4d28ce44440f081dd0e5630c20a0c00b080a3464639800701aa035c0718cdb00d61eb440a8121801634647dc8d3081d3002c8168d1881c7008c634803f18bd035e1f383fb000e002c6398d1919e234c469c80d50066035c48185971c2201ac21b84530f4e321c3d9803881af31cc019800b1a320b8c3aa871b0e9a1c743a98cdb03ae035c2368d3d27b20e242238c871c3209ac64e40d798e6002c68c80d50745001e1fc800681a333f4b5840378e1a1d4c8538660800f00dc00383ef0c221c6c38c80d1075502fe64b85eb191d001e1f78006815f0d5c1af4007806e1d543a68753015e02fc69a8d39006a0e0406b8c9d000e32ec0b782810016346406a8d390e1a1c2c3058d052c2e351c07190a31a15038e23f87190e3a42940e2807319b6055c04b40d78016346406a871d050205dc0988d0523ea067489280f50f4e4c043d98d0b01060b2c64340079a72034400382811a09001e0a9800b1a3203548ef87a524de350c3e780f7000e442c6a390b51a610346386870b29f902fe14d8036815f00dc14d8c72806f00dc1fc8d1c80cb0b847cd9124806f00dc0058d0d18ca34a40328d27224e1e9441996f100db0fbc68f406598ca00dc142801707e2002c68680d51a52585c68f4037801607fc1f7847f0e1a1d4c1428303006e0b2c032866700da1afa032cf530a121684693806505f100de1818285006e002c3a6875305ae38cc99e8d9f1abe03244cc800b1a1a31946418cd3224e00d43d387b30bf101b62f2800b1a1a319468f8d21006a2c3201bc39b0eaa1d4c22f871b0e3209e46938c831a4210f45de4023806a00cc673400b80160a5c145802300ee0a8401b850907fe0fd4202806d029e1d54385874d0ea6412c1a28cd3002e31946718d1d1a3e283c0698235096a0e041f682e70476342407c834d198d01b6385904b00ee053c0fa81f8806f008c0a7800b0542191403b863305160a5c632801719c608d4019806d0f4a3ea401b80af265a346a057c70d1246196497a86bb05de34a201bc023029e002c150807718ca0a5c671803300da1e9c3cd828b002e08d4319864501da1c2c3a687190e3a01cc1ed82f70796030c284903b136e094c90b8fa306ae2d0c1af8b651e262e6a011c02301da002c15182a105160a5c0f48c65002e338c117803307ea10141ff8593098e347c6918d1d1a4a13d406b8381195a0e1407a86028047002c01182a105460a5c6328ce3006600da032c1ef017d00de6328cd3033a1d543a6875300ca0fb418c84bd195a00dc059406599a606743aa810f02ae07240599579195a00de1ab96648047)) (q (ReplayFast.packedGroup 6 0x327200ac2e10536015400a8d4308d2109c1638d3103c60ccc65d401590523ea4170829b0e161d340f690b509163e3c1348d0b002a0bfc852933d1b7a246c69e86491eee321a054c70b0e3a47d408095dc810f00d4005800700025b2401980390e160a9c15786110c66021c69180170d9a0b8469480e30f4a02a469290b5068102a623480a881c7001c01c80010016348c36f8c2d1a3902a602a9059058e331c0f195791959021e00596c9029e402c3d6881500165b24043801705c20c2a043c7a51f52053c12583091a46005c284826f0d9a1c6c38e808700e63f741ab83751e422c72043c71906b25084a0b8357118e124c641809915a900d6005800700025b240198039006a0a9c157824b0c66005c0548719056e0d5c38c82b70e3a2e6c1af89fb171e0464391832e806b00cc00380390002021c01a8719056e1c6c38e80e3017603945cd835f170e27ec09a817502320cf2072c719093102a617080a881c71c6415b800b000e0004b6480330072021c01a82e1029e402c18887ac806b002cb648ccf006a00c40168177191d00d603587ad102a236c67c83490666329c0aa8bd6805b1c6c38e802d006200d40178c8f19f631fc0998131008a374483840b18e3a31fc0348c8e810f1c6415b800b000e0004b6480330072021c155802300d61eb440a812080470ffc0114087810e0a6c01c80b11a0a001c00580012d9205f438e81351466323c098819d037e31fc06bc02f205d02c6005800700025b2401982e1061a20443d487fd1045021e005800700025b240198039002e0b8404380a9829e3c2c80540878eaa1d343a9808707da00c45e540878e3a04c40df824d190500060008087010b5bb462b4001810e315c042800118d200cc01c8c6105c201640038c6f01ba1c743b38131033a02a463880d718ea11ac0588437087210fc6368c552c724ad4a8a81bf0a1e316c07a81011aae3e9a06bc00718de00e4630805900660b840008c69010a021c62b871d026202a4638819d00161d5438c87530a1a16042c98ea7011a317410a88fd18cd02c604280330072318417080072c3a31ba054c19d08d20f5462e81bf18aa10fc01d849e810f1c6404282b7006600e463082e100b2001c63780dd0e3a021c5198073016202a423480d71e3e079414840d798ca000401c871b0e1a1c2c38c867d2116035a054c71d010a1c6415b8087146601cc0588c65000200e438d80a92626035e1d58c7307ea0a6c0a040b194a604645f940a9810a021c5198633026a31ca043c0e30002043c042800718de00e4630805900660b8462e83d518e2021c21b8c69087231b405480dd07ea1424635880108ce316c0e98290815300e4003800b05560abc206816f071e49fc8338a16810f00e4005808706920aba043cc5d0c66021c042800718de00e4630805900660b841ea8c7101ba119c831806310a6319cb8b90b518e902160008c69006600e463082e100b2001c63780dd00161d5438e87530d9e1b346398c750c660214636845b08ca10e4054814f01ae315c0728c5d183a31c485a8c672dfa02c41af811b1561039605480e382fa319206bd6ed0153001c637800118d202146368439070611943a9875508b600cc3678c730c661b3463a803918c20b8402c80dd0016319414d80e318be034462b80a918ba307463890b518ce5bf40eb826681a308d402c871d065a2b1c059811105bd02a600380010ea61d5422d800b1b160b6a043c3f518d50216019800718de1b3c63986330d9a31d499e808500161d4c16a40858066001c63786cf2d6d00060038c6f0066000436780a918e5000604280d118aa001c637871b0e3a095c0008437087641c46a88c6c8003002c3a980d1000e31bc01980dd18aa00e463082e1061a203c3d9881710b20b5cb0e808726e611940008c7518da179499e40d1810a5adc0038c6f27b231b42328085006600e463082e101ba1c6c38e86cf2c3a0c3421b8811009e3f3c1c38c6b0bd6519a054d6b5010b00e400583ff055501a60df81308067001c0058d1518c65b2403487a70f661e9401c8cf5010a02a4068819d1a1a05dc06b8ce1055600cc005871d07fe0fd46888d13181e0e04640836301ea545206bc719012e002c686829b026a3462068c0a90e3a034409840a9800e002c68a8c63007233d4b6480850e321c743a98c910152035c06881b71a32343414d82da81af002c640819d118d02a600580071a2a318c01c8cf52d9202a4068c00b06923432054c00b1922021438c871d012e01cc05481b717ee044c68c82330c662a32054c00b192201a43d587ef0f4a1f743e780a91956034447f9119198a06d466840d18016067438e8719012e01cc059850d0b0240dc6688357036a164c4ff8cc51a2e156c16840a9801634340de819d0016343464887dd198a03e419990cf1a1d021603487a70f661e9402a800b0eaa053c68680851922055c0a98cd1195606f405480e10666343c17684271a2e15e42c996588153002c6628c910eaa1c6438e8c81039a06940db8c0f1a320ffc6884085829e002c38d871d0ece04c40ce80a9190200bc60780851a2210dc70c40a9829e1c74098800b2a2a06fc0808cd102aa32aa034c00b0e361c7436f8d111f3e01ac8058c810062053c64887670262026470c40398016001c01c96c904f21c6c38c8069015234fc06b80d12142) (q (ReplayFast.packedGroup 6 0x73c390805902ea23341ab8b6b04e22dba02cc24f00590156619816b0059010e3818bd8807b2a0c1a783510582063406340398942460a01ac67d0d060962016c02d06b650e2016d42514bd008e4ad82bf21960da40139470802b089412581751196222409a8e0d1fba48fc5ed87952875002e039878306d63b1cb0195cb0d524fec112800b0aee000429a92ec801714041db82811009001e06e820b0b110006003800100161d343a98409004600040168299002900b6003800107ee06a438d87190756349a00ac00107ee1004003802d002a351a016c00700020fdc0d48254802b000469c8d3519e20a348038d04800f000400382990002102c005874d0ea6101c37e802d0e361c64003817f0e1a100438583f718960eac68c828d1a0a0b8469c8d35070200f400a8d3f19e21c7408a82d525aa4cf406884391a7900b6003802d0e3a1c642868007005a00042038753004600e438e80430262002c01a81bf05b500d63a6803524cd00e60008007051a00543aa870d0e161d3438c8753193a101c1fb8401189602fc1e5402d82fe000200ac1350002001c01c82a5002a1c740398d43005a0fdc6988d39066632ec27a83168073001c33e93131e3e04d4016c1e500020a6400582a5051a34646788d05080e0b8c02c8d3f058a3e5c97a4015800e000400a80e703da05e200ac71d00e619f43aa802d0a8e00e408781351e3a005408981c92af200d201cc02d000e000438e817f081600e40989657020200d201cc74d0ea61d5409a8c9c806b001c000870b1e7646c2016c007005a000438c871d02fe1432019c04b138a02f2016c0010eaa1d3420385a6800f000438c871d000e01dc28640238816000200ac0770001001e00091450016343400a8d23000e1604000871b0e321b3c1fb84011a3e34746b180170506338c2e78135187d00562038000800f002c3a990968003001c00a800100161d343a990550c8a535423e80230de9001e1a880150002002c385874d0ea607cc00384830a4e00b49ec8801032e12dc52e83972a163e0c8cf402d8002002c3a9802d05ad001e0008007005b191400a800100161d343a986fd0dea12ec17f80a6800f005400080330e1a1c2c0038fdb0ea6199c016809b069d001e00080070976005423e8277018e572c00a403387de001a011c305139900560118015000e0004363800b0e9a1c6438e8753097610141fc86f50066345c69991270f5a205401a8cb9215a05dc0be8c9b061e336201ac00b1a2e3fdc69788db0f7a3362019c7190e3a42b400587530e9a101437a83f907de1b1c0a7816f02ee05f401a80d5006601bc3d587ad102a00e46598c9719aa236c69583051c3e07c40cf8cc8807301bc3d688150f4a3b8c9378ca71946236c1988cae80671d543a687531a7234d465d8033193900d60058d111a2632ac648803388e613d404f402d801600043a687531f5d008e00a80070002008c692802d19a612ec0058d0d00aa1b1c3a68753080a0fbc37a8d1f08e63fdc0318d1a805b001c3de80239a4a32b4003802309ea01b2011c001000e0054011814f07de0fe468f91fb1a39008e38c871d21590056638801518b2078c00380010e321c74856814f07de0fe46358c6909ea11cc86288391e8a570c0424015800e000438c871d215a05bc63240078002002c82a400180020d240434001810e00d4005800700025b240198039002a008c018806b0f5a205401682ab0c2218cc0328cd719da055c1b8406580165b24018806b0f5a20540328ccf01763332032c6cd0e361c6438e8157012e02cc0398175119622240328a4724ee443479040658e3a1c6404b807300163ee479081131432293483d8959141900b614d802d0d9e336c68282e106f65aea016c71919ae34fc0ab8260804700540438035000e000401980390eaa1c74011829b005a326409891f520da040c1658354805b1d543a6871d0ea61b3c66d8c9d1a0a47d408088b11975008e00a8087006a002c00380012d9200cc01c871d055618cc011802d19ba323c03581310f4a1e9c0ce87dd0f6641d463f9515008a040466191f1194d008e38e8023026202ec646402385c2008c366800b0eaa1c2c38e8753017633cc6468065068e0404a8a8ea680cb333402a8333216a32946778149201d008e0328d00802b008c019800700720054680808700021c6c38c83ab1a7e0a6c032c0bb19d9008e0038039002a340400080330bca01940118c9880cb002cb64871d026206740df80d71909005601a8001006600e400587550e1a1c2c3a6871d0ea61b3c00a85e50c66181c30583e303560aac6828023193a04c411185fd0151008e0188064802b00cc01a86cd0d9e021c005800700025b2401c80150556008c0348d07017633ca034c00b2d9201ac3d387b30f4a1f7438e806919ba020c0588c8f20ea0674098408399ba002c3a98083033a41d463f80e1036a330c07c82d505fe4cf40668cff1a06077c0b640838e361c6438e9275022a235c546406980165b2403587a500aa1c6c38c871d05c201a404180bb18fa32340719275022a3f7454640e381c23ea40da8cc11f1e337c17f933d019a33ac67781df2435020e03587a70f6602ec64681b1010501a603587a70f661c74098819d01061c7409881bf017631f200ac7550e9a1c743a9829b1a0a351c00a87a51f3e01ac643803100d2) (ReplayFast.packedGroup 6 0x18ec1af8173005a142c4f794f110c24e9c42583ea82e72c7c7838d6682d319e4ad2808e809b01345ae916b16ed01360b98b67011e2ad41ad8a730cf615147b2804d16c6093c5b0818902d2184c0168a7f078105a60478ab50cf601345ad835b14e63d945b1817316ce1c04207864b0032123c1af850b02d227ba0b9c08f0f022ad41ad80d714e5023e5b2816d13de14145bb8b6502e6023c5ae417381562d920b7c8a1111216b4727926882db2ddc0b78b5d02da023e1af807316ce05d4465813528222cd404780890059023e00d808f16c606245b0416d82de05b45ae416f82d62dda0b6c739156a2d945bb8543029e13f40ba8135119605b45b0866f02de1c1408782bf0636489c16b416f96ee093c1258a8a82db2d9427e817511a6220c4648f1b11a21e7c46588a1111204d45ad8b77129216b4934923f0736092c5528b35000e2d8c6e98aa9078251445b34007a6c2369c7da847705ca001a0b4c1191edd059e2838b5b156a140c9a7850b1afa0d7c3a889ef16ce29fc08c8f6f0059000600084fa82c300042e1415b800246da0a9c00124b105260008f5e828300047ae413d800245a2091c00122450486000823c823b0004847411b8002092208ac001250104460009000821b0004b7340f9800237d2079c001255503a6000903281cb000499040e38002368a06fc00123b10376000852881af000479440d58002568a068c001231903360009518817f000497640bb8002476a05bc001048d02d600083908163000485840a980021ba2053c00120c902960008594812f00043ac408780021c5a022c5152666161a01ec6cf1db900e633d801d8002420a00cc50509fa000400c80a50a8219ec281801d008a1d6492f878c803b000405280971cbe15041dd867b007a140c7d093e7095e128400e8a17186a1cd46e08759040a0c841438e20803b19ec7d084a1095e065200cc0971cbe15041dd867b007a006427884d30072101422d843501863c5c00e83bf11e5007600e802a807300042a083bb09e2134c38a8713012e19ec01e8039026a13f41158011014a140c04384a1080e0fbc6aa809b029a07dc06081f50d7e1dfc84140878a820eec27887130cf600f404b84fd0032397c22d8bc1081a021c8a681ba814b00f483b811d012f03cc01e84fd077619ec281854100021d6404c878d0e6a207c192403d807a12bc25082f4807b0eec2a0867b1f42116c210809105e900e604b83bb016e19ec01c8f830079027e2f58e92813718cca5740978002150433d85030eb2141404b84fd01323f2c3c6881f08e9025e0008541077619ec5f385050a061d6472f84fd012e1e3423a873506d6006471b88252025025e0869076810f000415283f7051a1c54ad6871306960a6414f83492d2e10d4a269447010e0f2c23a846e810f05d446588a1111204d40438e17053e25640ad40878e7219ec27e878d21a10216337895b057e0bd447e8c3680df08041ad8fbe800f4d84b74800703b2099a036c7310e95009601682630cd6262c000806d0e6a16ec33581c1004a35da036cd6b076616ec33581c1268a01b433182411a9635ac9a2866b0b7601b433186610852070400087510482048c6bb82fd2b961724063406d8ea216ec33581c11ad601b42df8d7500de352435086b9024501be8548f0c80db35ac1d985bb0cd607042df8d4a80bf0c6c83c402d805a141c016850b00da27c402f806d00de2f542a88b6880df01b45ac805f00da00b45b48ab700de140c164406f8e5236ac94f81730232217409e91b310fe0bc42c3964706c2082c410843280db01bc1ab802d00da084c57e406d810a01bc1ab8afd160600b4902876901be02f43c08aff0cfe01b2042c357025200041ab806f15fa19ac2dd802d0e62200c0429065057e0fca042c63b0cd6176a041c66f057e256c18d8e2705b101be1ab802d0432073ca628b0300de19f4341868115fe0b74094406f86ae00b410c806f15fe3f443c4806d017901be1ab802d298a2c0c0378219039e16ac309808304ca0dd484a408386ae00b4a628b030c2601bc183834b0432073c0418a6104965802041c02d0e62020a037c357005a5314581834b0e6208640e7806f15fe1c9c30986830da622e445a88931e363f8c90a826501070d741a0406f805a53145818219039e09e4318806f0cfa1a04b17812880df00b47e88789017a0864036c02d039e142c28180a515b636ac57540598d0204a2021c31b1b5100b602f805900861924029802c80d319d404c82510a8a11740c693f6805b30cc0ba88c91e36232c450804328a200b405a406586ee4f6a016c497008630cc0ba88cb1142222409a872100b200b46e98e6b00ca5b44a9c8b3680cb0cfc1ab8ada8087000401680590cea30cc0ba8043231a01a446988831866305c5fc839f27b5010e000804318660164016854316de2d647a58b6900ab4a5c3d1404380020154619813502ea0164016932100862dac5b7835f16d2392c265844a808700b402c80431c9644f2021c055186605d4465813500ca01a45da8043025101a602c8fe90059019602c802d1fd2306a031d58d00a50166619802d02d6018c57e8c330432073c390806302ea23443cf88cb114204d40328059160658dc565405980c601640944065986608640e7872100c601640ba88cb1142222409a81610059018e10c8b711866)))) (q (q (ReplayFast.packedGroup 6 0x2d12032cc4f010d01567838e36801700e408b80390006002c00ac4511669002e04184fd0cde1b1c0418739232a256c3c6918706ba4b2c87f8183005a53ec8a48a768007020c01c80150016000c112813502ea092c4658889247e2d047178b45166a2cfc02a8b388007005401c8b410106002c00a80390cea03446e9804d026a2d1459e8b39127a000a00ac015001700e4041811d1552002a00ac0150072112200ac03901060054717811c802b00e403f81351fce234c441801517622ee403280e2802b3f9c4648f1b119622843ad803901061734076816f11ba02442a394511b1e00542a98c0a82df00e404180ed1fce234c44188c91e36232c450886d11120d741a8834f03060acc0b7923f28a254c4125875d044a154c0c983c11ed600b20b7cbaf176e3fc42a8802d2bc248d454240ed8eb603b41ae816786a24c8c35e40ed91ba151c35e4091975e1e8c5db407f826a00e4041895b06ba2374790867d057a0244071807f005a500c5d5407f834a01fc9a5822481c72ec43d18bb88123151c29d8e2f0a0204845d885a30ab60d64016817d150d020e09a80910996020c04880e30cde05d44648f1b119621b444481350072256c15f918706ba060c78f905f0cfa1994207913f005a3e1c782822481c7020c039809102ea232c436803901da461c0c1835915123e1c0bc95070059020e01c808302ea01cc04880e3119a045c08e8145089203b20a2c72104e1047609783571681045e89e8b3e81c705d44658889026a365c37f80e281db01cc041809100721c7c5ce40e382ea232c09a83a10e060512048c0910072020c5d2807317520c545d0872102ea23341388ba312b61e5c47d409181061d0c9cb809101c600b41af913d06be01cc0ba88cb1142069cab640e3a72e02440398175119622844368889026a038c076898317de16b49348411246e00fc1ce82b3056a0d54266943081db05d4468879f119604d40b7852081c74e5c04881751196222409a8073247e2fbc3db8bce812305d4465886d111204d48c380431f0e060c0bc824b005a103c9b485d2810704d40ba88cb1112038c125803901da25ec09a81751196222491f88c91e3629bc048808306fe0d5c59f40ed826a05d4465888901c6092c91f88c91e3600e41af939701220d5c0418128812301cc076835706be02445a240ed826a01cc57484cb15ad038e0d58d492c15037e0168b1f02665482048c1350995022e06f8b8c80df0ed40b34039811614dc03780ed01c605d44658135021e1c1412581ab0071022e00c807301da05d4465813501c601bc087870504960ba408b904507a101be0768117023a0244037918701160bd4a2d834900ee060428489b680df03b4037819b049606ae18e83492039066e08b81751196222409a816da47e50ea037c11d01da01bc22c80398a1200e2037c0ed069201dc08e8117003201cc28480390a6e1154227857500de3bdc6c08ef91dd606acb7a40398e7200640398038823b03b40a781350cf610dc08e816d033614dc1a480771bce101483941ab822e006403981350cf65124358943a83370064039811701da038c0ba88c91e36508c284806f2876518ca15416d81da053c09a8437069201dc10b8de6823b04743a896b8823b04d40ba88cb095a553c1cd96bf049619ec317411781da00640398175119604d433d87390a8a02640b681170496047425692d507365afa08bc545013219ec08b811c82db00640718175119621740878357009a46f41af40ed8032038c0ba88cb10ba04d433d816d0a8a0264076810f0e0a092c80c85b512b20ae40cd83511ba20da449180af1f46421420f839b2b7200b20cdc545031e064c89d40ed8032151404c8175119621b433d91c7039a46440c1818d005a066c07680af048608bc89f84a32b0d066e0c6818f013219ec92d8415033505b607181ab00320d5c1ad8175119621741af89bf237a05b20d5c019013a038e0ba88cb111206c41bf824b114204a42d6813524d20e6c552867b0e7206ac01681b728920f44358873704f20adc27380e306ba500c05e41b782ea232c444837f0496228409485ad026a49a41cd8aa50016497c1b5812f085a09720d5c1ab0a6e05d4465888903620dfc12588a1025216b409a926907362a94468879f0cf6006c0978a81278d06c604581b7063a06c433d82bf28de41e4a388091032a1a8c55641b7836204bc0ba88d10f3e232c4448135057e45d4a3783550116465478b81231c0a16a42e9824b21020c1ca298a95289106c6725824e8357006403941a99aa600b20d2c81f0885067e0f58923245900060009656832f2fc44318bc6830b11348ff417f89923dac3958f6282fb064c29c959326b6545a0bcd1dd0d2d05de249925f03061df4016881f1c1905a600c8ade82cf0f241dc40f39dd63b9c2888e82813b0d5c738404d956a02745b0808f02ce084c5ae86750f0e013459a835b14e603cc06890c1005a2d6c1af84110742138ca068b66813b023c0b3821316ba19d43c3804d166a09ec1e085ab156a0d6c53980f301a2027415f90c1005a35645ad8b6706be152c39383a10c821234813867d0ebe2384444832b0bad059e55a816916ba2d8c0268b35011e191c281850b0a0e0d7c4f78b5b0232124c7988167078105a60b4958d16ed05a65bb8b6116c6013459a808f02d22d6c2498ab50a06) (q (ReplayFast.packedGroup 6 0x384117829b01de04f437e80fb0ea252040b6810f266d03861a48040815301bc020812f03d60234969407783d63524031822d01c241e40294041825e0d9c020405f80860d5c02c4041815201bc0f5867500ee017c11795a101c2067c16b907904960acc039813b0f0609b402086f9025a06da09dd079027a38f4039819d0d8e1af4ac4802d02b23bdc77c8d811bca104c208802f093d017e02f806f015207ac10f80bf027a01dc1ae8073003605840c89367005a056477b8411027603b40488df30089064647e83cc82c323641e3413d9c961074325407783d601bc03b9654815301bc0f580ef045e01dc0f5806f01de08b433a813d060209440e180a9055d04f60f58e1e817f19d41b687351a9901be3c5859b017d0196097801b8cea150c0328099003643042ba86bd2b3604f420a806e8257064401640fb81c6023e1ab80aa80cb01cc02981b70b5a023c032844302b206ec1ab81a50c560602032c05300e606dc2d6808f088600b4ac281590aea13240dd835700b202ac0b081a50e5244d491d889f030219f4437832706521cdc07d888b0bae386c1cd812b00c906ee016807301e2010c071887110e61ca4208889d11ce1d8c8e68652811f023c08d41978c1a0602039d13d00e5000e0018196836f000cb504035800600d20d8c00304b5069600183fc81e3000c0784105800604120cdc0030405060600183ca82ef000c5e2417580062fd20b7c003233905b600194c282d7000ca0b416980065b320b0c0030d69057e0018c1e82b3000c60941458006311209dc00317f504de0019562826b000cad3412f80065082092c0030c39048e0018bd2823b000c600411b80062bda08bc00316fd04460018b9a81db000c5d340e380062b5206fc003176502ae0018b428143000c5e3409180062eea045c003158501fe0018ae680e7000c5cb405980062e7a022c0031791010e0018b308053000c535401d80062fc200ad5e7018d002e0018b3100b20ada001c0030121001eac9802c8007001c27e80dd003a00b4003881300060064028854302ea00a44be83b1002a010c0228111001623cc1b5925f026a001c28290f9100a0edc6c3828f050e1092014c0071026006400e802d00520aec13a807f1ee2011200ec1a5000f02ac050808b000638a400e80031c1a022c39080df28ee00b40038073000603947c38193026a0d441ae835708ae2e1a06fc00315bd001e001801d000e383200ec08b00e6000ca3a40078006022c39080071f0e00b4a3b8ade800f007406f813500063de4469888311a21e7c0458357043a538459d8955000d037e56780a11ef2005402180de803b00e42a2867b00e61ce400e40a18156000c70680a101bb3fa412740a181160d5c0398003026a2e2c5c287211fce0d2446588c911423c6ca288b83228e0d745ae92ef235e151c05084f9170d023e1ab808e8117022c048c0030935022e0b5808b00e6000c58e824f025e000c094868123ca3c7c1ba8aba8117039403980bd000605ac58e8abb1ef223244698f1b11060c8c5774083810e196434b95c10d2e0afc06e407f82ea232478d88d10f3e232c45081350f6e0f04a288c0d175e41f45ff4045800654d2021c8cd00061edc09b8bad0822300a01cc41d00d1005600194e080172e1c5ae84db02ee05a459d4007892645c400340038072020c005871509a2133c865813502ea232c444803900060894125816c800705d44698883119621b444481350106002c267802d098200e42a18461002a092c001800b010600e423080430251000e0ba88cb1142020c00584cf005a1c5438980030b5a48dc15980510089010e0058083007211840ba84cf005a010c1ab82b3009a3dc43db8b98802b48fc1bf870506ae043c27e8014808b23cc139811a8087000c0ba80830016133c016803908c2232c45088c90982010c2d685ab02520d5c026807f0f6e0dac5cc4043a46e04a41ab8327009a1c943844015809a2dec2a48044801700e400a82250086020c01c8015044a0f0c005407f904a2e32005c08300720054112808b21f2043c092801109fa002c0ba88c900fe16b407180ed064e0d5c026872501221c22076c13502ea232c44492690b5a234c44188d10f3e000c0418739017a03b455e890f000e374c15b40ed82ea235441388d311061f6c46588a1026a08348b896e925a2056482e864d092a078c222836506f9038e09a81751196222401c8015044a020c005808b21f2049427e807f24d20044469888311a21e7c45080030e72179492e80e3017a0adc33a8aa9063a590c44682b32772450421c917081c704d401c8015044a020c005808b21f2049427e807f064e0d5c972804d0123132485d802c80ff05d44648129064e01fc1ab87230b5642ec5b08709099200b2045c13502ea232c444839b0ba216a4934812924e20d5c045407f86ae05845c640158006092c04180150a863f7409a81751196234c44487db1106174c2ec85b10b5e0e6c1d28df721f21414aa984fd0022043c1e08705017a43542c48d5b02be125409d83e0802b092c005813502ea232c44491bf02462f6a005c083026a05d446588890bb248fc1bf839b0e0a0d5c087835b21f229f2001c039000618640ba88cb11a22334444886d1142002c2d6923f028a092c112807f24be207c28e8183005a158c33e93e90a8e3dac00a407f8892) (ReplayFast.packedGroup 6 0x21400c803b006a0064010803b0f1a025c1a880010032008401d805f06ba006c15d82cd039607340f5806900ba01542be802900460102034c073081e3e540c08737022a53dc2178007008356840938f42803700ec1aa40018032008401d82bf02420d4c000878c8033006400d803580020d4200dc16f0d8e020c02f8019006a01cc00d8091270a047201cc32d0015006e0398037036e16b4a2f80df28be1b1c00d88e1114253acb40403580be19bc15f8035001606140334019801601a400c804110da21fc02f80390a964d840b740418032060c02f917b011e103c0bc80728033017c2a580390306010400c80df00363f947b540418072060c02f8037036e0104041c78d01ad01062a580ed241a21c4439889d11ce05dc39b804100e617040414041814201147e691cd0ec900e60c1803901f6000402f8037036e010403985ad011e21c444e91cb246d023e208917b22a20472042c0d700721e3201bc60d006d018e0b783570d02016201bc085006e018c005958d00e645ac0c08145011e16cc1ab8059226a0132045d55f011d021601b80630076008403f8e030f1a010c02985990396023406382b906a900deac6806300e6002c042916b011e19e408683570c1a06040888117092619fc01b406f80de3bd2044c41102de05b4879887102d6212c452408580760084701807f0eda0d4203fc02100760174003802d0e2a0e5433c802b0e0e49042f0405d8076008402e407d93920d644fb403981ae1e1c000895b007101ee06b80990a8a19ec01d81cd1ba208842cc80a5005a13ac96a404581421a0402240779caa054474d406f9df21444742406986ae045a033c3570099019628784d8805b14b4016405d8a5e00b202ac5310059014e2b3802c808715ac016403b832600b2014c4d50059008e26b802c804314e4016401184722df2007c03b2565002e097800b001e0044010801900fe02f433d91910326043c6e8811b237a07f442e8f7510fe151c2c48209091e0252010c02d004201fc005800f002202f408d8549034600a4044887f0b0a547c24781fd0c96471c207810f229d008600c800f804601cc0058239056e038c00780bd09260084016841128ae046a010c0530236003c05e8021036e038c0058239056e010c03f816929cd010e0058043004604bc399805480a7002c071802300e61044016808b06b2207c0144043801608e415b80e3001e02f4249802300e600840db85ad0302019c33f87e720a651140b4802d081e48d4097400f804206dc071802300e6002c11c82b7035e00b4007818100ce19fc748810500fd003e071802300e6002c0d7802d082200840db800f0cfa55ec451885f02360414a43807e801f002c0118021036e003c3ab8d9901c606bc016893f24da046c1b6836f0a8e132406380f110de04bc42f89172e02043c27e84e500fd00860cb867901c6002c11c82b7004601cc33f8021017a124c01b802d008652dc1599365025d010e011807301c6002c11c82b70cfe19e401080bd092600dc01688a1116e369c3088173025d00de10788a7109a0fac5f340218016003e086812e8017002c15b80230041002e005805d005a010c02981b70cf6008c039800f017a04bc04c8189006e12ac3259137178212146c8400b81c6010c3638053036e008c039800b0b5a046c89a802d00bb014c0db8043004601cc08d8729025e069c44e88e525d646ba029c05d056e1834029405d9e2218e41e2802080a73c4433c80430d8e01740c080730b661a0c071811b226a00b402988e517da50fc05e85470a662f42029c6830b6644d4016825f0cf22274a5b82b313164d9488940479b2200da007c04700fe517c071800f025d011ea2f801901c500860978001069e0acc000804725d200b411c867501a2019403f80bd00e6014c0db85ad00860d4403481830042038a023c0010cea034411c8166808300044ad402381ba04ba00dc0a1008a15448948bed02ee19f447d8072802319ec074400180360004554812e8003006c0008d4900c900066a48001003623bc00c95cd030219d41b4835500f6060c0db85ab002241e46d4831f123e09fc125808522de1a8c2e3866516e6103c214802d02b2145c768886f0c224d5a008cd490002006c477801906aa0c6c71f806f008e38f40088d8f033210ac8c740119a92006c477800100320c6c0378e3d017238fc167814b222e0d541b495cd030201041ae867502b2409c19c802328b606c43888281019a004414d8d6e802306c436e85050022066c11b809f048901be52c8e3e8037000433a94890002006c1b7836d0e6a01f4097401b803600046a4835d00de01dc31c83c480ef017cae68181036e16ac125872700ee0d5c055829d0742175c09788871f0e3c6c09a876280ef16ac0b480bd0bae04bc4438f871e3644b4016406f825e00049b2801b049601cc02981b7005a01bc0c1816d01f6131425c406f80020d5200dc0011a9204bc92d80d70de204f2000c31d069a01040008dd1025d0006097834d05fa010433a80010596072c3a883691cd100061b48d49057e19d416d808d00de006c3228053036e0d3417e804105d639a41e681ab15e21d4447e84850d4e05f4a409517000203ec0169071066a05b41d080f280df0dbc05f4041863a01dc0db804103d619d4037812f06d602a483c82d705b601cc00d834d0496))) (q (ReplayFast.packedGroup 6 0x395477e8eef03aa04fc00991d080530004b6c87510022141c7078daf11823952007c0010022140c00180b30262003c70740198002000c00880b30c8e3d44283822b02623a6c7079265040e59242a889c48023142c000400f9d1a39c2004c003006e00a2001c001000635fc0a786470a0e3d44004801104565684acf819d00323be40338e55103a078c0d981bf1d0a378c28183e901fa00bc3b38ee92ce60f9400787a50e5e3bd43ee874b030e365488f406780024b74ad0973f0e625bac06640118002000c6bf814f1d36055c3ff8e0f2af2140cb6c810124a604c2004c0010c8e000c6bf840d00123a6c0ab87ff02ca383a004c0011dde191c77d80090bce3bf42f5801706061794283850300d23d440a795a124d61e1c109801100ce5cfc72a4019800635fc0a780c90196034c6f18e9b221206fc40e40098002141c00186470a0601a4777840d1df635fc0a780190b9a0ef4092889710f620cc3d7806f07b20024b39806b1bc603240698e9b17a211ec8848d8b036a5b7a037c0010c8e3bec28380030a0601a400c85cd024a21ec3d788990fbe10341de819d1dde3d446bf80ad014611cc236806b1df23bd400292a92cd2061c7424069800635fc0a7822b02623a6c0ab8e0e803300040018647081a3d442838d7f029e019c72a81651c1e055c74d95a125ba4884301973f1df2001cb75801880cf00040ce80030c8e140c6bf814f0272055440e8e9b037e1d9c37d8de3086e032c01790e52ce5000e000814f00ce3a6c0348e5500ee075470786470a0e100428183f71df604c477496570ece3bbc07a8103000601ec6f191a5007e3b6c06c806f0506005c2f582e108623bf46e880b105961d1476a80d50faa49f4903406f80023a141c0819d0c8e3bec7a885071d5a0aa42e780810bca179c77e83030d8646ac242806f000d02060928899112e1f7c41982d107ba00a201fc0010702191c77d829505123ab400b85cf007e17ac1b18897024901ee00086470a0e019c03480771c1e053c28181310ece0fdc77796570206000c0408aa68007000477d8f510ea200842a2874b25521cbc77c806f0032000c2f38efc80d300040a780691c1e04e40338e9b2af23a140e980730c8e141c20083f71ea23bec0068ee91dde0834105835f009a0464562968320620bc421840738a060002034c0010202140cb2b40678002141c073814f0456568496e96551f3a06746bc81ed1caa3a1477c840107ee3ba4777838109ea11cc30f83d680cb060c7f8803a80c7141c000405f86960002023cbf7008d006e341801a80bb1c9c39483c080b318f4000401d803a00ea029d2a9006e360474e8e5701a6402c7ea8fd2801b003405e40518b5605fa023c22b147204c4700404593fa1c1a021c0010e620d5c1af811900f24782020cbe1180a2e1c58c8f7b188100de01b95a9147900de2ad803680730d7c0a38206806f152c50e40358c620002015c647000100a69548ef8803f03047bf401b8e52470c8de40158cf2006c00a8aa100a90076085806480371c540118d6680330f042ad8a98802b0154a7b802c80170a24141931e800300040974003890a0572000c037036e000411c800b0006497c01d8029002a043400c87510a860074a474019800208e439a8015021a00a47b882bb0566497c01d836b0006002c01b81b7012e006433e93e90a8e006c00f80930372261c0538d8c803f00dc0db80010472002c001873524be00ec7b882b3005200540868097003219f49f4854700360aec0c7956506d61924015801f022a02d40538e0b1b1a0e6428281412ba63ef41db828105b50056014800124be00ec0c1873506d600dc0db80030b5a002c3a78015291d00ae000836b1ee20aec4c3800124be00a47b882b3012e006433e93e9021a00ec01b81b70472002c001854700a2006a014c1a1000100762a3801b86ae02ac1af83a1011100660008785006e06dc00185ad0c9e229c439800b030600ec1ab816b1fe2013200ac7790a8e19f404540038002047c03940018016019c000835d000600ec0c1835729f60162000c00109fa000c01d895b069e01cc15c8137006e06dc2d68003007606340c1800101ca002c0b6835700c64244a9380ab081e12cc325400386a2000427e80010a7e039401b81b7000619ec04c8f5b1ba202940e6822102de08c4922839b1fda103c8278195230e0acc719848100e64504451888b008e49a2001c00302da00dc0db83a101f5000e000801503fa00dc1ae800301ca06dc1aa9187056601cc2d68019114622a4453888b10be209c4269269241200e4adc80ed06be007420884410d9e0df200ac0010a7e072c0e4810f002a02040008037000603940db831b06aa01cc15985ad0032228c453885f109a56e476280ec8033193c91b8044802b000429f81c9021e072c1ae800301ca00dc0db817502be0c6c1aa807305663f3400a88a30e52217c91c8122802b05d49e6815e8007000429f80e5006e06dc00c801503960734110810f06a20d7400d805d000e06a4016840f1fda47d4b2b87130e2a36a40a9835500e6521415985ad2282228c206888b0c2217440018175279e026c604401b800214fc00a81cb06a2088c00d4015800214fc049808d0052014c0158043002900ae000853f012600a4046801a8053001c01680290055006e0008053253a006a00cc07b0003) (q (ReplayFast.packedGroup 6 0x6a004ce95052a100a003c1310456016a002c011003e00740068007005600b471c840303aa015c003800d003e00ac0168403003a38e400a800900160ab4011826502aa402c3d287cf027e03d400280ff00f2001c006801f005600b4201801d1c7200540aa900b0f4a1f3c81088c10286005c3a8807300120064009819d2a2e4be401d854900a2284a005c01d0012002c14480288017101c0018007001a00ac016800900320aa4012800b0d760d9401340138262011c00996490c2648ca016c01d001200b4141802982b6254404340158056007c00680070052005401684071ee6000a016c0150496005c3a8802b0012007c00e801900e6001c1578265005a41b4165802f209e5452017c19d002e56646a7803b255200dc0298e9d06f63b72016c131008e106c00991bb13a1005600b87510056007c039827f052a0054030906c8053100c06d80d30006101c011cd711b05007e01595a1003a0034004801f07ca0d0c882807501de103200fc00d00e61d9c00f8022804f3c0c77685cf1d5d009676f8ed90b9e3aaa011c0170ea208aca40800903d60c8200fc02b2b4200240f38fc32caa0334206401d801a0074abc801500e6005c3a88fb32b310076ad087bd1f3a180c01383e50056103200dc357009a47141af40158012006403980070262011c0098613002a00ac709401580e6002400c8047000e04c400986130456044c00a802b1d3d0056019803914ae0f4cb25400d80120064039800707360ffc20080010ea200340b28daf0456011c00986131d3e360c70981ad272e055c24889c2802708ac546803e801b0ffc00087510802002400c8073000e0034275838b02b61fe4132835d00260b0c00e9480802708ac023841b016601f42d58613212a508a006c00d001205c2006c3ff00021d3c20083f900e6001c2e680090036004c0068389002a02541a28087016e50a432f904f254500560008751079e013c02492270561004e20080730456106c747400d803600541ff80010ea2520400695a1047e01247d1800900e6001c2e683cf071a021a006c07307fe00043a8874f07f2002400c80070b9a031caec9071001a004c19080b7014e172c1a690c68037002403980070b9a3fb40819187029100560049436801b0024adf4007800e006c006802900e60054023881b00462f5c0148073003e010c597402380b200043a880090b763fd49a28087076613ac022401f803e0d7c5ca868b1b55007e004820d00f246e200ac073000e006c0068029002a007c0118025041a05ec0948357004b0d7c6d58681285d008e03980b306ae27dc1af868307a6471200ac0cf001a0164000874f000e006c0148015158a2c9410680230d7604a433f8ea10456306478091eb1315008e0398ae900b200044a68ff5004a2b5c1cd85490926540a00ac073015e01640008751253e216c4358357284601540329187168a51fc00a40078046001c7c04023801a00a4608400780360034014800900e6012c02c80010e9e1d4400f86bb0062008c01685e30bb6001c13f816307de0c841b4833b2b92396a003c71500120d1430d8e2d2af2001a016c0bd07363d3c430885b113a3c6c1ab8b7928a22dea00fc00d00b2000400d80090b763fd49a2802507f24aa42ad80f900063bfc13f803c80370034b55804d005a01340758059009a08341ab800100ba0f040148af50d0621f401286bb1d4208ac60c807e801b2bbc00d80730012006403385471832007ca9a800d0082540434188e11d4221748f4802f14220f4c8de402fa53e00ba00dc0692a6a1544a70400d809628d4006801b184901a6015806880830104521406980ce01a4778800900323bfc2f38f0124d61aec74e80dd14f101a61fa965307de0fa40008ef700063bac3a787510872116c1c9406787822c546118b83187628fc7bd807317bd01868cb82ae80b729e473d4055a2d6512201fca371c01003e015800e80630dcc3418c2e805f08341af402d86ae2be200fc01f2355000603680008053084c0004023844e0002010c27d000100667be8000802f5b640004013a04a0002007cf51000100263988000800f00b402a84830d71000e00086470a0e3d440088009001e01c403a80032b424b741158d792b3e001c01081a9026652a2001c0010026000c77c85070c8e3d4400880090076140c00c40138002000c77c85070c8e3d4400880090352006400380212a2d000e0008e9b0026003c28386471ea20044004800301661ae42be8ee503a207cc0fb8e851caa03f40c587e10fba233c3f4801705123b6c1ad82288027000428386471ea2004400480c32db21d440118e55029a0424abc80130059008e000800f07ee3bbc02d84011dd20e04a6280231c1e118c06286471ea2075407b88c1007e1f643e98edb107a0bcc1eb83d91dfa13d42f291ab1df1008e000800f0a0e191c7a880110012000428196d92cae04c43a8812b0046001c009c48300a9003e00085070c8e3d4400880090a065b643a8800f1df2006400380130076545a009c001001e141c3238f51002200242818ef90032001c6bf80032b42180c72a80131c1e00c480b9132802700042818647235a1d9c03090fc801f000400886471ea2141c0078c191d35003e000800f0c8e3d44283801f298a00442818d7f1df6000c069900b0f4a20cc3e78029235a1d9c27991ab21da) (ReplayFast.packedGroup 2 0xbe003c0318011000a09e4a68800504f2056c01a8001055a5bac05d9331020e285a000c00500060044039803507ee00043a891ad04f2026c6d7895080070014010801104c601cc01a8407080208ac02381310006001c0048a572c924edc04e8e130d92)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39048 : (runProg 6 (evenMask 217) (s39048,get4 s39048 0) p39048).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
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
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4029 := (m.poolC true [11, 50] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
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
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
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
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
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
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h64 h69 h84 h86 h90 h91 h93 h96 h100 h107 h108
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u89 := (R u121 (R u93 (R u91 Z1274 91) 93) 121)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s39048 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3505,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z768,(R Z4850 u107 107),Z768,Z768⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z5800 u107 107),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2658,(R Z7072 u28 28),Z2658,Z2658⟩⟩,⟨⟨Z247,Z3760,Z247,Z247⟩,⟨(R u84 Z998 84),(R Z4989 u96 96),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u71 Z2016 71),Z6058,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2827,Z7347,Z2827,Z2827⟩⟩,⟨⟨(R u65 Z415 65),(R Z4059 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1172 71),(R Z5393 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 Z2281 108),Z6430,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u57 Z2940 57),(R Z7767 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z593,Z4579,Z593,Z593⟩,⟨(R u1 Z1663 1),(R Z5637 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2454,(R Z6845 u28 28),Z2454,Z2454⟩,(R u126 Z3291 126)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3611,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z797,(R Z4871 u107 107),Z797,Z797⟩,⟨Z1900,Z5837,Z1900,Z1900⟩,⟨Z2693,Z7181,Z2693,Z2693⟩⟩,⟨⟨(R u7 Z305 7),Z3803,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z1014 84),Z5033,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u100 Z2057 100),Z6170,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z2854,(R Z7452 u28 28),Z2854,Z2854⟩⟩,⟨⟨Z465,(R Z4283 u90 90),Z465,Z465⟩,⟨(R u84 Z1227 84),(R Z5409 u90 90),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2330,(R Z6546 u28 28),Z2330,Z2330⟩,(R u57 Z3019 57)⟩,⟨⟨Z654,Z4635,Z654,Z654⟩,⟨Z1729,Z5712,Z1729,Z1729⟩,⟨(R u108 Z2498 108),Z6892,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3663,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z843 65),Z4890,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5861,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u100 Z2709 100),(R Z7217 u28 28),(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨(R u71 Z330 71),Z3833,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u93 Z1064 93),(R (R Z5349 u90 90) u96 96),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2083,Z6238,Z2083,Z2083⟩,⟨Z2875,(R Z7595 u28 28),Z2875,Z2875⟩⟩,⟨⟨Z515,(R Z4427 u96 96),Z515,Z515⟩,⟨(R u91 (R Z1389 u89 89) 91),(R Z5605 u96 96),(R u91 (R Z1389 u89 89) 91),(R u91 (R Z1389 u89 89) 91)⟩,⟨(R u126 Z2391 126),Z6686,(R u126 Z2391 126),(R u126 Z2391 126)⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z691,Z4741,Z691,Z691⟩,⟨(R u100 Z1752 100),Z5741,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u121 Z2544 121),Z6916,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3385⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3712,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z906 84),(R Z4945 u90 90),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1976,Z5978,Z1976,Z1976⟩,⟨(R Z2766 u125 125),Z7271,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z362 71),Z3882,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1135 7),(R Z5377 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6358,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z2911,(R Z7696 u28 28),Z2911,Z2911⟩⟩,⟨⟨Z573,(R Z4458 u96 96),Z573,Z573⟩,⟨(R (R Z1574 u27 27) u29 29),(R (R Z5621 u96 96) u107 107),(R (R Z1574 u27 27) u29 29),(R (R Z1574 u27 27) u29 29)⟩,⟨Z2420,Z6757,Z2420,Z2420⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u7 Z722 7),(R Z4794 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1794 100),Z5776,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2611,(R Z6995 u28 28),Z2611,Z2611⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3521,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z775,Z4855,Z775,Z775⟩,⟨(R u100 Z1863 100),(R Z5809 u107 107),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2662,Z7100,Z2662,Z2662⟩⟩,⟨⟨(R Z271 u22 22),Z3776,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R u84 Z1002 84),Z5011,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u71 Z2022 71),Z6102,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2834,(R Z7401 u28 28),Z2834,Z2834⟩⟩,⟨⟨(R u65 Z428 65),Z4091,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1191,(R Z5397 u90 90),Z1191,Z1191⟩,⟨(R u108 (R u100 Z2286 100) 108),(R Z6454 u28 28),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7830,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z623 u29 29),(R Z4595 u107 107),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R u65 Z1692 65),(R Z5641 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6866,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,(R u126 Z3302 126)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3620,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z806,Z4876,Z806,Z806⟩,⟨Z1911,Z5843,Z1911,Z1911⟩,⟨Z2697,(R Z7192 u28 28),Z2697,Z2697⟩⟩,⟨⟨(R u7 Z312 7),Z3809,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u84 Z1018 84),Z5039,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u100 Z2062 100),Z6186,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2859,(R Z7491 u28 28),Z2859,Z2859⟩⟩,⟨⟨Z479,(R Z4294 u90 90),Z479,Z479⟩,⟨(R u30 Z1294 30),(R Z5413 u90 90),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2339,(R Z6566 u28 28),Z2339,Z2339⟩,(R u57 Z3030 57)⟩,⟨⟨(R u30 Z660 30),Z4663,(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R Z1735 u36 36),Z5716,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2507,Z6896,Z2507,Z2507⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3672,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z859 u89 89),Z4894,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1952,Z5866,Z1952,Z1952⟩,⟨Z2719,Z7226,Z2719,Z2719⟩⟩,⟨⟨Z334,Z3858,Z334,Z334⟩,⟨(R u86 Z1106 86),(R (R Z5364 u90 90) u107 107),(R u86 Z1106 86),(R u86 Z1106 86)⟩,⟨(R u57 Z2095 57),Z6266,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2884,Z7615,Z2884,Z2884⟩⟩,⟨⟨(R u91 Z525 91),(R (R Z4433 u96 96) u107 107),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u91 (R u84 Z1428 84) 91),(R Z5609 u96 96),(R u91 (R u84 Z1428 84) 91),(R u91 (R u84 Z1428 84) 91)⟩,⟨Z2402,Z6713,Z2402,Z2402⟩,(R u108 Z3116 108)⟩,⟨⟨(R Z701 u94 94),Z4746,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1756,Z5752,Z1756,Z1756⟩,⟨(R u121 Z2551 121),Z6934,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3412⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3722,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R Z938 u20 20) u27 27),(R Z4949 u90 90),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨(R u7 Z1986 7),Z5998,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2800 126),Z7280,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z3911 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1143 7),(R Z5381 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 Z2166 108),Z6374,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2916,(R Z7743 u28 28),Z2916,Z2916⟩⟩,⟨⟨Z578,(R Z4466 u96 96),Z578,Z578⟩,⟨(R u93 (R u91 Z1591 91) 93),(R Z5625 u96 96),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨Z2430,Z6780,Z2430,Z2430⟩,Z3243⟩,⟨⟨(R u71 Z736 71),(R Z4798 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5781,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨Z2620,Z7003,Z2620,Z2620⟩,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3547,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z779,Z4862,Z779,Z779⟩,⟨Z1879,(R Z5815 u107 107),Z1879,Z1879⟩,⟨Z2666,(R Z7134 u28 28),Z2666,Z2666⟩⟩,⟨⟨(R u86 Z289 86),Z3784,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R u84 Z1006 84),Z5019,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2038,Z6126,Z2038,Z2038⟩,⟨Z2843,Z7418,Z2843,Z2843⟩⟩,⟨⟨Z444,(R (R Z4262 u90 90) u96 96),Z444,Z444⟩,⟨(R Z1207 u20 20),(R Z5401 u90 90),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2310,Z6502,Z2310,Z2310⟩,(R u121 Z2955 121)⟩,⟨⟨Z632,(R Z4607 u107 107),Z632,Z632⟩,⟨(R u65 Z1700 65),(R Z5645 u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u108 Z2486 108),Z6884,(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3641,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z810 u96 96),Z4881,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R Z1921 u69 69),Z5848,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u84 Z2701 84),Z7197,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u7 Z317 7),Z3824,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1022 84),(R (R Z5341 u90 90) u96 96),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z2070,Z6202,Z2070,Z2070⟩,⟨Z2864,(R Z7568 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R Z489 u90 90),(R Z4299 u90 90),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R u91 Z1372 91),(R Z5417 u90 90),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2346 u125 125),Z6594,(R Z2346 u125 125),(R Z2346 u125 125)⟩,(R u121 (R u91 Z3048 91) 121)⟩,⟨⟨(R u30 Z669 30),Z4691,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u100 Z1740 100),(R Z5722 u107 107),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u57 Z2516 57),Z6903,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3372⟩⟩,⟨⟨⟨Z87,Z3690,Z87,Z87⟩,⟨(R (R Z886 u20 20) u22 22),Z4901,(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨Z1960,Z5871,Z1960,Z1960⟩,⟨(R (R Z2743 u54 54) u61 61),Z7243,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z338 7),Z3862,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u86 Z1118 86),(R Z5369 u90 90),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u121 Z2117 121),Z6306,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z2899 u54 54) u64 64),Z7630,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z547,(R Z4442 u96 96),Z547,Z547⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R Z5613 u96 96),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨Z2407,Z6741,Z2407,Z2407⟩,(R u126 Z3202 126)⟩,⟨⟨Z705,Z4750,Z705,Z705⟩,⟨Z1765,(R Z5758 u107 107),Z1765,Z1765⟩,⟨(R (R Z2581 u54 54) u58 58),Z6964,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3424⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3738,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R Z943 u27 27),(R Z4981 u96 96),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u7 Z1993 7),Z6018,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z2809 126),Z7290,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4013 u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1149 7),(R (R Z5385 u90 90) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2187,Z6394,Z2187,Z2187⟩,⟨Z2924,(R Z7751 u28 28),Z2924,Z2924⟩⟩,⟨⟨Z584,Z4531,Z584,Z584⟩,⟨(R u91 Z1597 91),(R Z5629 u96 96),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2441,(R Z6796 u28 28),Z2441,Z2441⟩,Z3255⟩,⟨⟨(R u71 Z745 71),(R Z4830 u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1850 100),Z5786,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2634,Z7026,Z2634,Z2634⟩,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3555,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z785,Z4867,Z785,Z785⟩,⟨Z1895,Z5821,Z1895,Z1895⟩,⟨Z2677,Z7158,Z2677,Z2677⟩⟩,⟨⟨(R u86 Z293 86),Z3794,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R u84 Z1010 84),(R Z5023 u107 107),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z2052 u36 36),Z6150,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2850,(R Z7445 u28 28),Z2850,Z2850⟩⟩,⟨⟨Z456,(R Z4275 u90 90),Z456,Z456⟩,⟨(R u84 Z1215 84),(R Z5405 u90 90),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6526,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u93 Z644 93),(R Z4618 u107 107),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1706,(R Z5649 u96 96),Z1706,Z1706⟩,⟨Z2490,Z6888,Z2490,Z2490⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3647,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u1 Z823 1),Z4886,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1925,Z5855,Z1925,Z1925⟩,⟨(R u84 Z2705 84),(R Z7205 u28 28),(R u84 Z2705 84),(R u84 Z2705 84)⟩⟩,⟨⟨(R u71 Z322 71),Z3828,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u93 (R u86 Z1051 86) 93),(R (R Z5345 u90 90) u96 96),(R u93 (R u86 Z1051 86) 93),(R u93 (R u86 Z1051 86) 93)⟩,⟨(R u100 Z2074 100),Z6222,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2869,(R Z7590 u28 28),Z2869,Z2869⟩⟩,⟨⟨Z493,(R Z4310 u90 90),Z493,Z493⟩,⟨(R u91 Z1376 91),(R Z5601 u96 96),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u126 Z2384 126),Z6646,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3071⟩,⟨⟨Z683,Z4727,Z683,Z683⟩,⟨Z1746,Z5735,Z1746,Z1746⟩,⟨(R u121 Z2535 121),Z6910,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3378⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3696,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z894 84),(R Z4941 u90 90),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1968,Z5962,Z1968,Z1968⟩,⟨Z2757,(R Z7255 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R u7 Z342 7),Z3868,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R u86 Z1127 86) u94 94),(R (R Z5373 u90 90) u107 107),(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨(R Z2131 u107 107),Z6338,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z2907,(R Z7689 u28 28),Z2907,Z2907⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4450 u96 96),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z5617 u96 96) u107 107),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2412,Z6751,Z2412,Z2412⟩,(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩,⟨⟨(R u7 Z714 7),(R (R Z4790 u90 90) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1788 u36 36),Z5764,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6977,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3430⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3754,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u91 (R u84 Z952 84) 91),(R Z4985 u96 96),(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨(R u71 Z2007 71),Z6034,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u86 Z2816 86) 126),(R Z7322 u28 28),(R u126 (R u86 Z2816 86) 126),(R u126 (R u86 Z2816 86) 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4029,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1165 71),(R (R Z5389 u90 90) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2212 u44 44),Z6414,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2928,(R Z7760 u28 28),Z2928,Z2928⟩⟩,⟨⟨Z589,(R Z4554 u107 107),Z589,Z589⟩,⟨Z1614,(R Z5633 u96 96),Z1614,Z1614⟩,⟨(R Z2450 u107 107),Z6815,(R Z2450 u107 107),(R Z2450 u107 107)⟩,(R Z3259 u125 125)⟩,⟨⟨(R u71 Z751 71),(R Z4834 u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u108 (R u100 Z1855 100) 108),(R Z5792 u107 107),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨Z2645,Z7046,Z2645,Z2645⟩,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3506,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z770,Z4851,Z770,Z770⟩,⟨(R u100 Z1860 100),(R Z5803 u107 107),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2659,Z7079,Z2659,Z2659⟩⟩,⟨⟨(R Z268 u22 22),Z3762,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u84 Z999 84),(R Z4990 u96 96),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u71 Z2018 71),(R Z6062 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2830,(R Z7354 u28 28),Z2830,Z2830⟩⟩,⟨⟨(R u65 Z418 65),(R Z4070 u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1174 71),(R Z5394 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 (R u100 Z2282 100) 108),Z6438,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨(R u57 Z2945 57),(R Z7768 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z599,Z4585,Z599,Z599⟩,⟨(R u1 Z1666 1),(R Z5638 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2463,(R Z6846 u28 28),Z2463,Z2463⟩,(R u126 Z3292 126)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3613,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z799,(R Z4872 u107 107),Z799,Z799⟩,⟨Z1902,Z5838,Z1902,Z1902⟩,⟨Z2694,Z7182,Z2694,Z2694⟩⟩,⟨⟨(R u7 Z306 7),Z3805,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1015 84),Z5035,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z2058,Z6174,Z2058,Z2058⟩,⟨Z2855,Z7459,Z2855,Z2855⟩⟩,⟨⟨Z467,(R Z4286 u90 90),Z467,Z467⟩,⟨(R u57 Z1244 57),(R Z5410 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2332,(R Z6550 u28 28),Z2332,Z2332⟩,(R u57 Z3020 57)⟩,⟨⟨(R u30 Z655 30),Z4639,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1730,Z5713,Z1730,Z1730⟩,⟨(R u108 Z2499 108),Z6893,(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3665,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z847 65),Z4891,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5862,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u84 Z2710 84),Z7220,(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨(R u71 Z331 71),Z3835,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u93 Z1067 93),(R (R Z5350 u90 90) u96 96),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u57 Z2086 57),Z6242,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2876,(R Z7596 u28 28),Z2876,Z2876⟩⟩,⟨⟨(R Z518 u27 27),(R Z4429 u96 96),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u91 (R Z1390 u89 89) 91),(R Z5606 u96 96),(R u91 (R Z1390 u89 89) 91),(R u91 (R Z1390 u89 89) 91)⟩,⟨(R u126 Z2393 126),Z6702,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3102⟩,⟨⟨Z693,(R Z4742 u107 107),Z693,Z693⟩,⟨(R u100 Z1753 100),Z5744,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u121 Z2547 121),Z6920,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3386⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3713,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u86 Z909 86),(R Z4946 u90 90),(R u86 Z909 86),(R u86 Z909 86)⟩,⟨Z1977,Z5986,Z1977,Z1977⟩,⟨(R Z2767 u125 125),Z7273,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z363 71),Z3883,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1137 7),(R Z5378 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z6362 u28 28),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z2912,Z7703,Z2912,Z2912⟩⟩,⟨⟨Z574,(R Z4459 u96 96),Z574,Z574⟩,⟨(R Z1578 u27 27),(R (R Z5622 u96 96) u107 107),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2423,Z6761,Z2423,Z2423⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u7 Z723 7),(R Z4795 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1797 100),Z5777,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2612,(R Z6996 u28 28),Z2612,Z2612⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3524,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z776,Z4857,Z776,Z776⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z5810 u107 107),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨Z2663,Z7104,Z2663,Z2663⟩⟩,⟨⟨Z286,Z3778,Z286,Z286⟩,⟨(R u84 Z1003 84),Z5015,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u71 Z2023 71),Z6110,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2836,(R Z7413 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R u65 Z431 65),Z4107,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1203 u20 20) u22 22),(R Z5398 u90 90),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R u108 (R u100 Z2288 100) 108),Z6486,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u121 Z2949 121),Z7831,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z625 u29 29),(R Z4598 u107 107),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u65 Z1694 65),(R Z5642 u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u108 Z2481 108),Z6867,(R u108 Z2481 108),(R u108 Z2481 108)⟩,(R u126 Z3304 126)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3632,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z807 u96 96),Z4877,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨Z1914,Z5844,Z1914,Z1914⟩,⟨(R u100 Z2698 100),Z7194,(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨(R u7 Z314 7),Z3818,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z1019 84),Z5040,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u100 Z2067 100),Z6190,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2860,(R Z7512 u28 28),Z2860,Z2860⟩⟩,⟨⟨Z484,(R Z4295 u90 90),Z484,Z484⟩,⟨Z1296,(R Z5414 u90 90),Z1296,Z1296⟩,⟨(R Z2342 u125 125),Z6574,(R Z2342 u125 125),(R Z2342 u125 125)⟩,(R u57 Z3032 57)⟩,⟨⟨Z663,Z4671,Z663,Z663⟩,⟨(R Z1736 u36 36),(R Z5718 u107 107),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u57 Z2509 57),Z6898,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3675,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z864,Z4895,Z864,Z864⟩,⟨Z1954,Z5867,Z1954,Z1954⟩,⟨Z2735,Z7231,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z335 7),Z3859,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u86 Z1108 86),(R Z5365 u90 90),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u57 Z2099 57),Z6286,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2885,Z7617,Z2885,Z2885⟩⟩,⟨⟨(R u91 Z531 91),(R (R Z4434 u96 96) u107 107),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u91 (R u84 Z1429 84) 91),(R Z5610 u96 96),(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨Z2404,Z6735,Z2404,Z2404⟩,Z3119⟩,⟨⟨(R Z702 u94 94),Z4747,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1757,(R Z5755 u107 107),Z1757,Z1757⟩,⟨Z2556,Z6940,Z2556,Z2556⟩,Z3413⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3733,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z940 u20 20),(R Z4950 u90 90),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1987 7),Z6002,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2803 126),Z7284,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z3923 u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1145 7),(R (R Z5382 u90 90) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2171,Z6378,Z2171,Z2171⟩,⟨Z2920,(R Z7745 u28 28),Z2920,Z2920⟩⟩,⟨⟨(R u108 Z579 108),(R Z4467 u96 96),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R u93 (R u91 Z1592 91) 93),(R Z5626 u96 96),(R u93 (R u91 Z1592 91) 93),(R u93 (R u91 Z1592 91) 93)⟩,⟨Z2431,(R Z6783 u28 28),Z2431,Z2431⟩,Z3245⟩,⟨⟨(R u71 Z739 71),(R Z4827 u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1847 100),Z5782,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2623,Z7022,Z2623,Z2623⟩,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3548,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z780,Z4863,Z780,Z780⟩,⟨Z1885,(R Z5816 u107 107),Z1885,Z1885⟩,⟨Z2667,(R Z7135 u28 28),Z2667,Z2667⟩⟩,⟨⟨(R u86 Z290 86),Z3787,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u84 Z1007 84),Z5020,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z2044,(R Z6130 u28 28),Z2044,Z2044⟩,⟨Z2846,Z7420,Z2846,Z2846⟩⟩,⟨⟨Z452,(R (R Z4263 u90 90) u96 96),Z452,Z452⟩,⟨(R (R Z1208 u20 20) u22 22),(R Z5402 u90 90),(R (R Z1208 u20 20) u22 22),(R (R Z1208 u20 20) u22 22)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6506,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u93 Z635 93),(R Z4610 u107 107),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u65 Z1701 65),(R Z5646 u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u108 Z2487 108),Z6885,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3642,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z811,Z4882,Z811,Z811⟩,⟨(R Z1922 u69 69),Z5849,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u100 (R u84 Z2702 84) 100),Z7199,(R u100 (R u84 Z2702 84) 100),(R u100 (R u84 Z2702 84) 100)⟩⟩,⟨⟨(R u71 Z319 71),Z3825,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1023,(R (R Z5342 u90 90) u96 96),Z1023,Z1023⟩,⟨Z2071,Z6206,Z2071,Z2071⟩,⟨Z2865,(R Z7578 u28 28),Z2865,Z2865⟩⟩,⟨⟨(R Z490 u90 90),(R Z4303 u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u91 Z1373 91),(R Z5598 u96 96),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u126 Z2377 126),Z6618,(R u126 Z2377 126),(R u126 Z2377 126)⟩,(R u121 Z3055 121)⟩,⟨⟨Z679,Z4711,Z679,Z679⟩,⟨(R u100 Z1741 100),(R Z5723 u107 107),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u57 Z2518 57),Z6904,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3373⟩⟩,⟨⟨⟨Z88,Z3691,Z88,Z88⟩,⟨(R (R Z887 u20 20) u22 22),Z4902,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1963,Z5872,Z1963,Z1963⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7249 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z339 7),Z3863,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u86 Z1121 86),(R Z5370 u90 90),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u121 Z2119 121),(R Z6310 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7631,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z548,(R Z4443 u96 96),Z548,Z548⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5614 u96 96),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2408,Z6745,Z2408,Z2408⟩,(R u126 Z3204 126)⟩,⟨⟨(R u7 Z707 7),(R (R Z4786 u90 90) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1779,(R Z5759 u107 107),Z1779,Z1779⟩,⟨(R (R Z2582 u54 54) u58 58),Z6968,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3425⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3739,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u91 (R u84 Z945 84) 91),(R (R Z4982 u96 96) u107 107),(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨(R u7 Z1995 7),Z6022,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2812 126),Z7292,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z386,(R Z4014 u107 107),Z386,Z386⟩,⟨(R u71 Z1158 71),(R (R Z5386 u90 90) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2200,Z6398,Z2200,Z2200⟩,⟨Z2925,(R Z7753 u28 28),Z2925,Z2925⟩⟩,⟨⟨(R u108 Z585 108),Z4539,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R u91 Z1598 91),(R Z5630 u96 96),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2443,(R Z6808 u28 28),Z2443,Z2443⟩,Z3256⟩,⟨⟨(R u71 Z746 71),(R Z4831 u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1851 100),Z5787,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2635,Z7040,Z2635,Z2635⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3564,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z788,(R Z4868 u107 107),Z788,Z788⟩,⟨Z1897,Z5824,Z1897,Z1897⟩,⟨(R (R Z2689 u20 20) u36 36),Z7160,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨(R Z295 u69 69),Z3799,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u84 Z1011 84),(R Z5026 u107 107),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R Z2053 u36 36),Z6158,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2851,(R Z7448 u28 28),Z2851,Z2851⟩⟩,⟨⟨Z459,(R (R Z4278 u90 90) u107 107),Z459,Z459⟩,⟨(R u86 (R u84 Z1220 84) 86),(R Z5406 u90 90),(R u86 (R u84 Z1220 84) 86),(R u86 (R u84 Z1220 84) 86)⟩,⟨(R Z2321 u61 61),(R Z6534 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R Z647 u69 69),(R Z4619 u107 107),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1712,(R Z5650 u96 96),Z1712,Z1712⟩,⟨(R u108 Z2493 108),Z6889,(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3649,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u1 Z825 1),Z4887,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1928,Z5856,Z1928,Z1928⟩,⟨(R u100 Z2706 100),Z7208,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u71 Z327 71),Z3829,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u93 (R u86 Z1054 86) 93),(R (R Z5346 u90 90) u96 96),(R u93 (R u86 Z1054 86) 93),(R u93 (R u86 Z1054 86) 93)⟩,⟨(R u100 Z2075 100),Z6226,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2872,(R Z7591 u28 28),Z2872,Z2872⟩⟩,⟨⟨Z497,(R Z4311 u90 90),Z497,Z497⟩,⟨(R u91 Z1384 91),(R Z5602 u96 96),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u126 Z2386 126),Z6650,(R u126 Z2386 126),(R u126 Z2386 126)⟩,(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,⟨⟨Z685,Z4730,Z685,Z685⟩,⟨(R u100 Z1749 100),Z5736,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u121 Z2538 121),Z6911,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3380⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3707,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u86 Z897 86),(R Z4942 u90 90),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1971,Z5966,Z1971,Z1971⟩,⟨Z2758,(R Z7256 u28 28),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z343 7),Z3875,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R u86 Z1128 86) u94 94),(R Z5374 u90 90),(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩,⟨Z2136,Z6342,Z2136,Z2136⟩,⟨Z2908,(R Z7692 u28 28),Z2908,Z2908⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4451 u96 96),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z5618 u96 96) u107 107),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2413,Z6753,Z2413,Z2413⟩,Z3211⟩,⟨⟨(R u7 Z716 7),(R Z4791 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1790 u36 36),Z5765,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2607,Z6979,Z2607,Z2607⟩,Z3437⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3756,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u91 Z958 91),(R Z4986 u96 96),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u71 Z2010 71),Z6042,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R u86 Z2818 86) 126),Z7325,(R u126 (R u86 Z2818 86) 126),(R u126 (R u86 Z2818 86) 126)⟩⟩,⟨⟨(R u1 Z395 1),Z4042,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u71 Z1167 71),(R Z5390 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2214 u44 44),Z6418,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2929,(R Z7761 u28 28),Z2929,Z2929⟩⟩,⟨⟨(R u108 Z590 108),Z4558,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u30 Z1620 30),(R Z5634 u96 96),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2451,Z6816,Z2451,Z2451⟩,(R Z3260 u125 125)⟩,⟨⟨Z754,(R Z4835 u96 96),Z754,Z754⟩,⟨(R u100 Z1856 100),(R Z5794 u107 107),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2651,Z7050,Z2651,Z2651⟩,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3517,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z771,Z4853,Z771,Z771⟩,⟨(R u108 (R u100 Z1861 100) 108),(R Z5804 u107 107),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨Z2660,Z7080,Z2660,Z2660⟩⟩,⟨⟨Z269,Z3763,Z269,Z269⟩,⟨(R u84 Z1000 84),Z5008,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u71 Z2019 71),Z6082,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2832,(R Z7357 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R u65 Z422 65),(R Z4071 u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1175 71),(R Z5395 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 (R u100 Z2283 100) 108),Z6442,(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨(R u57 Z2946 57),Z7802,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z620 u29 29),Z4586,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u1 Z1672 1),(R Z5639 u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6854,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,(R u126 Z3293 126)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3616,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z802,(R Z4874 u107 107),Z802,Z802⟩,⟨Z1905,Z5840,Z1905,Z1905⟩,⟨(R u100 Z2695 100),Z7183,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u7 Z308 7),Z3806,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z1016 84),Z5036,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z2059,Z6178,Z2059,Z2059⟩,⟨Z2856,Z7471,Z2856,Z2856⟩⟩,⟨⟨Z473,(R Z4287 u90 90),Z473,Z473⟩,⟨(R (R Z1256 u27 27) u29 29),(R Z5411 u90 90),(R (R Z1256 u27 27) u29 29),(R (R Z1256 u27 27) u29 29)⟩,⟨Z2334,(R Z6558 u28 28),Z2334,Z2334⟩,(R u57 Z3021 57)⟩,⟨⟨Z657,Z4647,Z657,Z657⟩,⟨Z1731,Z5714,Z1731,Z1731⟩,⟨Z2500,Z6894,Z2500,Z2500⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3670,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z849 65),Z4892,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5864,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u100 (R u84 Z2711 84) 100),Z7222,(R u100 (R u84 Z2711 84) 100),(R u100 (R u84 Z2711 84) 100)⟩⟩,⟨⟨(R u71 Z332 71),Z3837,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u86 Z1103 86),(R (R Z5351 u90 90) u96 96),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u57 Z2089 57),Z6250,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2877,Z7612,Z2877,Z2877⟩⟩,⟨⟨(R Z519 u27 27),(R Z4430 u96 96),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u91 (R Z1391 u89 89) 91),(R Z5607 u96 96),(R u91 (R Z1391 u89 89) 91),(R u91 (R Z1391 u89 89) 91)⟩,⟨(R u126 Z2394 126),Z6706,(R u126 Z2394 126),(R u126 Z2394 126)⟩,(R u108 Z3103 108)⟩,⟨⟨Z696,Z4744,Z696,Z696⟩,⟨(R u100 Z1754 100),Z5745,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u121 Z2548 121),(R Z6922 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3388⟩⟩,⟨⟨⟨Z141,Z3716,Z141,Z141⟩,⟨Z917,(R Z4947 u90 90),Z917,Z917⟩,⟨(R u7 Z1981 7),(R Z5990 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2769 u125 125),Z7275,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z364 71),Z3884,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1139 7),(R Z5379 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6366,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z2913,(R Z7736 u28 28),Z2913,Z2913⟩⟩,⟨⟨(R u108 Z576 108),(R Z4462 u96 96),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R (R Z1579 u27 27) u29 29),(R (R Z5623 u96 96) u107 107),(R (R Z1579 u27 27) u29 29),(R (R Z1579 u27 27) u29 29)⟩,⟨Z2425,Z6762,Z2425,Z2425⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u7 Z725 7),(R Z4796 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1817 u107 107),Z5779,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2613,(R Z6998 u28 28),Z2613,Z2613⟩,Z3447⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3545,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z777,Z4858,Z777,Z777⟩,⟨(R u100 Z1867 100),(R Z5811 u107 107),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2664,(R Z7130 u28 28),Z2664,Z2664⟩⟩,⟨⟨(R u86 Z287 86),Z3780,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u84 Z1004 84),Z5016,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2024,Z6114,Z2024,Z2024⟩,⟨Z2838,Z7416,Z2838,Z2838⟩⟩,⟨⟨(R Z436 u89 89),Z4111,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R (R Z1205 u20 20) u22 22),(R Z5399 u90 90),(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨(R u108 (R Z2291 u107 107) 108),(R Z6494 u28 28),(R u108 (R Z2291 u107 107) 108),(R u108 (R Z2291 u107 107) 108)⟩,⟨(R u121 Z2951 121),Z7832,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u93 Z628 93),(R Z4599 u107 107),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u65 Z1695 65),(R Z5643 u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2482,Z6868,Z2482,Z2482⟩,(R Z3315 u96 96)⟩⟩,⟨⟨⟨Z35,Z3633,Z35,Z35⟩,⟨(R Z808 u96 96),Z4878,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R Z1919 u69 69),Z5846,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u84 Z2699 84),Z7195,(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨(R u7 Z315 7),Z3821,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1020 84),Z5041,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u100 Z2068 100),(R Z6194 u28 28),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2862,(R Z7526 u28 28),Z2862,Z2862⟩⟩,⟨⟨(R Z487 u90 90),(R Z4297 u90 90),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R u30 Z1305 30),(R Z5415 u90 90),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R Z2344 u125 125),Z6582,(R Z2344 u125 125),(R Z2344 u125 125)⟩,(R u121 Z3045 121)⟩,⟨⟨(R u30 Z664 30),Z4679,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R Z1738 u36 36),(R Z5719 u107 107),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u57 Z2512 57),Z6899,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3677,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z873,Z4897,Z873,Z873⟩,⟨Z1957,Z5868,Z1957,Z1957⟩,⟨(R (R Z2740 u54 54) u61 61),Z7237,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z336 7),Z3860,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u86 Z1112 86),(R Z5366 u90 90),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u57 Z2102 57),Z6294,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2888,Z7620,Z2888,Z2888⟩⟩,⟨⟨(R Z541 u107 107),(R Z4438 u96 96),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u93 Z1487 93),(R Z5611 u96 96),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2405,Z6737,Z2405,Z2405⟩,(R u126 Z3200 126)⟩,⟨⟨(R Z703 u94 94),Z4748,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1758,(R Z5756 u107 107),Z1758,Z1758⟩,⟨Z2560,Z6944,Z2560,Z2560⟩,Z3415⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3735,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R (R Z941 u20 20) u27 27),(R Z4951 u90 90),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨(R u7 Z1990 7),Z6006,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2806 126),Z7285,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z368 71),(R Z3986 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1146 7),(R (R Z5383 u90 90) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 Z2175 108),Z6382,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z2921,(R Z7747 u28 28),Z2921,Z2921⟩⟩,⟨⟨(R u108 Z581 108),Z4523,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u93 Z1594 93),(R Z5627 u96 96),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2435,Z6790,Z2435,Z2435⟩,Z3247⟩,⟨⟨(R u71 Z740 71),(R Z4828 u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u100 Z1848 100),Z5783,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2629,Z7024,Z2629,Z2629⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3550,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z782,Z4865,Z782,Z782⟩,⟨Z1893,Z5818,Z1893,Z1893⟩,⟨Z2668,Z7143,Z2668,Z2668⟩⟩,⟨⟨Z291,Z3789,Z291,Z291⟩,⟨(R u84 Z1008 84),(R Z5021 u107 107),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2045,Z6134,Z2045,Z2045⟩,⟨Z2847,(R Z7434 u28 28),Z2847,Z2847⟩⟩,⟨⟨Z453,(R Z4271 u90 90),Z453,Z453⟩,⟨(R u86 (R u84 Z1209 84) 86),(R Z5403 u90 90),(R u86 (R u84 Z1209 84) 86),(R u86 (R u84 Z1209 84) 86)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6514,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u93 Z637 93),(R Z4611 u107 107),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u65 Z1703 65),(R Z5647 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2488,Z6886,Z2488,Z2488⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3644,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z814 1),Z4883,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1923 u69 69),Z5851,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2703,Z7200,Z2703,Z2703⟩⟩,⟨⟨(R u71 Z320 71),Z3826,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1044 u22 22) u29 29),(R (R (R Z5343 u90 90) u96 96) u107 107),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨Z2072,Z6210,Z2072,Z2072⟩,⟨Z2866,(R Z7588 u28 28),Z2866,Z2866⟩⟩,⟨⟨(R Z491 u90 90),(R Z4306 u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u91 Z1374 91),(R (R Z5599 u96 96) u107 107),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u126 Z2380 126),Z6622,(R u126 Z2380 126),(R u126 Z2380 126)⟩,(R u121 (R u91 Z3057 91) 121)⟩,⟨⟨Z680,Z4721,Z680,Z680⟩,⟨Z1743,Z5728,Z1743,Z1743⟩,⟨(R u57 Z2521 57),Z6905,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3375⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3692,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z890 u20 20) u22 22),Z4903,(R (R Z890 u20 20) u22 22),(R (R Z890 u20 20) u22 22)⟩,⟨Z1965,Z5954,Z1965,Z1965⟩,⟨(R Z2745 u61 61),(R Z7252 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z340 7),Z3864,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R u86 Z1124 86) u94 94),(R Z5371 u90 90),(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩,⟨(R u121 Z2126 121),Z6322,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z7647 u28 28),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z551,(R Z4445 u96 96),Z551,Z551⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R Z5615 u96 96),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨Z2409,Z6746,Z2409,Z2409⟩,(R u126 Z3205 126)⟩,⟨⟨(R u7 Z710 7),(R Z4788 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1782,Z5762,Z1782,Z1782⟩,⟨(R Z2584 u58 58),(R Z6972 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3427⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z3750,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u84 Z947 84),(R Z4983 u96 96),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1996 7),Z6026,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u86 Z2813 86) 126),Z7301,(R u126 (R u86 Z2813 86) 126),(R u126 (R u86 Z2813 86) 126)⟩⟩,⟨⟨Z387,(R Z4015 u107 107),Z387,Z387⟩,⟨(R u71 Z1161 71),(R (R Z5387 u90 90) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2207,Z6406,Z2207,Z2207⟩,⟨Z2926,(R Z7754 u28 28),Z2926,Z2926⟩⟩,⟨⟨(R u108 Z587 108),Z4543,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u30 Z1608 30),(R Z5631 u96 96),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R Z2448 u107 107),Z6811,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3257⟩,⟨⟨(R u71 Z748 71),(R Z4832 u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z5788,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2640,Z7042,Z2640,Z2640⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3609,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z791,(R Z4869 u107 107),Z791,Z791⟩,⟨Z1898,Z5825,Z1898,Z1898⟩,⟨(R (R Z2690 u20 20) u36 36),Z7164,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩⟩,⟨⟨(R u7 Z302 7),Z3800,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u84 Z1012 84),(R Z5028 u107 107),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R Z2055 u36 36),Z6162,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2852,(R Z7450 u28 28),Z2852,Z2852⟩⟩,⟨⟨Z461,(R (R Z4279 u90 90) u107 107),Z461,Z461⟩,⟨(R u86 (R u84 Z1221 84) 86),(R Z5407 u90 90),(R u86 (R u84 Z1221 84) 86),(R u86 (R u84 Z1221 84) 86)⟩,⟨Z2323,(R Z6538 u28 28),Z2323,Z2323⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z652,Z4623,Z652,Z652⟩,⟨Z1718,(R Z5651 u96 96),Z1718,Z1718⟩,⟨Z2495,Z6890,Z2495,Z2495⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3651,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u1 Z827 1),Z4888,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1931,Z5857,Z1931,Z1931⟩,⟨(R u84 Z2707 84),Z7210,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u71 Z328 71),Z3830,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u86 Z1056 86),(R (R Z5347 u90 90) u96 96),(R u86 Z1056 86),(R u86 Z1056 86)⟩,⟨Z2076,Z6230,Z2076,Z2076⟩,⟨Z2873,(R Z7592 u28 28),Z2873,Z2873⟩⟩,⟨⟨Z500,(R Z4425 u96 96),Z500,Z500⟩,⟨(R u91 Z1386 91),(R Z5603 u96 96),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u126 Z2388 126),Z6666,(R u126 Z2388 126),(R u126 Z2388 126)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨Z687,(R Z4735 u90 90),Z687,Z687⟩,⟨(R u100 Z1750 100),Z5738,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u121 Z2541 121),Z6912,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3382⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3708,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u86 (R u84 Z902 84) 86),(R (R Z4943 u90 90) u107 107),(R u86 (R u84 Z902 84) 86),(R u86 (R u84 Z902 84) 86)⟩,⟨Z1974,Z5970,Z1974,Z1974⟩,⟨Z2761,Z7266,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z344 7),Z3880,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1129,(R Z5375 u90 90),Z1129,Z1129⟩,⟨Z2145,Z6350,Z2145,Z2145⟩,⟨Z2909,(R Z7694 u28 28),Z2909,Z2909⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4454 u96 96),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1553,(R (R Z5619 u96 96) u107 107),Z1553,Z1553⟩,⟨Z2414,(R Z6754 u28 28),Z2414,Z2414⟩,Z3231⟩,⟨⟨(R u7 Z719 7),(R Z4792 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1791,Z5766,Z1791,Z1791⟩,⟨Z2608,Z6980,Z2608,Z2608⟩,Z3441⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3758,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u91 Z961 91),(R Z4987 u96 96),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u71 Z2012 71),Z6046,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2825,Z7329,Z2825,Z2825⟩⟩,⟨⟨(R u1 Z398 1),Z4046,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1169 71),(R Z5391 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 (R u100 Z2279 100) 108),Z6422,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨Z2930,(R Z7762 u28 28),Z2930,Z2930⟩⟩,⟨⟨(R u108 Z591 108),Z4570,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5635 u96 96),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2452 u107 107),(R Z6840 u28 28),(R Z2452 u107 107),(R Z2452 u107 107)⟩,(R Z3261 u125 125)⟩,⟨⟨Z758,(R Z4836 u96 96),Z758,Z758⟩,⟨(R u100 Z1857 100),(R Z5797 u107 107),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2655,Z7051,Z2655,Z2655⟩,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3519,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z774,Z4854,Z774,Z774⟩,⟨(R u108 (R u100 Z1862 100) 108),(R Z5805 u107 107),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨Z2661,(R Z7097 u28 28),Z2661,Z2661⟩⟩,⟨⟨(R Z270 u22 22),Z3775,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u84 Z1001 84),Z5009,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u71 Z2021 71),Z6094,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2833,Z7398,Z2833,Z2833⟩⟩,⟨⟨(R u65 Z424 65),Z4079,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1182,(R Z5396 u90 90),Z1182,Z1182⟩,⟨(R u108 (R u100 Z2285 100) 108),Z6446,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u57 Z2947 57),Z7826,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z621,(R Z4590 u107 107),Z621,Z621⟩,⟨(R u65 Z1689 65),(R Z5640 u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6861,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,(R u126 Z3301 126)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3619,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z805 u96 96),(R Z4875 u107 107),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1908,Z5841,Z1908,Z1908⟩,⟨(R u84 Z2696 84),Z7189,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u7 Z309 7),Z3808,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1017 84),Z5037,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u100 Z2061 100),Z6182,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2857,Z7481,Z2857,Z2857⟩⟩,⟨⟨Z477,(R Z4291 u90 90),Z477,Z477⟩,⟨(R u30 Z1293 30),(R Z5412 u90 90),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2336,(R Z6562 u28 28),Z2336,Z2336⟩,(R u57 Z3029 57)⟩,⟨⟨(R u30 Z658 30),Z4659,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R Z1734 u36 36),Z5715,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2504,Z6895,Z2504,Z2504⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3671,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z853 65),Z4893,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1951,Z5865,Z1951,Z1951⟩,⟨(R u100 (R u84 Z2712 84) 100),Z7224,(R u100 (R u84 Z2712 84) 100),(R u100 (R u84 Z2712 84) 100)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3854,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u86 Z1105 86),(R Z5363 u90 90),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u57 Z2091 57),(R Z6254 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2878,Z7613,Z2878,Z2878⟩⟩,⟨⟨(R u91 Z522 91),(R Z4431 u96 96),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u91 (R Z1393 u89 89) 91),(R (R Z5608 u96 96) u107 107),(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,⟨Z2401,Z6710,Z2401,Z2401⟩,(R u108 Z3114 108)⟩,⟨⟨(R Z699 u94 94),Z4745,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1755,Z5750,Z1755,Z1755⟩,⟨(R u121 Z2550 121),Z6926,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3390⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3719,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z930,(R Z4948 u90 90),Z930,Z930⟩,⟨(R u7 Z1984 7),Z5994,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2770 u125 125),Z7278,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z365 71),Z3885,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1141 7),(R Z5380 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6370,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z2914,(R Z7742 u28 28),Z2914,Z2914⟩⟩,⟨⟨Z577,(R Z4463 u96 96),Z577,Z577⟩,⟨(R u93 (R u91 Z1590 91) 93),(R (R Z5624 u96 96) u107 107),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨Z2429,Z6763,Z2429,Z2429⟩,Z3242⟩,⟨⟨(R u71 Z733 71),(R Z4797 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1845 100),Z5780,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2619,(R Z6999 u28 28),Z2619,Z2619⟩,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3546,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z778,Z4861,Z778,Z778⟩,⟨Z1871,(R Z5812 u107 107),Z1871,Z1871⟩,⟨Z2665,(R Z7132 u28 28),Z2665,Z2665⟩⟩,⟨⟨Z288,Z3782,Z288,Z288⟩,⟨(R u84 Z1005 84),Z5018,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z2030,Z6118,Z2030,Z2030⟩,⟨Z2842,Z7417,Z2842,Z2842⟩⟩,⟨⟨Z440,(R (R Z4261 u90 90) u96 96),Z440,Z440⟩,⟨(R Z1206 u22 22),(R Z5400 u90 90),(R Z1206 u22 22),(R Z1206 u22 22)⟩,⟨Z2295,Z6498,Z2295,Z2295⟩,⟨(R u121 Z2952 121),Z7852,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u93 Z631 93),(R Z4602 u107 107),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u65 Z1698 65),(R Z5644 u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u108 Z2485 108),Z6876,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3635,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z809 u96 96),Z4879,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R Z1920 u69 69),Z5847,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u100 Z2700 100),Z7196,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u7 Z316 7),Z3823,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1021 84),Z5044,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u100 Z2069 100),Z6198,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2863,(R Z7530 u28 28),Z2863,Z2863⟩⟩,⟨⟨Z488,(R Z4298 u90 90),Z488,Z488⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5416 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2345 u125 125),Z6590,(R Z2345 u125 125),(R Z2345 u125 125)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u30 Z666 30),Z4683,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u100 Z1739 100),(R Z5721 u107 107),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u57 Z2515 57),Z6900,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3689,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z885 u20 20) u22 22),Z4899,(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z1959,Z5869,Z1959,Z1959⟩,⟨(R (R Z2741 u54 54) u61 61),Z7241,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z337 7),Z3861,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u86 Z1114 86),(R Z5367 u90 90),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u121 Z2115 121),Z6298,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2897,Z7624,Z2897,Z2897⟩⟩,⟨⟨Z546,(R Z4439 u96 96),Z546,Z546⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R Z5612 u96 96),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨Z2406,(R Z6738 u28 28),Z2406,Z2406⟩,(R u126 Z3201 126)⟩,⟨⟨(R Z704 u94 94),Z4749,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1763,(R Z5757 u107 107),Z1763,Z1763⟩,⟨Z2576,(R Z6961 u28 28),Z2576,Z2576⟩,Z3422⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3737,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R (R Z942 u20 20) u27 27),(R Z4980 u96 96),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨(R u7 Z1992 7),Z6010,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u86 Z2807 86) 126),Z7286,(R u126 (R u86 Z2807 86) 126),(R u126 (R u86 Z2807 86) 126)⟩⟩,⟨⟨(R u71 Z369 71),(R Z3998 u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1148 7),(R (R Z5384 u90 90) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 Z2177 108),Z6390,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z2922,(R Z7749 u28 28),Z2922,Z2922⟩⟩,⟨⟨(R u108 Z582 108),Z4527,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R u93 Z1595 93),(R Z5628 u96 96),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2437,Z6791,Z2437,Z2437⟩,Z3254⟩,⟨⟨(R u71 Z742 71),(R (R Z4829 u96 96) u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u108 (R u100 Z1849 100) 108),Z5785,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨Z2632,Z7025,Z2632,Z2632⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3551,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z783,Z4866,Z783,Z783⟩,⟨Z1894,Z5819,Z1894,Z1894⟩,⟨Z2671,Z7149,Z2671,Z2671⟩⟩,⟨⟨(R u86 Z292 86),Z3793,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R u84 Z1009 84),(R Z5022 u107 107),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z2050,Z6142,Z2050,Z2050⟩,⟨Z2848,Z7442,Z2848,Z2848⟩⟩,⟨⟨Z455,(R Z4274 u90 90),Z455,Z455⟩,⟨(R u86 Z1212 86),(R Z5404 u90 90),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6522,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,(R (R u121 (R Z2964 u89 89) 121) u125 125)⟩,⟨⟨(R u93 Z641 93),(R Z4614 u107 107),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u65 Z1704 65),(R Z5648 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2489,Z6887,Z2489,Z2489⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3645,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u1 Z817 1),Z4884,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1924,Z5852,Z1924,Z1924⟩,⟨(R u100 Z2704 100),Z7201,(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨(R u71 Z321 71),Z3827,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1049 u29 29),(R (R Z5344 u90 90) u96 96),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u100 Z2073 100),Z6214,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2868,(R Z7589 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R Z492 u90 90),(R Z4307 u90 90),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R u91 Z1375 91),(R Z5600 u96 96),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u126 Z2382 126),Z6634,(R u126 Z2382 126),(R u126 Z2382 126)⟩,(R u121 (R u91 Z3059 91) 121)⟩,⟨⟨Z682,Z4723,Z682,Z682⟩,⟨Z1744,Z5734,Z1744,Z1744⟩,⟨(R u57 Z2522 57),Z6909,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3376⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3694,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u86 (R u84 Z891 84) 86),(R (R Z4939 u90 90) u96 96),(R u86 (R u84 Z891 84) 86),(R u86 (R u84 Z891 84) 86)⟩,⟨Z1966,Z5958,Z1966,Z1966⟩,⟨Z2748,(R Z7254 u28 28),Z2748,Z2748⟩⟩,⟨⟨(R u7 Z341 7),Z3866,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R u86 Z1126 86) u94 94),(R Z5372 u90 90),(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,⟨(R u121 Z2128 121),Z6330,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2905,Z7676,Z2905,Z2905⟩⟩,⟨⟨Z557,(R Z4447 u96 96),Z557,Z557⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5616 u96 96),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2411,Z6749,Z2411,Z2411⟩,(R u126 Z3207 126)⟩,⟨⟨(R u7 Z713 7),(R Z4789 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1787 u36 36),Z5763,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6976,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3428⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z3753,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u91 (R u84 Z948 84) 91),(R Z4984 u96 96),(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨(R u7 Z1997 7),Z6030,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2815 126),Z7314,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4023,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1163 71),(R (R Z5388 u90 90) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2210 u44 44),(R Z6410 u28 28),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2927,(R Z7756 u28 28),Z2927,Z2927⟩⟩,⟨⟨(R u108 Z588 108),Z4551,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u30 Z1609 30),(R Z5632 u96 96),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R Z2449 u107 107),Z6813,(R Z2449 u107 107),(R Z2449 u107 107)⟩,(R Z3258 u125 125)⟩,⟨⟨(R u71 Z749 71),(R Z4833 u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z5791 u107 107),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2644,(R Z7043 u28 28),Z2644,Z2644⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3610,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z795,(R Z4870 u107 107),Z795,Z795⟩,⟨Z1899,Z5831,Z1899,Z1899⟩,⟨(R (R Z2691 u20 20) u36 36),Z7175,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨(R u7 Z304 7),Z3801,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1013 84),Z5029,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z2056 u36 36),Z6166,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z2853,(R Z7451 u28 28),Z2853,Z2853⟩⟩,⟨⟨Z462,(R Z4282 u90 90),Z462,Z462⟩,⟨(R u86 Z1224 86),(R Z5408 u90 90),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2325,(R Z6542 u28 28),Z2325,Z2325⟩,Z3018⟩,⟨⟨Z653,Z4627,Z653,Z653⟩,⟨Z1720,(R Z5652 u96 96),Z1720,Z1720⟩,⟨(R u108 Z2497 108),(R Z6891 u28 28),(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3661,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z840 65),Z4889,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1937,Z5860,Z1937,Z1937⟩,⟨(R u100 (R u84 Z2708 84) 100),Z7213,(R u100 (R u84 Z2708 84) 100),(R u100 (R u84 Z2708 84) 100)⟩⟩,⟨⟨(R u71 Z329 71),Z3831,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u93 (R u86 Z1058 86) 93),(R (R Z5348 u90 90) u96 96),(R u93 (R u86 Z1058 86) 93),(R u93 (R u86 Z1058 86) 93)⟩,⟨Z2080,Z6234,Z2080,Z2080⟩,⟨Z2874,(R Z7594 u28 28),Z2874,Z2874⟩⟩,⟨⟨(R Z514 u27 27),(R Z4426 u96 96),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u91 (R Z1388 u89 89) 91),(R Z5604 u96 96),(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,⟨(R u126 Z2390 126),Z6682,(R u126 Z2390 126),(R u126 Z2390 126)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z689,(R Z4738 u96 96),Z689,Z689⟩,⟨(R u100 Z1751 100),Z5740,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u121 Z2542 121),Z6915,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3384⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3710,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u86 (R u84 Z903 84) 86),(R Z4944 u90 90),(R u86 (R u84 Z903 84) 86),(R u86 (R u84 Z903 84) 86)⟩,⟨Z1975,Z5974,Z1975,Z1975⟩,⟨Z2764,Z7267,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z361 71),Z3881,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1132 7),(R Z5376 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6354,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z2910,(R Z7695 u28 28),Z2910,Z2910⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4455 u96 96),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1562,(R (R Z5620 u96 96) u107 107),Z1562,Z1562⟩,⟨Z2418,Z6755,Z2418,Z2418⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u7 Z720 7),(R Z4793 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1792 100),Z5774,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2610,Z6986,Z2610,Z2610⟩,Z3443⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3759,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z997 84),(R Z4988 u96 96),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u71 Z2013 71),Z6050,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2826,Z7337,Z2826,Z2826⟩⟩,⟨⟨(R u1 Z401 1),(R Z4058 u90 90),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u71 Z1171 71),(R Z5392 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 Z2280 108),Z6426,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u57 Z2939 57),(R Z7766 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u108 Z592 108),Z4575,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1659,(R Z5636 u96 96),Z1659,Z1659⟩,⟨(R Z2453 u107 107),(R Z6843 u28 28),(R Z2453 u107 107),(R Z2453 u107 107)⟩,(R Z3263 u125 125)⟩,⟨⟨Z764,(R Z4837 u96 96),Z764,Z764⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z5798 u107 107),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2656,Z7069,Z2656,Z2656⟩,Z3503⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39048 ok39048)
