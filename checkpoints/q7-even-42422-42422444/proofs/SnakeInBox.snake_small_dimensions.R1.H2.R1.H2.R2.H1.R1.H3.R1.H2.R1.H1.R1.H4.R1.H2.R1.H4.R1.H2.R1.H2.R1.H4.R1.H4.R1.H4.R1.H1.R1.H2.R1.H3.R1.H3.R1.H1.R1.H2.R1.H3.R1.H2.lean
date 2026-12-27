import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s34017 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3424599) (lf 155653) (lf 155653)) (node (lf 88253503491431971867082756) (lf 9371981909726180720680) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15503777987) (lf 1103463281693196296) (lf 15503777987) (lf 15503777987)) (node (lf 131407143526599) (lf 7969885249331675054128) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1155085) (lf 819754097288069172) (lf 1155085) (lf 1155085)) (node (lf 96768366002340) (lf 8855355988668131672116) (lf 96768366002340) (lf 96768366002340)) (node (lf 6375989323) (lf 1103490771094913056) (lf 6375989323) (lf 6375989323)) (lf 132507192058063)) (node (node (lf 14161240211) (lf 9150359765465805717532) (lf 14161240211) (lf 14161240211)) (node (lf 62125695672361) (lf 9371909859828724056118) (lf 62125695672361) (lf 62125695672361)) (node (lf 1761367) (lf 134705073422430) (lf 1761367) (lf 1761367)) (lf 17114800375)) (node (node (lf 12550660251) (lf 6715389554328785485864) (lf 12550660251) (lf 12550660251)) (node (lf 104466155389082) (lf 9371909876321398472788) (lf 104466155389082) (lf 104466155389082)) (node (lf 123710025162959) (lf 7305766419586253045782) (lf 123710025162959) (lf 123710025162959)) (lf 3326221))) (node (node (node (lf 1597575) (lf 3309929) (lf 1597575) (lf 1597575)) (node (lf 125905692565637) (lf 8264961094718503436332) (lf 125905692565637) (lf 125905692565637)) (node (lf 118761216065732) (lf 1103463281961631756) (lf 118761216065732) (lf 118761216065732)) (node (lf 66528037642343) (lf 999907975907491910) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 918828892453707908) (lf 1035927976698888203) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 129204361715875) (lf 9150548929844295155764) (lf 129204361715875) (lf 129204361715875)) (node (lf 1712209) (lf 134701181108260) (lf 1712209) (lf 1712209)) (lf 9372022478413690945710)) (node (node (lf 12147925125) (lf 7896026204447548293148) (lf 12147925125) (lf 12147925125)) (node (lf 1080961228892078224) (lf 9150639002936354357302) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 9076770979996205891734) (lf 7305586270103599759372) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1153058410315284696)) (node (node (lf 87971467526284) (lf 9371756729744811786280) (lf 87971467526284) (lf 87971467526284)) (node (lf 1144019321196298398) (lf 9150639019429028773972) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 53332287299617) (lf 7453250302382673575962) (lf 53332287299617) (lf 53332287299617)) (lf 3244321))) (node (node (node (lf 10000375941) (lf 3424627) (lf 10000375941) (lf 10000375941)) (node (lf 127005338443943) (lf 9371900847131911159852) (lf 127005338443943) (lf 127005338443943)) (node (lf 15772278987) (lf 1103512759985618956) (lf 15772278987) (lf 15772278987)) (lf 131407546245323)) (node (node (lf 927837191354318982) (lf 1117010363385823243) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1351106279510409228) (lf 9371981916323250487348) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 123709085556881) (lf 1103490772168654896) (lf 123709085556881) (lf 123709085556881)) (lf 1153054011731837136)) (node (node (lf 12282224791) (lf 8633995046589074866204) (lf 12282224791) (lf 12282224791)) (node (lf 4228309015) (lf 9371972912422530613306) (lf 4228309015) (lf 4228309015)) (node (lf 15101272277) (lf 8781623033578455236620) (lf 15101272277) (lf 15101272277)) (lf 141304358756543)) (node (node (lf 14966579355) (lf 7822338313941447966760) (lf 14966579355) (lf 14966579355)) (node (lf 13624729795) (lf 9150666042126304673878) (lf 13624729795) (lf 13624729795)) (node (lf 15504023779) (lf 972865487422292000) (lf 15504023779) (lf 15504023779)) (lf 3244337))) (node (node (node (lf 9740061023700435124228) (lf 3473791) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 57727112241161) (lf 8486322028001467220020) (lf 57727112241161) (lf 57727112241161)) (node (lf 130305886871749) (lf 1103475377260806166) (lf 130305886871749) (lf 130305886871749)) (lf 15906676941)) (node (node (lf 10805715081) (lf 7527028272577902870556) (lf 10805715081) (lf 10805715081)) (node (lf 4228243495) (lf 8633995060882726027318) (lf 4228243495) (lf 4228243495)) (node (lf 1728707) (lf 1103512763743715396) (lf 1728707) (lf 1728707)) (lf 135256306630866)) (node (node (lf 87970997764232) (lf 8634085118581622439964) (lf 87970997764232) (lf 87970997764232)) (node (lf 991287) (lf 8486511192379956658252) (lf 991287) (lf 991287)) (node (lf 14899822746) (lf 7453205264187376533526) (lf 14899822746) (lf 14899822746)) (lf 3187075)) (node (node (lf 1335331) (lf 8855401018067335692328) (lf 1335331) (lf 1335331)) (node (lf 15369609413) (lf 9372063005305799114848) (lf 15369609413) (lf 15369609413)) (node (lf 130307497681093) (lf 7969885243834116915238) (lf 130307497681093) (lf 130307497681093)) (lf 3227975)))) (node (node (node (node (lf 155659) (lf 3375461) (lf 155659) (lf 155659)) (node (lf 125905424130211) (lf 9372026945722454507560) (lf 125905424130211) (lf 125905424130211)) (node (lf 127008023044291) (lf 1103472077786349576) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805726941351) (lf 972874283515314224) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 81000834017446539126980612) (lf 1008905281637974068) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 96768365985928) (lf 8265096207105371308084) (lf 96768365985928) (lf 96768365985928)) (node (lf 7449862223) (lf 1103503965234642976) (lf 7449862223) (lf 7449862223)) (lf 140203773485287)) (node (node (lf 46732801122309) (lf 7822230220953321111580) (lf 46732801122309) (lf 46732801122309)) (node (lf 97318524526761) (lf 8855446061760190873654) (lf 97318524526761) (lf 97318524526761)) (node (lf 52232641372183) (lf 6125057697579801018376) (lf 52232641372183) (lf 52232641372183)) (lf 17114783975)) (node (node (lf 18143888236565) (lf 8855211866882985787432) (lf 18143888236565) (lf 18143888236565)) (node (lf 8523341879) (lf 8855446078252865290324) (lf 8523341879) (lf 8523341879)) (node (lf 14967038159) (lf 7453376400973216923670) (lf 14967038159) (lf 14967038159)) (lf 3260687))) (node (node (node (lf 873787397950718084) (lf 3441003) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412490009117514285188) (lf 9371765739143089799212) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 118761216065672) (lf 1103472078054785036) (lf 118761216065672) (lf 118761216065672)) (node (lf 62129454227497) (lf 8781623067663315697738) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 647199) (lf 1035930175722176523) (lf 647199) (lf 647199)) (node (lf 1053937981860438178) (lf 8634085131775761973300) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 12396716465226540220432) (lf 1103490771497566246) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 62129856716849)) (node (node (lf 117108525670533) (lf 8855256896282189807644) (lf 117108525670533) (lf 117108525670533)) (node (lf 1482805) (lf 7896125300132025040954) (lf 1482805) (lf 1482805)) (node (lf 53332287348821) (lf 720652913172807692) (lf 53332287348821) (lf 53332287348821)) (lf 2105581)) (node (node (lf 4228128799) (lf 7896026211044618059816) (lf 4228128799) (lf 4228128799)) (node (lf 516129) (lf 9372062998708729348180) (lf 516129) (lf 516129)) (node (lf 141302345490593) (lf 8781559990880253329434) (lf 141302345490593) (lf 141302345490593)) (lf 3260709))) (node (node (node (lf 13221666949) (lf 3408249) (lf 13221666949) (lf 13221666949)) (node (lf 127005875364007) (lf 8855464070661142249516) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388921925) (lf 1103473178103300116) (lf 44535388921925) (lf 44535388921925)) (lf 1071986469458690250)) (node (node (lf 3288473613) (lf 1144037459715145824) (lf 3288473613) (lf 3288473613)) (node (lf 130303739125901) (lf 9150666023434607001652) (lf 130303739125901) (lf 130303739125901)) (node (lf 16174948497) (lf 1103512762401538096) (lf 16174948497) (lf 16174948497)) (lf 1153054011731607728)) (node (node (lf 118209782145171) (lf 7896161312436369653788) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802505322663) (lf 8265096220299510841420) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777877) (lf 891794097059708948) (lf 1777877) (lf 1777877)) (lf 140203773386943)) (node (node (lf 1318945) (lf 9150503887250951602216) (lf 1318945) (lf 1318945)) (node (lf 15235375299) (lf 8855464099248444571744) (lf 15235375299) (lf 15235375299)) (node (lf 15772475619) (lf 747687705076613156) (lf 15772475619) (lf 15772475619)) (lf 3359035))) (node (node (node (lf 1188972292932182022) (lf 810733703893778460) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 7046766629) (lf 9371765743541136310324) (lf 7046766629) (lf 7046766629)) (node (lf 130306155323533) (lf 134700241584150) (lf 130306155323533) (lf 130306155323533)) (lf 1957999)) (node (node (lf 14027071633) (lf 8412471988117571960860) (lf 14027071633) (lf 14027071633)) (node (lf 11879702695) (lf 8412670160794827784246) (lf 11879702695) (lf 11879702695)) (node (lf 5973385285) (lf 1103512763877933126) (lf 5973385285) (lf 5973385285)) (lf 2007221)) (node (node (lf 118757994446984) (lf 9150611967044938924060) (lf 118757994446984) (lf 118757994446984)) (node (lf 8120606761) (lf 9371954907919625748556) (lf 8120606761) (lf 8120606761)) (node (lf 794701) (lf 7010501420816051503126) (lf 794701) (lf 794701)) (lf 3350935)) (node (node (lf 11208532131) (lf 8486511172588747358248) (lf 11208532131) (lf 11208532131)) (node (lf 15369543813) (lf 9150666049822886068324) (lf 15369543813) (lf 15369543813)) (node (lf 1099008066820260036) (lf 8781650069469870669862) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3162443)))) (node (node (node (node (lf 548899) (lf 3506533) (lf 548899) (lf 548899)) (node (lf 99517413531813) (lf 7822230229749414133804) (lf 99517413531813) (lf 99517413531813)) (node (lf 13356277897) (lf 1103486371437723656) (lf 13356277897) (lf 13356277897)) (node (lf 1108016365720846502) (lf 909831585313407038) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 112711552868493) (lf 1053941277911760948) (lf 112711552868493) (lf 112711552868493)) (node (lf 90068884478223274941366282) (lf 8855392017465150701620) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040730831) (lf 1103475378200330276) (lf 16040730831) (lf 16040730831)) (lf 140203773485231)) (node (node (lf 12147925139) (lf 8486313007608072929308) (lf 12147925139) (lf 12147925139)) (node (lf 132503030833321) (lf 8634103147273783115830) (lf 132503030833321) (lf 132503030833321)) (node (lf 119311441748119) (lf 747672311913824264) (lf 119311441748119) (lf 119311441748119)) (lf 16577781943)) (node (node (lf 88521223397525) (lf 7822230227550390878248) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015911309471) (lf 8855464092651374805076) (lf 105015911309471) (lf 105015911309471)) (node (lf 17114587295) (lf 8191264178321450680342) (lf 17114587295) (lf 17114587295)) (lf 3162391))) (node (node (node (lf 4630585349) (lf 3309935) (lf 4630585349) (lf 4630585349)) (node (lf 1368103) (lf 8265060173910305767468) (lf 1368103) (lf 1368103)) (node (lf 99740291179273090748661770) (lf 1103486371706159116) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13282160193960349040680) (lf 1071978764487688286) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1433745) (lf 1008922873824018516) (lf 1433745) (lf 1433745)) (node (lf 1417261) (lf 8486529193584326639668) (lf 1417261) (lf 1417261)) (node (lf 132505178595533) (lf 134701315325990) (lf 132505178595533) (lf 132505178595533)) (lf 1657386792661942320)) (node (node (lf 1237015) (lf 8486340029205837201436) (lf 1237015) (lf 1237015)) (node (lf 1387137825643986964) (lf 8486457139288823463994) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123709622509781) (lf 7969759128750899150860) (lf 123709622509781) (lf 123709622509781)) (lf 69826438225983)) (node (node (lf 4228112407) (lf 8633895973994342301736) (lf 4228112407) (lf 4228112407)) (node (lf 1597507) (lf 9150593984532266614870) (lf 1597507) (lf 1597507)) (node (lf 1013431976446263456) (lf 792721502327144480) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3162411))) (node (node (node (lf 188423) (lf 3539321) (lf 188423) (lf 188423)) (node (lf 8486322024707362447494) (lf 8855491092258906521644) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 42336231399437) (lf 1103492969312894996) (lf 42336231399437) (lf 42336231399437)) (lf 1071985919098699946)) (node (node (lf 5435957257) (lf 1080990361923141643) (lf 5435957257) (lf 5435957257)) (node (lf 1062944631225090188) (lf 8264979114614571089974) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5839167571) (lf 1103500668712976446) (lf 5839167571) (lf 5839167571)) (lf 811059)) (node (node (lf 14563860629) (lf 8634031075386093895708) (lf 14563860629) (lf 14563860629)) (node (lf 135252682399910) (lf 8855392030659290234956) (lf 135252682399910) (lf 135252682399910)) (node (lf 16711950553) (lf 6493947550754970746902) (lf 16711950553) (lf 16711950553)) (lf 1153061708313116862)) (node (node (lf 10805829789) (lf 8486457129393218813992) (lf 10805829789) (lf 10805829789)) (node (lf 11953940561512599404548) (lf 8855473106447699329120) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15772442787) (lf 7674638258362913259556) (lf 15772442787) (lf 15772442787)) (lf 3522875))) (node (node (node (lf 11342585993) (lf 1008892087498440732) (lf 11342585993) (lf 11342585993)) (node (lf 57727649128457) (lf 8486340042399976734772) (lf 57727649128457) (lf 57727649128457)) (node (lf 1062962225558880396) (lf 1103489671180615706) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 69826438324327)) (node (node (lf 1543675923) (lf 9150341751067296202780) (lf 1543675923) (lf 1543675923)) (node (lf 12819226795) (lf 9150539923744552026166) (lf 12819226795) (lf 12819226795)) (node (lf 12544182333624451366932) (lf 1103512764146368586) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 8121147479)) (node (node (lf 10404098780955983101962) (lf 9150620974244193681436) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1414164371814629418) (lf 9150621000632472748108) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 630813) (lf 7010528442413815775254) (lf 630813) (lf 630813)) (lf 3211529)) (node (node (lf 15235080355) (lf 9371954888128416448552) (lf 15235080355) (lf 15235080355)) (node (lf 125908377182341) (lf 9371999958209550696550) (lf 125908377182341) (lf 125908377182341)) (node (lf 1099008066820014244) (lf 8781442906086034505770) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3342667)))) (node (node (node (node (lf 1335429) (lf 3424615) (lf 1335429) (lf 1335429)) (node (lf 125906229469349) (lf 8633886968994110799916) (lf 125906229469349) (lf 125906229469349)) (node (lf 14564335813) (lf 1103500665089097736) (lf 14564335813) (lf 14564335813)) (node (lf 9076870067985174806694) (lf 8781623064364780814404) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 112711552966797) (lf 954863185621057590) (lf 112711552966797) (lf 112711552966797)) (node (lf 102815948431523) (lf 8412679166894570913844) (lf 102815948431523) (lf 102815948431523)) (node (lf 14966972615) (lf 1103492970386636836) (lf 14966972615) (lf 14966972615)) (lf 9372026984762366017710)) (node (node (lf 117110136283283) (lf 9371756723147742019612) (lf 117110136283283) (lf 117110136283283)) (node (lf 1080961229026328744) (lf 8634112154473037873206) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 135804653068487) (lf 972852293282758664) (lf 135804653068487) (lf 135804653068487)) (lf 8121032793)) (node (node (lf 720662262378037388) (lf 8486313014205142695976) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 140200551833775) (lf 8855473099850629562452) (lf 140200551833775) (lf 140200551833775)) (node (lf 1843297) (lf 972859989864153110) (lf 1843297) (lf 1843297)) (lf 3293463))) (node (node (node (lf 9463472261) (lf 3457393) (lf 9463472261) (lf 9463472261)) (node (lf 88859811120682653817520134) (lf 8265096202707324796972) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13758980291) (lf 1103496267310956556) (lf 13758980291) (lf 13758980291)) (lf 1630363545429098570)) (node (node (lf 1695879) (lf 1144030862645379156) (lf 1695879) (lf 1695879)) (node (lf 26941055082509) (lf 9371972909123995729972) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101206733) (lf 1103496269324222506) (lf 15101206733) (lf 15101206733)) (lf 141303419363505)) (node (node (lf 10256777044239291965446) (lf 7822338307344378200092) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1499191) (lf 9150548933142830039098) (lf 1499191) (lf 1499191)) (node (lf 15101272279) (lf 882782499758440460) (lf 15101272279) (lf 15101272279)) (lf 1720444884026638398)) (node (node (lf 12819112095) (lf 7822257249148155150376) (lf 12819112095) (lf 12819112095)) (node (lf 13356277955) (lf 8634112172065223917654) (lf 13356277955) (lf 13356277955)) (node (lf 1859683) (lf 8781505950983259668512) (lf 1859683) (lf 1859683)) (lf 3375405))) (node (node (node (lf 1237127) (lf 3359103) (lf 1237127) (lf 1237127)) (node (lf 57727112241189) (lf 7822239241346715402292) (lf 57727112241189) (lf 57727112241189)) (node (lf 5167947789) (lf 134700107366420) (lf 5167947789) (lf 5167947789)) (lf 15906726061)) (node (node (lf 9731940489) (lf 1117024658043895920) (lf 9731940489) (lf 9731940489)) (node (lf 7449485359) (lf 7822338321638029361206) (lf 7449485359) (lf 7449485359)) (node (lf 14295916691) (lf 1103496271069052996) (lf 14295916691) (lf 14295916691)) (lf 2007251)) (node (node (lf 10805747849) (lf 8265105201110486532124) (lf 10805747849) (lf 10805747849)) (node (lf 450613) (lf 8486466156383682871372) (lf 450613) (lf 450613)) (node (lf 14966939803) (lf 6493974572352735019030) (lf 14966939803) (lf 14966939803)) (lf 17249018097)) (node (node (lf 15100813469) (lf 9371900844932887904296) (lf 15100813469) (lf 15100813469)) (node (lf 117111747289283) (lf 9150639026026098540640) (lf 117111747289283) (lf 117111747289283)) (node (lf 1603338648727339076) (lf 972867686445547556) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3547567))) (node (node (node (lf 106507) (lf 954855489039663144) (lf 106507) (lf 106507)) (node (lf 92919941079177) (lf 8265060178308352278580) (lf 92919941079177) (lf 92919941079177)) (node (lf 5436465223) (lf 1103472079396962336) (lf 5436465223) (lf 5436465223)) (lf 140203907735787)) (node (node (lf 10403094675) (lf 7527046286976412385308) (lf 10403094675) (lf 10403094675)) (node (lf 16040583343) (lf 8486466144289054965814) (lf 16040583343) (lf 16040583343)) (node (lf 1098997070630109332) (lf 1103512764549021776) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 8523800631)) (node (node (lf 10537361555) (lf 9371999917527620468764) (lf 10537361555) (lf 10537361555)) (node (lf 105015911211163) (lf 8265105231896812109908) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101321431) (lf 7453277321781414592534) (lf 15101321431) (lf 15101321431)) (lf 3326217)) (node (node (lf 29140078370853) (lf 9371972902526925963304) (lf 29140078370853) (lf 29140078370853)) (node (lf 12027736546106338197510) (lf 9150666053121420951658) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 57731273252903) (lf 7305766433879904206896) (lf 57731273252903) (lf 57731273252903)) (lf 3342673))))) (node (node (node (node (node (lf 286725) (lf 3490135) (lf 286725) (lf 286725)) (node (lf 88255274378863047984037892) (lf 8855491090059883266088) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14430101703) (lf 1103464381204840456) (lf 14430101703) (lf 14430101703)) (node (lf 131407143526567) (lf 891809490222497840) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 42334217805837) (lf 918833289090400308) (lf 42334217805837) (lf 42334217805837)) (node (lf 792726454291169416) (lf 9150503893848021368884) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 7449731147) (lf 1103492970118201376) (lf 7449731147) (lf 7449731147)) (lf 132507192058031)) (node (node (lf 945840594210685075) (lf 9371720694350722990108) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 7583703085) (lf 8412724203990356328502) (lf 7583703085) (lf 7583703085)) (node (lf 52232775721031) (lf 134706147213416) (lf 52232775721031) (lf 52232775721031)) (lf 16712130791)) (node (node (lf 12550627475) (lf 7822194198753371848744) (lf 12550627475) (lf 12550627475)) (node (lf 1564735) (lf 8412724220483030745172) (lf 1564735) (lf 1564735)) (node (lf 140202833862871) (lf 7969849206241004863510) (lf 140202833862871) (lf 140202833862871)) (lf 3162383))) (node (node (node (lf 1335443) (lf 3342697) (lf 1335443) (lf 1335443)) (node (lf 125906229436549) (lf 8633895976193365557292) (lf 125906229436549) (lf 125906229436549)) (node (lf 972891882010476680) (lf 1103464381473275916) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 62129454243881) (lf 8781650087062056714310) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 253969) (lf 1053942377423388726) (lf 253969) (lf 253969)) (node (lf 129205167055019) (lf 9371909858729212428340) (lf 129205167055019) (lf 129205167055019)) (node (lf 62128917192781) (lf 1103512761596231716) (lf 62128917192781) (lf 62128917192781)) (lf 1974385)) (node (node (lf 14295408773) (lf 8264961085922410414108) (lf 14295408773) (lf 14295408773)) (node (lf 3691421747) (lf 9371999931821271629878) (lf 3691421747) (lf 3691421747)) (node (lf 9076798002144061472918) (lf 8781325796003048243212) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 136905708437720)) (node (node (lf 1302559) (lf 6863008542915004121128) (lf 1302559) (lf 1302559)) (node (lf 1144019321196232862) (lf 9371999948313946046548) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 123710025179297) (lf 765696606027989018) (lf 123710025179297) (lf 123710025179297)) (lf 3277089))) (node (node (node (lf 11074117765) (lf 3473779) (lf 11074117765) (lf 11074117765)) (node (lf 127005875314855) (lf 8265105209906579554348) (lf 127005875314855) (lf 127005875314855)) (node (lf 15772246211) (lf 1103466581033435156) (lf 15772246211) (lf 15772246211)) (lf 131407411962059)) (node (node (lf 1187857) (lf 1144031962157006934) (lf 1187857) (lf 1187857)) (node (lf 97318390292645) (lf 8855491096656953032756) (lf 97318390292645) (lf 97318390292645)) (node (lf 132505178579089) (lf 1103496269726875696) (lf 132505178579089) (lf 132505178579089)) (lf 1153054011731837104)) (node (node (lf 14429708439) (lf 8855355975473992138780) (lf 14429708439) (lf 14429708439)) (node (lf 3691307031) (lf 8855491099955487916090) (lf 3691307031) (lf 3691307031)) (node (lf 136904298930389) (lf 765693307493105684) (lf 136904298930389) (lf 136904298930389)) (lf 140204310388959)) (node (node (lf 12819095703) (lf 8265060171711282511912) (lf 12819095703) (lf 12819095703)) (node (lf 14161600707) (lf 9372026971011221946454) (lf 14161600707) (lf 14161600707)) (node (lf 15772459235) (lf 8781623044573571514400) (lf 15772459235) (lf 15772459235)) (lf 3375413))) (node (node (node (lf 1188959098322862084) (lf 3506559) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 3288670245) (lf 8633895980591412068404) (lf 3288670245) (lf 3288670245)) (node (lf 112713566560397) (lf 1103486372377247766) (lf 112713566560397) (lf 112713566560397)) (lf 15906676909)) (node (node (lf 11879456905) (lf 7822176177757792567324) (lf 11879456905) (lf 11879456905)) (node (lf 7449468967) (lf 9150503894947532996662) (lf 7449468967) (lf 7449468967)) (node (lf 1728659) (lf 1103496271203270726) (lf 1728659) (lf 1728659)) (lf 2040053)) (node (node (lf 972865490509791368) (lf 9150593952646429409308) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 8120623145) (lf 8634085144969901506636) (lf 8120623145) (lf 8120623145)) (node (lf 14094516378) (lf 720658410730946582) (lf 14094516378) (lf 14094516378)) (lf 3195139)) (node (node (lf 2617548835) (lf 9150548923247225389096) (lf 2617548835) (lf 2617548835)) (node (lf 13758931077) (lf 8855473108646722584676) (lf 13758931077) (lf 13758931077)) (node (lf 130307497681061) (lf 8191246172719034187814) (lf 130307497681061) (lf 130307497681061)) (lf 3260743)))) (node (node (node (node (lf 548875) (lf 3391845) (lf 548875) (lf 548875)) (node (lf 99517413499043) (lf 9372062974519473537064) (lf 99517413499043) (lf 99517413499043)) (node (lf 8486466157489704943750) (lf 1103473177297993736) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407143297191) (lf 8781623053369664536624) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112709673787525) (lf 1026919680147488820) (lf 112709673787525) (lf 112709673787525)) (node (lf 1400875) (lf 8412670159695316156468) (lf 1400875) (lf 1400875)) (node (lf 14027448523) (lf 134700912672800) (lf 14027448523) (lf 14027448523)) (lf 131407411994831)) (node (node (lf 10182836931262867980292) (lf 7896017197248293535772) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 132503030849709) (lf 9150593966940080570422) (lf 132503030849709) (lf 132503030849709)) (node (lf 103367511432038939215151174) (lf 738665112659066888) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 17114783959)) (node (node (lf 18143888236557) (lf 9150359772062875484200) (lf 18143888236557) (lf 18143888236557)) (node (lf 34638576148527) (lf 9150593983432754987092) (lf 34638576148527) (lf 34638576148527)) (node (lf 17114587351) (lf 7969885235038023893014) (lf 17114587351) (lf 17114587351)) (lf 3326223))) (node (node (node (lf 872488965) (lf 3457387) (lf 872488965) (lf 872488965)) (node (lf 8412526037914533249156) (lf 7822257251347178405932) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 118761216049288) (lf 1103473177566429196) (lf 118761216049288) (lf 118761216049288)) (node (lf 66527500738601) (lf 972891875701358672) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 81605370723245044590002182) (lf 1035940071326973963) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1053944579064430763) (lf 8855446060660679245876) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 12396716473473078771728) (lf 1103492970520854566) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 62129454063665)) (node (node (lf 117110136348821) (lf 9150404801462079504412) (lf 117110136348821) (lf 117110136348821)) (node (lf 3557187621) (lf 9150503897146556252218) (lf 3557187621) (lf 3557187621)) (node (lf 66526426882133) (lf 7969732107153134878732) (lf 66526426882133) (lf 66526426882133)) (lf 2007277)) (node (node (lf 2080595991) (lf 8264961092519480180776) (lf 2080595991) (lf 2080595991)) (node (lf 4228259873) (lf 8412724221582542372950) (lf 4228259873) (lf 4228259873)) (node (lf 123709622460577) (lf 8191327230915257237530) (lf 123709622460577) (lf 123709622460577)) (lf 3162407))) (node (node (node (lf 13221798021) (lf 3424633) (lf 13221798021) (lf 13221798021)) (node (lf 6715398561535624495238) (lf 9150611975841031946284) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5436448843) (lf 1103475377126588436) (lf 5436448843) (lf 5436448843)) (lf 1071986469458690218)) (node (node (lf 5435957261) (lf 1035953265466703883) (lf 5435957261) (lf 5435957261)) (node (lf 97318390243469) (lf 9372026952319524274228) (lf 97318390243469) (lf 97318390243469)) (node (lf 132506252353681) (lf 1103489673596534846) (lf 132506252353681) (lf 132506252353681)) (lf 1153054011597390000)) (node (node (lf 7896026205551422750854) (lf 8265096193911231774748) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135802505322647) (lf 8412670172889455689804) (lf 135802505322647) (lf 135802505322647)) (node (lf 16711885013) (lf 936830093333495828) (lf 16711885013) (lf 16711885013)) (lf 1153061708850118878)) (node (node (lf 6509830175) (lf 7896161319033439420456) (lf 6509830175) (lf 6509830175)) (node (lf 8338874188302428700867) (lf 9150612004428334268512) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504007363) (lf 7969759141945038684196) (lf 15504007363) (lf 15504007363)) (lf 3391803))) (node (node (node (lf 92918464454789) (lf 819740903148535836) (lf 92918464454789) (lf 92918464454789)) (node (lf 57727112224777) (lf 7822257255745224917044) (lf 57727112224777) (lf 57727112224777)) (node (lf 1062963875027697860) (lf 1103469879971020826) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 62129856929895)) (node (node (lf 14027202705) (lf 8486258964412544385052) (lf 14027202705) (lf 14027202705)) (node (lf 12819243183) (lf 8486457137089800208438) (lf 12819243183) (lf 12819243183)) (node (lf 5973385237) (lf 1103496271471706186) (lf 5973385237) (lf 5973385237)) (lf 2023543)) (node (node (lf 118757994430600) (lf 9371972895929856196636) (lf 118757994430600) (lf 118757994430600)) (node (lf 991273) (lf 8486529206778466173004) (lf 991273) (lf 991273)) (node (lf 794653) (lf 7305658333195195957270) (lf 794653) (lf 794653)) (lf 3482023)) (node (node (lf 11476967587) (lf 8634085125178692206632) (lf 11476967587) (lf 11476967587)) (node (lf 125908377247941) (lf 9372026978707803340900) (lf 125908377247941) (lf 125908377247941)) (node (lf 1099008066820260004) (lf 7010555475006696325162) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3195211)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539301) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 95119098552453) (lf 7896017206044386557996) (lf 95119098552453) (lf 95119098552453)) (node (lf 14564335815) (lf 1103489669972656136) (lf 14564335815) (lf 14564335815)) (node (lf 1071983720075411622) (lf 936853183077679166) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 95118293049477) (lf 1080962875676033076) (lf 95118293049477) (lf 95118293049477)) (node (lf 96218878664867) (lf 9150539922645040398388) (lf 96218878664867) (lf 96218878664867)) (node (lf 13893198023) (lf 1103486373316771876) (lf 13893198023) (lf 13893198023)) (lf 140203773452495)) (node (node (lf 14295408787) (lf 8633886960198017777692) (lf 14295408787) (lf 14295408787)) (node (lf 132503030833297) (lf 8855464076158700388406) (lf 132503030833297) (lf 132503030833297)) (node (lf 122610110881991) (lf 792708308187611144) (lf 122610110881991) (lf 122610110881991)) (lf 16577650871)) (node (node (lf 88521223397517) (lf 7896017203845363302440) (lf 88521223397517) (lf 88521223397517)) (node (lf 140200551866551) (lf 9150611997831264501844) (lf 140200551866551) (lf 140200551866551)) (node (lf 140202699579599) (lf 909809595080851478) (lf 140202699579599) (lf 140202699579599)) (lf 3211543))) (node (node (node (lf 4630618117) (lf 3375473) (lf 4630618117) (lf 4630618117)) (node (lf 56628540153895) (lf 9150503889449974857772) (lf 56628540153895) (lf 56628540153895)) (node (lf 12175328513094792527882) (lf 1103489670241091596) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 13282196226605860044840)) (node (node (lf 1695889) (lf 1026937272333533268) (lf 1695889) (lf 1695889)) (node (lf 26941055131685) (lf 8634103146174271488052) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101206735) (lf 1103512761730449446) (lf 15101206735) (lf 15101206735)) (lf 1657386792259289136)) (node (node (lf 10256632915856606773254) (lf 8855274910680699322396) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16376045732) (lf 8855392020763685584954) (lf 16376045732) (lf 16376045732)) (node (lf 14564384981) (lf 765688909446594572) (lf 14564384981) (lf 14564384981)) (lf 1720444884563640414)) (node (node (lf 6375596055) (lf 8855256902879259574312) (lf 6375596055) (lf 6375596055)) (node (lf 4765294659) (lf 9371954913417183887446) (lf 4765294659) (lf 4765294659)) (node (lf 1153045214564909216) (lf 8781442900588476366880) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3195179))) (node (node (node (lf 319495) (lf 3187075) (lf 319495) (lf 319495)) (node (lf 8486322024707295297670) (lf 9150666019036560490540) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436448837) (lf 1103496267847827476) (lf 5436448837) (lf 5436448837)) (lf 16175177963)) (node (node (lf 3288604689) (lf 1117019159478976523) (lf 3288604689) (lf 3288604689)) (node (lf 1062946280693858444) (lf 8412553067204515938358) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14430150867) (lf 134702925938750) (lf 14430150867) (lf 14430150867)) (lf 1666396739890462770)) (node (node (lf 10805764233) (lf 8855392004271011168284) (lf 10805764233) (lf 10805764233)) (node (lf 135252682399894) (lf 9150539935839179931724) (lf 135252682399894) (lf 135252682399894)) (node (lf 2040025) (lf 7010456384819777716246) (lf 2040025) (lf 2040025)) (lf 17249067257)) (node (node (lf 123705863954589) (lf 8634031081983163662376) (lf 123705863954589) (lf 123705863954589)) (node (lf 13758931139) (lf 9150621011627589025888) (lf 13758931139) (lf 13758931139)) (node (lf 8634112179769926238370) (lf 7969786163542802956324) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3350935))) (node (node (node (lf 1187977) (lf 1035913683047514123) (lf 1187977) (lf 1187977)) (node (lf 7046766601) (lf 9150422829054728552500) (lf 7046766601) (lf 7046766601)) (node (lf 1062963875027648652) (lf 1103496268250480666) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 110620845065368920025317422)) (node (node (lf 1812111379) (lf 6641602571436743295004) (lf 1812111379) (lf 1812111379)) (node (lf 16040452267) (lf 9371900852629469298742) (lf 16040452267) (lf 16040452267)) (node (lf 117112149942421) (lf 1103500669920936016) (lf 117112149942421) (lf 117112149942421)) (lf 8121147447)) (node (node (lf 102815008792731) (lf 9371981903129110954012) (lf 102815008792731) (lf 102815008792731)) (node (lf 1414164371814629402) (lf 9150639015030982262860) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1826911) (lf 765694407004733462) (lf 1826911) (lf 1826911)) (lf 3227913)) (node (node (lf 15235113123) (lf 8486529186987256873000) (lf 15235113123) (lf 15235113123)) (node (lf 8412670172895966150788) (lf 9150666050922397696102) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892455) (lf 891806191687614506) (lf 1892455) (lf 1892455)) (lf 3178833)))) (node (node (node (node (lf 1597573) (lf 3457383) (lf 1597573) (lf 1597573)) (node (lf 125905424130181) (lf 9150395803058917769260) (lf 125905424130181) (lf 125905424130181)) (node (lf 14027366537) (lf 1103503963624030216) (lf 14027366537) (lf 14027366537)) (node (lf 62129454243941) (lf 909835983359918150) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 774704907479523460) (lf 963870384875814966) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 129204227498147) (lf 8486466143189543338036) (lf 129204227498147) (lf 129204227498147)) (node (lf 16040714439) (lf 1103496268921569316) (lf 16040714439) (lf 16040714439)) (lf 8855513644349823500462)) (node (node (lf 10537312389) (lf 6863008536317934354460) (lf 10537312389) (lf 10537312389)) (node (lf 8855234388183685070992) (lf 8855473083357955145782) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 9076798002144061571270) (lf 8781623031379431981064) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1693419988264484952)) (node (node (lf 87971467575444) (lf 8633886966795087544360) (lf 87971467575444) (lf 87971467575444)) (node (lf 140200551833759) (lf 9150621005030519259220) (lf 140200551833759) (lf 140200551833759)) (node (lf 53332690018385) (lf 1071939182069088278) (lf 53332690018385) (lf 53332690018385)) (lf 3326231))) (node (node (node (lf 10000343173) (lf 3482023) (lf 10000343173) (lf 10000343173)) (node (lf 100616656707747) (lf 8412670155297269645356) (lf 100616656707747) (lf 100616656707747)) (node (lf 129206375243971) (lf 1103500665357533196) (lf 129206375243971) (lf 129206375243971)) (lf 1630363545429098538)) (node (node (lf 1433759) (lf 1008923973335646294) (lf 1433759) (lf 1433759)) (node (lf 1351106279510458404) (lf 8634112153373526245428) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 16174948557) (lf 1103500667370799146) (lf 16174948557) (lf 16174948557)) (lf 132507191877809)) (node (node (lf 10671546515) (lf 8265060165114212745244) (lf 10671546515) (lf 10671546515)) (node (lf 4228309043) (lf 8412724206189379584058) (lf 4228309043) (lf 4228309043)) (node (lf 15101272279) (lf 891789699013197836) (lf 15101272279) (lf 15101272279)) (lf 141304358953199)) (node (node (lf 14966595743) (lf 8264979106917989695528) (lf 14966595743) (lf 14966595743)) (node (lf 13624713411) (lf 9150621006130030886998) (lf 13624713411) (lf 13624713411)) (node (lf 6913040483) (lf 891800694129475616) (lf 6913040483) (lf 6913040483)) (lf 3391789))) (node (node (node (lf 1368199) (lf 3383707) (lf 1368199) (lf 1368199)) (node (lf 3288670247) (lf 7896026217641687826484) (lf 3288670247) (lf 3288670247)) (node (lf 114912724082885) (lf 1103512760522489876) (lf 114912724082885) (lf 114912724082885)) (lf 16175177957)) (node (node (lf 10805715085) (lf 1144050653854679160) (lf 10805715085) (lf 10805715085)) (node (lf 3154468903) (lf 7896125297933001785398) (lf 3154468903) (lf 3154468903)) (node (lf 1761491) (lf 1103500669115629636) (lf 1761491) (lf 1761491)) (lf 2023651)) (node (node (lf 14563942549) (lf 9150548916650155622428) (lf 14563942549) (lf 14563942549)) (node (lf 3691421737) (lf 9150548943038434689100) (lf 3691421737) (lf 3691421737)) (node (lf 14161633435) (lf 7010483406417541988374) (lf 14161633435) (lf 14161633435)) (lf 17249018081)) (node (node (lf 123705863938193) (lf 8265105207707556298792) (lf 123705863938193) (lf 123705863938193)) (node (lf 125907840311491) (lf 9371999954911015813216) (lf 125907840311491) (lf 125907840311491)) (node (lf 1603338648727339044) (lf 792724800862027814) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3195205))) (node (node (node (lf 221195) (lf 1035920282332479528) (lf 221195) (lf 221195)) (node (lf 97318121824393) (lf 8412634130898297126964) (lf 97318121824393) (lf 97318121824393)) (node (lf 6376005711) (lf 1103473178908606496) (lf 6376005711) (lf 6376005711)) (lf 132507192090831)) (node (node (lf 14161191059) (lf 7822194192156302082076) (lf 14161191059) (lf 14161191059)) (node (lf 8781505959783715651750) (lf 8634040096878999814198) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9002984002601856041108) (lf 1103503968992739416) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 7986798679)) (node (node (lf 12550643867) (lf 9150666010240467468316) (lf 12550643867) (lf 12550643867)) (node (lf 12752216234) (lf 8412679184486756958292) (lf 12752216234) (lf 12752216234)) (node (lf 15101321423) (lf 792716004769005590) (lf 15101321423) (lf 15101321423)) (lf 3178765)) (node (node (lf 55528357437477) (lf 8634112146776456478760) (lf 55528357437477) (lf 55528357437477)) (node (lf 12027736550504854511622) (lf 9372063010803357253738) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 61029808136231) (lf 7969849220534656024624) (lf 61029808136231) (lf 61029808136231)) (lf 3391829))))) (node (node (node (node (node (lf 548869) (lf 3318163) (lf 548869) (lf 548869)) (node (lf 95119098552483) (lf 9150638995239772962856) (lf 95119098552483) (lf 95119098552483)) (node (lf 15503843527) (lf 1103466580228128776) (lf 15503843527) (lf 15503843527)) (node (lf 127008828350631) (lf 909823888732012592) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 80999653353768227677749252) (lf 954862086109429812) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 92919873962120) (lf 9371864822732938641460) (lf 92919873962120) (lf 92919873962120)) (node (lf 6375989319) (lf 1103496268653133856) (lf 6375989319) (lf 6375989319)) (lf 140203907735759)) (node (node (lf 1220629) (lf 6715425576528734748700) (lf 1220629) (lf 1220629)) (node (lf 7583703081) (lf 8486511180285328752694) (lf 7583703081) (lf 7583703081)) (node (lf 52232775720983) (lf 6124949611188743929864) (lf 52232775720983) (lf 52232775720983)) (lf 16712130775)) (node (node (lf 837756402579759250) (lf 8264916056523206393896) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4228341815) (lf 8486511196778003169364) (lf 4228341815) (lf 4228341815)) (node (lf 140202833862863) (lf 8191210135125922136086) (lf 140202833862863) (lf 140202833862863)) (lf 3211535))) (node (node (node (lf 1597587) (lf 3359083) (lf 1597587) (lf 1597587)) (node (lf 6641602578041397330052) (lf 8855256905078282829868) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 114362498449544) (lf 1103466580496564236) (lf 114362498449544) (lf 114362498449544)) (node (lf 66527500754985) (lf 1071965570348154950) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 385041) (lf 1116992772206690358) (lf 385041) (lf 385041)) (node (lf 129205167022243) (lf 8412724202890844700724) (lf 129205167022243) (lf 129205167022243)) (node (lf 12396716473473078771788) (lf 1103475378334548006) (lf 12396716473473078771788) (lf 12396716473473078771788)) (lf 62129856913489)) (node (node (lf 14295670933) (lf 8412535038512355262492) (lf 14295670933) (lf 14295670933)) (node (lf 3959857203) (lf 9150666024534118629430) (lf 3959857203) (lf 3959857203)) (node (lf 9076798001593970114710) (lf 6272586616372495335436) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 140754200461528)) (node (node (lf 2214846491) (lf 7527091329569755938856) (lf 2214846491) (lf 2214846491)) (node (lf 1144019320927797406) (lf 9150666041026793046100) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 141302345490641) (lf 792718203792261146) (lf 141302345490641) (lf 141302345490641)) (lf 3178789))) (node (node (node (lf 13221601413) (lf 3252619) (lf 13221601413) (lf 13221601413)) (node (lf 100617059360931) (lf 9150593961442522431532) (lf 100617059360931) (lf 100617059360931)) (node (lf 1053955576194228418) (lf 1103469879568367636) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 131407411765419)) (node (node (lf 1140957193) (lf 1035951066443415563) (lf 1140957193) (lf 1140957193)) (node (lf 97318390292621) (lf 9150639001836842729524) (lf 97318390292621) (lf 97318390292621)) (node (lf 16175079633) (lf 1103500667773452336) (lf 16175079633) (lf 16175079633)) (lf 1085498367919390896)) (node (node (lf 14429905047) (lf 9150503880653881835548) (lf 14429905047) (lf 14429905047)) (node (lf 34638307581975) (lf 9150666026733141884986) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101272277) (lf 792714905257377812) (lf 15101272277) (lf 15101272277)) (lf 140204310388927)) (node (node (lf 14966579351) (lf 8412634124301227360296) (lf 14966579351) (lf 14966579351)) (node (lf 15235342531) (lf 9372062999808240975958) (lf 15235342531) (lf 15235342531)) (node (lf 15369789635) (lf 1071944679627227168) (lf 15369789635) (lf 15369789635)) (lf 3391797))) (node (node (node (lf 9740061023700435124228) (lf 3539327) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 26940786647049) (lf 8855256909476329340980) (lf 26940786647049) (lf 26940786647049)) (node (lf 130305886871693) (lf 1103489670912180246) (lf 130305886871693) (lf 130305886871693)) (lf 15906480301)) (node (node (lf 14026940553) (lf 7895963154052764991516) (lf 14026940553) (lf 14026940553)) (node (lf 7449600047) (lf 9371864823832450269238) (lf 7449600047) (lf 7449600047)) (node (lf 1744981) (lf 1103500669249847366) (lf 1744981) (lf 1744981)) (lf 2007269)) (node (node (lf 118757994446996) (lf 8486529180390187106332) (lf 118757994446996) (lf 118757994446996)) (node (lf 434217) (lf 8855446073854818779212) (lf 434217) (lf 434217)) (node (lf 122059885199514) (lf 8781370837496880168982) (lf 122059885199514) (lf 122059885199514)) (lf 3260675)) (node (node (lf 2885984291) (lf 9371909852132142661672) (lf 2885984291) (lf 2885984291)) (node (lf 15369674949) (lf 9150621013826612281444) (lf 15369674949) (lf 15369674949)) (node (lf 125909316706469) (lf 8191327237512327004198) (lf 125909316706469) (lf 125909316706469)) (lf 3293511)))) (node (node (node (node (lf 286739) (lf 3424613) (lf 286739) (lf 286739)) (node (lf 125905692565667) (lf 6715425585324827770924) (lf 125905692565667) (lf 125905692565667)) (node (lf 14027382981) (lf 1103475376321282056) (lf 14027382981) (lf 14027382981)) (node (lf 135805189808295) (lf 1071953475720249392) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 95118293082253) (lf 1035926879402246196) (lf 95118293082253) (lf 95118293082253)) (node (lf 58827831877675) (lf 8486457135990288580660) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027448519) (lf 1103512761327796256) (lf 14027448519) (lf 14027448519)) (lf 131407411994799)) (node (node (lf 10182981059645083369476) (lf 8264952078723155656732) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 132503030849705) (lf 9371954895824997842998) (lf 132503030849705) (lf 132503030849705)) (node (lf 103367511432038939215151126) (lf 6272640657369000624136) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 17114783927)) (node (node (lf 15944730714125) (lf 6715425583125804515368) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823216705591) (lf 9371954912317672259668) (lf 69823216705591) (lf 69823216705591)) (node (lf 14967038111) (lf 8191246163922941165590) (lf 14967038111) (lf 14967038111)) (lf 3195157))) (node (node (node (lf 1409359877) (lf 3539307) (lf 1409359877) (lf 1409359877)) (node (lf 8412526040113556504708) (lf 8264979109117012951084) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663051) (lf 1103475376589717516) (lf 1663051) (lf 1663051)) (node (lf 66528037642281) (lf 1071971067906293840) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1187975) (lf 1117004866834595916) (lf 1187975) (lf 1187975)) (node (lf 1053944578930204834) (lf 9150593965840568942644) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 14027448525) (lf 1103496269055787046) (lf 14027448525) (lf 14027448525)) (lf 1657386792662138960)) (node (node (lf 117110136283269) (lf 9371765730346996776988) (lf 117110136283269) (lf 117110136283269)) (node (lf 3557187605) (lf 9371864826031473524794) (lf 3557187605) (lf 3557187605)) (node (lf 66526963769431) (lf 738667311682322444) (lf 66526963769431) (lf 66526963769431)) (lf 17181868268)) (node (node (lf 4228112411) (lf 8412535045109425029160) (lf 4228112411) (lf 4228112411)) (node (lf 401441) (lf 8486511197877514797142) (lf 401441) (lf 401441)) (node (lf 141302345375905) (lf 6493992592248802672672) (lf 141302345375905) (lf 141302345375905)) (lf 3309863))) (node (node (node (lf 7231862348606289805445) (lf 3449251) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8486285992611741450374) (lf 8634112148975479734316) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535388921869) (lf 1103486372243030036) (lf 44535388921869) (lf 44535388921869)) (lf 1071986469458493610)) (node (node (lf 2214731785) (lf 1053968765702455398) (lf 2214731785) (lf 2214731785)) (node (lf 1062946280693907620) (lf 9372062981116543303732) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8855446076609906966672) (lf 1103490773108179006) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 974947)) (node (node (lf 10805764245) (lf 8412670146501176623132) (lf 10805764245) (lf 10805764245)) (node (lf 135801968320663) (lf 8486457149184428113996) (lf 135801968320663) (lf 135801968320663)) (node (lf 16711950553) (lf 972858890352525332) (lf 16711950553) (lf 16711950553)) (lf 1153061708850118846)) (node (node (lf 6509830173) (lf 8265096200508301541416) (lf 6509830173) (lf 6509830173)) (node (lf 1613893) (lf 9371972933313251541088) (lf 1613893) (lf 1613893)) (node (lf 15504007331) (lf 765702103586127908) (lf 15504007331) (lf 15504007331)) (lf 3440955))) (node (node (node (lf 1122437) (lf 954848891969896476) (lf 1122437) (lf 1122437)) (node (lf 3288670217) (lf 8264979113515059462196) (lf 3288670217) (lf 3288670217)) (node (lf 936861435992506508) (lf 1103472078994309146) (lf 936861435992506508) (lf 936861435992506508)) (lf 69826572574827)) (node (node (lf 7674638256168252833928) (lf 8633832917002489233436) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16040468655) (lf 8634031089679745056822) (lf 16040468655) (lf 16040468655)) (node (lf 48933972254741) (lf 1103503968053215306) (lf 48933972254741) (lf 48933972254741)) (lf 8523817079)) (node (node (lf 1269787) (lf 8634112140179386712092) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 9150611993433217990732) (lf 1531963) (lf 1531963)) (node (lf 696397) (lf 7969741119849947774998) (lf 696397) (lf 696397)) (lf 3383707)) (node (node (lf 15235063971) (lf 8855446054063609479208) (lf 15235063971) (lf 15235063971)) (node (lf 117111747289221) (lf 9372063007504822370404) (lf 117111747289221) (lf 117111747289221)) (node (lf 1099004218327990436) (lf 7969786166841337839658) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3244363)))) (node (node (node (node (lf 1106053) (lf 3359079) (lf 1106053) (lf 1106053)) (node (lf 125905692598437) (lf 8264952087519248678956) (lf 125905692598437) (lf 125905692598437)) (node (lf 14027382921) (lf 1103490769484300296) (lf 14027382921) (lf 14027382921)) (node (lf 1108012517094375590) (lf 972881980096708670) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 112710479093893) (lf 1116991672695062580) (lf 112710479093893) (lf 112710479093893)) (node (lf 102816082665643) (lf 9371900851529957670964) (lf 102816082665643) (lf 102816082665643)) (node (lf 14966972619) (lf 1103489671851704356) (lf 14966972619) (lf 14966972619)) (lf 140203773452463)) (node (node (lf 99516339626131) (lf 8855247889082935050268) (lf 99516339626131) (lf 99516339626131)) (node (lf 132503030800529) (lf 9150611981338590085174) (lf 132503030800529) (lf 132503030800529)) (node (lf 119311441649815) (lf 8191246156226359771144) (lf 119311441649815) (lf 119311441649815)) (lf 9372063017957162926262)) (node (node (lf 86322065875085) (lf 8264952085320225423400) (lf 86322065875085) (lf 86322065875085)) (node (lf 140200551866543) (lf 9371972926716181774420) (lf 140200551866543) (lf 140200551866543)) (node (lf 140202699579551) (lf 936831192845123606) (lf 140202699579551) (lf 140202699579551)) (lf 3227927))) (node (node (node (lf 2483200005) (lf 3408241) (lf 2483200005) (lf 2483200005)) (node (lf 88858040197222780681601030) (lf 9371864818334892130348) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13893214411) (lf 1103490769752735756) (lf 13893214411) (lf 13893214411)) (lf 1925227)) (node (node (lf 1302663) (lf 1035944469373550603) (lf 1302663) (lf 1302663)) (node (lf 26941055131661) (lf 8855464075059188760628) (lf 26941055131661) (lf 26941055131661)) (node (lf 16174948559) (lf 1103489672254357546) (lf 16174948559) (lf 16174948559)) (lf 132507192107185)) (node (node (lf 10256777031044682629126) (lf 9150422815860589019164) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16376045716) (lf 9150539925943575281722) (lf 16376045716) (lf 16376045716)) (node (lf 136903762043093) (lf 7969786150348663422988) (lf 136903762043093) (lf 136903762043093)) (lf 1720444884563640382)) (node (node (lf 10805829787) (lf 9150404808059149271080) (lf 10805829787) (lf 10805829787)) (node (lf 5033730115) (lf 8486529212276024311894) (lf 5033730115) (lf 5033730115)) (node (lf 1153045214564843680) (lf 7969849211738563002400) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3244331))) (node (node (node (lf 581639) (lf 3219847) (lf 581639) (lf 581639)) (node (lf 1384489) (lf 6863008549512073887796) (lf 1384489) (lf 1384489)) (node (lf 44535388872717) (lf 1103500665894404116) (lf 44535388872717) (lf 44535388872717)) (lf 15906726117)) (node (node (lf 5436088337) (lf 1144040758250029158) (lf 5436088337) (lf 5436088337)) (node (lf 1433647) (lf 8633913996089433210934) (lf 1433647) (lf 1433647)) (node (lf 1745107) (lf 1103512763341062206) (lf 1745107) (lf 1745107)) (lf 2023669)) (node (node (lf 14563942551) (lf 9150539909450900865052) (lf 14563942551) (lf 14563942551)) (node (lf 135252212498582) (lf 9371900864724097204300) (lf 135252212498582) (lf 135252212498582)) (node (lf 14967005387) (lf 8781343815899115896854) (lf 14967005387) (lf 14967005387)) (lf 17249067249)) (node (node (lf 15100813471) (lf 8855392010868080934952) (lf 15100813471) (lf 15100813471)) (node (lf 14295802051) (lf 9371981940512506298464) (lf 14295802051) (lf 14295802051)) (node (lf 1876069) (lf 792723701350400036) (lf 1876069) (lf 1876069)) (lf 3375425))) (node (node (node (lf 11342585993) (lf 1116978478555529244) (lf 11342585993) (lf 11342585993)) (node (lf 89464347790445215167578120) (lf 7822338320538517733428) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 1695823) (lf 1103500666297057306) (lf 1695823) (lf 1695823)) (lf 110621361578709332299202606)) (node (node (lf 1812127763) (lf 6715389547731715719196) (lf 1812127763) (lf 1812127763)) (node (lf 12819226791) (lf 8265105215404137693238) (lf 12819226791) (lf 12819226791)) (node (lf 119311307415701) (lf 1103503968455868496) (lf 119311307415701) (lf 119311307415701)) (lf 8523800679)) (node (node (lf 10671595675) (lf 8855491083462813499420) (lf 10671595675) (lf 10671595675)) (node (lf 1414164371814563866) (lf 9150666036628746534988) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 69825498701911) (lf 7231916392896497319958) (lf 69825498701911) (lf 69825498701911)) (lf 3260681)) (node (node (lf 1017906985415508131) (lf 8855464068462118993960) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 1630279) (lf 9372026979807314968678) (lf 1630279) (lf 1630279)) (node (lf 61029942616135) (lf 909820590197129258) (lf 61029942616135) (lf 61029942616135)) (lf 3211601)))) (node (node (node (node (lf 1204359) (lf 3178857) (lf 1204359) (lf 1204359)) (node (lf 99517413499013) (lf 9371756731943835041836) (lf 99517413499013) (lf 99517413499013)) (node (lf 14564237449) (lf 134699302060040) (lf 14564237449) (lf 14564237449)) (node (lf 66527500755045) (lf 936857581124190278) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 918820095555379332) (lf 1008906381149601846) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 129205167038635) (lf 8634040095779488186420) (lf 129205167038635) (lf 129205167038635)) (node (lf 16040845519) (lf 1103500666968145956) (lf 16040845519) (lf 16040845519)) (lf 9372026984762365821102)) (node (node (lf 12147990677) (lf 7527091322972686172188) (lf 12147990677) (lf 12147990677)) (node (lf 1080961229026328720) (lf 9150620988537844842550) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 8191327264458147414166) (lf 5903633720499123699724) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1153058410315284696)) (node (node (lf 87971467575436) (lf 8855247895680004816936) (lf 87971467575436) (lf 87971467575436)) (node (lf 860289795624386718) (lf 9371981933915436531796) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 53332690018337) (lf 7010483408616565243930) (lf 53332690018337) (lf 53332690018337)) (lf 3162395))) (node (node (node (lf 11074084997) (lf 3359091) (lf 11074084997) (lf 11074084997)) (node (lf 127004935774371) (lf 8486457131592242069548) (lf 127004935774371) (lf 127004935774371)) (node (lf 15772262603) (lf 1103503963892465676) (lf 15772262603) (lf 15772262603)) (lf 1630363545428901930)) (node (node (lf 1695903) (lf 1035945568885194763) (lf 1695903) (lf 1695903)) (node (lf 1351106279510458380) (lf 8855473082258443518004) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14027432081) (lf 134701583761450) (lf 14027432081) (lf 14027432081)) (lf 132507057660081)) (node (node (lf 12282159251) (lf 8412634117704157593628) (lf 12282159251) (lf 12282159251)) (node (lf 3691405335) (lf 8855446063959214129210) (lf 3691405335) (lf 3691405335)) (node (lf 16711885015) (lf 8191327223218675843084) (lf 16711885015) (lf 16711885015)) (lf 141304358887647)) (node (node (lf 10671579287) (lf 9150422822457658785832) (lf 10671579287) (lf 10671579287)) (node (lf 14161584323) (lf 9371981935014948159574) (lf 14161584323) (lf 14161584323)) (node (lf 7181475939) (lf 936836690403262496) (lf 7181475939) (lf 7181475939)) (lf 3440941))) (node (node (node (lf 1630343) (lf 3408255) (lf 1630343) (lf 1630343)) (node (lf 2751782921) (lf 8264961099116549947444) (lf 2751782921) (lf 2751782921)) (node (lf 130306155323595) (lf 1103469879702585366) (lf 130306155323595) (lf 130306155323595)) (lf 16175177933)) (node (node (lf 11879456909) (lf 6641584557038233780252) (lf 11879456909) (lf 11879456909)) (node (lf 4228243499) (lf 8265060179407863906358) (lf 4228243499) (lf 4228243499)) (node (lf 14430134467) (lf 1103503967650562116) (lf 14430134467) (lf 14430134467)) (lf 2023635)) (node (node (lf 14563844233) (lf 8412724189696705167388) (lf 14563844233) (lf 14563844233)) (node (lf 8120623157) (lf 9371909871923351961676) (lf 8120623157) (lf 8120623157)) (node (lf 14899888330) (lf 7231844335302459260950) (lf 14899888330) (lf 14899888330)) (lf 17248952545)) (node (node (lf 15100813457) (lf 8412679160297501147176) (lf 15100813457) (lf 15100813457)) (node (lf 125908377182403) (lf 9150666047623862812768) (lf 125908377182403) (lf 125908377182403)) (node (lf 1603336999258325028) (lf 8191210143922015158310) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3162439))) (node (node (node (lf 352267) (lf 1035920280117379083) (lf 352267) (lf 352267)) (node (lf 97318121808009) (lf 8486421107193269551156) (lf 97318121808009) (lf 97318121808009)) (node (lf 7449747535) (lf 1103475377931894816) (lf 7449747535) (lf 7449747535)) (lf 132507192090799)) (node (node (lf 10403111059) (lf 8486276978811053899804) (lf 10403111059) (lf 10403111059)) (node (lf 1450033) (lf 8855401025763917086774) (lf 1450033) (lf 1450033)) (node (lf 1098995421161226388) (lf 134704670769240) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 7986798647)) (node (node (lf 102815008776339) (lf 9372062967922403770396) (lf 102815008776339) (lf 102815008776339)) (node (lf 12752216218) (lf 8855401042256591503444) (lf 12752216218) (lf 12752216218)) (node (lf 17114603743) (lf 8781442895090918227990) (lf 17114603743) (lf 17114603743)) (lf 3195149)) (node (node (lf 55528894308389) (lf 8855473075661373751336) (lf 55528894308389) (lf 55528894308389)) (node (lf 13893165251) (lf 9372063014101892137072) (lf 13893165251) (lf 13893165251)) (node (lf 108203214782563847118798918) (lf 855780693203468336) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3490133))))) (node (node (node (node (node (lf 286727) (lf 3514795) (lf 286727) (lf 286727)) (node (lf 99517145063587) (lf 9150666016837537234984) (lf 99517145063587) (lf 99517145063587)) (node (lf 15503909063) (lf 1103469878763061256) (lf 15503909063) (lf 15503909063)) (node (lf 135805726941383) (lf 936845486496284720) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 81000833945388945089052676) (lf 963869285364187188) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 96768366002312) (lf 7896161325630509187124) (lf 96768366002312) (lf 96768366002312)) (node (lf 7449731143) (lf 1103500666699710496) (lf 7449731143) (lf 7449731143)) (lf 140203907735727)) (node (node (lf 46732801187861) (lf 7527082315773431414812) (lf 46732801187861) (lf 46732801187861)) (node (lf 91882494582086001678942224) (lf 8634085132875273601078) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 48934106488855) (lf 8191029983444245594120) (lf 48934106488855) (lf 48934106488855)) (lf 16712130743)) (node (node (lf 1286173) (lf 8412490009113151242280) (lf 1286173) (lf 1286173)) (node (lf 8523341883) (lf 8634085149367948017748) (lf 8523341883) (lf 8523341883)) (node (lf 140202833862815) (lf 855766399552307222) (lf 140202833862815) (lf 140202833862815)) (lf 3244303))) (node (node (node (lf 1597603) (lf 3391851) (lf 1597603) (lf 1597603)) (node (lf 8412526040113757855906) (lf 9150404810258172526636) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 118760544960648) (lf 1103469879031496716) (lf 118760544960648) (lf 118760544960648)) (node (lf 66528037642341) (lf 936859780147445834) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 647185) (lf 1144014369970962486) (lf 647185) (lf 647185)) (node (lf 837765199746654370) (lf 8486511179185817124916) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 12396644407632502292496) (lf 1103489671985922086) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 62129856913457)) (node (node (lf 99516339626117) (lf 8633895967397272535068) (lf 99516339626117) (lf 99516339626117)) (node (lf 3959873587) (lf 9372062982216054931510) (lf 3959873587) (lf 3959873587)) (node (lf 1777753) (lf 6493947545257412608012) (lf 1777753) (lf 1777753)) (lf 2105589)) (node (node (lf 2214846487) (lf 7822239234749645635624) (lf 2214846487) (lf 2214846487)) (node (lf 516145) (lf 9372026969911710318676) (lf 516145) (lf 516145)) (node (lf 123710025113761) (lf 891797395594592282) (lf 123710025113761) (lf 123710025113761)) (lf 3195173))) (node (node (node (lf 11074183301) (lf 3375481) (lf 11074183301) (lf 11074183301)) (node (lf 127005875298467) (lf 9371954890327439704108) (lf 127005875298467) (lf 127005875298467)) (node (lf 1679437) (lf 1103472078591655956) (lf 1679437) (lf 1679437)) (lf 129207851638955)) (node (node (lf 2214731789) (lf 1117015861950873696) (lf 2214731789) (lf 2214731789)) (node (lf 95119232770189) (lf 9371999930721760002100) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101206673) (lf 134701986414640) (lf 15101206673) (lf 15101206673)) (lf 9445818464107209818288)) (node (node (lf 100615985488019) (lf 9371864809538799108124) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015642742935) (lf 9372062984415078187066) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711885013) (lf 855765300040679444) (lf 16711885013) (lf 16711885013)) (lf 140204310257855)) (node (node (lf 14966841503) (lf 8486421100596199784488) (lf 14966841503) (lf 14966841503)) (node (lf 14161633475) (lf 8486529217773582450784) (lf 14161633475) (lf 14161633475)) (node (lf 15369789603) (lf 7010510435711887654948) (lf 15369789603) (lf 15369789603)) (lf 3424565))) (node (node (node (lf 1188972292462395396) (lf 126452897726475) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 2751766537) (lf 9150404814656219037748) (lf 2751766537) (lf 2751766537)) (node (lf 114912724033677) (lf 1103496267982045206) (lf 114912724033677) (lf 114912724033677)) (lf 8855504637150434525356)) (node (node (lf 11879587985) (lf 8264898035527627112476) (lf 11879587985) (lf 11879587985)) (node (lf 11879702699) (lf 8265096208204882935862) (lf 11879702699) (lf 11879702699)) (node (lf 5704933445) (lf 134703462809670) (lf 5704933445) (lf 5704933445)) (lf 2007253)) (node (node (lf 118757323341960) (lf 8855464061865049227292) (lf 118757323341960) (lf 118757323341960)) (node (lf 991285) (lf 9150593979034708475980) (lf 991285) (lf 991285)) (node (lf 794709) (lf 6125057705276382412822) (lf 794709) (lf 794709)) (lf 3318163)) (node (node (lf 2886000675) (lf 8412724196293774934056) (lf 2886000675) (lf 2886000675)) (node (lf 14295801989) (lf 9371981942711529554020) (lf 14295801989) (lf 14295801989)) (node (lf 130307497435301) (lf 999890383721447462) (lf 130307497435301) (lf 130307497435301)) (lf 3342663)))) (node (node (node (node (lf 548883) (lf 3457381) (lf 548883) (lf 548883)) (node (lf 125906229436579) (lf 7527082324569524437036) (lf 125906229436579) (lf 125906229436579)) (node (lf 14564253893) (lf 1103478674856214536) (lf 14564253893) (lf 14564253893)) (node (lf 1108016365720846534) (lf 891817186803892286) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 112710479126669) (lf 1035926877187244043) (lf 112710479126669) (lf 112710479126669)) (node (lf 90067113590792198824411146) (lf 8634031088580233429044) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966989007) (lf 1103473179177041956) (lf 14966989007) (lf 14966989007)) (lf 140203773485263)) (node (node (lf 10537312403) (lf 8412526031313100505116) (lf 10537312403) (lf 10537312403)) (node (lf 97318390276241) (lf 8486529194683838267446) (lf 97318390276241) (lf 97318390276241)) (node (lf 103367511405016791359471638) (lf 6494001586253917896712) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 16577781975)) (node (node (lf 18143888187405) (lf 7527082322370501181480) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911309487) (lf 8486529211176512684116) (lf 105015911309487) (lf 105015911309487)) (node (lf 17114587343) (lf 891795196571336726) (lf 17114587343) (lf 17114587343)) (lf 3277077))) (node (node (node (lf 2483101701) (lf 3285391) (lf 2483101701) (lf 2483101701)) (node (lf 8412526040113757855876) (lf 7822338316140471222316) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12175202411205714526218) (lf 1103478675124649996) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 13282196226605860044900) (lf 1071975465952804952) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1302673) (lf 963886877550231636) (lf 1302673) (lf 1302673)) (node (lf 1053944579064422562) (lf 9371954894725486215220) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 123709085573325) (lf 1103500667102363686) (lf 123709085573325) (lf 123709085573325)) (lf 1657386792662138928)) (node (node (lf 7822230220957683957892) (lf 8412553052910864777244) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3557072917) (lf 8412670162993851039802) (lf 3557072917) (lf 3557072917)) (node (lf 66526963769429) (lf 7453250294686092181516) (lf 66526963769429) (lf 66526963769429)) (lf 2089087)) (node (node (lf 6375596059) (lf 8486322021404397453352) (lf 6375596059) (lf 6375596059)) (node (lf 175926021586976) (lf 8855446079352376918102) (lf 175926021586976) (lf 175926021586976)) (node (lf 1153045214564909264) (lf 7969786161343779700768) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3408169))) (node (node (node (lf 73735) (lf 3473785) (lf 73735) (lf 73735)) (node (lf 8486322021408760414342) (lf 8855473077860397006892) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5167996997) (lf 1103489670777962516) (lf 5167996997) (lf 5167996997)) (lf 1062978719843958954)) (node (node (lf 3288473609) (lf 1053968763756265483) (lf 3288473609) (lf 3288473609)) (node (lf 1062946280693907596) (lf 7822257256844736544822) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1728595) (lf 1103496270666399806) (lf 1728595) (lf 1728595)) (lf 974899)) (node (node (lf 10134659209) (lf 8486457122796149047324) (lf 10134659209) (lf 10134659209)) (node (lf 104465886920854) (lf 8634031101774372962380) (lf 104465886920854) (lf 104465886920854)) (node (lf 1843417) (lf 5903651740395191353366) (lf 1843417) (lf 1843417)) (lf 1153061708849987774)) (node (node (lf 10625756950164884652048) (lf 8412670153098246389800) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 55531042086981) (lf 8634112177562782056544) (lf 55531042086981) (lf 55531042086981)) (node (lf 15772442819) (lf 7010555471708161441828) (lf 15772442819) (lf 15772442819)) (lf 3473723))) (node (node (node (lf 11342520453) (lf 963856091224653852) (lf 11342520453) (lf 11342520453)) (node (lf 7046832169) (lf 8412553066105004310580) (lf 7046832169) (lf 7046832169)) (node (lf 1062963875027697804) (lf 1103475377529241626) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 69826572574823)) (node (node (lf 1204243) (lf 8855193845887406506012) (lf 1204243) (lf 1204243)) (node (lf 11745452199) (lf 8855392018564662329398) (lf 11745452199) (lf 11745452199)) (node (lf 5704818709) (lf 134703731245130) (lf 5704818709) (lf 5704818709)) (lf 8121147495)) (node (node (lf 85231410240267290920763402) (lf 8855473069064303984668) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638576050203) (lf 8855473095452583051340) (lf 34638576050203) (lf 34638576050203)) (node (lf 696349) (lf 747680008495218710) (lf 696349) (lf 696349)) (lf 3178761)) (node (node (lf 11476983971) (lf 9150593959243499175976) (lf 11476983971) (lf 11476983971)) (node (lf 125907840311429) (lf 9150639029324633423974) (lf 125907840311429) (lf 125907840311429)) (node (lf 9003074083391570215076) (lf 792726999885283370) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3293515)))) (node (node (node (node (lf 1204357) (lf 3408231) (lf 1204357) (lf 1204357)) (node (lf 99517145063557) (lf 8412526040109193527340) (lf 99517145063557) (lf 99517145063557)) (node (lf 14564253833) (lf 1103496267042521096) (lf 14564253833) (lf 14564253833)) (node (lf 1108016365720617126) (lf 1071961172301643838) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 112711552835717) (lf 1144013270459334708) (lf 112711552835717) (lf 112711552835717)) (node (lf 129204361732267) (lf 8265105214304626065460) (lf 129204361732267) (lf 129204361732267)) (node (lf 16040714443) (lf 1103490771363348516) (lf 16040714443) (lf 16040714443)) (lf 9372026984762366017742)) (node (node (lf 117108525670547) (lf 9150395794262824747036) (lf 117108525670547) (lf 117108525670547)) (node (lf 797232803100295312) (lf 9371972910223507357750) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 118211661586583) (lf 8191327221019652587528) (lf 118211661586583) (lf 118211661586583)) (lf 2039929)) (node (node (lf 88521223348365) (lf 8412526037910170271784) (lf 88521223348365) (lf 88521223348365)) (node (lf 140200551866527) (lf 8634112170965712289876) (lf 140200551866527) (lf 140200551866527)) (node (lf 9371954918370892693662) (lf 8191327228716233981974) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3277079))) (node (node (node (lf 4630814725) (lf 3441009) (lf 4630814725) (lf 4630814725)) (node (lf 88859811084653856798556166) (lf 7896161321232462676012) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129206509478091) (lf 1103492968776024076) (lf 129206509478091) (lf 129206509478091)) (lf 61030076604459)) (node (node (lf 1433735) (lf 1117009264881107028) (lf 1433735) (lf 1433735)) (node (lf 24741897609229) (lf 9150611980239078457396) (lf 24741897609229) (lf 24741897609229)) (node (lf 132506252353743) (lf 1103492970789290026) (lf 132506252353743) (lf 132506252353743)) (lf 141303419363537)) (node (node (lf 10256777044238822162438) (lf 9371783744745506291740) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 134152566636692) (lf 9371900854828492554298) (lf 134152566636692) (lf 134152566636692)) (node (lf 14564384981) (lf 792710507210866700) (lf 14564384981) (lf 14564384981)) (lf 1720444884563509310)) (node (node (lf 10805829783) (lf 9371765736944066543656) (lf 10805829783) (lf 10805829783)) (node (lf 5033746499) (lf 9371972927815693402198) (lf 5033746499) (lf 5033746499)) (node (lf 1153045214162190496) (lf 855771897110446112) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3326251))) (node (node (node (lf 1122439) (lf 3416479) (lf 1122439) (lf 1122439)) (node (lf 2751782949) (lf 7527091336166825705524) (lf 2751782949) (lf 2751782949)) (node (lf 5436448781) (lf 1103503964429336596) (lf 5436448781) (lf 5436448781)) (lf 15906726093)) (node (node (lf 5436219409) (lf 1144040757645852683) (lf 5436219409) (lf 5436219409)) (node (lf 3288719403) (lf 9150422830154240180278) (lf 3288719403) (lf 3288719403)) (node (lf 14295916739) (lf 1103490773510832196) (lf 14295916739) (lf 14295916739)) (lf 2007267)) (node (node (lf 14563860617) (lf 9371900838335818137628) (lf 14563860617) (lf 14563860617)) (node (lf 1107989974220062870) (lf 8265105227498765598796) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14967005339) (lf 6272613643467817746454) (lf 14967005339) (lf 14967005339)) (lf 17249067233)) (node (node (lf 10805813393) (lf 9150539916047970631720) (lf 10805813393) (lf 10805813393)) (node (lf 15369543875) (lf 8855491120846208843872) (lf 15369543875) (lf 15369543875)) (node (lf 57731139018789) (lf 8781442902787499622436) (lf 57731139018789) (lf 57731139018789)) (lf 3522881))) (node (node (node (lf 1384585) (lf 810740300963545128) (lf 1384585) (lf 1384585)) (node (lf 97318121824421) (lf 7896125296833490157620) (lf 97318121824421) (lf 97318121824421)) (node (lf 5436465227) (lf 134700510019610) (lf 5436465227) (lf 5436465227)) (lf 132507192090855)) (node (node (lf 10134659219) (lf 6862963500321660567580) (lf 10134659219) (lf 10134659219)) (node (lf 16040452263) (lf 8412679167994082541622) (lf 16040452263) (lf 16040452263)) (node (lf 1098997070630109380) (lf 134704133898320) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 8523800663)) (node (node (lf 102814874558611) (lf 9150638988642703196188) (lf 102814874558611) (lf 102814874558611)) (node (lf 1414162721943142426) (lf 9372062994310682837068) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332690001951) (lf 7305703369191469744150) (lf 53332690001951) (lf 53332690001951)) (lf 3293449)) (node (node (lf 1351717) (lf 9150611973642008690728) (lf 1351717) (lf 1351717)) (node (lf 12027664488512300269574) (lf 9372063008604333998182) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 61029942616103) (lf 972870984980430890) (lf 61029942616103) (lf 61029942616103)) (lf 3244369)))) (node (node (node (node (lf 1335431) (lf 3228009) (lf 1335431) (lf 1335431)) (node (lf 125906229502117) (lf 7822239236948668891180) (lf 125906229502117) (lf 125906229502117)) (node (lf 14564335753) (lf 1103512759717183496) (lf 14564335753) (lf 14564335753)) (node (lf 57731273498665) (lf 972886378143219782) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 918828891648401540) (lf 1035927978913873974) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 102816082649251) (lf 8855401024664405458996) (lf 102816082649251) (lf 102816082649251)) (node (lf 8781650092566125297862) (lf 1103503965503078436) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 9372026984762097385646)) (node (node (lf 14295474325) (lf 7822239228152575868956) (lf 14295474325) (lf 14295474325)) (node (lf 1080961229026295952) (lf 8855491097756464660534) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 9076798002144061571222) (lf 6493929530858903093260) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 140754200477940)) (node (node (lf 86321998758028) (lf 9150395800859894513704) (lf 86321998758028) (lf 86321998758028)) (node (lf 1144019321196298414) (lf 8855491114249139077204) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 53332689952801) (lf 720660609754202138) (lf 53332689952801) (lf 53332689952801)) (lf 3195163))) (node (node (node (lf 13221568645) (lf 3391859) (lf 13221568645) (lf 13221568645)) (node (lf 100617059377319) (lf 9150539918246993887276) (lf 100617059377319) (lf 100617059377319)) (node (lf 13893198019) (lf 134699570495500) (lf 13893198019) (lf 13893198019)) (lf 1630361895557480490)) (node (node (lf 1695919) (lf 1117010364392734806) (lf 1695919) (lf 1695919)) (node (lf 1351104630041640972) (lf 9150620987438333214772) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 132506252353741) (lf 1103489672657010736) (lf 132506252353741) (lf 132506252353741)) (lf 141303419117745)) (node (node (lf 14429642899) (lf 8486421093999130017820) (lf 14429642899) (lf 14429642899)) (node (lf 4228309031) (lf 9150593969139103825978) (lf 4228309031) (lf 4228309031)) (node (lf 1777879) (lf 972854492306014220) (lf 1777879) (lf 1777879)) (lf 141304358887615)) (node (node (lf 12819095707) (lf 9371783751342576058408) (lf 12819095707) (lf 12819095707)) (node (lf 15235326147) (lf 8855491115348650704982) (lf 15235326147) (lf 15235326147)) (node (lf 7181492323) (lf 8191327234213792120864) (lf 7181492323) (lf 7181492323)) (lf 3522861))) (node (node (node (lf 1122313) (lf 3441023) (lf 1122313) (lf 1122313)) (node (lf 7046766631) (lf 8412535051706494795828) (lf 7046766631) (lf 7046766631)) (node (lf 114912724082829) (lf 1103472078725873686) (lf 114912724082829) (lf 114912724082829)) (lf 16175177901)) (node (node (lf 14026940557) (lf 6715371533333206204444) (lf 14026940557) (lf 14026940557)) (node (lf 7449468971) (lf 8412634131997808754742) (lf 7449468971) (lf 7449468971)) (node (lf 14430134419) (lf 134703328591940) (lf 14430134419) (lf 14430134419)) (lf 1859795)) (node (node (lf 14563942537) (lf 8486511165991677591580) (lf 14563942537) (lf 14563942537)) (node (lf 450601) (lf 8412724216084984234060) (lf 450601) (lf 450601)) (node (lf 14899888282) (lf 7305631311597431685142) (lf 14899888282) (lf 14899888282)) (lf 1157564758855909600)) (node (node (lf 1008894837821505680) (lf 8486466136592473571368) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14295867589) (lf 9372026976508780085344) (lf 14295867589) (lf 14295867589)) (node (lf 1603338648727093284) (lf 855775195645329446) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3211591))) (node (node (node (lf 614411) (lf 1035922479140667403) (lf 614411) (lf 614411)) (node (lf 792726454291169416) (lf 8633995059783214399540) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 5302214727) (lf 1103489671583268896) (lf 5302214727) (lf 5302214727)) (lf 140203907735783)) (node (node (lf 14161207443) (lf 8855211860285916020764) (lf 14161207443) (lf 14161207443)) (node (lf 3288703017) (lf 9150548930943806783542) (lf 3288703017) (lf 3288703017)) (node (lf 1098997070629994644) (lf 1103512765085892696) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 7986667575)) (node (node (lf 10671579283) (lf 6641602578033813061672) (lf 10671579283) (lf 10671579283)) (node (lf 12550750362) (lf 9150548947436481200212) (lf 12550750362) (lf 12550750362)) (node (lf 15101321375) (lf 7231979443291280621590) (lf 15101321375) (lf 15101321375)) (lf 3244301)) (node (node (lf 55528894341157) (lf 9150620980841263448104) (lf 55528894341157) (lf 55528894341157)) (node (lf 14430036163) (lf 1103458883646619656) (lf 14430036163) (lf 14430036163)) (node (lf 108203214782563847118798886) (lf 8781505959779352690736) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3359063))))))
set_option maxRecDepth 524288 in
private def p34017 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f4c41147f98fa61fe2402c8051061208640288208f4720bc3d1476390aa1d8a3edc8550fb51e9e42a87a68da7210c3694765907a1b4a009c76500251d8e3b180129d7b014c75e4ed381ea01447694eb580b63ad273cc6e31cf11c9637187249cc71b8c73145eb8dca17aa125c05b0495094e02d8252849f016c127424d80b60932128c05b04a113e637384f8829701640a545e98dca17a22f8c6e50be117b637285ec8bdf1b942f744ff8dce13fa27dc6e709f513de37384f689fb1b9c27e43378dd20cda38fc6e30e3d1c76381871c86671ba41994e3980b638e27bbc7570e593dd617c8a4e9ee719843964f718b9e00a27b7c75f0e593db6332846a881701742054f6b8b2e3da626d85629ecf19e47b2c7550ea11fc63e987f09ec70f4c7b0c4bb08d51e76429879c9ebf00941f94f5d83823d1a7adc0f900513d660db80c09eaf009c1f94f55827a040a7a9c1e904513d4620385209e9f0bcc3504f4d893218627a5c54f0b6d3d26075848d01813d1e0758f45891e03027a1c1570a351dee3bd808892370e2448d4f41898a16da79fc0e301811e3e417878e9e7b13143654f3b8fba1dba79cc54f0b5d3cde06f809a9d7b0b6c75e47eb90aa1faa79ac2e701813cce18980c09e63011404e4edb81d63cb2055c0ab1db604d2797c0dd1e5928264fe8a030ce22822796c05b05d20302795c4bf0d950d1602180a080030d140004f29897a0302793c0b3063d3c9601580888f6b1dcc3da4ee188ee013c7704f23809e0fe2790c4c301813c7e17982ae9e3b104c0b4478b8f1602aa78dc04501353c6631b84329e2f1dcc3fb47838f0602aa034c04f00d10196055878310a61dbc032483f90ae20fc36949a3870e268a766c7730f81018e02780628f5b013c0188062846b167c2554001809e000440287ad046a00340018ecc8003013c3bb879900013c5617686a09e2707ac16747e78fa61f9a3bdc77b01553c460f582248fe702ac25587f30f053c3e17686c09e1b011c785c1e904493c1e02780c51e0d3c2605783169e0f02140318f058ee61dfa431c05b10c53c0e0df8ece851f01f41474f0190ba1f2e42b87ca8f031fe43e987809dff037416583169dd303741658ee89dfb07bc17782ae9d6b0ba4125486385d23ad2425c84d1095200e401880710c51fee42b87fa9df70c941b947c9847e0d423b6c76d0f913be65768567160d3bde37b85750e6d3bd6193838d06e53ae606d8eb89de7119c04f485990b621647524a4f892203023d9c0d9149d1e1614880ab0f0a1eca3d8c8530f613bc60e380c08ee721143b94eef90b61f223bec8550ef93bb672088089dd7176c764c6d31d922022774c04301353b9e42a87b28ef71e0c429877a9db3011404f4a4f8072026a47ec8fd122207fc4b247ab807200ec0cf47698cda293a3b3c7e701561da43c547618f561eb43b087670ede1f9476c47878f0e02aa772c2c704fd3b6676c80649dc702ac1fc87870fc321143f04ee1876e0fe2000c061000204ca76fc1b907453b7624580c08f131e240554795908a1e5276dc795108a1e1a3c4c7890f2e04ca76cc00507f13ae60cb8eb88f23214c3c84ebb81563aec3b74a4d94a219bc5264ed790661aba76ac2f107453b4e0d581329da3214c3d5479f90aa1e7a758c0af1d611f7642987dc8f0b21543c24ecf85d60e8a766c13300c23b2e3c888530edd1e3642a878c9d93216c41e47a58f4a3b1e0f28ec5865e00d41004ec38ece1eb2760c2f506a93afe42e882790ae209a117c2f10555089e1138019045d3af60f382349d77214c3c14eb98082026a75bc05b05ea3ad60f4824a9d67016c17a81e9049920e643086af0ed71dac41c4eb181620e8a757c6ed0e6a390e721871a9d5b006c013822487431284235439f874202ec1cf4eab8eaa19fc3a64ea18dce3a820f8c1f10dc13aa6373872c9d4f05141aa4ea58dda1cda3e2c8570f893a8e37384d51d430f7c27b4e9f823a0cd637483349d3b02fc2cb47238dc614f43914e9b8e0e3a6238ec6e30eb21c7250bc367142d3a6637187228fab39ac014476d8eda1f5274bc04304513a5637c87369d27047c0cd4e918dce134c29b811f09f13a3e37381250669210642086d29d1b1c043a64e8b8dc61c0c38f4e8981ce0c5a743c6e30e391ffe42d87fe8f8f21343e34e85804600942e94e83811e076c0ce4e8185de0aa273fc657087a11aa73ec7330d5a216442d88329cf71b9427b4e798ea61c7a73bc1eb06fd39d61be837f1ce707ac738c2f105512dbe5b7861b0c4e2dc25b7cb750c3a2dba737c9c116a618ac5a547258eb61c923cbc82f0f2d39b605c80289cd707b43704e698d821b2c1768e67893a0302732c6db0dbe147a731c7030e450efe1de83bf0dc1398605680b503bd397e37187248e431b8c38087209cbb02ec0ef4e5b81ce0c723f9c8530fe53966088820b0051148e176869e8a3b148c36e851c8b5b16b439645a58b4a1cb272bc223041e00a272ac6d90e59394e17982aa9ca307bc1534e4f9092202e42b880a9c9b1b64725c6650e59392636e824306a9391e07d81010335391625984c70181390e4238e4190b621625d7c6df0dba185430782f704952df65be8b890a562eba5bec52d0a5e2df271fc4d709b200a271ec3030d6538ee193838506e138e60f782ef04a538de1b08e3586d626ca719c3030575) (ReplayFast.packedGroup 6 0x41660bd9057887a158a82ad025116a15b4455886787c2219a829d025116a15bc439856d1156159c46285270a5622f425c8579209f07642d84867a04a22d42b688ab0cc215bc43988670be217a402385c70b8a043c0145025a04a21cc2b588c509aa413c828c54109ed413e81288730ae241361ef88aaa0970fac2f750498e2605141a95047853a0dfa822c8cf208719b431e50418b86192281fc383207b05ec1be43758c82235c03d807d070e0dd281dc43d0ab940e603b842aa06f10e42ae50358e260514819c53f0a3d40c638981450a6e147a817c17b0abd40b62e380289ee71b947b946418c821d5c46285690ace22ac45a83df0c821d5c4628567116a13542b588730ea6234c27e902582564092815c3cd0bb140a609484fca04f171c2e28028a04b0d9c447502189aa157280ecd2f0e95405e2b688b4a01701e403e901a9fe712fc3604f3386163cca697c6d50e59228615e887e8c83190480588c50afa228436e874b0cf21a14343874f10ce01fc03c807d09c234bc2b08445097e16d40dc81dd018134be27186dd0e961a14343874f0ab606fc80b80c1030a132c1bc85b51fce34ba450c641201623142be88671fe621cc2af88a102ea405c3a848a187063fcc4398641201623142be886700f601f42af817b02ea22a480b874b0daa22841ba50178d0e1a140609015099616d27fac68701813fce7f9856f11693fce80588c50afa403c7f988730c82402c80888c49fe7190480588c50afa3fd43a586850d0e1d3c43390150b6616d42a184cb11a603041cd8ff2a02b076c0e980c0a02312fc2b888aa9eff047c27c48a18c821f3c4128fef0e59190680588c50afa01ec03e8f7f202e22ac2b68571116a21cc26a855f02f622a480e900b118a15f47bf88d1202e22ac2b688b50dce13542ae87cd1096228439686410e952286375870d0e02228446990152021406e18182bca02f10f480b855c9eff233c80d88ab20423dfc811c6dd0ab93dfe46788d12016231403d807f00fa1d3c3a583830cd20be431e869b105a12443eb87d10b6a0dd40e488a9075e0e4c18188a110fe0d843328f7ea0433fd43a7874b092e407e17c869aa037402c462807b00fa15b42b888b510e615f426a855f02f622a480d901d86ea0ddc1c183270e9e1c34450501b80fe01f43e788250c7a19a480d4f7f9efe234a80dcff50e95406610c8332a02f1b6472c50158c4e232c2a0901387ca13da808c71b0a4e0d7427c8125111d403e2a085aea01b0a74325500b9ffa159c75488b4a0130a741bd50078cf21b02802c32506ed400e0f582a8a003195c33088cf11963ffe03f807d1fd93ff603f807900fa15a42b58567115621cc45a86650cae198443f88cf119616f431f882d0f7e0afc0fb81ff111e3fee09583369ff3212c4144ff78e8e0df27fac70111a61c347f9c36111413fc626580c09fdf01fc03e865b0ca6232c4678fed8b7a18fa7f5c4970d353fa603f84830f053f9e06d80c09fcb005c11245a781d2169a7f1c3b71fc30fe479d80609e8b06ec0748f449fbf1ba4372822a9fbb17243244fdb80620fe479d80629fb300e404e4fd78b123f5626d855c9fa706f407e81849fa319942384fcf868204ca7e6c54f0b613f2e39281de9f931b8473580290b8a08b27e3c4db0af215727e2c0f9036a06440c24fc3866a089a019c0cb006611540444f898caa3e227e0c185020215727b8c5d11ee1181e30086070dc13efe2e986e09f7b3b4475e4fbb85d60c727dcc70d0e953ede1e283c30dc13ed6342874a9f671b6c38f4fb181e600d27d7c49908153eb602c81c301813eae12e80689f531c2c3ab85830e9d3e9e32b864e9f4b170c2f44fa38ca619e43264fa185da0c5a7acc0591eb11af635f86bd0e593e7e2dd85dc9f3b00ac03145a78b4e077a7cdc65d0e593e660e3839c9f2f0dfc1d14f95866a08aa7c9c2eb038e3d1a733c1c71ccd3e4634f869d0b92193a7c7c53309a63a827c6c67b01813dd607b814a8da71dac369410b838601647ba4035806a0cbc0854f7d893a3df27c5c34b0dc1399e17c8e669f13170c3274f878ca6193a7bec7491ef93e1619283709f0716840e74f819cd608a27bfc6e30e593df617c869e9ef7111c2544f199e320e727bcc64f0b8617441164f498772102a792ce6b04593c8e1cf839d0e163c6617c874a9e0f12342054ef38cb20b32765c4bb0d951cfe17c873f0745396632b872c90b71d2417c83a490af008c19a822c90ab037c77948538cb20b3a426c7b500c121160308ecb1da51c863a9872090871d5c38585830e9521063ac8e5e907b1dcc030477b80f21dea3b0c0550ec120ee0908e58846b11ec11a483180fe3c62417c0791e0d20ae02e8f48903f11e4791443180f23c92030c04f00c1019e027806682df01ec0b7408980f20222148c07d052105c603d817087f301541fc408580f202121fdc07f08610fde02a83f6847301541fd405380a608e211bc053046d04d60288134826f014409b413980a204e2099c051026510be03f842e810f01e4043443380fe10ca40cc84d108120364268818900321344004807909a20323ddc8570f751fa6422881e8f07214c3c147d990a61fa23ebc7d90fad1f463ec87d08f7f1f643df47fd900e1ff2412c83b1055206e41d881a901f20ec407476590b61d92411c85b1049205642d88148fa7)) (q (ReplayFast.packedGroup 6 0x1fda885c01b0042009c71f84fa9f6b1d547da51098d161724307510781ce077c2d181668fdf1c343a6467387f619cc40287ee9f9f06c40788fcea20b1374881c3c90dc1440605683bb009200a227ac04907e613d421446c985d20b140f782a88d8b1b1439486c8a1ff10d47eb50fd8a7216bc8428e44a1f7125c32183c908891b3e26d86cf0d9a157c2ae816d085a0dcc8588638a1f305b42168560a1ef023c23750f580b60302879c67f21e31c243a550ef8dde1c6a876c7130dc13c1e2138f07085543ae2a38ea0a1d316f42ec50e7837241fa872c6ed0e35438e0ce819b0082027a870c43d08e1437e2e085e8a1bb1c4c28d50db8cda41ce2de90730c7143662de8809104618e286bc66b0b7e18e286ac66501320b3a869c3d707d200a27afc0171ebd43460fd82ff0581433e02280a0a19b176c865c807106d3aae03b82889b8f0d046e34ddd8e123aaa6c2cd8506863772864c54d1d0d431e7208734a18b196c39650c380ee059a860c54909f142fe03b853f080e109a85ec07702d142ee2989052a17316f42ed50b789aa158a85ac65f059d42ce14683770c7642c641287ce9fc711fc7f150af8b0616ca782c02b00c63c1421850ad9032217a855c2ef03de0932854c2e903d209dc12650a783e61b82852c6e103e60dfa851c597015e1332850c0f50155427e0908336a13b06fc1bc8184a1371bd439a509981ce425e0dc80c0a12b039c6edc1bb0181344e0f582a684db09b4689825d1bb509b6137825b04da344242cc859108d424e26e8519078a1b82848c3ff0051421602c9084a11f136c817508d8b7a1772845c6af21131dac42750878b7616fc588508580ba1472841c49b0e9542063058252810b3c14042507f85e20302055c051015541160258028a0871d5c3a5501b8b060e7a80bc5cb20171c44370500181220b3a7fec2d703ca0acc1484fef890e17d41fc41bd837a03f40a54eeb837e0de4178839c9d2b0ba413d831a864318ec1c1828b06f50c6619080b10631368604c81a091af153c2d948d391a6235c4cf8629156d235e3168627132d234e564899d0c562ad2468c49d0a45233e2a88724919716ec2ed48c58bfe205440448b58b763baa369c6d30d5d22ae1c48e94915318ac38d487f8e0e21ce3ac871e90cf136c2af47bd81f206122a1c66d0e6901fe03f887310ce234c2b785710ad622d445588c50a863a8a320c6df0bd101fe43388d30dc601fc396875b118a159c3208547116919062b4856711563a8c45a437585e20e9203fcfef11a201e403e807f1196198c822887f105a1efc80d407f9fde234443388d30c82235c03d807f00fa1ef432c8665119e22ac821866d105a1f447fe856d118a22d41ba854309aa22a427b817b07aa36842af8da98af61112447c4d509ed1ef643f8da9020a219c469900b200222ac7fe856d118a22d42a184d5025613dc44783cd0f79402e7f7900b11a13fbe6d4886711a61b8c03c807d0eb21cb432f865b1fde197443f88cb105a22ac3df856d057e405c45a4da990ce234c6d488c50ace22d42a388bc9b53219c46986e30eb636a439688b50ada22ac32e86652002234443f900b905a1efc8054da98a9a22f26d0cda11b520bcc34c507d8ca61cb2839c5d920cb201c414505b8eb21cb23dec07900fa07fc15f87bd0f8e201c19886d10bb9413632d86caa02f07fc095888ea023037c04f4fff9d0e1b6c2f5487d8e0a3a1a433c87d116a219c2a488bd89aa13e243ec87d119e15b44558567118a3ffc450852b11793ffe83288cb2022212432088d70dda1c6c31388d1097621f4467865710ba1d7436086690e6615cc79c48a1887a3f1a43ec87d1156405c43e88ab10ce135427c85410ad2231243ed06511963ffc41488070b7a4044424864111ae1bb482688b510fa1c6c27485d890fb4194465862711a21974315887d209a22d47ff882d0f7e01e403e8567118a1d7476582fd06222282826c86720f5404683288cb104e40447ff88cea02341cc82688c50eba209c7f790651196416c43985710ade404445588b507be39fa82dc72d0db21b9c82d88b50ada22aa826c867209941ee26a83df09f941e60bd837ea0e7219c83988c5209b159c45a84d509fa15a4826507390ce41cc455901720ef135483ac54109f141ce83288cb11a2189c413880b10ce19048009073116a135427e83cd0bb216e421e864f0c921574179857b0d3d41ce4139001087a41cc1e69060a0e7419446586270c82235c376807b1f8e22f4295871b108e39043e5880b00fa17642b785b90da221cc32483770cd222a481fd03f0e6941c626a84fca08b190446b807f00fa196c32a904511a141be10f8336a0db02640bd819ea0d71c4c29250698e260d4a832c86706d60d9c43e9065111d419e1f284fea0cb086419b506381ce16bc0dd8e68a0bf1d743964f418eba3d0282ac07702d5414e26984f8a04b208c3dc4867a04a22d42b688ab20a6219c4655053a0aa133c8299025116a15b44558567118a041482f88490ff6209c2788fff079a233c830c4b91cfd417e82a86d920a6409445a856d1156159c462864111ae1bb438d862711a241763ae8f9aa0ab414c81288b50ade21cc2b688ab0ace231432088d70dda4154465905b1092217438d862711a21d7432e84bf0d8219a439a8387207e22a282dc7cb104e0dd47ff88a9119e) (q (ReplayFast.packedGroup 6 0x498e799900105f21b1a800cf3320020302930c45b111d497e38586e09b7f07346df4ff9a1ae3fe4916525d82263d5292dc4970d893d6e27b84f907763d6a814c3ed205149667e285b2a4af1d4c8d352558a923a82929c365140d49461b58990a49f0d94505524d803608aa925c361162549261f08e30a48f137401452458df20e2439a5243952649061b08a58a47f0744060523d8486184a91dc3cd1c6148e6387851aa46f095c2ff523587920eec2f451a985ce46a28eac1f323a948ce3888350a463125c360522f89be00a2916c62121dd48ae387860ea4530f8486f5227842a17aa912c66f0c423aba911c359164948861b08a5ca43f189c357521d892e1a7290dc527097216ba90cc2150be1485e41388350d59485637a866f0e6548369068b9ea42703ac18f521187220d4a907c28705860a12906c66f172d482e1b28359136548261b28359136d481e336867117a1481633686711731480e33686711579480626f86e0a3ff1c047da4d2f9f6a1d5469751fd932a0dac55651fb86b22bb28fcc39723d547de8f690e706f947d61ac8afea3e70d941b38a04a3e30dac4cb51ef86d6237282dc6e320b547b63ae85b4a3d71d54697874e9337266c56251e99eea05a28f3c7030c2147961ac88a4a3c7026414a817b053241b40ce855f01f6053436e8e4d236a0df43aa90e70372016c8e551e18cd62e728efd0e50e361bc455151dd9caa157a8edc1310a19476625c91d78a9a16ba8eac1eb0bd5474e3368eaea3a3012c23951cf86ce0d6458a51cd86c224928e5c355074947264308ef6a38f20944308734a38b0d8452f51c387de470611085eea37f12ec1f08424a37b0d9c5f6433d8532060c19e51b5815a02448da80289033206441451bb86d626728d9c66f2135318e0da80c08677156c21a8439051610b40c1837905321cb436a874f06760cf68cc8029098202442da847301ce46ca19dc6e50daa1b8c02c805b00ba222c4488895110a225c1ab85250b7a1bb444088870c7e13444148819067a0cec63151b986ce2e2a8dbc3ef08e546d6261831308e646ce02582d2a36319bc72151af86ce2e828d6c2f30d8946ae1b08904a3530bcc36151a78e021d3a8d2c36114c5468e5328361159146864aa835d123d467e25e919d87c611ca8cdcc8b1a02167c67b5199852a0604060519786ce255267dcf010e69322667d859b0b4232228cac2f30d39464e2978529154146461b08880a31f0d845344cfb990e167c67d518d836a077a4cdc36b1335129e06884a68ce7120c339485781ee215a8a2c0d12289231630d88c4a21f1cac88751218dea44828c5c4db2069428e24790a2a31300b403051338cb244ca84cc2eb213142be3ab90ae9e7b1d7479e4ecb8cba3b2a11ac0d5046920c62418830905f00ac4174f0b84f23c2a74ac0e31d29461e30d88caa1030bdc840485b838e216a2d3c1bb0b4d410632a9040a1e71d548794e8d8ea63a32728c2ef1ca145d68ba9181013d4616021822ca307111401383c7205e0ab28c0c019003645fe154917d817e11128bdc7290e961d4436e83790abd08de2fd8236a2f305ec2b051778e52403a8bac0b101660aa40138444a2e712748b8c2f3018145be0ff82bea2db05ec8a0516b8aa6397a8b4c53309ed459e2a0888e857b20b43df82bca2cb14fc28e51638c3e07ec46547af90161eba8b0c023002e08aa8afc1e9049d45762e186550bd53c2e01e8f0a90c709dc4314f759eea05aa8adc49705e6191434d4237800608da8acc58b10cd455e3ab874ea2ab011c0975153879e42328a8c3671231453e37d86f10dee2fda8a6c0dd05960c728a5c7110b82183a042c02b010945262ef9147a1961aba8a2c5a109553f6606c8fd8a28707ac114514189aa157a89fc1c10f7944f637083bf227717340144e438dda390c3994e8183de3a02042c0c5010a018289cc0cd00c13ee61d18fb9073944de32b85cf0876192289ac3170cbe0c7a34cc1e904a51a5e34b80bf0d3144ce14e82cc918b16ec465866f118944c689888b10a5a22ba898c52f0a5622ea897c6d90daa1492896c193013944ae0d98509026944a602e8015003e3f7c64b512780ba016c3878614a24b0b8c3bd5123851a38ea890c66f0bf9447e3378389213510c62238430a23b16b40b4511b8cbe1cb2004c7e30fc21e5c3c38009026944562e085eaa1431b7c36d85209fc31ba439646179fd21dba170c5bb0bb1000617080008c27185c36d86129fb71bb43994ecd887a1922718c665013211ca711c709222938861c38ea49bd306ac8504de783fe177a6f1c65d0ca61112001c01100063f826c2c44707e51f6e32d85e887a30f443ed87709a2f198c3964d1587663f6a683cecd060d235605c80b500ba01646f38596913f017402c80571a2e341c2838d1490fb154c74c855310fa1c043838703016e02d402d80591cbe1d641d28de3113e23546c2487d817202d402e805910fa1d4c2cb87051bcf136c290487d817202d4743887d0e02165a6f1c0b9016e017402d85f30d3e38846f38de30bea37a2710ce311c4217dc7114e318bf217ec71848d58712235288cc05b00b21c1c1aa511782f6066a88ac05d00b619fc30b4e798e0239e2889c05b00b20d52888c5c10c29443e7ef82d08ec31914323860e846f1d8411b510d8dbe07d241ec1e305c608da253c4a7107a) (ReplayFast.packedGroup 6 0x18fc3ac92cd06b21c7c383891e8c7f10b42a8882d239246bc2168551105a47241b3895517522e4c5c5817b211e41e42de8b7f051646e431f51c9951e242454a8a8b151205ec8479079150e0a2c7f691b986fa20941c191c8905b0cf4942833b1f9220b2816c5f10bd60fbc816482d8aa20cf421a833b23721d748ec875d097e47b4216882d235e4b7c1b38b93246307fc2de9230905b2a3c5458a930b7a0d844168a58a373416c2a892dd0ad646e296fc367147d4b762b58a888aa30cec19e8551250a3f22787cf0f0d954b6e3ac871d1d0e1b6c2f4845b1c9a3c5678a86caa5b310d40bd90790abe1b7c73a837d0bde0bc423182a9033a4b0c00f90e69f930f847e492d78be205ec73a52d58e220d527e4c3e1097611cc3d991bf00ba3f22967c4db21b94b1e2ad86e09f931b941f084730bd217c436f86db00863f222a8c56f067a10d419d92c7259e1d74966875d097e16bc21692d525ae15444bb52d78eba12fc2d791ed25ae154496c5231a462409296cc5bd06b220b449552d78eba476448b52d5897e1d742d7855112d14b3e96392cf20b6159c5ec52cfa58e15bc19e8435067610b496792d502f6423c83c905b05163fb41be882507060bc443082a9003e4b0c83f839125ae159c95452d7955a2a8477b8acca5ab4b4496a856712c60d648e58922a5ab1d64969c56712c54b462b3890ca59f416c964c56717954b1e1b3856f258e244c0bd855f0db21cb43ae856715514b1e2b7833d086a0cec21692c725921d748d592cd82f64772964c56724414b1e96485bd258e12fc3ae91ed105b072436086cb0cd20bb435082fd01ce18e43888317105a090c3eb83af07060d42812c5bd211a0f3423986c10d96020433482fd0c72409416052319012208c9188638a58f159c4868889258d4b2e06e86c4a593243c44592c782f641e41be82f107224b1606092c3811e075c0ce52c18e26051428f52bf897e16d295ec4bf0b5d4aee18a830d01814ae638792b7880e146a94ec7110e3d498e7408350a33f12ec3604d2f8116467a19ec33b067a1d5493f8d2f24c64a7448f835912114ac6380874aa53b0cf4931929d0eaa49fc2b892af86b22b62955c57116954a76931926f8ae229d2931c33b067a15bc9379262a4ef0d64493526f8eaa49fc697856d06b22472932c56d1279498e69792358ada241a697d0791a5e460a918c6690d810cf619e9079246248d4484836720b6255291ac33d246215c453a836720b62d4a918d0790ada15bc48390790ade15b41b3905b128947e6174827b01c60c5a8fbc947200224fa881c3c7220547ae88a86130d8a452c43151d7898a475a8f1c16d0abd472e383871ea30314ac2978baaa00316fc33886389c9b1d643604b498eb23a2a22cc4c50d810cf619d842d0516393419e9001169246048d4845912a146a68ba8e812395116647d8939129a07fc7f68829105a201c3df908d08b20afa5a4c1870ae22d249588a2f14ea2d2c7f681ff105a1efc15d82fd1e79400619d90010ada159c2b791a9128a2d9c0bd875d23b946a619d91750ada159c2b783672351472e8c1817b033a02fc05e855f033e0df436e814d239546a648391a914f1460619d8e4d067a46048ba927b1212460c0bd819d087e122c0cf83f302b2056c21151d5a0ca454a8dac497018146a60bd919983b20672800c75920021114013917fa3520aa2800c759091648c2726c023004a45fa19ed181246a11148ea8e6c8677416c93b833b0eaa49fc8f591f90e5a1b6436a855f0e960de40bd9001067a4994442433d8ade21d41b0886a867749dc21a905b06760dfc0c0817b24c60cf440c856b255520668dc8a88867b159c2b7905b24c649ba19dd277086a10e4942905b052a0a648f191b5067a0cec2b5895510da03048cc837d07220d8448f433b867a49dc9428439053246d421a833b20b622dc5c59199097e47da19dc33d24ee4a1421c8299236a0cec14c8295051610d421c9285085a2e344588a89170e1bb4060802923320df42af8391099e1b7c57391c306462e0c2de88191fd90cf693b8439086a159c2b78e4d250a0a648da91e320b6258c43a84bf0eba0cf48fb4e4d8ade159c93b8439086a478c94e833b8eba39342af8367067524ee49d8b49127215a44a54b498ad615c45a4493b8ada159c2b7893aa51b010c04e5277a4ee416c94692af256b2554959c57116a54ac65a7857112a14abe957836712114abe2b8836714e94a3682d856d0ade4a3448352ada48249c4549524186ce4902955d197121149b61b3926ca5530d6458552a794be2984877c61d21dd4a9624585aea4df4a744b151fda3fa0d9c93752a38ce22f4a950d267122d47be1b391eea53f0c4410a82cca53b0d9c486529b81be027294cc3c90ba546961b391a4a52f0d64571529586c2295a949c28925233f64169528f86ca2722946c36712894a2e1b5898ea513122c24b86c6a50f434c2f4528589c64a0e0c1855ea503122c222527f87261c343a7527d898a16ba93dc3c10926111293cc52d170500fe210803f085149de0bd855f06fe138c1e38299088a39b4049811b033d49d624b86a0a4e70d641b38af0a003125c17c9000a4e30d64578526f86ca27ba936c359125549ae4cf835f14cd49a62958958a4cf0d94478526586ce22da931c4bf0eba1cb436a837b24c6016402d80b72395)))) (q (q (ReplayFast.packedGroup 6 0x165a9b2c17b26ad4d8e26e8e56a6c30d84584535f86d626929aec0bd09990e8621683a0a6b713743705359885a0f3423553579cea0cca9aac12704460cda9a8c32926a14d4e2ba9214a6a34b5c73c922ca64b01140cf522d82f648b4976837502f64b5c38392f726494d3e336924486eb0dfc1ba837ca69b0c0c357534b87d217b25b4cb8d0ada2da25b2c56d16c94d263358bd48e471c14391534587c211aa99dc56d15254b5e9a2930125ae4cec9a3c5670ad229d29a2d30125ae4cec9a1ca89268315b453c533f8cda1be4399533b86ce4cec96b93010ace4cf62b48b52a6770d9c96b930117164bce2b68b66a5631254222522d82f64ac42b05089a5e6422491653398b8248aa99bc685096a1b02997c70f265d4cd62e085eca457101c91553338e224cba998c65b22294cbe2038614a65b066c0cf80db013d4c969928e750bd54cae37285c120154ca610d85f0a64f162c847498d86c20dac4c651b78cc202548db52d787c24b5a992c5c71ce14b5e33092d6a647123c990c43508d54c7e24a8596a63b015c02c8168a637007c0fa829f01814c660cd81bd02c94c5e0de8168a627016402b8166a6030f9498984d522da05ec2c78563260211140138e70a62b16fc335863aa62713548b6817b09ee158c97684950a66165a095c12b0669190627b87290c810c6e17380dd06354c46316862515794c3e01481771ce14c360eb81a101b2058a985c3930e1a498a984c6610bd14c1e1b3930586b20d944da530385ce0aa2980c17b1ee61d041be52ff8e521d3297ec3bb088945a62699168864316fc338832121354bee08f9070a5f31c4412185c10c214bde394871ea5eb1c1c2a58e98a5e719bc31086aca5e30d9c95452ef87ca48c2976c1c706f948a63309228a5d719841f585e8a5d315d42968e42a5cf39ac11249618a96398a4a8c9510ace25824a8c951170d4b9673c8b20a5c70e4c1be52e187260dea96fc5531cc54b6e3828e98a5b31b7c30852b388e61ecc21249518ad625424b0c56f12c14ac683c91a90cc24b62957c75325614a9e32d85f09eb70d9c5634e5f86763d6c3ac85471cbd43ae26a90ea8da31b441985263a4c60dea94ac7110b9a1b828f9c6df0dba47ca93bc36b132539c61bf8e7106f949d603b8424a4ab393c38d51f3848e18623e3c7c7100e0cc48f985dca2ef13148bb52438b8e08242f552318cb6437a8fdc5c7041a17aa7adc33b09aa157c8b691fb24aa3d6c4a251fb86ce47ea8ffc70f0dc147ee19d84d50abe45b492a8f5b120d47de11e85cd03e93d6e8fb8445004e008400d85451eb547de3ae848b201d47ce1e6810509f947b6556856b122d258e1c7837a928b47b44a2856912c547b62b8856b16cd24f68f685690ad624f28f6cb5f0ae2257289ec7112279241e4838a790ae22432483c5690ad6241a8ecca7b0ae2243a8ebc4d50096011c27e51c986ce2a3a800c67120023afc84d4e4d8cb639328dcc31105a546be32e905aa34f07241d751a18cbe1b024cdd1f31335465e33886f50e6545ee121923294530d7451450fb80ee10a24a0c36b134124e6389910491f3036c04d482d8daa1b5c30745519e1e49d219dc33b0e521cac32f865d11f2154493f89411f9220b48d08908905b490c1b392b28aa343ec19d865f0cba20b447c917b06ce255432e89390ad215444a5517ba2f643ec19d88f90ae219745a9865d0e52472c957517b86ce43ee19d865f0cba20b447c8a750ae22422745c56f122523e619d865f0cba23e47e487290e5625042b78e8b0cba0d9c832c56d12893f2683c9183092e45ea745c7290e5619744a0927f1d1615b45414e8b8ada4a524a0c70123fe1d2c22290fb078e1b8247cc33b0cba197c41688f90ade15b44a048f98ada23e47e4833b0cbe1974416856f0cb61974394842d20ca465c1b38e8b1289465e32d865d127a07fc2de8729127e47dc41487c7100e0cc42ed83230c3a24748e58944a0cb24f40ff842d20ca0d9c5a48944a0cb47dc414880709de423247cc33b0cbe1974416856d0cba197c2b788f89f930cec32f865d105a15b432e856f120d23ee1c8907e910b15d4399482da35241e231fc70706a1154639491d6867b15b453e433b86760cf49428fc9067a15443aa882d0c7e49fc19d91fb0eaa409447d86870cd249fc21a8359085a287c57488991e422212812c181072e157c36e874e910b16f40ff863920ca4092416c63f0aa20cf447d86870cd243cc9428435067610b45088a8f151a16fc31c8829100e20b47e48a8a905b1d5493f8a5921e62a34442916313220d8454991a7072e0304261882c8c7f0cf4942833b1f9218fa80ec5671245212e1b3892a8c7f0cf42a88755259a49fc19d856f0c7e49dc489463f91f619a43aa92cd24fe10d4216863f109616f431c8829100e1d542b3901d06b223d280ec1ff204a0d6425f892290970d64492463f885a243c2de86391052212c43490f30eaa159c48684bf23da16bc293863f122e469c84c86ca9f671d54774c7010e3d23ee3aa901c905b0c54365463f86c24a9a2a8c33d250a0cec2a8882d0c7e4b64484919710da10d421c875925b623ec22d8fb30bd123ee81687591c9a1b2c7878ee90d4211cc2e0870307de00a40f4840f0c2918fe4168551067a0cec216863f097e1d7496688fb12a22424918894c8c7f20b42a8842d2392) (ReplayFast.packedGroup 6 0x4ec61b08aeea59b153c7a0522d8afa40ba847c579211d1626966922d0b1146668cc8464a64f0f4c236522d88ca1d5c2c19327245a43f29abd1e511294b3630c92cd276211940bd837f23060dd49ab875d26d311940bd8e7100324cb41be837f05e23a04013801f235207642bd93690b6e11140a8856326ff1b741aa5357a6ae4dfc2b68b72a6ff05ec1bf8e81051639c40f9802706fa0e0c9ab8465235215cc2bd84450ac61b749db93b526fd4ede2b68b76a76b19a4338866d0c222fca8c1c465017a15fc8c19178a6af2e845d48b7f0dee22dc232817b06fa39c41bf838300320a2c74082f1265a471c338866d17362e943ae9357152646a40ec835926d216dc578815125a94ece42f8736a763233c23253af82e64bb29d6c077274b153c21553a38dee4e9c39953a1838e39a29cfd37505813fb632e84650eba05ec7f6801f1ce14b36232817b06fa0dfc17893510afe074c8bc819d08be3f32864c6f70df22bfa7f6c17b259a0df41bf8e830af615fc83f42bd88ca05ec1be837f05160bc49a8857f03a645e40ce842d01020af47f6475b8e0e1d6c864535188ca05ec7388e83003e030421a857b22f14c9e1cb817306f94b0e1ca86870e9948b61ca837b05e61d427e4c4b91e953a5e2a6872091ab130425780c08c3311943ab817b0afa0df4738902522f24b341ca801f1f923a0c9a880c088cb1864916846511aa4e545e5481983d63a5a232c8190b121192286c3671571119640c93a508ca4e8c2b38619245a4b0c5ca8b7b02f64dc4376857506fa0dfc26786dd07063a0439b885f100214340988354a58746048e2c52d16f52066961930b274a186491691c502562062860c11f218144ee04f819c9edf172c89d4f618cba0f7c7b04619a74618627a6c5cd047a185230cc61906ce3d325d9c52b17653d36993872f1ede3d329c1d29500513dbe37384d502f64e7c85287131edd3d367a693831d3e2aa29c1cf4d26ca2a249d093270e5e4e0c2958a970b1316247b75383a6ca3d349d092211e9a4d949d08a15264e1bb49c1899502f639d4738823b25914eae31589f0a7530f6427e5327a7563d3499393a8a7574e7c7a6881927534d9455753a19e9a23549d08aaca74f200c28653a1825618629c1c1fb27054b164248847104e39047f68ea5085a15cc2b04f4d9e9a11942c4c17b09b6423c1be8e710ac616342c4838f003e009c9628444946f14b42978a36a59301dc1424f4d9e9a4b0e1b393a49e9b4e7c9d384650e5e4d940bd937106fa1b7436f838f072205ec1bf8e81051639c400f837d0706159c9a38a8f150e4b0c2ba80c126fe10d433486710ac23d345464465a5921cbc7b7939f08c93dbe0bd93a1211d1196964872f26ca23540bd937106fa0dfc1ba86d925da06e42b091a9033a0cec2328f6ea5934b249d3916d02f64c9c9d053a7a73e4b229d2c61927473a449cfc17b273d4e862c68374a73f0df437384d522da4dc43a390a4a73b081c10b8028a7171c4412185cb08021852514c361134d28765148a1ca31f0d9c8c7531b874a0be417a8612a593186440c856702f639d419992a386ce2a5230cd22d11aa18645b3d2c9172518669c588d510322f649b28aad17c218640bd835906fa0dfc73a8e7116160e0c1c8828b1d0207cc2b68b6725864c6c21a856322f215cc24c849d26fe47cc951519f8cba467a9cdcacd06b22c9a9ccc7131d4d4e5e32e8472a717159c30c533f89761b12920c66d267e3afc31d461991aa20645d48b8b26ca2a4c5d088b702f615a45a9835915e20df41bf8e7107060e441458e8103e64b0c83f84350ac645e436e85731cce12649bf86190ce22e6a40cc819245a49049c593959d3e4e4e1b38aa4a7230d849c7c36714bd4e361b38a8aa717206446a922d172648b446a92c8a20b441471952a9a5522ab29c4c077084d488e9118ac8a70f1d5433f90f30d863e4c3605297a52e2a0a40cd32710314e1630e862b13d14e0e3158e4e90334d9492088d510324e0c1b3930b11aa4d94920881924424e0e46a8bd9148a2ec455681ff27064c2c585538386461bfc3e152418ace4902938c31509921b12920c8d526ca49c49859240a4e32a4c0bd92e324e1393e38d8e4f21714e0618e80dd01ce0672863d0c71065451e8a390b88f8716f4268876510121f0c84684ef06614d2604a81a0a40f481c9a48bdea6ff4dcc75f8738a53b1d6494e537d8e0e4dee2a98e98a6f319b49b95377823e152c27c51c7a38e4dce2de863a8ed319c43b442bf83fe0afc882d375217142968528e7091ab05ec73c86e311aa4dcc382908f09b616242b1910508894dce0bd922d26e21b7426a84e11ce20dfc1be8019003e3a041788553265a0fcc8d492ed26d20dd42cb849906aa053c21151a982f646a42b0537182f640bc987c56325da4c7a46ac17b1cf21b8c2a9937326e21c1484784db11aa158c21c90a5261d4dc673c93710aa61b7474c53758f7e204a9b9c11b012a067a9b8c17b0ac640bc21a936fa5da165a9b6d0cb0d6508ce2df86fd0cd608cc2ff536b87be4bea9a8c58f086a158228ec59308061472794c4ad1e5142de0bd90b6a68307dc1995301884a4b5e7db840aa45b4c049a8817b268248b49ab8a88a45b4d44980936525ae48b43a98f73268d4da68088f4503394d069b2922d0ace4d9496b93510ea63dcc9a053678166)) (q (ReplayFast.packedGroup 6 0x51a61f290dea8cf140489888b70a52231aa32c60b27b9231637a88c4a7ab194c9ea52c38eaa4b0aa30c0991fa1470e33291c2a8b3198c90c504b8cc2412a870c65721c147ee33191faa20f06e4883478980a21e22004c051001137a603d8de8a5cb00f43ea50af880e14fc2144f758622084414446958e121a543a64e9784821842451c53b215d0afe2f4924321a5042e74b8b2106ce0dac9728a631362153c4518491057e131403b810b02d21c243858f7501761a6a085c077098e05a40b5810b02223ea48ab858702954b9642182bf0eae0dac4d8854f00ee47a40b4858703861d42451c2bf10a31d5c7a546eb81d2293a15fd2e50dd615f48ab81b90eae1d2c17c88a303ba030424885af02b60cd415f46eb91461c0459088510dd62c7c1b589b103b207540ee8ff51eca1614060830d0dd62c7c2d387430d891bae36e86eb0e161c04590870916321884a2c884910160dac1b389b114c60ccc0fb8219230e2c42428c74707061c04590870916321c2c37586d50dba07243ab872d10a2518458f48518c422144a2cc71b0a4e51641b384f9024a298a428c6211092214440587d728c6288c33186651622421c57085d9079a0f3c8288aeca8c70c0c1d754618cba2b842b6917715d93fd63428ff4a8bf0844199545d886a1572a2dc2ed21293c5678a86c0a8b32bb42958afaa8af01dc0a2853f02cd216642c90e4a8ab02c4059869ca8a702ec05e869ca8a30524850544f8e22090c0a48354a89b04f41aa544b84f20d52a24c30d0d061b12a23c6dd02054f2e32d83ef26514bc606c809e87bb17141ee85e89b6b4f2c6fd83ad1b6948869789220a88b1c4c2905443869e09dc2f594418db60d4aa1fc23b03e91e7e3cf87709eb71bb47ad543d8c121b82a1dc1c707453f5e2ae85631fae070406054398e221852a1bc14302d150d607d819ea86719dc34182aea863171c92d542f805205dc1be535b8e264d6aa16c1771eab043c7aa4bbda29e2ef2a15c2d105a60c2c157542983720dd2947d28f1505509e112942583d24e62a11c28d057550862bc8866a83f047c83b541d87ba135c27e53d58cee192a99ec35f144d4bce979933d17154bce2b392f2a4b7196c2f54ded823601326e9d3df0d892da69ea8b689b9705dc08a819e9a6b12c492d4d318ace2762695cd2b1bda34d415b8dd29a5734ac15982b91a6134ae69582b51b95506e7b485612833123c2cb5417822a50560bc819e8ce70edc31b85fb0ce54c160bc9304a8270b9c15550ed89b643b2a06c0bf2819504617382ed0c95503e17382a69e1302ec7844fa1a7be3e82a06c0b3062d3f960118fe4a8170eec014413581e204d29b1c6e521da1b949009362a813397c1e54f5ba29e3d6aa03c11d02cd50160a2939920d2500e17a824ca80304c49d1531fa63e158a9ffc2f90d412d1e5a38385164d4ff621c846a936f0dac1b089b6a7f7138c0bc93fb2562158a9fdc55d0abe11140bc8e6ca7f305d42af53eba7d6395a9fbc6370ce54fd6411863a937f26dc1c289be93470e244d153f386ca278a928c36724a14fc61c38b34a7df0d549f6c0ff0dc14fae08a8334a7d30d9c4bf53e78bd617142e3833727cb04540144855808a21529f1c1c502d14f8609e8162a7bf02c405986a0a7bb0bdc12653db8b2e127424786c4a7b3064c0ca816aa7af0d9c93b53d58ace15a45aa524f832603f40b048c3917214a4461494192820d9c92752018e2648029e9c14102c54f4604c846ea79f05141a753cd823a0cda9e0d24527821cd29e5c3a7075236ba9e4c38706e14f1e38a86e0a78b275c1b28a92a7870e249e0c38715ad4efe1c383711e021ce2136c26d04e609bc12f8d0ea77b03ec37050c98dda43229c0c1bb0b2d48fe0eb923ea41306740ad819e928325045664d199a3220bc69f49a1a41226829b4c1c5069d4d961c391b2a6a302340ce530589c6157a5dec6ef177949ae4c6930524d54b165648305133d26361b3898ca35315cc2d7461989c21112257c0150042015c02e83f3084d0af615e8527095e186247dc499085112be232817b23523a0c1bf8e7106fa12bc00f88faa35305ec1bf8e7123520a7c9a849898c5626228e4c367150d46a623292ed03a616c28ccc70f0c2145be0de81628c330af42938465097218648b7518387fe10a28b7c46522de16c49d78ff0a2df11940e98ff182f60dd27f6c61d0c4e2af26d4c17b0ac50af615e8fed08ca13540bd8e71004e36a27f6c2bd08ca05ec8b6837d1ce20dfc74193af0af6007c83f4f5b8dea2eea6d4d16d1b52158a565c0b1015e0e92528c1ff03fa262a51ac1d90b6d28762d785b70b0a4052454c4b71fe116262de8638857b186415e84650eba05ec7f6936906fe460c1ba42bf86ce298a15ed3650b1205ec30c8e7506fa39c41bf919907060a7c1458e8101024e0415e8acb057e212496287bb158645bc52842bf8dda22a41b3828113390af6232858926ca05ec30c837d07060dfc145919901024724738856d053e007c31382bd1eb643944238e411d4a15cc8bc91a9086a117c80a8fcc857b189c0bd837f1ce20a7c1be83830c32474c15e8a3526a20e4450e42bd82f60dfc145861906060afc15e8a84a7771c443084acb86ce2b2a8e4d1c92772189c8e98a95057e29029dcc3671521422e336830321154ede9ce8332a76b19b4845d08b21c9) (q (ReplayFast.packedGroup 6 0x1cac36c861f0c5618a45cd88b7299e2e9243cc6e50dae1b5439386e30dce1cac36c8879139e275c313861d13aa2744a67c407299b1484307851b038a127434180c109921b2c0718428a9971b943738407171d2de637286e716f618ac4e549598e4e131c457c1dd0b6d221e37386e912b22a5c0838b7890df1b9c37488af10de041c44354c98a863bb485c54c78cb2172432554c5853a0a94114480f85fa203a882c28d2209530e9de8028a9830e4c8bd54bf89aa13e489fc563227e1572a5ec217066552ee14c837ea973198c10f9114a96f0854a5ac6630bd50fae1f584f6a9674804014545b893a516a9b6d36d0bbd52c621e9178a95f1c2c2ca874ea5db070497654ad8e121a24308525d89aa060c92e54ab89a652a638981450a414e9e37b93a70e6d4bc626886f71dee15d429493a6807300e4978503189a640c2a53c38d064e0dc2963d2c706fd52960c1837ca9471274a4653d58b924f52a50c6610be1527e07c80fb0abd39f630d866f0dea39f2a4ec4bf08d5526e33b8fdca9330eb41d48dfc9b6f1b741a84da39b620e9c6db407b80fa01ec6d1549784f207a41a382f5049508de243823687a300c41da845107a252560628060a9271a5c34d849d0e9d4b9e121828097cb16bc07485b293fb27f45f289f7140e186c4ff4be393ee267c0ff898a83f307e40fd8ab693fb2f8c4fe89f50c4227ca4fec61d0c4e27f25f1c6250c5618b45f14be9807a4b9a5f2d49317d2188c5f254938c3e18a45f9549184e201a2a47c02f00c5523617c869ca917429c1535489837e0de47e04d538352354aa43c3b708fe0fe2a42c0ff02954bf624592fca9070c9c1b9548183820612692c07d00f63492a3fc5e52749359e19f8d669f0700f411582250cc617a2177c0d51f0507be0f782ef049551f65e38b8f0a5e2f92a3dc4930782102aa3cc3bb2561227632a889ca8ef15f42af52a58af64a942ae4a5786c20d9c52b5475828a05a2a39c125066d341e0678d0700c151be17b8698a8cf012c7ab822ca84b11dc25453a5809608b2517c567145d4dde39485eaa6af487c014531d882a0a1a807c4c50eba403a986c077215d4a262e584090c29489ea129404a43f044419a5217898a4e928f2c12509f9464637786710e650f2636f855f0ac60f249585165823a4c3280bc6e9202d112e42e8861104e1dac86b844b0d6142163379187201b432c90f4ff78b9218427ead2890cf61922778c4c31de1379640d88609bc3110c2ae4dbfa3663bb48c34dab8a9e413a407c5bd101e2094a3785da9b2f485c31c4d838096502a6b6c58b1fa934f602c837d01fa00a24d0c9a106ca0d7c53448db963a0d6455f47f185460a5423247b7836a03a476e478b836a0612003c0d70c6e0b7c23b807b000e1fc422583fa800f1edc3c58007052101960278064918709e40f4824a831300b40798189019a1e7e0b8879f00c522ee17780c0917311fc1db83f685570aac15381f30c91227e32c85c3244d22762e1864a912f19e43614889913a225c05c888900b601641ac8355114922761b38896913719e432540b99cf202e244bc897110202e41b08e791129225e44491129127159c05b488b819e018205cc0b91112016c02c836706c20d54440487d8b92403205cc8890172016c02c835526ad02e62a9805900ae059c05c80b5015a016402b8892817302e405b8567117102e605c80b50b2e02dc00e8015111604bc44b8575113e21f4a3380591b2e016c6f2805702d209741a18191032e36ac69e80c50056211244bc889110e016c02c835506b2226a449c11f1175222e05b80b9016a165c26a888b10fa225c44988950a5a3dfc4348e611b7d224e43e84d506ce224c44e48bb83be05a244bc87d1ada22fa445c0b71116224e0c3805900ae22ea445c4d50aea3dfc43748898dba224c46d937711261c14380887d016e1c1c444888b118615d444b4d6d86ce221a449c89311b7398444585272639224e44588930dba236c6b5c5271efe44c246dc0b71116224c297871306c23a4444c48939116149c02c8057112622ee73081689127222c36e88930a4e3dfca3348a78dba05ec7fb902e911b22ec05b488b911a21f444580b7114e22ee2b388b6914f222c446854910fa02dc36e8567116e15ac44ecf7f10e9223644580b7111a224c38087070e0a222444bc359110d224e44a88bf0e264792446c88b016e14044468895113a1c348f2488d816e15d43808707112e0d64453488b86ce222c05b91910e261c3445d888691171b6c05b805d00b6016402b836706c22204388870d069e223444b838310b2489430e88931116196c2f491bf07ca4d1a464d15b0ea1231e268850a917715d444b48b187ca1f6a44ec8db0aea22fa444c89b0aea229a438c12f02cd1d962a4946a8a7b0c943b240b7816e231c438853d00b2015c0b08e9f1cc121c605b88c706ce222408e812510e215bc458453d86ce222205bc89d00b6016405b887d0ae614f445d805d1ad6140c2a98d6c913b21f42b9853d117602dc02e805b0a1214142a98de0816f02dc88c889c816f0d0c05b453d8a7a421205bc87d0ae602dc05a805d00b2446473c889d119251cc2a9916511760e9428183891b0551ce88c889d1cf202dc05a805d00b20cfc1d28d80a8e31d543f7546fa6e607dc14582cca8db1c441ab500d8cb24032a35c3e5111d) (ReplayFast.packedGroup 6 0x11663ae84588f73508c14693f50f71464e1218286a3131b1489a86c0885f0edc23f8451085d1fb60c581ce885f10bc3f687e107f144ce1f98424a05b1984816512784224f32857c65f20b53ef6089813f0a6e059a6b5c02509c2256e2b194810ab9255692a90e8901f19b431386ed0e364ed4407884e91b34b4c4aa48c18ad6159c4a648bf8bba0a641bd45dda94a00a2276c4350af615721f8c66307e247020e5c29d22660b4406e809c82130844166410786660cd402394c480cb14b427640618bba0d9c2ee832f09d61b8c1b28d6b193a018429f89e280c3018408285dd06ca23647de9189020e256c0cd8d6b065e31e41d48c93037e0bac64d80d509d632740d080dd02121b8c89388c1117e42bc23a854f00ee2ec40b08c090396167c1a38065193e323c73382e3194535ae7de8061020a17741b288d91ad6462637186e70dd22dfc89393c49ad70414083895b1ad606824adc1050dc6256c89388f09ad71b9439386e30dd20b2c02180dd044e027c6078fc91ad53ef603084eb0dc61b9c7de853f0a9e35ac5bf48d98bba0d6403081050dc61ba457f8c0f24d5177603086e30dd223642ee8aa0a24f1b54753814504f605827deccc5075a321a2eec1050dc61ba42ee8c0f8a7e415246cc061020a23640b5853f06c21ba4030810511b20584a788fbd02d523661b58077020a1b8c37489930bbb49ac0a2853f02c90b0616093750bb921be60383ad181d018643786e30dce464c39380610e561b2c43784eb020a1b8c374912711b214fc6798cc502ce1aac0a2922291b313ac46c853f19e52366437806109d614fc03b8cc50d562362893c4eb0a7e33f2437c36700c20414393872b0dd20dac1b0886f0d962a7c4ce945714c921be1b3806109d621bc29f8cf3198a1aac67e486f8d461b9c3748a8710de33f47dec54f0ace2a5a437c6e50dd22a643138a9e84fb1c9c39586ca80c313ac030886f0a7e09f24c7c04b045509f61978c9d29ae33cc67e80e70dca1b8ca6e898f02a609f489389fc931f535ca698cfd01ce3064a6a827321323cb46688caf067e534c60c94d501a2462479a876f1f7a32ea437c06101ce13ac43791c9131e33f4a6b930d29ba1b943748fed1562188455a51278dae1b5436c9127080e183ca2d8524a39313ac03086e30dd24724564853f0dc61b943748ab7112a1b5436c8cfd19e61a9430d8cff157e516c95b51c980c2039c4c794d729b9263e29f80608dd70f3c4c740618dc61ba48e48aa124ee095437186e923922a8407393f302aa057c3758cf718d23074078802d01a201843b7879106c204da375c6e90dc62a843728a990dce2a1c3138a9f0a9e159c37553f38dd21b8c55086e5153213ac08287270e5633f4313861d153e2a6c78786c10d0201dc7ac8166a3931b8c373836723272dfc4ad81d91ad7159c5d8486f81ce041429f80e18daa1b8c374926b1d4e016c82494cf01c113ae082852709d613b4a7a886f239203866b594d70dc61ba493581df028a03840b34d6b8daa1b8c37486d903ae49ac0a290491d4e4b0429082f50932536243cc6e910f2464c8fe852f27e521bea7a85270dc61b64a69886f1ad622fa8c9c6e30dce1ba48c98a86a9ff100c29054fd81a2033c66154fb9e5a1842a7cc0f1026d53d627681dd09d6149c37186e929ea49aca679048a9ef2e4c0fe89d6a9eb13b40ec84eb0dd24f5c4ad54f38dc61ba493544ed8a4e0414276816aa327464c54b54f18dce1ba4543814514b113b62758527020a1b8c374816509da21e40a2926a90f31b8c37386e913962dfc1b48a8689db13b443c94f10836337aa78c879191613ac29387270dc61ba42db8cf729df16848fe4b7b8dca1b9c37489cb16f607f454354ed8b42326aa75c6e50dce1ba45c189cd03fa2a22a74c3111d953b2676485d88b3b149c6448c850b3a168467a54e788c60fcaa72c4671e61538e2068cdea9c3041c5414135836204d2275c1052392515c37186e70dd213ac95651c98dc61b9c37484eb2391256e37186e912b5537e1b08928a39347245bf54cfa99e1b5436c94d325823a9c2c082f50181533e39381d5038e16ca4adcaa10dc61b9c5bf810712b531ee2c98fb48ce732046468c7d18f619cc64151318a4e1b8c37380c1299e44c445f54dd8e4e1cac3608f0f29a61b5436c8e690182126c28d54db817a1c9c395848f1cd1536691f80c10382066aa6bc6d50db206ec0db851ea99f534ca6780c0975b2e9430d8b9a90f3041443c8bad28ae1b8c373871929ae13ac57854d78dc61b9c374835909d62a4aa6ac6d50db2100c28d848f0851534e36a86d900b2017429054cb92e23a5e30d897a975b1b8c373871909d62dfa5d5c7270e5612d4360849b0851221e186823f050d1bae37286d70daa2eac05b88870c3a07440eb8bad299612d43758e970181418e393872b20c55346a2d86c090f321e42758b78a0c7131479e90631e812de637186e716f22dfa43cc52709d621e2a67c6d50e4e1cac36c80b3080612d4734851aa99b132436550afa47e030406e81a091b31b9436b86d50dc61b6446c89fd080e42bc290851b0c1e18540398143093a0bdc06046eb8d061baaa65c7270e563c3c3608681247d22ce1b28ab690f31b9436b86d50e4e1b8c373872b0db221e4a678b93116618943168b8f299653345c854cf8dae1b5439386e30dce))))) (q (q (q (ReplayFast.packedGroup 6 0x63c62741398346013c36b803102720b141658c910c96328c16f95011932185c03141398062017c09c81e910c63f7c02393d28273068c02d82b1193a0b4461481ef00c620bc19c876f03161e4463681411eba317c64f8505027117de35d804f0dae0c44185865f0bee016c854824d2156009c0f08c910c961aec65182df00fa0ac425d84b525023ccc64c81a30c6e120c3c245f783fa1aec18882370bee007c00a8fde8bef1aec32f86d7062207f411b82c30c960c2c77f910f009e0ac435184bb096a111479981a30bee337c6818c3f19de32c40188451090644922fbc6e30bee33846598c4119e209841e884510f4a18744e445f78bee1e941308ca71856329465582df076a11449fb45f7809e17dc6158ca519563e7416f86168f4b1b8c37489ff0f330d9c4cc42378dca1b9c6508ca3191e32542fb826113e6274425d83cf138d07f635d86e50dae1b543748311061612ec206860f006e09344c78ca11946325c64782e304c208da01bc6e50dce00647ab4013806e03dc3748311003a1b54371831324d6043c1a981fd0f320c2c01183110daa00dc07b86e90dc649ac1aa824d0be60ce408780f90026017c37291610e4e197c35181690f4a028c41e82670dd21b8c373854f29b247f241ec6e50dce317c6368c9b192e3b4c23c8d150f3632543fc8f7b1ebd1e96185802306221b5401b80f70dd21b8c9358355049a1b5c35d84130c1d1e6618886d5006e03dc37486e324d60d4c19c810f01f2004c3729161003a0c4c06681fd18ba31ac63c8ed3005e099c317c7970eea019a0fec1b902b6418c0ef40378026017c36c80370276040c0da81608147519436040378dd20c443718037062203bc37486e522c2004c0fe801d1e6612d40518475004a005c39386e70cbe1a8c3178c9b188e317c016879300c6325c3b787790f221fe489584a9193e111c24a83f31932112464a462f862203bc37486e522c2004c0fe801d1e6612d4051862f002600bc23a805f004a005c37287270dce197c351879300c61de43fc84a9088e44ca317c013062203bc37486e522c207f400e8f33096a028c39383130cbe319c317876f0f221e4c671912b2a1633d23c9c49b0d8118bea47801281471b8c37482b10146034406680c518a6321461c8155058a319c65c926b067204cc3c88c9b04ce1e920fec01300be0c440fe44a5827a059a12cc0d109563c5c03141fd8dd21b8c01b816683c71b8c37386e903c607f4294852d152507f60f186e30dd2543ca7541e38dca1b8c0f194eb0a562f2c0fe89ee83c71b9437186e70a5214b4a7b407f8daa1b8c3748dc880270c4418984a50dd2007439386e30616197c00986c100fe1a04060813b04b2078c93542598e4e1b0409d8681003a008c36a8eb504b2418c1a9801d0dc61ba473390990b3b17ec2ce91fc8bf71b8c3748cf3191247f212cc13b0daa1b640ae8353037e040a0f1c6d506a901fe188830b00460934a7986d506aa1b8c3748037827a49aa009c6e90dca458400e80230dae1b5436c86bb082a106c26284b50976107c30780c1049a068c09d85210026337c6328cd7192a336c65387930a0e09644ef40138daa1b6429086d70c1e1ba4372916101de1b8c37380131942317c64e8c970f26141ca3e8b79079e2d62009c6d70daa183c01b862f29e6340c6348ce719620ce402881330766078c2fd879700fe004a317c5d70c5e1e4e3c985f70bf233a23c9ccb30bea32a2317c6e50dc61b9c4f9947d04b232ba252c311002e1ba4372916101de009401186e706161a8c60494f3067204f460184a5182e1aec60e8c1f0f26301c0d381330f323b0c41084c509760fcc60985d70c5e093460585f704b220f2317cc1d0dca1b5c36a86e70be6183c3178413080e30648c0927916f51e4ea79813d003a1b5425a8763a1320d4a252c6e70dca1d8c7af84472a1a1284189831129e604f4601833901de0074393865f0d461b04a2d8c1b08f606cc099879b0ff212a425280cb0b362ffc60c809902b654223b1d50d09420c44a79813d1806014419c86e90dca458460480ef003a008c393865f0562304c01b8c1d0d82175ca2d8c1b036604cc3c9877d0f4e00cc5ff82c5181a01f40f2876304060ecc12c8c1528ca302aa86cc0701aa0c44a798339062603bc18586a32a2603dc07c810f180630140d581330f361fe4a868c1b021e545407b80d5003a1b5437186e9095211d406081c72a2f0d4c9355515804a005c37286e7088e0fcc04e8c1308aa2ffaa89c4a106220c4c32f950b180e128439385b51836167ca88c6e30dd247f2a87c52b1559543623d8025002e1b9437382350952111c04e83f3184e115463f550b803a1c9c36c8e69038a07040815509803a1b64a8281b7036a040aa83c77300c51e063c084a8aa0b077c2a79062aa0742ac85482d0aa03117c93d510f804e006c8874ff7867249aa6e4c35524d534460c0837c815719dc7fb400f8156002400783f69a1334446e482731a11344613382691a2153d61bf81bf06f553c60ea85b2a9b3159c2b588e2a9a710f432654cf95e60e1459b54a59c260ea46de54a18ade15c45a651c98b8219fc38491c90c1d520620685e8a7eb076496653f387c25282969c4bb08dd4ade1f29334a4ef15047a0525587ca45a2911c54120cd467e3aa919ea3931d54918865b081a1b028e0c2dd0f11) (ReplayFast.packedGroup 6 0x1284027805f0d4630cc22487ad186e1dbc3bc87f901e61f74616807d0dae192c62084af24f611f416f8c3d186a12ac3c183b30aee0fda079c497084a10ac222853f27aa102a054c011062200b402282c3221e1ba4019805f00261b9c18982b1015203cc22a882f030e4554627818d18e2485c8c640f381a23c12054c0d10dca1b9c025817080230c4401680450586443c37286e70562004402583f3088e12ec61c80a7818a3c12008c02d00660c441858011014e30e435d8c410912121c61e91291e89029e00880a70622004c0198045005a0b0c88782b101523c144178447030e03cc09c86bb0b4e06cc678848919d906ce241845119c104e666c845119d50046188802d008a0b0c88780330dae197c0088c390d76192c09c8c3709764a0209cc6bb18820b0c32f86d70c9630fc61686d5061618dc09c882b186a183c2fa88cd02df12d479941398db206d40dd855e80230ac40628f05062200b402282c3221e013c36b830b0cbe111c0088c39185a30cc35d807d006230fc3258c4125020b7c61b83b500c61dbc3ee87831fde068c4158c348023111c188802d008a0b0c887803300260c4c15880a901e604e42288cd9196a1aec670863705be00ac031876f0f621f641488011106104e60158079009e33ac65b86bb19e20b7c031882f0ede061c3c181a3098a077a079c6e70dd21b640528187105d02a601582c30dae197c158863527aa192c85486bb195a33dc65c81e705b6098414887b52929029622292b1017a0cec0c2855e808b00b4019804f06260c2c32f82b105a230a403c80c50056018c782882f0ede061c0228c9b0d7607f42d38ca3192a327c22884891932122c7ac8c5f03661e0c17282e31926323c0dc805b20fd01160168c290056031403187790ff20ac441781871e0a111c01986e50dce0c4c351844d08aa326464a83bb008a0fcc64b804908f2311c255818d0b324634636404580ba12840168c290056197c01987270d46103c3608c9d28b6327c23d859b04b100b611b80a9014a0b2c1628c9100fa00cc189830b0cbe01140c38193032e31b4623802d01e60174250804f0e4e1b0424d945b00c63f9c7ac9099193e1dbc0d18c5f192611ec3c8879d0f0605bc1c58132808b08dc02e80a9014a0b2c1628c9100fa00cc02780130dce1ba4188830b0cbe1a8c2fc8c47005a0a3c00c8097008a325409c849b28b651947f38c9f191e018c0d1847b05b63aea09ccc910dae192c651927b08fa32641da8138851f0c4c04e823700ba02a425080a5059600cc00987270cbe1a8c14786c108f6516c64f42378152128405282cb0066017c00983130d46325c11b8477084917e6020812e88ef11e416586e50dce011414783f31e6200840c38193032e516c6368c47193e03cc01681af0f3d0a3e37386e9088e0264254812f0fee311c3b9802d00c508de05484a10e4e46820c4c0450dca1b9c23b4139889217dc31b87f50fd60fea054c0a505960b1464880330dae0c44185865f0562326c35d81fd0c96328c16f80a9192e121c09c40a98db20622052c2cb058a324401986d70db20c44189830b0cbe0ac405280a701a2326c35d864b015204e40c4c05d2a023d142ae4139992a1aec6518ca10dae1b5439386a3192e183c1d98fef0bea08dc3ef87e500b6093477388051e8a078414786750e96327c1b687311dbe324a054c6e50dce0114233809d07e612d4010923e80670c441858033019a031463c8eff184d00ce01981390dca1b9c188830b056202a464d8cd91dfe0b0c0258c39221e05c66c28f04815300cc00986e70dd20ac40b885f9015231fc619882f030e063c8aa8c4e81530c44161910f0dca1b9c158804b07e6111c0548f05184d02a637286e90622012c11581e9003e1b9c161910f07e6111c00982b10d4619cc8aa8f05184200b403187790ff212a430b80a903123092339c6e50dce0c4488783f3088e0ac40c3819d105e30ac30b87f70ee63eaa30bc6a3046a12a461e847503823cca2fcc6e70dd231e464a8c29105e061c0c78c470a0b0124097417180661b9437382cb192a01140b884778776539a0b8c03305963254022831118f2004c37386e90db20c2c3518c9902e2018c0168c47025e06542b1417188ee1dbc3bc87dd0ff245142548c9d088e103c01b8c971dc232842f985f9049a323a019c13906220c2c15886a30062141401982cb1936018c3b987790fee05c42fb8c9882e30b2c64d80130d461fe411a8c9f0ab231b40d286e70dd2018c0c4876f0eea311c3ce87a3008204bc0c382ef02e2327407a815118bd00ce158830b062204e4282803100261b9c37486a3006630e461480630ef21fe411a8c3d0bee30dc2ac8c25033a06940c49155184117de2249424895f1b5c620864b08fa4ac42548449186d00ce00982b1006200cc2578c9a806700c437386e900c620bc3b88187031e1df48aa803318a514160188c79190a3bfc61384af8066541c3bf4139809e1b5c36a83110616197c35186bb03fa04e463c8c7f191a3bfc1618031184e443c63e864b05be12bc64384bb08264a043078c832152114433944af8d76323416f8c2718fe149c35d8c8d0dca1b9c15884bb096a4a042578f331906068c24184510ef504e60fe86bb0dae1b54188830b0cbe0ac42fb86110c1e016c2468f33082604e464a8eff03d23f7c6198047105e)) (q (ReplayFast.packedGroup 6 0x1aec05484130c1e094420f80cd868e0ea460840a980fe104c35d807f008a000436b86d506220c2c30790a904a20d4c02d86e50daa1b647c99033083e106460e8c03182a302460d8c1304d2175c28489dc80ff011402d86d70daa1b64188830b0cbe01fc05486bb019a105425d860f21560934128864b004e0d4c9408f930ab9033602d831129e605040b740a98e4e07242db807f008a016c18880a901a21b8c374806d014a49ac0a280cc81a31c9c0e485b706220c4ca7985fb0282536c79940a9808a1b5437186e906220c4c32f9517039202a2066c6e30dd247f400f94ec818b016c733842125820192054c7270b6e016c37186e90d82399c2ce407f839201fc0b4406589360192052c6e50dd207a41154065a8ca182c013840a809f01948fe4045839200041888313008a016402794f302823ccc96686e30dd247f425a8c170b3e536c60d407f80b20c4400094f302823ccc0e486e30dd2306403384b529de305a027c04500b2072437186e90622053c0ab8067009e315493591fd0282168479984b518a5013e0e4804506220c4c0ab806700b204c436a86e30dd249ac8fe814106a23ccc1c1804f096a0182027c6d50dc61b9c374807f009e494203fc6d50dc61ba403f804fa5e2013c4a0407f8dc61b9c37493c480cb1b8c37386e909d6019429493c480cf016439385b70b6612dc0e28f3280c7399c64f4045862201fa008c07d238100362c28fb480031ba437380130022003401682c500021b8c188831306160ac4935826700c605547ac81b7028a01140c3819303b2007c65d8c5518ea07947628fb10f1e1ea2022c47504ce00bc39381df0b3212dc2d78499014a3cc42238067094e1dc43d38044814b017c21140638dd21b8c93586e7005a017c36a86d906a60d540dc8f2d00c6441c0ef855d088213b421f80a480c7016c0dc86d503263e5c027d4db1f6900d600c809c805b065c2fc400da59a00441628001005e017c00986e30dce1ba4188831305621a8c935826723fa00342fc80c502c201640a08f3308ea12d403387710ef21e343d387f9008a034425484471e620734622804f18fd003618886e90dc649ac19c800104ce0044162802f00be0ac40c38099005a00340b08195006a07940318c6b18ba18bc769406384ce00bc37186e722721dc43d3820106ce4bca01acc6f18c231f40668844801b099c017815100ce1dbc3b88ed10f1a1e9c0318c4b1d8a003401a40638672099c0f28ebd1d8a3124622834707523132022ccb91d8e314a016c3110dd21b8c8fe800124d60044162805f0e4e0c2c9ec816906fe01640a081451e66007c643802d075233cc66886bb1e8e3ee2016c6d9191212542b1401f8dc6078c43c4011800200bc39386e30dd20c44189865f0022128406880630ede1e44016801f04ce02a461d80c5008a309c2db94ee808b076402240c58dc61ba446e836711e1011637486e324d60ce425091fd03c6166c0308c3d184206ec0a681df1846064402240a981a200bc03187790ff21dc43c686e90a7e153c44480a9184e056c0aa8c21184603c401a40a989421c9c3518235075230f49d08c30808b3b4c612401f830e0c44016801101a2000401780630ef21fe43b887a70f1a128432f81f705a2004c39386e70dd21b6415886a304ce01141e685f708e630dc0278c21025e006c00f404f8dca1ba4762832f001a265c375810c808b061c37386e9186614146108ec5065e00342b7810c805b004406882b108ae3c1200fc0a50c8a1b02008c65f000207dc16880130dce1ba4188831306160ac4008801f005a04bc00a801b009202a40628f05105e3e743b7804f213a03cc0c58c8b008a31fa079cc71008a31da027c447018a01e402786e70dd21b640798ccf190a04e40d4818b014a31cc322855919f233d417284890f0503ce0628079009e1aec0798451008a33bc6458d0319a6122c0c582e503523cd463b87830382122468040458dca1b8c374804481e701e46658ce118fe06a4172818b0f0631c42448f5d19b902a637286e30dd230cc61f804584d6175c4fb803386ce265a016c187033a20bc61c8c270d7630fc135802d075230c2016cc41187e1b5c36a8727037e0de44158fb90c1e30d47ae85f510f5007e0ad814d005a06e400f818703b220bc61c8c3b03c612d4898401f8dce1ba409780150092007a016c6d50dc61ba4a8b401f8e4e06e483f81df096e30e42d780c51e0a125409c40118cbe00040fb82d1009e004c189830b056200446298c210d7601e4062882f1f3a316c0c3876f003e31142d38c57091200b462181af0f060b941718c4d189206e402d88a903bd00b6262918c803f061c03c818b1886427462681a905ca1e0c7f4848918a2156462b40118cbe00040fb82d106220c4c158801100be1b5437186e924d60cbc13384b510ee3cd40a0876302c1004637186e70dd230e44178187031e06346428c73231a0cbc0308267133e26442a7852b19e5000600880d1062200b402282c3221e00cc185865f0d4602a4079800118661eb43bc87f9095211d423d8479187a44a484a40018cbe004405484a10e4e1b0401680450dca1ba4188804b045607a4615865f0022128437382c3221e0fcc237801f01a200cc189830b092e30fc7ac8f332132098461181a3000230c2079c6e50dce111c079817180960fca079c44701a2) (q (ReplayFast.packedGroup 6 0x2dee193883e96f315cc90a4b478b16462a5a0c58b09b640ea569c80d22412ae619a833302423d4a368c1ff10161f1436885da949f11ec36f905680c7015403149f3876618424eec28d2009263e1c38ef68d73089c115865f1e2509767b88f8684af097412b46b58d721ad439648d98eb20c4436148cd89aa10f489f84fc88ef170c23d866104ce43840f58043058e11da454c7090b0a1a4c3a5487b805a43740a4909090f30bd47cc4877824e04547b7427b84f60932433cf190e9d21160ce8041033520f60238043033d20c61469314905f03ec9234805824a13e426b84d9273a0cda31dc63b21620dc23fbd017270507c61ff871309a61b9c1f384111f7a4e640f880288feb409c10f85768fcb010494d409d808202723ecc4e309c2395a3dcc75d20f91ed638782431d4d1ec629f8f508f5f4884954476da7862c9a12fc3851c761db41d7425d84be342212bcd0904ba095c68547ad8cae3b32156c027054e0ab417991368f5310f47d147678ba211ea031c063090e1d9a3d2c023002e08a23d1d39f0bb51e7e0e38ddc8f3b409c2f647938cb20a7416847918a7e4e22339c1270ce51e3e32f821323711e3609383368f0f19e43a6478581fa0d4a15fc2bf2486409c86993288f070504908477f8cfa3e323bdc5c126951dd63d790b88813051429d93990486091c199877509ba102429047758dd61d8e023803d02cd1bae01481111f291a6620391108ceb3ac47d64673843a0cda317c1dd1f99185e7d4839b0b061d5c87e45fb80b60bdc8da42e5892a376a159c2e51a6e34b41598d328bf312e423945f78dba0d4a2ebc61b0b761ab486585d88b3f2aec3108ac28b3b016c134459b879a25521b7c16d06de158c21690008b3314dc82945778cc617ba288c6dd2025142632a82a521a63e92275c62b13b512be14694a6895307dc84644a7a7562f32244c1c70b2d120e32c829d0c9d11ee21e8fa688ef026c05880df1cfe0aa222bc8d90ade15ac5c54451805238fc9d444178e520fde2358f3708e10ed633293d087671b6c1a8438b8cd616fc3dc433b8cc6085488a432f85f2425a007c0d3001d0b961728def056e3752172c2b9056a3732171c2ed0d760c7216fc45f2022006c94042dd8d2e1a7c24b864e85b71c441a942c38cae3f72148c4631db10a3e288842884e707bc43182d084d707c4126426983d2057a007c2d90f0d002e1798612801311e40d385070012002c00741e5892e0792004c1a70a0e0022133c5c30bdd09861758e8883c703ac0f142598c0a1834370420189c6080211bc4e3020508d607e834706f90806301943c83fb47cc94a41e7831e10920f2c2ed031d078e1768a4e801300241fb41cfa14e0aba0d9c0cf292106be3cd87e70471068e30581978936102a0b7c1b102dd063e02b8f3e831b09cc1fc8f3b00d105be03e82dd0f0d057e1df904482ab07a47ca41398eaa446a086c14106a5042622d92fc81eb155437040f384f23d4a046c08d0341038618a86cb01ca0a22068c70d0eaa0e4c3a6867924c501be037842a819b06fc43340c5a37a2ae2054c65f06220422051c53f217901fe4ec83871371019e58b8385168101861c4838715a500de01b8250808b4f0c5a340378d320a22016c7130a3d007e3aa94ae802716443a740018daa0c44000803729e6004c1aa8059008a301c0db8f3300c22eaa009c03700020114603831129e61b54189830b00b6004c25a8f590ec5004e0308045000200dc603831129e6004c39383130616197c00f82470146019a00fcc190e4e1b9c37486d92a0642a40168c0902ce038400f92a51eb1019e01b842900c300dc0008311008a301ca7986d50e4e197c0ad815518020d541a98c0300b606e479984b500c21e4c60a850918361274027c7270d8100de37186e9062249ac03f80450dc61ba418880a9006e054c0338c45009e321a01bc0a900fe1b540b2835506a6015c0dc8f330e4e197c25a86c103723ccc25a86d906220c4c32f8681018a125ca8293dd27a200da054c0a9062201fc02b80450daa1c9c189865f02be055c6228c8118ba0d541a980d118f2107c20e80610d82322c2848138815301fc02b86d50e4e197c20b84150d82126c79981410ec6059203fc057008a1b5437186e90db20c440ac814f02ba4b34643926b06aa0d4c0688c79003e147c2908403038e3cca022c6e30dd20c447fb804480c70ecc7f740458392033403181610622000403180cd180602a460b94f300fe011402d80130daa1c9c189830b0cbe0d4c079810d2a06093407a802708ea14fc205410d848e028a079c6d5019a0c44000806329e60d4c60180a9182e011402d80130626197c60a847901ea540c12380f3008e3f7a079c045062253cc32f9503048e02a402d872705a203cc36040f5834e035437386e9058a17e40ca8c0d030e301403e80f51da61e243ca82df0f42307c0e78e670b3e306a031c07f02ba0c4437186e924d60c4402280d100fe0334054805b0daa0c4c32f806306a503ce340943307223cca031c1c90e4e4b3420b841d0d82018c733816f2a220434079416f8dc61ba48cd91fc8273399c079410d8b3e314c6338ce30a120182079c2690dca1ba462b8cdd065e175c4cb40638dc61ba464d91fd0b3e018a068c03d0149033603f804500020c440ab80cd29e502a603f804500021b5c36a83110616) (ReplayFast.packedGroup 6 0x214a5ebd20717ad289602d8029049a092c271932a840308049ee476186be0dac51291cb14a508d60f790ab0e221d8477e8235030608da48dc91b197624da31cc5cf0ba232a2224c4490c713ad672f90209b8f371c478861d11d5371e30f862b12e10d0e1a18dc69d4f36642d08d949d170d0c6c34e4980ae00eca614199821e0662711c4db0a3d37be0ff8dbe97fb4ad42b7906495472a8c2958a9497ef173c221865097db2fdc5fe861b17d937961ba839e9bc70f4c9fe4c3d8dc20cd407d815e946b1ca451a4bef97de30f26edc75d097e3736365846f01ba372244bc755112d33763318cdd23f6434a6e4c46f1e3611aa6c2c70d0afa455a6b5c29b03e90b0e21e82c287d70fac36f904a9a6708ec1424d2d8a923a8a692c52702c934561af899499db128c35944df8a7e0514a3a8ced00ee008c26f87b1280916661f08c888a6f134c2cc8537192232a41dc84f6814705140514d0b8d123f72684c3e104cd340610a8311254e413464282d299eb06e44334cf3880e324266eccdd0bd133c614b864c90e3009400d812e803b005400e805710e133b60a2816528ea00ec0974ce98d1a3f7266ed027044217c266cd1fb250d32be2fb82f526fd212e425890494ab32bc52a836715ad246e65d891a99af406c7914cd3840a084c0144cd18e263b048344ccfa7862ff2665c385290532ee1c38385125932e6720909a97bf2e9c2b38bde996f0d9c8f84cb5a4a62b22459c8b313ed32ce1b3928a94f70d9c53d447787c211da658c57918a532be1ac836114e532b626d858b22b21c2c7e9851e839b295c94b406797ba07344bd406180c2019a655c3871df52c0637986ed160132a608981230051329e09e913c8fdb06943f64c4981d23122625ce5918951ec638787b08013035400448858dee2212652c4391ad5328e3298fd498fb008c63e4c9f8a823a8a63bcc771bb9298e2a48a628c5f131c3174c9d8cca3f8218dc2c506351e1e3aa878684f70ba413d4819858e2062079c03d01e50b8e07582e299331d24a514c978cba527264ac5c92959324e0f6947e992314dca5549598a9e2562647c2eb1dbd323638792889137194c44d48bb80b622ea645c72f1eb52ef638b8bbc91531d5c4544c898caa3e9263dc70b18f5321e329949a80f301e46924c8581be5392641c05725c931fe32f942a98fb005c9fd4c7981f2493a63bce23270d215e00b8856977b1bb45de4c758eaa4cda639c591204931c6331929e98df1924327849b22e1036e06d912c8fab011c3ea47ed818e1fb23c4c24f049a0ce416a878898db0d347db4c6b8b6e1ca42354c69896a196c340840523d5317609481171edd315e33084b92689314e3ae92bc95533f2c8f44913824a1662448c11f0e3b152483341f183e22aa438e81f115522244629936b1225314e0f8856b1551313e17e84a10d65313632f8ea89897392c2324c1b8cb65332563c6e521892b160f58f1e9587163c7da4abb88563d242144ab38eb245aa54ec4cf23b617da547c3f5084129fe26a90c094c7048c1f384fa94331704888860f05ee315a448c56914fd1c762b38a8e83e307c44678ac48b3f16e42ec41f18a9e31340f88579153907c638e81f1151e14ac26887171336167c09890bc8e3b07c454781d91d15167e1b08a630e2e266c62e8ac70e3a2b0c626857327464e9c3378c4a83e315140f8812307ce13fa0f8c1f1153a313c1b08a630e2e266c2a2889114322acc27c81130b3d2ace36e8e3f04760d5250cc14d117907c61b08a630a8a224426994ab03e213da2cfcc5306c2298c38b899b0dce31745638c4d0ae61c74561889118d22aec2cf866f1072390c50c850718362acc33182be98a70d84531871713361b9c38e889118d2167c6294c699ede39248054c5398ba2b1c38e8ac315761a5c3378d9a989f1514629811f122615c46278a7e98cf0f5427b4c538a8a1c5c629816a98cb047c0b54c618a9e05aa62fc5451efd31762be8c4c98af127434e4c4d98ae313453f4c578972315c6d5891298af15bc62b8c4e98b708549f94c578a822a3a625c383189531564478109204131460ec85b4989312441974c47988e1d740ea81dd1fea1d2c36a905c8e3b3144262871d0eba224479e86c11e1e31242da80e70182125c72a855c98a701dc4cd4c518cba29fc2b68569151e2aa438e9176989f15bc7518a8e989b15c42b4856d12262aa4a0f8a8e989745ec55d4c498e3a1d740ea84c50b69311e3ae92be8e3b131438e8c470eba22442bf86cb1cd20c544cd471d8a9a1c743908ac68e3b1c74623872f0eba1314360849d1e29311e623865d14fe3d042a0856d151d311e2d1857b0cba29fc2b68571151e244c44784d5117a06442b183bb1bc5311626a91d71f01310e6018e3906f520e618186210cde20e490a4bf386061da2526d1a306b20d9c59247698ed229325f7cbef17e619c45fc4bef8cda19bc5f74c41a31e4e6a61ecbf717fa19ac5fd4c358e1e1482619d35702420cd2616cfd708820304615c58d27f130a60bd932c984f17242e682ae984b170c610c3e10fb5306e2dd92151bca4482608c64f0c920bcc34f4c0da18e1ab2605d4d10d9530267f291548467188c1194c07854a07d2198c325066130160bd8e7084d70d4c1aa82f504d5300e17a8252980306fc1d24bff823a05aa133c65504cd2eae0a28763284d)))) (q (q (ReplayFast.packedGroup 6 0x8d60038073046a105425a84bb04f207a401e80570472036c9188f5304d20bd475b8349066a3a7c3f282ef0d7603ba177c65f03d20b3c07780c10f0650ca134c1e904f208e416d886304960bdc0038239246208d420a803d04f23d4c32f81e901b612ec02b80ef03de0b3c74f8fd88473001c11a84bb04f207a401e827b22be42aca0182391d3e51047ec87db216a3d4a11cd4411f0508d6003827903d200f402b842128ca1b1485480db246210043754201995213ea008c011186506c677e82ce835f1d5c34a41a98dc205be271816e834f1ec426e922e82df1384014415582aa2c541b589ac82ab0d841af89f681e303c41af836b125503c646f836111e1036e01e822b0b823e0a008c3c7202d002633285f8800f001c13c841b03d2015c004801104f6457ca0193dd0d8a4df44fe90d301e2056406d8352826b07a413c80fba80642ac1bd40f183d2015c00382790022457c9be841b27ba09ec36289fd21a6093405f90ab01e2002420e8135046e03ec2b1413581f20592008c011026a07a413c803d07ae092451241538a5614bc4ed41378372077a09ac057007a09e4208801101de180c38880a503d230f411540ef8e2207a48a5860f0456172c619401183d2015c0778d83002103be13c80ef03d204d2008c41103d209e4077803d0456015c5d78137001204440088102826f09e475b81e9007a08ac0f7837b026e04744ad41378022158a09ac03d0456015c012935681df10440f4827900ae092c17b85e521a603bc307413392a615c45a840fd93c20d7c57e40ef8012036c08880ee81b70044a234009882209e40f4803d00ae053c00480db03de092c8af8baf017e0bdc0aa80f10ac5036e7ca813d21a501ee731937d22bd00460f4805704f200f419a822b07c2179c2f2801100121074052816501b603bc03d827b21560b3a077c279083a457c731926a81ab281c181898a802307a402b80f31e1600f41eb9356801309e40f4803d00ae0352003c41b0022001c0048d9481ab03f48698f948013106c0a98dbd292e0ea47094007800e3b9c00481e904f200f41eb82f71449002606a80ef0022001c20e8279083600f405281e900ae1b14099800921563e549be85e507ca22748699201027a36646c98d7b1b3635cc31b86a917f22efc2958b9e8267001c13c915f083a398c19a926a81df09e40f4803d077603bc09981ef0496457c05f80f11ea6531c222846308c20b3a078c3bb01e104ce1dd800704f207a401e80092156093405f8f9501e30f8444e844481df00f402b81e9281609e4052820081ab001c13c81e9007a0ba406a40d988fa1aa42554011800e10742088279083607a402b813101b207bc431824b1d6e457c5d782f7186a03bc70e8d491c4a380c6f98e0f01e211f406b81b106820042077c6c50be601440778479026604dc28382390fc204d46a18d4502de351a09ad4f9026a385c6fe86a91cc62f041b189e0826f35347e78e14826711e43cd87950fce069c283823881df352c7158e131c5a141c09a8487035d0366003841d082209e420d803d014a07a402b833901b2352c7158e1d0a0e53e47ca879b07ae0f843f388b91c4e502c11a8201229622748be824c81b30ce4003841d082209e40f4803d00ae036413d90ab049a500c9ee80bf1f2a0f5c1f0889d21a6111407781331c4a380c6f98e0f08fa035c0d88010826706a409b81330a0e06c470a41a988f201443cd87950fce069c28388b91bea38140b78e10834f01447048df71c2a05be06b816e81b309240038279007a07a406acf9507ae289203dd0d30202402a004c711000e10742088279007a452c770860f1ea6199436f85cb09f20fca003c279083607a401e81590352001c004834d28065292004c00701f203bc0128da304d2069c0d48339083a104413c81e9007a015c09987950f42002470f8da70b420bbc3f681871a761ecc06c809d10760f84115400981de069c06a80f904f200f40f48479069a42ac03d8788800f015c0f48279007a02940af81a9007a09e402b81e91b06368c13481a702b21074208841b0e220d2476190ab049a4f7405d82d521a600a47a9822b07620ac41bd811d0f7a5294004800707563bea003ce251be6386c0038da68013002470142698352368c1d48279007a02940f4805704d2361ca01834902be0d3607d8111265608aa134c279007a029402b80f7069a09a20d4cda304f21074208841b03d207bc431824b1d6e053c16a82f71c0e366c6ca8d8f1b0e3a9c6bd8d7308fa03543548055035201f43f94e079c0e380c1d58e0e9c0f3bec1d580099c0e00247044efb9c26002470a4da384f2056477d88631d6e368a77dc41d04f205646e084111b76053c6b18507083636f423c803d014a07a402b8efb04f6500c6d14efb867217cc38882390fc61e5c09b80ef02bd3b867708ee784f207a401e8f949dc3452c2e084110bd13b1e7638ee09b8b37141d48e169dc3385c77083a91b893b867858ecd82b20cd2763c2791d6e340c07981e928063c2c19a8ec58e22452c2e08fb71c913b0e854814f05b53b0607d91549d7b16dc0dd85ae9d77170c6cecce91821356e262842098931d5c8ab85b3189216ba6a9c80b104e43a422790d6835b077407641ab86ce2a9a0d2c1a50356069c0d88d9c834b354c0d281ad1ab5354e6a98d4e997701d41444853853a) (q (ReplayFast.packedGroup 6 0x5a402d937f00ba02b41b38889003a076475088690ae2220a056c0ad00b6016405a889506b222949bf805d1112153c00e8ea118be22b42b8887480bb017402c853f288902d605680b5015a4c4c092811d116e15bc43a40b58a92153c44640218a9e1d7493e401580ba015c01080150852109c25c85ad0bce0fca00ec05900ae05a40ec801c815b446439180b9016a02b402c80570aa6501c55440b9919e1c8c05c42358cbe3f820d2c341067e35ba09ace8b1bbd03f633586ac81e71eb436f903a81df16ec30d85d881b70a941bf40d380924c92064c6490c9e0bcca4540c789623c8203dc3e50a8e1904743407988921ab2031c6dd0a8e404a02fc6e7277a13cc3ea40558b8e07a42f5401f8736007a028ca37148614ac51c404f8e56013a01ecefd0599004639385ae801f1efca11400784f2004403184ab00be07a4a01824d000e457c09894411f060474a028111017604d40c2800f084251ec6578562801f09e40f4805f049a015c01e8063000e457c0088131280651047c18111005232bc855827b082a0f2c007930908ba117c1678f52801f105406d81e904f2017ca0180110262018c0ac800722be51047c18111049a02ec09a811d030a015c01e802907620d4c3869405024a09ec16a833927ba42ac255807b1fb201e407780f3191203240078051075a370c38c826f01a901466ff83a91b65003e09881a517de0154028800f0e3236ba02acbef07561a9c069852b1b69014638c8e00801f01442438fef0bea1f8c3f080550f2e003c0638ed31a4d032600382790022018c0ac84ab00f6017c0f4827b28064f748af824d05aa04c4a208f83022202ec09a811d030a036c07780c91d8d03be10f89fd1b8a0326a4c8db11b76367c6948dc10192121c2838de881b7018c0f48279000e017c8af80110262500ca208f83023a42ac13d803d0fb608e47a984bb0cbe08d202fc0630956001c13c81e9007a015c06d8111023a03f47a9805f0cbe0b6c05d80291186100438880ef0f06108435d9433097608d216dc03d04f203f47a9805f0cbe018c0f4800701b6047408880730956015c0148401084212d425d88bb1e5a08d67ec82ce80bf07a413c800701b6017c01e80630222029402b87111ede06a20c5c5671725017e01e827901fa3d4c03181e9000e036c08e8111024a12ac03d8073002204c40fb823100be015c0f7824b1d6e02fc17b81a71ede00a4a6384010842183c5d78709079610cc25c815505b6062c3138bfc831709a411a818b0a0e385216dce3717f9062e11a8e0e81fb018c0f48279000e036c08e8111024a12ac03d8159002204c401e805721be48a49188655043e3f6474a8e8105b6092c75b80bb06f6069c01487bd080203f407881e9049648a403d90df0e523adc34a8655043e3a041bd818b17fa0c1418183611301062e75b807b0316107c13483f906821db207ec4ab04f2018c00390df0e5248c40f482db0496036c0888057007a00a420080110262069c32a821f1d023adc1bd86951d2a01ec07e84dd07f20d0471a8cce89bb09e416d81e9000e48c425590df0e52036c10f807b09ba0bfc3b044dd9c6e281a16dc00703d209e4031815900e612ac0088131007a029416d84dd28ca3b120c5cdb11a6e062c6d244dda1be1ca432a9231245210848a58491099a326446b44ab82ba018a1d5c3ab17e61da417f8a0880fb428413a406383d209e4031915f28060044098807c890b0bfc1828a5289031bc458044618cbe3cf2217c54109fd0fe66fd85071bf10eae5e1830513c909d69ad94b284d309a41b0835f13c508d61a08269074e08d44da8b210eea09d211ac6f1046a0dac2958e4f136109a64d4836b15fd08d61b589a680c7001c13c81e904d10046003827903d200440a78269029e09e40f4803d00ae457c09e8f95204e018a008c00704f207a411a801104f6457ca0193dd26fa0fe40ac815d06a61c341d58d65075a35f21d5c3ab13fa32245f7841f8e3236d21fcc2790022457c0f4940300fb001c03e43ab9ac6361c1d58d7a81a72e645d2862513a901f6a208063866a3e0a008c00704f207a406d8ecd00ae00f40f48279000e036c1fc82db04960b5405f80bb03de0dec4318011083e17cc11a8073085e10845d780d3022204743de807b1ede00a40d2860f07620f2c384843309721f94230806300fa3592031c0790902018c02a8d7689033554691818b01e1034e20f816480c7034c1d58d871b0235fc0318d7080fb358c6ab8d5f1aba018e03e806288c311846ac80c91a39118606980c71a3d015602a84871dc510ce266875f08ba3f82217c1e904f200f420f80a50c1a18142008e4902c90fe600881e904f2001c06d803d00ae3adc077840126ad004620f81e904f2001c06d823500e600f402b860b05ee182421088c309220d4c19a81590022437c9148c890e52133464c85b2802318241a9860b08420bdc0f48f5324263a7c9be8421092217cc73386eb01820ec41cd81bf0d3a18d432c80111f22206421983f9085d10ce2198d8909023632219c48508fe3642217cd51075a353a1fcc3f91aee35d468f842f1af10fe621983f91b1e362c6af8d2104de1c640c588f088671f7c21983ad1ac110ce3f58432883f07a413c800701b60bbe0ae8334846b001c13c81e9046a107c0ae823904d30cd406d423984f207a413d93dd0d89) (ReplayFast.packedGroup 6 0x4c42874d8f8e22363a6c9cbc91b06215a6c8c0f70669360e9c582430e22153c03b9193050a360ca26895319a645540b58e5b1b1f0bac17689f29b071b9c26a907702261f52624c75718912f265e48d831d3e35e26c1c6211d3e359a5e4cbc90e2e3a7c6c14bc990ae2f246c6c1af0f531d5c2a787a91a9621b25e4c8570333076412187112716153c03b816b02d20a1408d810f0282326401483510c2207ac17c819902f63e5a42bcbc910ad362e1c9903c991f091ca1c423782f208da5e4cbc91d3e323a6c4c6e723ae3c925a5c5690ace2d2a0ccc243271601dc8c981990509323e5e483670ace29fc54541999d620bac6478f03063a45340cc8cd29ae70d9c54c4bc99ae6215e5e4862d13ce18845e38857272535ce6c48d729a8b1c341c98d449b1318b4310856b11d2259442b890f86ce243a6c3cc990351360e1b388d29b03138481b48578666085ca2f86e90e22090c1aa8857078e32647db943880eb1a4c121871100ea0d441aa83991f591a4e2028693247935ee03b94bd1af535fe38886111afe50e24fac36b13e935fe202869c9afb01dca5e83551af735c409e80289af30d9c55a4d7784864cca6bac499018135ce2b589669ae308ec10382849adf23042b7895c90770cd441d83329ad3259c31688e89acf0d9c5584d65905e47fa6b1c17b207a0fe40e38374900b15144024d618cba3caa6afc5791c4535763ae84bf0b6d356622186489aaf02640ce4d558ae64eca6a8c12520ed353e14693788d1b1d7c7f0468b8d161a340604d4d8d1644242498fdc8457010c11547e1870a1f8202dcc4d0dce016a6a5c58729e13526a49874c915f22bc0604c4998921d2a6a3c75709aa22f4a3b857d24b135161de92629a870c2418780c09a7702c472e4d378ea206e47dc41b185120a1c94681b08b27164c0604d29887a42da627cc4f1c6106be1cc81ae9a4f1c0462492ae801f003c8464d23894211ba3cac43d0f2934860b5816703a2052a68fc2cd05a2037418f4d1d847600a202fc281031e0a1200ac01500bd337600a917298c70054631407d802a01f20d4c015035105be00a816e989300546244275802a09d2100c0150401069e00a81a68c73005431c4537802a14da3eac0150fa930f600a8c3c99a700546694ca9802a32a266cc01519b9329e00a8ca698df00546374ccf802a336262ec01518b930b600a8c2c986700546194c47802a311a605c0151815328e00a92ba84bb005412e4805802a2012284c0150a111e7600a879c8813005420447d9802a1f623fac0150fe90b9600a82e4905f00544174c99802a3dba43bc01510ed21ee00a887a8fef00543fb477f802a1dfa62fc0151db9057e00a815e986b00546c141e3802a078a197c015065d114600a8450917f005445f45dd802a17725f9c015204d2f0e00a94da977f005483147b7802a1eda5d7c01526ad2e7e00a8ff4857f005415f4b01802a50ba521c015247d28de00a93e6944b0054a054a1d802a4faa4edc01526c5235600a88d4930300547944953802a4e7246bc0152059230e00a90d2916f005487348ad802a3cd2452c0152129226600a907e912f005484c4895802a3cca449c0152029223600a8f44911300547334883802a3e4a440c0151cd120ee00a883a90eb005472b40c1802a0302436c0151c8900a600a802890d7005471f48698cbe31da40cc6e920b91fce1c990488fdb15f481d47a9802a1d5c50e46198afa51dc30c85608f0f197433c843d0f521eb415586db05e21e1a3f3c6790eaa3d9c3a586dd0db61c342af8eeb11351f96374907c8fc719e42be841f09f63d9c36e870d11363baca3b47e1851a18ea3d0cfc10ac11e6e08e8da08f2f1d5472586d50002007486a81eb0f2e0abc78f82f10e991e5e00a87551c96000486a86d70daa197433c878719460a5c3638ef10e951e5632b8d0a8f13003c85c47758cca0264168476984863252007c00f10251d8600a870d0fde3e4c3a546eb8b921a243284643802a170c21e8fa7054a190c0b783ef1911190e00a843d0b863e9c1528641018e0fbc1ed85dc818f005482b8181087a194c73f84c3018e1dfc151864c8c83005482b8183207610f4329837904ba193473384c30117022c2374637a822037418e45f58bea0de482b460d893a3daa2fac657087a11ec32685c91ef916b681d94b10dbe168621e847b29121582283c01502de378401444fb8afa1b7c36d855d0c86107a26ec36703e112ae00a8f70890f00542be8c49083d112608883c688670774428441f8afa410a1fcc67304f50f1e00a93b6877b0054103939d0b9e06a21d5c653112d0d0e2be87570b650b6e32c872c85ab0a6404c82d5077a0f1c7e842d5802a50bc0148379286909ee00a9079205e0a640b742798b921a24325872921e109be1ec84f6824f005409393e48473005404c801d06160c4c6d0819f18c612c421a83b48173039c173831e816f091c9dd40b58686359c6b440ad843e0cca02ec65d1d51016e83e846480b31d7456340578cd64d3200ec0990cca0b4a00ac05900ae02b41b08367002a220400e889900b621ac08e816103b2224a02dc015015a0d841b38881003a15bc44c401d8a920494989401580b601649bf805d002a15242a780b711123a7c2b5856710d90056889931300ae01640b486d5003a3a7c0928333002a398200ec05700b2))) (q (ReplayFast.packedGroup 6 0x15241ab82470c0237cc09881928c0300842a487110d6a066434980210c0205041ab82470a92100420a8ca902cd18061ab85490e22180442bc6c50d93181435acdf30c1d18161238249080210143028ca9112a3cbc0c78193044e0f9c02643578e22184436f835714c604f464c46019c6a092425341938dce21ac805413187ce10ac01d84fe8043066440180210262064c285c67f1bf639146fc41938326071c285850f8d021802285c193038e142c2028df91b75142e27582491bf5064e3888ddd06a60d440e282491c8a13ac3408df8826300840cc8803026209240c981c70a1619fc34084ea8a17066409882490042064c0e38e35068e1a4c38886c5009e142c63b919f0ca6197c89a8d9b1d12037449d819d0a1e155c370450b838e38d44018711287613ac0598405092a37a430786df26e2077c2b18183193201b4212850502c1064e09882490042066440186930e2e37740c9868109d6142c712875d0a9e3af2285c717098a38920c9c6930332200c6ee813104920084388850b016612d420284951bd223bc362860f281a44d436f856303261ad4a208fd306f61b24237893a8d6b1b7c2b18179076a143c0498c9883271b7c123918d03264dc40bc8c7f1932001c42b450b8d2606644018ddd02620924010871709d602bc28586c5226a1164712450b804206644018ddd0262092427581bb038a1c44a208e130c1d04c60108199100636ec28581c7026219fc300c68309d504c6010850b038e04c40cc8dbb0e2202ac40186110d8a225c17584eb01820e4c8cf80dd079218041aa450f8b96068463e850e8c0304f47e981a10a1f046c64c450b833236ec01088031bba129c341936909d7165c060875d0a9e07746c944a78e2227ca098c1991b76008440184c5099238446ee850a80431c447138e2b0042091c7228df90c0604c43748073066630f421241318e22389c7158021049206647228df90d0204c41a38603048e1ba41978e1f024206a2098c353028203040398e3e8043066471580211c4e1ba4349880309d643cc5db87111b760d441aa8dfb070604c433486831bfa3eb419a83f50c0201cc7c5810502a2133c21583cd0d6a09b428787351c3a159c253450f90ba217c3fd880109e2143c4e54e2b9c4e3a7c71581989c3f387c19b4e49800e10926fdc7111bf618426fcc2470e2237e43074e45848e10046194e3f827a1ba421284290b3a054419b4e35896a13240604e2d8ace47f2715c4c5097624ea713c19900421c5c3498e25a3fa388e2b392509c3f001c0b044eb804213aa285c8030d261c5c8fe92511282142c9eb4e1d93b218ac5ca44eb89d6385c3158e1ba38a2e0a70bc9cb0a5a2732709c4151e3913ae8c0852b0a5e13aa708c489038e383e1cc80c09c0f0a641664e03871e380a702c18107220df2701c391018138060258049066d2ede37686f1176e18ac4f24dfda87237ee2e68df98b9630ca6fac65d1bb5220e44186c0823304b408c43d987da13e427b83d919510fb626b886b19520fb427f4df38b9a37ca62ec6df18ba13e26f9c6df0b9632a427c4de98eba02cc25b918884570b3411582ce9bc31d7432e8ff2824f049c19a4ddf83aa05a26e2c75d17c935763ae865d097e314e6298c0b1ab936be141885780961092349c1990d2636bc42b4dbd862211826ddc681080a184a6d7c4c52892153c8bd807721f6464c2028315112e24367d6816890af4e2c1b38daf03321c44121944d22f601dc4439193050a0c4418a895310ae36cc4868a890ae234b453c4db3920e15ac69689089b1313546c446938cfe37741cc92710d2536be6d781989b630c442328ece9b5f4e2c121871100ee51344439193050a0c4418a89530d2645ec42b83671b1b15bc96848578e22215c3c18465018223be3298d4c90af0e8c0a083548d271a4c8798ddd038e0302269c53309a601dc6488e9120623ef4531947508060ffc0148d3b114a08ec1434803828a136c3d8419990ae189c0cc861d0e2e27f440188ef173220146d74c6583b23192477c8570c3a189c0cc83671fda3a7c2b7896e83331c5c0cc88570c4e18ac1b388d311de360e74789d491df189c3158e9f0ade23ba0ccc8030332360c40141999b1a0662636c23b00520f5463684269007215c30e862710062f446d8856b12dd36c674f8daf86ce3fb2401c8570c56189c38b880313da159c4ea83671d1e234a401c71104864e2c03b944d23260a146c7895319a6396c18e80eb10061b9c2a484f382d640e427987d4900736bc42b450b89a215d429687110a160ecc1aa838302624bc2285c6ed0e2250e430883f50cd2142c4018fda80eb090c03a82849b5f189c9dc83671b4f159c5554da58a7201dca3a81dd03aa369411f93989b4b14e443680c11b47100c87d46179f520e6430b4d7b83ba0cba6b4c53900ee0764a3a4bc98b06312255ac579259d2ac603b8d71297a35ec6b4802893eb01dca26828502be00a47db842690af2ac45e4896710ae27d438b89fd06ce2ad4402856f172135a608890c28233046401449f595622f2442b8d8313e92ac63108d691792259438b89fd10ae18841b38ab1100a15bc5c74d9b8e22352e2a78486915f153c3ab8d4b10da22ba6c9c5b70b6615fc4364d699792364c42b862d1ad2366c6cfc56f139d366e2a786e709aa41dc44792951b330f546544d9587ea) (q (ReplayFast.packedGroup 6 0x2dac5604c6d91862fcc2f44c099812008444887d28fd31fa44e285670ad218944e047e98fd20d5c2b6862516c131a60a48ac098ab1b941354c098042196c33a8b8d87ca15241004b818b8e09341d9494b8a7e53fa40ecf3101ba374a3e9c7d324a11fa65c2862513990e460a08391069d1f4e38b8e2c8d07132420d841902d6059c69d8f588ceb00840ab893a8c632b0409e8bf285af083c0d440538042196c86f83d72662014c02ad21f10e9014e01085c10492196c86f8711266207846348c5500a6290c15a8ccf0042015499542b5821e4f82124c7110d06092430840558042196c86f83e918d217049988711044a3c4402a80b727aa1a0c23283550cea36da0f0c411000e4442061cb8d0a5a2e02029c0210cb61c4437285c100a6333c62a9331027a0d5400393bd02cd014e0108c5525de4cc432d90df07d231a42e0871102ae1a8c2ea90cf044a3c4460481e100aa02dc88886830822059c0a080c10186014a130d2691295014e38885f306720d440b5826104da18c440e87e90fa63b443e0877900a601a46868d051a1e0b5c15a830698ab008432d90df07d2170438886e5081e09de88882470351055e32d815704ee0afa289c513260909de61085c50db612ec9f983e100ee40e48df944d0a7e09dc0d186c4987b05e408141579842171436d86df07c212ec9f986e502ae10ac003944d1905055e61093f32452196c560853f1842171c2e284bb24520f8409e8157005230ae8df8043178f51ec2364bb7a562397a5c1d28d059d08061ee85e90dbe171c1004b6b9b222fca560c6db127d271e43a85c513b5235e2f883db11ad24fe1aa835300aa500a2c3d3230b2d154602a93988333130c25880c080b702cc05e81de80671c341cd85870e9d00860cc805b006600842a888ef898a1d742a790fb20723d2424c85ae8aa3016c6d28032835715b449f405d8eba378432e84bf0aa2376a02dc05b11de4e54010805b11de18740d5405b91de066402d8021138e04ac02e8ac10ad229ea560c61d0ad20d9c53e405d8eaa01724e3c19900b600cc4e3870d0eaa004c5a54a8b800e109a4e3c0210c3a27140cc803300b61c343aa8013a33e3b2c3428ca30736004a4e2c5670ad22d32477c8ef0066271c4e28a8a956351ec95949c58ad623bc01989c7138a243a4e3c8ef13e62304477c0210c3a23bc4af856f170a016c4e3803291df23bc30e8033004227141b3856b1221271e03b86e70e1a1354538823b1cd60a123ccce852401016e02d89c70f3200cc545c9c5272529c62a488bd1b32223a4e3c79914fe00cc3cc84e506ce271a3ccc05b0f324e5402d879913e735bc5c1479980b60d9c2b38a8b1d3e23022b2c1651b91100e0b7856480b7008430e805b0806257c0d5ce9f0355100e2b78b851d1e06aa02dc79903320084019840300ee221c4f98e9f14e21b9c2a4805b023e4bec860816702d61ca41f386dd0dbe13640a08c6d03ae38d4143835121f636c4a3d8c6e94e31874010836714c7159c54649f391de139474783671b65272e1b38a9a89a715ac4a7440380ee221c38984d30a7e515c9cc90490f0608ec71a90fb2072100c1ff80491c060fcc41792710c824f7a3ccc61d00421e645ea856b12e63a7c400c36715811e6638c83670dda00cc0cc8077110e1e6430e802113963a7c5538a711536263c2ba885f1002159c5468549023e43040b58edf1539272e30e80330042272c4af8aa7138a15bc5c249cb806623bc27289c79b6627162a4812515620f5488548ef8c3a00842b58567129d215e45e9141293e3f4c3c581688f3301dc29f94751dbe4122287c567139d00ce1b58021033200cc2a78d5d27ea1e64287857111d11e6638b861d0c56371c35ac571138d13ae32f88950d9500ce1b586b5004213ac0198e9f0ad623a235ac021270a1c5c0198e9f0ad6371a302c60509d6159c35a40338f32359c31280328f33187431587988d93009c00d82288d6b2e3c31289ce89d713ac4f346938a9243ea24ad141092a1052302c61d0c564e14301c56713a118062b68b828a1f2dac31289c489d718945e344a789b630aa155c2ab0c99105626a913e86af159c2b689c282cb02bc9b3403f87360e6471a402180421c44098803f004217342e5806482631b9c26a86e080cb046419a403f80421a4c0cc8cf3007e01940e381310cfe143a098c131038e1524388885706ad04c626284b509923842032c021007e01940df914080cb06643498021007e019433b868321e63ad41d140658a9201940a081b902ca37cc09880b7032505962a4871102d2059420a806d0226326430740658a9201948798711074638d436283570c0a183c2e48eb486af15240328e350d8a1b9c3888dbb0c22225c0c786df0b9a172c2158a63194e32a40b140658e2209246f98610807f00840cc869319e6377401f80650d021a0c27581c50c0251b435a860280cb15242538249048e0d5c36481c109aa158c44788bd02620192364c249048e0d5c36285490e221b221abc5491c6a070426a8563111e22f453180658226289201fc0210a9206643498cf306ae23bc03281410c0200fca368603848e180c0c9406583321a4c0108cf306ae23bc34086830a921b9c0608073085210ac032860107ce36dc653495d91ce18ac4ae48ef8cee152462a46b58a9201b41f384268c030194a3643578042) (ReplayFast.packedGroup 6 0x161462441e780a6008432d83d10d0a1d548e4828f03ce0f84289803f0d96225c42887e88a271b9438685e50dc2196c8e4893f01fe16741a841e780a6008432d83d10d0a02843aa91c9005a1c3437292d70a260e6c01f81e70d95144e5c087da87a31d5436087610d850a3e01092a724b60fa4010865b00a64724318402d8042495401086e5051e271c104802d0bca4804461402d80a60f444f08021051e0d9c4e382190c2e082410d89db0a2e198498482bf0dbe162c016906b0a2628066c692dd1211276e372814900522fcc9ad49c780a60f444f080210c2e4fcc28b43d180420a3c0298755003e31ec0508ca318360302147c3670042278414789dd1402271c4ed83d118d128064f0828f06ce0ccc4eed3111b250a3e4f080530e1a008432d8755003e31ec0508e3501821b2c071828f0042014c32d80a113c21d5400f8e350d9631ec06080e30e1a27724f0c0530e1a008437285c1080e4804888824711864cd4003853f084d145e4f089de851f0fa449f86e502922fcc92f8517051d27763ed842b084a1b7c28a8c548997328c265904c91af198446b40a187321a1ca38405587ca2772029c02100aa02841f2925500a632245b0879c93bb15048288d9109ae1364246479d87ca01dc2a48f0709ae39ea2dac5ed0dbe17142e3833d995213f2050c36700aa00842da915d04321e74310833d01422a3219ec5b5190a1e7431080210b6a322402a915d04320d9c19e479d804216d4644805522ba0864029836715220f844ee45b586ce01540298021140216d43ce862120322a323ced019152116d601080552032008402a8367140216d43108567154e1e7419ec3e106791e762a7903909720cf22dac5b500a6008402a836707c240644ee45b5804201543ce836700a616d4500802100aa277455a8da693bb15b4540479d843252f419b81110f3918f614689dd21f218f2667c981141132160108055014319542e18c890dca1c44121911107724fbc0504b8980522d9609e810f046d2d8697c87110486444424d8cf296a30ad415f4ab598ae0f8425c947b24e92826212947b08d5280602a805300421c4412192f92222126ca46917b00a927ee7e3927b1569278631089c5938a2d842b68b8493bf277c5c4856916a1277e2b38b64911b1c4c372865522ba3224642924302bd16d60a280550e26008437285b50436082403b94570a7e05a4417903319a243b4446871d8bca10aa2dac14500aa014c01086e50e2e369403b853f1d560a140b4875f047e345c72d45118b8235da246c21b041200a2050d1152486086c014405580420154050848d0b6a488c1f2854120a2364428884d71e0e001c0a783548b6b00840298055014216d432a94688b6b170438e83e520a2048c667886a894b21ac25b448da4aa00821e8c5e313b50286029848d13c2015401085d506663a7c2a7821f0446489c25286550cc2179c19a80a106320dac34b89df13f638647058d41075a370c0ac84271a3651ec1e88e28894b278401083330446083c636802518651236010871113c201540298333041e088c25287290caa4cac19a8baf0786452c8888a1905ee1a7424685b502b616ba252c9e1004217041998223041e1c4402a85e90a9e31b40f08111094927861b589e093f727ec504866d140127860298d7f1b31277e4ea862113a214ac4ef49d593aa14ac4f04d7f804248a433a4d058ada494263fd3351a0a106488a8729266a45742db8c7f0b69238e4e0857111c535be2b688e09a0b4454394933522ba16dc2d9840d1431333e3888247016e35fc17c835080ab008468283e5199e01525f4c00707ca1b942a48d6f0a222fa438e8db1829e4dfa55ec0f91ce901560298055157a01540298d9986ce364e4cc8621133936462f686df09ed333e667820f044621ac8f24ccf8bda0cdc2e285c70231280e3318cce93f727ec5014d6f8cc6343e1108d0d8c6217a24fdc62113f528063108a009a0b014c02a89e897a3093417482cc93d327a431686251732159c5e84abd8c5a18941b38abc93d32b0431086038c0627a2560c9ed0ace275213bc0b1017e133202ac053004209dc02a83e51a0a1524215415382a6385a02ac02100aa0f5c0298711158234343e9944d10e9343638891110b821844202915d291a48ca560c247004201541f48ac080ab014c01080551a0b17042f68c890e22001c8888611080a33cea46835080ab00842e085ed04ee109420080550fa5329e72485ec98ff103c50c42778042170438886e504ee47eca5a8c3d844206a213bc021091a1704029922904ee195426680b128aa03a40728d7f229602dc2008413081a17b46198f0d02d512362468491229509de2e087110dca17a4a4083e904ed19d6928856d1965014e010805900a50b5e1f482d6896f32a483a4157899612dc7d640538042196c02982bf027a055c01080530cb60afc01292ef07ca45a42a48c7e82af008432d8053057e00940ab8675187a227c63e4c858dca170c9004c3d8cea0084029865b057e005c0ab8077027a043c443816102ce075c04f8c3d02ee482261ecedf0bee30f240ecc85103931fe32d85e9254e3c1c36d944a96af14bc2958b5698df0e1c5364c09857e005c9218ac18dca1c442e081a880a700840298c6f11620f9460492a704462b02637c02100a6055c3f44b6b85520b9c8d64ac18cb6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dc188865f0361068e02e817f86223aaa01ec05d156a01dc7ba8cf3156a12ec5f494490182017418884bb0d8a300404b865f00ee00f41028ca519a605fc231842503460a1a01ec03d05053006188865f05a60b3c102943297d3017455a80771eea33cc03b8f751b7a4c3420384bb0f223d7c2828682956b003402e8ab515cf02b44c6417d86f60df414a817d01812ad6475854f1aba300251bce5f0ac1257610e909e80bb0174265805d1d1e345a01bc037050d0cbe2df90b2825b0c5460d405d80ba1d54563832f27ea2b9c096805d0eaa19747f08cf2865f04b402e895d065e23bc680494d97d22532197c4c50b0631ec42185391f52371419785b09413460470d49f58dde2ad2302c00d13e90176302805d0cb628249aa8a3718d3083c636802514391f6e46187da9413181402e865b141200b415f8b5f804a31f2504c60500ba04b432d84bb27e60f848db8c210b8e282474f8224941340e403b853f1411181602e8a7f0c092d2e29f91828c0b01740068d170c0a329c5a593f515b92d2e32e84bb1bc51816096805d27ea1812300cb4b0c022d7a458c109084d017609688b10eba131402e904d0cb6116478a849b098a153c87d8fa080bb22c468b805d100a04947e1833698031c5c600405d825a22c402e8c689a2f04b4679494da55625324a7d4a1129d22c64ae84cb025a22c4686895d17a233ca686d3df24e133ce0068cf29563197425d8f8f07be2ac47b048b192ba340445883e50dbe00348f2898c9a03003409689f58e2e27d24b9c9730ade2e72679d3910c3a32161b0836714c127d60aa800d0c3a18ac4fa412d825a32140958c85025a00340168ccf80ee32be748811f0a92430426c8d20965b4d1c9a14ae5a99e15b457283851659321609693f519092b9e0068add86c22b6656c8add0ada2b9a653c333040e049a642c12d1d3e003438b8c5495b315a42b38ad898ab4ab45ffc5670f5d2d562b389aa86bb184c93d835c8287050c3d8436380ee2ffa1aec55d0dba4b62096c35d06c62d54402835d16aa04b40068361123b24742b5857115b92d5662a8c68928f2d544ab856d128d2d562b7857116a931a60068b8098ab2574624c54f1ab92576006860786c216d62da8ae70ad6247a1b1c35d06c64bbc0968d51127a18ac30388e18ad615a44704607927a18ac4ae8571138504b6374865d09760f7c23987b3084a1354838812d0136181c9654363801a312491483629803238c3158c0091d70d8400685b511d53126006871701e215bc1b088ea98032fa4737857112992fa62b7926486c727cc1b188e297a301dc092854902d6059c0db81de971b0ccc5c18c011ce92e0e199900306f52e061b089f286bb00341ae836714ae248e2b891aa923b24742b4892296c31d8c1164af98a92223a4edce350d890d7600687171a5a4ab4006856f235600341ae856f13b528361b38a0c93e727cc56c8571123d27ce2b7856d1239238e471856f1add1a663878698918323044f945e38bc653644e648eb801a2ba431589a68d6b1ad44754ab58de21bcc57c49f586c226ba40ec65f0622486410a89f505a61d5440e49f58cbe34024f4cb83059927863328ea893bb1c5c526421984324f324edc3671209250e37687348fd31b943308f768f5315bc2b689428bc715bc2b388e68bc30dec73a81bf263516d62b7901c82ff05bc0bf85628a2f1d746b043d18dd20ccc19a8207042e0444126cc991ac9080664c861080a7011c19a402d801a2632010c1e904990036006802d00a61c3401086e504020f943ce85490b6a090c10d820913e908060068e8f07a20034016802107ca152410086631d5a145c5f48f068a2f003401083e50a92014c10092fb0cc2366c289c367120d132e32d8b8c87a3003401081e787ca16d2006c0530042079c00681978caa4574921821b0b861b9438681a8828f051c1a941018072068204ed2910505003628981e7005a014c38680210dca04043ab8033013a082400680770a9e27a41cc839310da40e487d85e511860f5c0cb8faf277a34dc9f0400d8eae00cc38680a1001a132c060409d80a604043ab81e70a2600b438680210dca0f4403b854f27e6276c14289e90dbe171411f8393068e3c1c3d481cf0fd2059c2f08761013904060f3851300a600844ee821b0412278408083e10a2d04060298ab50e1a079c09e83530736513411f80210a26277410d820913c2085403b802d0202178c66785168817065c7d7874a8203009437293bd0dc24c240b08101265a077c02d80e90816329a55ac02100a6144c0f389dd043608244f08bf3091a24fc28b49e98e1a35243a6823f05da0a1a4f0c70d0cb61d54636813d289a0d4c854803f2099277601093f300a6079c1e885130a2d027604e82d093b701dc142823b0dca17b437083e902dd24fe1ed93088fd30a2472d81688ec30c3c65d43d18cb60f4434280a10eaa1c3407080c1021b0e6c08645138a26014c0f380210e1a179e12185c10dca4fbc9c5848c8a27014c03a81e783ce1d84029851300421fa4107870d0dca276c2f385e502be4fb449f49db8a9e088c107870d0dca34342f18c4918660cd43708585078622bc213814f195d079e3b081e713d1271e8558bd08fd30ccc28947618042144c99587d90665144e0f38d7f0a2518c6048846e8c2f010c02381a08a270d9c4ee428f915e) (ReplayFast.packedGroup 6 0x443247fc755189914e6385853891b70ba46c748d98a8a319206cc70b1791035e06b80d8816f173405b48058cbe23623fbc0b3178500ce3ab80328e1f171449f444b8cd6112a204c70f08111ef637487f68f23136c61646998dce31120e5c6590395125664288da88c32874199441595b615a457a426184c214bc296894885a30f4c3c842af85a60b4418482ae87a3105422280bd0f7a125204fcf1f0c25012602483f28017517c80c84eb0016027c6a8875d00ee153c262921721f61004a5e83f30cba314a04fc09f1d3e181a04fc12b013d039e02e9050801713ac073802d07a2118474788050d321c6c424880b0f96002c016924b276215bc47f811d279a07640fb819b217205b458f8ccb16851a669d8852b0d3124864d98b08923f2e442b78966900b4d842b393b08d2b2f6c2b38ba28d272e542b38bcc8c2f2ba42b38b028bc32b7c2b48b0281cf039c275c71104864e2c6be40e79d3e039a240c38723a50bae574856f1249068e1cb83950181002e2248333004e006c2e5840100161ba44e040e781ce00b40d182eb170212e49d6930d079a0d842758273090243a44aa880b0d0620d42b78a1f15e619b49a644eb92422ba2175c0770eae22a445782410d2a0bac1434273924e15bc576425999ea455a0d1c60701cf04ac073400b971a1784120800a81cf201404fc1250a9201dc0b39055036e1ba45e880e701d2464c143930d0d26521412c405d87ce0f5408c803590d641d2016c00d09d61884316836104e600b44d79019190900b6006891f005a09cc38b805d013e49ac01a891f04e600b402e81a3001a0764914854f0676185a48fc4eb0c4200344f4891f190927a6006802d06c209cc9148ad8923f00b4275862d04e60d84006901906c72d544d3402d84e6224448f802c84e70d84275862d0c42189c0068b0f135a09cc2a789e900ba07641b1939084e70d84275800d0c4e00d458189e90ace09ca4f4c4eb001a0d843138e8f271d2736336888493831c240d4435786ae27342b489c093bb298c553491f8a920494833461780ee253c08782bf146a131c98b90e2849729f42b68a8c813f076408e819b0342185c2a79229049652e404f81bd22c913ae01a800d0e2e293401a800d06c213ac584891f025626ce2b38aee923f00d41b0800d09d62c242b589288d032ebc01183c689f314fc2568da289d713e41b08035123e13ac34088051d3e0172451c7290599068e0ec88a303461c3c2038a191b5525d609290ba92bf01dc81c8b4b07e521a62a784b910d1253e03b81d918c1247e0068035123d1e365f5861d17e9185e30b878c8a7314e45e44933804a111202ec02d00ba48a480c89330c5a238a499c00d006a00b402e891fa03238da125d019049501760068035123e189c02e89218ade473248fc035001a01742b794de91ff24a44ba88ff224624ca224c44906691a661b08afc84974ce434c82f7049623ae10783328ef7088c3bd405d86c209ca016c02d001a13e43108c84805b00b4475805d06ce48a402a862a83eb0a640fa490984361dea475c367001a46ac1b0800d0ad62972434c3e12071207629f92b88f53152481c478f951a14ac54d46f38a9e4152341c91f0a562482340c00d1626187458d44d389a6159c2b7895e89a7134c5c241ab929e52840d5462b8c5648d4484462b8ade49ba099c7a90265068e99c869905ee068a307c52f0a562a5a27cc00d006a2772275c00d162618ac4d9413f8e1e101c3c88f4d07a60f8c014813f034d13267d4901f108512d6574852b15ed118637886f315f90c4e0b580f702d109ce0068aef0c4e2ba202ec03500b9068e248869c80bb003438b8a4d0c4e4e4201ac05d006a068c199820b043a21ac5d783d523c908461f3804709fd068e01681a31a5a00d20d1c00d006a333c02e83110cbe00d49498213040a05f643580a98a9213e42a48c67195100d602e803502fa12ec92480a90c0a12ec1da831129d243543628d350eaa3d3a054c17d006a017425d8e3107a60034054802d024f0ccc1058126815321a41da8099062200743628d35040a334c0548c0082fb068c74f80348153009400b8b01159605f40bb8de506fe06e405440c3818614bc5d941a3801a1c5c956856d14ad02a6163819c807b024c3c7403580ba197c0068035016202bc05984c9062613ac3628755074a00f4697809105a60b3c23981eb1e3e0f4c45f409d885210ac20083f2807b017401a831308c224ea01ac05d013a00f405686e9006a4174475403d813a00b201ac00d00ba0274573800d00ba00f404e8605096a02fc32f86811b761b14125803504e5027602e803d096a0c440bf86c500ee1a047ba8cf2807b003402e8ab50cbe05fc01e8c770eaa53a40d183110cbe027405441a380ba2ad40bf865f007a31dc679417f8676316c40e409d9c72084404e403d80ba2ad403b8f7519e6017432f8ab50622068c4f4828b00ee3dd4006817f03ee00f4334871727224ab452b91a523aa4dca201c181080500f602e8ab5007a197c18881a313d20a540608dbd00ee3dd4362860f088a118a307c5cb080221c430786dd25da1a0ca04417f80ba05fc55a446383024bb42b041b18302158a0d1c05d007a2ad418884bb0d8a068c9ff8f4f06f5068e55a805d097600f403b8f750cbe512406081a329ea4bb41638e5f08dd00f602e8ab5007a)) (q (ReplayFast.packedGroup 6 0x246417985cf175d2c3e747893a96130094221816f12b50bce32b8fa705e619221b9c57323c60dca583c2fd234d1e363c68bec9607159c5854afb9cb224ea57bc03908ad2bbe05d8ae9006d039e43580e695cb110c1e549f395ca0e244f94aed8072251252bc02514ad2ba605d80af063917e62fc8b9295c34c0c7408286959736fca648aca95bf32940144ad58cde2f3a565cbcf0a5e2e5a3c6c78d0c42189c5f34a578886256a511c94d026606ac6df8946943f030443684050851286621d8fa693f74c7c2af49f588020efc545861493872dd42b68ba4938315c44b849b18ad625a24bac401078a4f1a496cbdd0ace2e9228dc52502a2146a494c2fb0181249e3308fe0924b0be4309491988761a0247ac2dd0c950bce17982a6915312ac32548518e8a1c52407c2c706fd17160238e6b0dc21f542e282288feb1ba40d447bba1b242e2341c66d181918660fd87888bfb0a3451f45f98ade25a229dc0e9099912d6176869a894f1c4c29d81451abd11a6651904c88bf1c34243445d8b7e19c48cb85030bf910ce75189fa882b224c422418580661c3416f857d083e1e8424b84450c3200940c242eb923215bc54a42df87263612139c70d083d09a6405882721d24d642c441af806622a40d788d50866030210cc9c30ae2239a0e7cc992015071600e877505ce073a0b1c43902f200a2094c01d21aa38c41da81eb260a30d2046c70d16050186a2b81450e264e641bf823b117620bc4a54039811a0d84030803902523544139408d80c20d8401c89270ad62c1a01cc36100c2071410c806106c2058c0858b2303b200b45888129007204743cd8aed011a068451182bd15f6020440c8ad50a562c7c1c390e5244a212458c87bb001643444d8421982c601841b08ae10ada507c57641c5a34a0dac10c89b082c701841b0816315c24dac77c416386c201842b48b0682534694030c0610252198420a81630a7621a41f084b90bf207142bc85b10c5e09a404d8eb900860cdc4c642698cc20f842fc886904d226320e2c0610252198420a83e10bf2058c0e282de82530d8420a81630a7604a403089f303b215e42d98729161227045874269a0de025c08887f4849f0e9c35741c5897249220b1c12900c210541b081c502c627cc0568b0082c707140308163082904a603084150252049491141298e2e49ac20a805500c103667488aca80c310541b08a571aa2018429d80d915d215b42b785791f8e2b7c492904f03b2047422f81a081b3105452b80610a7603641b08d51005a02344f98cb11f8e10b4094824f04d215bc49488f50606436c27493b484d30d8420a8a571aa20184046836b13e63f1c21c8449134d093e4f98fc7087220ea094caf30ade24b2046cb0f03b204740d0853b01b21e6c89393f5011a423c2bc8fc709b6129c1cf85b124f64a0462f9239004e4f341278697058e0b2c17d406186c2105452b8d5100c20bac094802d06c2105452b8d5100c209a422e89f30dd24174234856f0d0623d4494908b125911a61b0841514ae354403086e913e64174094802d04d211745778a1f15e619b49a68a19106904a60168361082a295c6a8806104d211741b589f30cca04a425a856f0d0611a225aca5706c210546a8945f134d11764f987570afa12d422e833703ee486c727445d8afa1d5c374815b090e16bc36e855d08ba3dda25ac7571f9111a6494880f125901861b0841514ae3544374802d03b204740d0897515ee2ba425a86f10ada445c38d8adf20ba211c2348b131c822c5c030854288d321442348f7692eb295c20a802d04d227d201cc975193e00e252bd391082a0d8401687170b7a071429d8b1b255a15b42b78a57109615e47e38cb1209e10b452680d9094231043368d9696371c5c748884b0ae23e3c52b41c5882a0d8438b8b1b255a15bc0e2884a96371c5c5a1884b0ae234b452b44c19d72026c26085b694430bdc3a64a1d898a40e24fac1d9023a4f340cd81f7037a3494727491d89724eb22f0ca1f0ace288220ac41506c2178458d8e9f0b69178620a83610e2e31543d7856b26d6212a20ac361082a2b6448e811f16be507450e87170f5e15a452b42698de21c5c134800b13e910561b0802d15b22474748811f082a1bc445e90710a4e0f344aa85e096871c5c667926a8947128c71e49e993d215b42b38b629637049483d4adb879a2b6a587c1d9023a068416fc53b1f8e15e416f904e96131c5c9358c0f021e0afa581c7550e9d270610f93cc809b01b4026416383b204740cd81bd02c51e6e0ec879a80bb17044e040398a8a04940ec81a10336017401c916e960319842a7922907c2315c25c85f928f61ecc2114a318ada28c257eca110ace2852307c60f150e14b45444a6b94d6159c5364a199016286257ad47b08452b9e013831119a6197c70341c58e2e49ac0ec854f199e01dc956816923d207147e6856d097207320b1c11d03b2066c0d0854f20de058c01c8c57097215647e6405d885e0174105833695b707dc5314acb83b2047c2a29318943b21d47fd41298b6a1d7450e40b9803a02e43ba41178252045c5f94ab58dba455a54dceb703de0dea54bce31144a0ed2531cc4f0039287664e89f294334d0485c49e9969e15a45c349b39482015c5ce45958eaa08d22c9c5950b25259e9a08e4e92930ba412946cb9c6a1b2a49fc86b0532) (q (ReplayFast.packedGroup 6 0x105c26087c880a32ef419981f7018628245be8051159610e41c1855d1d3a2e0a3e4c4b907a62f1c21045ff83560ccc10386091d3e52f40e1852702de17fc4a98ca512b630d493d93888bff149c088813d218513ee304870d0386149ca5e84fb090217fa27dc11109f60cda340c70d07321f222ffc6091d3e06ac57d85ff0b39184e2e981a88bff52f474f86808b3b3a7c49d4261a26e3044201849101364c9a0d5c6130892173c374860903860ccc19a8207042e16740b784430356195c81d83bd226d06ae0e186091d3e184c3748333042e081c19a859d03ee04ce4a3894d035604cc51183a7210901460618a0904c22df40288303210a15c45ab8b4c8b3b1c341c992e306a20d4c07c859d1a7a3edc2ff48c7895609d2309c333040e52f474f8b09186517fe2938a8a89f704f4a26800702cd134e2558029220619243278691054d070e74781c287eb1bc43778bb483873a7c0e143a181fa0e847fc43cb8b7617fa0e1c6090dd252f41998335040e04440e187111b0d0ef624e8c1083871824a5e81c30666081c0b78335022212040fb8449001a1ba41e58713094e0ef426988c112a21bbc72743cb8dd22ef438d884910160f2c48f88f711962e621e5cbbd0e36211c720884f0ed60f2c4a684390aba15cc309896b242a25921e5c71b108e1ffc424880b0bb6461c72785df0b7206ac1e68439082e15741e58e590ae60fd45cb88c71771120619986e91a89070e30484fb09021c44121923325aa002c75881c30b92240e3458610890313ec304800d17862ef438d8849108e202c72084810266247c47b8ba717322ccc1c38e21213615cc33480f313e523de2b7896f2682232a240cbbd0e36211c720884f0ed623dc24086138ade184c9a68a3a890325ac240892e91ef2ef438d88471c82213c3b58849120615bc47b896726ca0e1c7108a3d126e06aa4b3c80b12e6251c52082e1147a38f41e68931894239fa47bc8f7166e1fb45984903977a1c6c4238e41109e1dac4248931120612062409365070e38840d5896d126f2e147574903904e202c4b9894712060b8471e8831079a128473f8978926323dc49b89310fdb19bc9a644fb8c1213ec1218c95001513ee30494bd0fda13ec57d47ed8c1200343f688c109a6254437789668fdb1824a5e800d1276230426990ef1092202c3f682e0947b27cc9a68a2b147a4d9452048f791ee15bc5154bc3a0924e6426d823f287640d258fc6ad04d312841344afb9b0a00cc2be827307323fac3d044fb8e1a1ba4019857d04e613ec3d081a922b6081ca1f47ed879a2c7a304c2a300721fb419982070c12085c57d47ed8546182401c87ed0afa4c1465380270036141a57acaf508d51fb615186090fda182415180390b422e025d9c343090e0cdc39dc6dd1f8a51da304c0390e763a3c5d9860915b921e638486890b92184413cc5c90d121c2472882790c9621e497f4bb39d1e181a55acccb171e38ea299c53319591fb62a08d468b4315f427d87ed0b422ad259dc56716752cf659e856716652bee2be92850a0d2bbe32b8f768e772bbc15186e906660cd410b84491d1e044457d893b077a1cec89b4b958b5a1d0472c4791887a43dc3c84b8f851605b45274b8d895604c2154c0bb055253d25c3d0ff087a30425c2c5730cd203ca04fcefd013d2d8e2de924080df0f8c0374b1386f653d41d2411987aa04624afcb1312bd017e574805e96ab03a47ac4b4fa8220c725a1d3e323d12c8e2e48ce91a26193a58fd0e11e6e39fa2b2d4190ac92c6e7db8e6d25ad2c660b7855e962f03046518cba95df28946534ad590ca1f5ca314a2582f6286627084430ac51a564f9856717ae481c56a86948bfb2e842fe8b3493e72894902920c8c272e3c5ca866f1721039607284cc8c13329c28cc5cf055b0ab450c4403816202cc34f42d185da0c72151ce9f0dd252f44f9945f08920a8c30482d10772105c2018e59171a02c404d84b908d9100e4f986e908920b447db83c30c120a8ca2f8403226e2e3405d86130a321572201c2d113e61124374849b08064bb484985968807112416883c30c121572168c2a308920b4420184b907a61082512cba723c22e8a4bac07103ba05a2201c54f05a3182415189f30892517c16884030c2713842ae8597017e127489b8b8c880727cc2248609297a009c976840285a30a8c16884488c130a8c21c8448854711243748b0f119e25d4587854f119e01dc4f9833320321124747945f297a1ba451282a312be1c541df84230c1239d433381bd22391826a5e8333161e233c51282a30e2a112401286e907790a8e4f98333161e153c03b844928be1ba42e589f5084e10a41dd84c70966184c120860905462e32309c61305c60a1a512c54f00ee112401280271f8e2894213497587fe0f0c4ba42a389c22fdc15181b1018127cea2f89f287fb36e41d68dfe87830f041fe8c1093e740644f98aef0dd24174a5e8aef1aa227cc58b895f8a9e13144af88ee962f27cc5778d51297a2c4e03b854f098a027222cc6530cee11624f9c9f3162352f4340491b923615bc58b4681994a1a024f9d01915de354458889f32682288a588cb111cc63a3c5894b17a99e0e1c1c48ace96272e045fe4b118a9e2bbe588807725be154c391884115de47a4554805b01d22aea4a4c28912920a12588ce8f15ee2c3c1998217040e) (ReplayFast.packedGroup 6 0x1e941038335020e011c47184ab04da057403980cd01ca1942177c06500a6002c3298e8f06662a6c18c833511c609b40ac815d0685014e0ca800b06661e9402981a380ca002c37494c50956068a10fc709258e1baa0d1c37b0c9e22a4963868910a1065603286e90666087c11182ff1cea060c43a81a30cc210e41ed819483470bfc57682ff00720ccc10f822300ca39d40c188750dd2083c02e87d900162a6c3ab857d1eee196c2ae8319087e0c041bd81a317ca105c177826c860339cc46442ff8666019437487d90b861b8417f83350222142217fc37b0e8a227213cc00b020d097e088812100510866005810700c9085e18c826d042d019674f8064837f39ac7df411d823a3f0c9e640e58d221a3c06040cda8f603941dd81be80cf15a4517406580ca1c2c03387550b161d3c066886683df12ec36341bf809205c419b406780ce01940df891308ad019e0338065001600e42e4868923321a240f794c704f1019e03280670dd2086447d825e84c30d7c58e425f8a66115a10cc06704320d7c1df892a8433019c005841680cf0dac01c80651682002c033821884670d844d2406780ce00e432c830080cf019400583c7088600e41198a53164a2d14503806717f20bfc12f4233801601941e3844300720d2c01c933d04c20d7c1198b1c878f01945a083c7037e25121e3c36b037e019400585330bc506fe0df8065878e19ec22b8607078e19ec0328944878f181c1e380390016172432c86890c9607bc64a46079d1e19ec3038af68cf70f1c309c7091a9518262e081308c0f21e41e34065994a019210cc8e10431173e43685b6871f0e3c5784565887a415c2b086df0e7a1eb2276c6df0c910e3e1c78afe80cb0ccc105806489d713ac57f86fb163913ae37e86ff1775112600d8fae884351ec21043c79d1e11241e342338c4608ca260c3430e76121a224c00b066a04943ab854f09822e0422444c19f9212e40ac891e89170dac514448186862ecc7e287d928ed1126078841706be0efa20bc9c90ae223c2180c6e91eed08ce180866b0d5e20d441b8827101a20c41198ad6878f181c22b43bf8ae22b8a1c7c5291615085e10b8a06869727bc2b588f082a7054c4f789e30a52275a156c5a718150a8e5f987da84c30d7c5904217940a27fc4c589bd01aa0e2a072c421084e122c072400b801613ac151800b0e121124a5e80270b961fd2103c3971a2106fe7d48757284206fc66b41ab85f218420c2c273035e1a240c24195882e1cb2005c00b118e39e4005c9470666085c10386e9001609d419a882f0e26406430989470356002e4998947066a517c30486e90016206432e82611f36329c2329137087619ec35b846f032a023c1564261928e24cca2f800b01a2182432e88190666085c103833504c239d4154816f01f20f1c21c856484c3002c3048333042e1302005ce9f00163a3c22b8933128e0ccc103833528be09843048e7501f20f1c21c821702de0aa437484ed09020e3c70188d503ba173c0a8834b077e31aa2e7c54f12e912064998947066a517c19982611cea03e41e382170c122e0c058823f01360d3c0a887c884c324cc4a3848128be0ccc10b86090cae112448c85cf04c11206199821728be1c341c992e30f0a12024a3ce9f00163a3c22b82a30c1211242be8d8092772e842b78976926f057c21349339d3e2c44304410d8e1a0432497c6810e1a0a3a48fc8f70b5d23ee577844291ef23ec55d46099d3e1822309c5d31f6e184a463d37d05451e661f28d908c131824151937d1d1e1e623f2c0e712890a3e2a7828e8f33002c5fe4793892e1d2a304c00b1d1e39e45fe425d84ba00a22c1c64f0c921a4468944438eae110a28fc8a702f60dfc1e482990351094e1298c0314411326499878a84bf0a3412f444389923ea42c180bd1e4503de014882f01ee147a005d45f0015072e03b8948825716449fc4051839601043c9400ba0320144095800b0ca631dc15181618e22090c055412b888618240b0812b0e260cd41998e7501f2085c10380290dd23edc41786138a7e52a22b2c5650ab9166e32e84bb1d960c546e441618256110c304859b02c20cca2cdc6090f3204ac824805118f61d5405188971d9504ae0288799025601443cc86090b3620642938e9f297a12ec03b90391ae22aec1e9805b062639b22cdc05111de182474f94bd0f32110c00680510976184c5de8d0d01362544460859b272d184e304805100ee35c43cc84bb297a197422186e90e1a31d496b927507a6184a3ccce8f0fc90f162b9919082c3081c37490492732051411f80071dbe05843cc83c48fcb3a7c19980511276085c4af4525892e1e821e2c7130dd252f48248145287609d44178029078a14922ffc39b194504ae0958ab089f70eb46e0444388860ccc10b80510983194c22489191ec5110e7478442835706ac0128448888701443f2875d0b390ab6701837c84bb05bc57241c389560ab401441aba97a1ba49cc823b118d04ce014844304b904662558d590051030ea0783aa80a30ccc1038051066a04640288333042e081c43581c30a4e13da028c60900a2002c12187110dd217249f783332716254a028c1c30a4e182437494bd06661124103816f00a21c4c7db94a880a306ac30485ff0666081c15494bd1d3e0cd40b781f7089213ec0e18527001a0144099843907a6)))) (q (q (ReplayFast.packedGroup 6 0x129c22f888f079a01dc29980a911de08ec13f82fd06ce2a1453e8a8105c219bc806408d8e1a3aac0468fb50bfd01e603c85130ad215c4005836b11cd01e6119871700f215c42b681cf007e51cc4ab41cf887e151422f915082e700cc38680e50e961fbc2c28e0e80f30ccc3768233001a1c5c0b9843f0dce135413790750a8a044c091888f079a073c03c899b27ae255487488091c82205422e84d306ca1ad203cc43f02e615c42a284d520ea044c37382330246073c13786ed001a01dc53888ef047609fc17e83670a12146c26981f1122a19c4225807908b905ce1198173087e135483a925d02462e3453882a507ae0d241bd4173846610fc373836706d615c426a83bf11ba41d425b8545094e18e494a84fd09a605cc03b88ef10ae24542b988388b5b1b9c26a929514e108ce1b585ad046616b438b857101e116b61b387170016248c0e6458186ce0d8452d45778b76201c4069237119501e62de8817101a202c413883700f243a2299c243259114c690a85032241146e87284d31092223c2dd880b2055134e53e85711221110e48a8571150110ce03b854f143d0f5e2e88c06877f135452b43378a9e2872137c531086507d632a81f4845f002c913407b89ae09ba031c06300f5087e32085f50b5907d605f8eba83cf32cc94741d39b164dc20d6d0e905c22fc208ac115066d068e53e83cf151906160c28627131106164c3862d149105ce4798571141d01ce26380730359013602683bf0207013495b804d030a0ccc02981031b361f4a081c185009a014c19984d30e221f4c99881d918fd014e99892e704864be414280e305a1013602681e700a6045c2f6405387ca013608181e7030a4a9c029866328b215dc02682ff0db651345f9405382064a9c0c286e50346110c03b80a3050a17b4144823f0db60c740758052820706140f3810322ba05cc0fa81d307b507d68ae866300ee52d48fd86df03ea0abc15f8c791ea907d636f942d03e9074e0f381030cc606140ec854f034601dc5a841a3866619d20b9c66324b650c436f86db11863d54a2681771dfa31c44e3410382060ccc2c5410382060f5c1f4852703ce0ccc0c281d9034605cc20b41a380ee0ad468e82848207153c0f381d9020645741f4818703462d7c5f985eb0e52074c11794131b6905ce6b48674820714cc8ae818503ce4c2c0b983e906660f340d181d90a9e040c4618bf30a3615cca3c858109021c6c424884f0ff61dac6d48c29207a133c082838309e2216410f45818a9e07649cc94750b02091403990f48a670fa48ae81e724b650c436d85328b2b0d9c546458b86ce2cb2299c6e516be033228fc399047e4f3a15bc0931bd9074e2db841b10aa37646fb8d3f056e34620b9c0af03a605cc76c819c8a3707649bb85b2809b024c08d804c85ff0bfc4e341f58cc60afc1f488c317e60bfc0fa410382ee043c09e8e470205142e2bd8441204112162428b5c83cf079c269450994ee15c448544fd847635aa27dca0f15021fb453e44d3866610fa242cb5926ca2ca2240c6f10dde272a221c0771d560a141748e5a887f0d9c3154417a4a214ac9eb41178dbe045c27e43db86d60d5a135c6df04d504be097816a878f238c1b4862a877f198c88a4393887a1eb42418c11093a02f43d0434b838203020dbc16b02ce06dc0a54301887a1eb460884030922372217fd0ab048a347a177c72d034207643af421f974626cc5d3421982823b5210bc717007e002c4ec852b13c9068e8ae802c830b457401c415396a6020c51f410786d6238a02ec0af26b900fe74f803e80a326142b38982807f0144386800b007e0e4c9718333066a4b841a8818303d2048410390aa807f014402e850b00a200fc05bc00b034500fe02e859500ba00fc02883330cfe472400580b7042d00fe028805d01420434386800b15860ccc0108351020e030401f80731575041e02e833300a21c3400580a10042054c1aa405d820e0144199805d066a082c10e8111040d0176199810700a2002c0c2824700ba085e3648c3280bb0ccc0c28051020e091c374822300b90616028870d020e0ccc10b800b0632061496a8335029e09b42f140d5890a035210bc00b0c121a62103c16f0f79041e028800b020e068e9138332832b2604239415d8f663ae4a3a410780a21c3400586e9020e0ccc75981e9000e00841a980bf027a057c96b842702a7054419a410780a21c3400586e9289a0d5419a812102a2053c08389fd0666054c1058b1b126d054e028870d06aa05340a78151024a002c18c826d08be054c0ae410780a21c341aa8335029a053c0a88121024a513400586e9015a0c64240833303ee083c1368153020e085c016815d89f63822083c65509a503365f981a880cb1d54803405381664c02028c0510e161ba402984db0b160cd428d8fb71075014e028870b00ca002c374805306fe136c0c183350b8a0cca029c0510e16019400586e906660cd402381eb105e450c37085c50b862af2028c0650dd20144199903d02f6229c1bf8e77107a06a40b78b19245a36a43a086471896147c602405180a219ec7478af680a3065403286e900a60a74823865906f6060c5ca8051043a068a028c051066d014e0ca80650dd2014c5ca821906f5014e0058065032a1ba402985c9020e087a029c00b00ca0ccc54d819500a6194c1778e8f0632) (ReplayFast.packedGroup 6 0xfb6004833502223a7c199820b008e1c5c01f883b049a0f6c64e816f15be10e43af8e0527b61572126c111008e1ba4126822e87b7002474f8b0e86570a6c283402187065322004c00910060082004c3db09f20f6c34493d70de2008400687170a9e0fb433284b90012366c4a0868d082e494438d84d11092211c40587ff0cf6266c195923b21d119ee006854f19fa1bc438885c90cf61b8470a8a9d06a61cc42b981411c5e18bc345468d87be05f421582470be90fb634480210e2e079c2b685ad24a10f6e344800d27ae1bc438b91fd0a5a1c6c42387ff00420f6c71185491d4237cc26783ed048e4dfc6ca943887b70f6c344c02103471c44121944d2716334c29940218346129c0d1802109f3197c22fc54f177e417a010c45f034600840ec854f09f2026425c8647833a413c2ac83b489f31c5c0f3856d14fe494222fc1a300420c260ec854f00ee05a40a0830910da10be47b904e861308fc184828687270d9c1b58998804313e424081a3001a153c32384b90042105c38d88491016091417f83cd07250bfe2108f6c848b153c22f4021801219942a783df00f605f4217824500420bfa323c71703ce15c48f7442fa0a210bc6d88f068c731c34147839906a10e4e4aa8665072617622fac4f71b6213fa27cc1a309f2153c03b84b90012247447b8abb07a618e4142823b0bea39b231cc4f9034612e42a7807711ee24741e98cd30beb04f4a4f816689f301e4109820502fa18e226ec07711ee2aec84190fa83471c5c0d184dd1d2238940d1806109bb068c26e84f91f1e0da227cd22700f1137e27c84df0a6f3aac289c897209113760d186411f1e01e410285368347068c3e984dd0c8e1c5c0d191fd27ae14b400684810e36211c3ff8e4111fe250477b857507062a7486044dd83461c5c8fe856b23dd08c653f85128347120400685f50c1e1a243238311034600740fb84dd0622183c1d581d7109e211c40d8e410461068e32383110bea183c240800d03463aac0fb84dd9c9e13720d1c00d0c8e0c441d585f50c1e075c424880b1d5607dc2ef88cb0345191e34485f5001a191c2c546898bea1902118c3110756120403b84bb1d560a1c3628205042608c433483cb10021ccc2b9816f207517d653f85f48d07043406045f59a5a144a28ec36b13a5085e1b5821686571c5c4a0871b109e1dac928856d03ce21244cd85bd0a3a393c41f832b0be919ee1c188591d5e15cc3348fcd298e21f414b8ede8013025c1f1800886ab3acc1aa45f78dda1bc41b589e486d3178c1b48a0087b70f6c747871703ce15a48fe451d8cda2c7a0ebc36723bd0186a2b80a3023606440e881d70a7e0514668871300c2030428e894b074617da33bcaab0ace2a42323c4810c1e1c6c424884f10161dac1b389dd0c8e232c170856703ee0f345318aaa8ca329d45488a9508a64222298c81710ba14c2323ca91151a232c56d82e0896f0d9c25b43938b720d9c1c981f08c830d9c5004639801610fa0d1c3670345183e1b3860e828f03041cd81468c6301dc46c462d83b23d2a315c11f117910ee1da843b0132195c00e81270d7202548e84627812a4672306c22d03d63de2302c5c9001618dc3028288811f195c23786491f4e023c66e4519944a1462304c657087a15ec2bf846f011e03046ce86df0c0f12ac0bc9056877b0ef432446058b9218dc8c2823d050d17fe01f868c81f3026432b80b90eea00746d0819d052e0a6c90980f9063e11bc88084728bdb15942cfd0590dbe167a064c6e70cae1354694843d2052415c81d817909561eb43a180c88acb195c2b28e5520b115960bd85648ba3518421d81268a0f4c1428342698cda150c341826910b9066e0bb810f033511ae2c7945c886f195c21b849108d5100632b8b86878310041e042e585ca1e4a0f1d45303c648741da45c58182260499045a182364d222cfc43d0f5a52c40bd84630c1913be32b843d0f5a13bc3458c1089df10f40ba85608467009c92642298baa08cc114862709de002c30285ed1c6d13be114802d0c3a189c1198717149a174424a4229846634b438b822909de00fc62a8233007208a42d084ef8e2e26dc0058c4084f30e0c6df42298e5e08cc2ea859f007208a42e284ee845300e44c68333066a09e4090821f0ece08a2277c71700164ab45ff800b0e2e4ab401c859f046622842c0821f0a564394424836109de283212dc25b118917d648a856f1521167e1198039087a17d446694bf20420f34293857321ca390c42486691016167c3d645f58e2e17d400580f10ade122a2fac0390e5e08cc38b92ad0ace1ebc45085810a56246c2fa44ef901615bc4828de709de1b422faceaf170a21622f6c0390ba3172433b87ac8b8b3a8c2a0845c8b0f1424225426f956a1eb43e8866904dd161621e865709b643fc7b4903b03821614237809101821dfc67845858cae1adc67881988a3749145c288aa8a131d7426944fd812e0b4a269c665087a396436c86d70aba158c3d681c10cfa1dfc0cc8630896f2a442958a9e8907025c1f190e0843f10f424190090dbe087a22ec43d0cae13547c783df2042415c0e08586889710f46fa4131826245a438a43d786c24d7a1dfc8cb197220221a4c36723b101e6199807884df2194922407986ce01e402691d8815308ec9cc4079866601e4119800d1966144c21f854509aa)) (q (ReplayFast.packedGroup 6 0x44e03d8113125e15141ec80a90baa073c03b82aa839f002c037411380f624bc03d9077024601dc0be823b050e002403d8af9079a0bf483b85ad0eb6507c0898bef069e073c0fb839b2291044e004807b0b5a142c83b812302260bcc57c83cd05fa01dc3ad941f0a8a073c55d81f709420d3c9b6839b96de186c4e0434f92f615c45ba42f3815232441ff802885d7081469942e395ce00a210cc23b127e086203dc2e30a9201dc1ef8f8f00f616b478341c1a0761eb423d905702ca070466e42e3a5ea002453f8944839f073c755823b047e32a418e83d501d61ea210cc23b221a36dc10c937e846f04f411b42ab87be02aa00acc93002909fe12192d48497011c11641a7828a1ec40d3824726fd039e69889f08043291c2b38a408013008400485d501ce4e6410bc00b1571039e01084a701ce1c5c8fe85d50012008403f8e2301cf00846d280e70baa0024010807f0c81039e030802081c3051438994570a7e043c08d8029105e0ffc290408d955e159c54a407f9f1e3a4474787131b1201e2010c27f06d6023474f800b004214ac2b788e480431754046800b0012039c2fb824b01c20dac13f821706661b240fb8e9f0e2e00fc006807f103230cc4ea81eb0ece0dec010851c80ff07dc1b5807f055627441df8dbf0ce22754225851c85570dac4dc898303ee149c6ae89d5220a147432b843d164509fe04685f7001a1c6c424880b06d6039c12580e11d3e002c25c833303ee393c2ef83cd1cfe14742b788ec81c33a7c1b5800b0bc5023612580e7011a4f5c20b80e1001a494437883670e36213c3b5884910160dac13f839305c20f3425c854f0e2e15bc46e93f5146a39fc4ce83a1133509fe004800d24a21bc41b3836b12fe1c6c427876b0e2e153c25c8d9b1aba25044ce856f269a23743368dab146a189c304899a81c3023412587d2815712e42a78af508461ca451a947b1f9216bc236844911f10236155870d1a9602ac240800d0496183c38d884910160aac1b380e707a207dc13f865d09761d5404680e10b22220213fc0ab09020034125860f0e36213c3b5884906ce039c00482e304fe07c42b389dd142a015c555427f801a002412580ab06ce183c240871b1092202c1e880e7069e0f340fb82ab0cae1c3403b843d1cfe438425e827f047e08ec2e2814107361e0ca2082f284ff0ecc13f42e390160d9c2ca8a1127720b8402b8e3d079a24c40f842ab86ce02ac03b824b01ce002400682ab0a9e12e447782e3096e1e3c55185bb05d6202c07783cd09d22bd45088729235220e2175c66f106a14c49a68a1285c7002425c854f06ce00342ea81d71092213c423880b0ed63904171843303e215bc85c90e9079a2bd43948a350b5e0bac1e288fc886712e42a7865715ea0f342ec85b9087a0c041de8daa85c70d9c2ca92a314221fb49dc42ab801a092c30781d7108e39041b380ab01ce002417182ab03e2159c4ee8641155e0af43388c6f21350aae006824b01560d9c30781d71092039c1a783cd055612ec73f42e38c1e075c4238e4106ce2a1c5448641066e0b8a155c0e7049601dc055800d00120d9c30781d71092202c1e881f7050a08fc32b834f079a10f473f82ab095a1b6c60842ab8cae10f473f84ad13021a7c3c182aa87a3232c4ee43b381ba18dc7dd83b2869f202c17089dc81570d9c03b919305fa14cc0fb82430496002400680ab298232540f88d9b0c1e29ac72787890de2284a055c0090e22090c29981f700ee092c073800d0baa02ac037c0772326236c3888243289a14cc2a784b90462357487d806f274a101410081eb0ece1a72055c5d50c1e075c424880b2172177c0f883cd0cae02ac30290e0866f167c15e42e386ce159c535898f2545092e69680e6839f0a04142814f00e23eec1a740e781ce073c74f867a839f039c0e7843e84630cdc03b93ad2326131c46d831c839f039c0e781d9001a19d400485d50a9e01dc0b582b5023608c4388938b0a66090c64c8171275a464c1718610846307642a7834327ea0d9c12585bb046212dc551866f049a13a45088a8710724d342818ad3106d093633782e10bae20242508e4116f236aa118c24b03ae2124427880b0ed60b84328856d09f62a120e7c59d0b15039e1188d510462151400485d5020201e4113821102fa07b407392cd11de07540ee82490865039e11885d50012040403c8545042205f40f4863903d607b411386e701ce135457c824d079a0dec1c18f8b12ea380c285807903ee00342ef88091c82073c4a183670597480c0f8424d8462002408085d500f21514108817d03d218e483b80e703d6009c113807709aa0f4457c913f10ae1104a3d85730afe002403c81f7001a0f342ef880b106a202472085d5044e01dc1a281cf1fb63a94334838305960bf427a84a104990b2e0398928839f073c2b88367150904060ec811f02022362126c6b306ce110a118ce8f0461039e2a487110dce089c03b82432716464ca2688db063a396c07584f280130b2c004833304160cd402386e9022220ec12682ff01cd17de38b803f001617da17fc54f09720f4c34482fe81cf002474f80e70cf51a263888c9913e919ee005810681cf0b2c004833304160cd402380e687db1af423743db952e1adc89b42cb859619941ed42cb80120ccc1f682cb0e2e00fc41d83db193a10e43af86bf08dd) (q (ReplayFast.packedGroup 6 0x3c004807b057609e4175d41f278a0684170c56d03cd09e69be800f001201ec9fa85d504f10b7e9b5810085770024007937d24ce0aec004800f26fa499c69682c18ae2079a15dc56f278901ee004937d05762ab48f6856915064dac03d42bba6fa003c8fe80090576003c9be91fd058215a49b581e685834df4007800923fa15ac93342bb8ace4f12156c9ef0ace275a155c1fb0632375213cc22714a20c6406a8dd484c734b44a2425b90ee082c0d4424d8eea00741e682e7242638c211dc4a126d908de11b81511d3108de1aa8352843318a437a866f0aee20dc357826304b5070632b8790835f2a4c1988b3482c7435404c801d28c207ac0cf821302c506b63c681ac83472f842b38ba8832b065430381c0832b181c200417389422a3a095cac309aa002c47f812b1b122c5a086caad00f7159c549400f801e043416f810d001e1d6c03d800b0012175403b806f1b4a23bc0b9819503460c242b794ca83470654005807b001e043403b85d500de369447781730012153c03b875b0ade15b40d181af097224741e682e11012390441182190642068410f893a834312e42a781a0843306844be41af8eb62ff40ec817b207a05a40ce837f068e0b1477241a38a9e2dc44b884b903410656005807b001e043403b85d500de369447781730eb600245d48b9b174a2eb40d182e1079a24740ca41a39012202c7208835047506563ad8bfd16a605ec81e824d089e411c1c19001174105ce004854f0eb605cc5d6856f0ada2dbc25c81a311ee186c6d5897a82e71d6c2a781730ade15b40ca80ab09720f340d182e1101620d40d7890112f61fb44be41af8972153c0b241a382ca25c20cacbfd16ea28cc5b88b77150640f40ff827882e72ea45cd8ba5152628fc2dd866f269a07fc866416583b20af42d08609209d0436007807b0baa01bc086853902c323bc3ab870d0a9e01dc0be84dd10da12cc2638399047e05cc3f784b5050d04362ea807b001e01bc2a7807702fa1d6c0048da5021a0584477854f001615bc2b68195097224741e6816509a2453c0d0891712e224d42dd83251d2e3b220d0c1d90132191a0cacb7516ee2d6c5b88a831656322c26885bb064a42b49b2416191de002c5d48b9b174a2a4c59a93f1191616ec337861b064a30340ca83cd08a624745a9410d80ee002c47781610a9e15b408684b9157623dc21a904f0f4104365198b7516ee2dc4541810d165505860b08a9280df002c0d185330462519c0d7806e832b17647648809099e390477783730e6d05965e08b39178a2eec155936482c32ea45cd8ba5147e2cd4086c3871bdd004e863934c801f003c03d800b0baa01dc4438013028a02a43da9457014614fc070805b0a263aac3b18ec116c221ec834865f03760ab42d387410746093c362821f0d41004e004807b001e04343aa870d10fe004c979410d801e21fc03d8009021a0c440d1865f25e6115c25d809908de43543628d35087a3d3a086c00f10fe01ec0058009021a21fc00585d525e6115c2b3865d0976189c19b8aad176229145f08b3f03fe1bdc19287c317b2058473f843d17a60f34306846f0b763aac04082fd058104360048b7f152628fc0ff8ba917164bcc22b865d0976189c19b8b35064a263c42e87c50f960cc49e48105051617f411b8767026503f62c284d281ef04343408980801f4df400783cd043201ec07e80a90146038402d851302ca02a4070800b28ae21c429f80a30e263aac81c82130b4e03da0b2c00b0152038429f81450baa2d8426f40fd80f608640078195079a0024175816501fa159c5e985bb0c36115c04c94611c62438421684a117b219ac6cb40fd879a00245bf8b9b0b76186c5c58457013238c415d90e1094220cc07e8ba082cb002c03d8219032a0bac004816503422ab45e98bb1148a16ec30d84d10df607fc8c388091026202c720853d0f7e20d459f8e3304760a2c9708be08343002403d8219032a0bac2b3816580162a4c51f8b9b03fe05948c34195a6fa1c44121944d001e0f3410c807b001201dc0d191930a664e2c57488db1cb645344c0846d08ae06540d0872b033a156c3ea400fa6fa003a11dc66f04750aae77680ee801f086403d800b00120bcc007834f0012115c2b38aad17a616ec30d80ef101220444058e410ffa0aac5d884d10df63b2429e832d167e13c46c5853117c10d3e5cd80ef02cb2024409880b0f7e20d42dd8b8b00162a4c22b8165147e0aec0308b7e8577208c7778e4100162a4c37d93531752362c59a83250a7a133c235812b1a8643541458377262a05b482b8ba082cb186c0ff830300ae0aec9a68ba1051619a432b94d2801f01dc00582430346464c29982fd15d2236c18e81f710060d3c22b856707362ab45228b3f02ca1da40078bd882cb159c59f832517622f841d181650dee36dc81d87c317b10d3e29981f700ee464c46d82fd08ae0d3c1cdd4c1066d0d3e51f834f0ed217f45d082bb26ea42321a7c3a322f50bce03d82eb801224b2155cbd3168e462c5bc8be0849f01dc81c8b4b009108ee12791b2843301ec004937d25e5073e5bb83cf1751019e0338a311471044e20182d080f701ec089854500ee403c93b84c502fa07744438d7521f505f60a08dde822701ec497807b0226048e03b81cf02460bac0be41cf8a8a41d427f84d909ae0f9c66982190949) (ReplayFast.packedGroup 6 0x2ff2050ca8316562dc45198b73064a0cba00fc56f0ae22e4c64f8b6c802b002400a801f196e01fc05084cb00f2162a050c015003e4df48fe82491c46007c00a937d23fa002465b807f27ae14b400686f10e36213c3b5822f006a128c0f3407f8a7e01f45d5810280fb0f8491486610dca1c4c0a2853f04d62eac2f7401f802a4df4004801f116501e637284bb24520f849f98c210e1e3f9436f86db17e6320c615401fa3fa007c2b38891278901ce33085c304ce10f42c140358a9222441f2866107d641ec91482111e1a0fdc2fa926115e9007e1318456802b002400f801500e601e49c987b501520514051853f01c21b9432d827520d2016c01a81370a26399468692710e7a306a039c0730dca01f403cc01f00e6064c03f4073802a007c004939280c301e449e401580e600543aa80a10e1a051c039801501421c3400f80090ad6159c487812b2719005600a8061002a01cc00f8009142e050405481450a3e028c29f945701c21fcc29782a71cb62d840ae8d2a802b007c00a8075003e00543ce807f8b16198415f836716ca280200ac073003e002450b807f002a01ea03fc0091af200341fa8d6706ce2a64181852d0e36213c3b5805719da07c453d80f700f7159c9c640799a5a2302039c07300f2196c921807b035609d40cb407b803e01cc03c807b0cb60afc03f879d0b160544500407f8dca1c4412185c127dd01e6039807900c3007c92a80610c8101e6039807b00f2064c046407980f6007c0398075001a15ac2b3856900f2322416592e9150e242c1558a7680f70d9c00f407987c20f9459640758dca1c449c592290486170407f810280e7007c03980a9028a01fc29f80e116c2137c03c407380121434376800d06ce2a64296857503ae21644238383070e1ffc54e8a6f0ad6074c48740158a9201dc388938b0a66464c46d8e5b063a03ac3d4801502d5007e9be8009003e2f2c03a80730cb602843aa8c75025a1a0a039c07526fa002400f8bcb155a29145ee80730a2222345e9930b17b219ac2df8b3f064a0a3403b80a30152038428f863b1cb6016c57083a70d3637c203ad37d0012007c5e580750cb6490c15f807b0e26081c13a814906a6343409b407ba6fa002400f8bcb00f601d69be801f17c229140048bcb17ba01cc288888d17a62f6437a80a3209207241c18ad50a8501ce00f937d17ba29140048bcb0606064c03a8bd908ae4bcc232922927e62cfc0398bd280eb064c15d401f80ea03540d180a10eaa31ec00f80c1025a055a0d1c0d500ea055c32d81ab04ea490c0cbc2bf1a1a052483481378146038409b415781aa028c05481450a7e03845b0805b0a6d051e32d812d057e31d40a340d580ea4df406a807b8326055a03ac07526fa01ec372807d8e2601dc05180a9028a14fca2b80e11a76396c755821b00fa20bc1ff90350faa169c38e920080f7002405480e1136101d606a81a30e1a01ec2f3807480f7068c06a937d0326065c985856725e62e9451f8b9b174201ec59a40f78a9201dc1ef865701ee2bd2029c7112716090c02985c101ff09fc1a8848d01fe3e2a0d1c0d504f203540c9937d05d6068c232845685d703540c9937d057732241f092f28557045c97542798e22179c29941a397de159c0d18ba5147e2dfc5cd8b351742221475f8830832715243ce879912121704104819284eb196c92186e50b8600d2124c367237508be1b593e8835706ac99842258cb6490c9e5870f0051081e9be80091796196c9189331009606ac2a882248357090c646944f091905960cc846e82af115c0a892f281ab15a42b3856b26fa002406a41518cb6490c9e5870f1711053621c82aa8283002403f938c81ab25a45c9936b16d901ee9f9830300e707dc1c540358bd217ac0258274801f06649cb4009806a175413c8009066610241174009806a0024007833502220484036c83b004e081a007c0090e2209e401a937d001e175403d86c900da1d7419a821718664b541a881ed029a054412481570b6d01b62ea806d007e1e943648e9f0e221ba418c8335042e30cc96a835103da07ac0a7814102a21f5406a83450cce1cb4039816512c6287a0b2c73f0c21035696a8151028205340f6871106a203540d583a281ab07ac73b89630aae23542d8406d88b2175438885c91d3e0c6419a8121042e450c96a847b02820d14039890280134df4004803504f201ec0368335024a044410e883b1d3e1ba417f8bfc80db01ec01a8e9f04f24df401f86e9001e00242ea86c902ca0484092825f03da03542ea806d20ba17541f984c50a9e1d7415d8faf0b5d0aee2a78d5a81ab1ee45fe8657060101b64fe80d5063201b2155c4e127fa50642ae4279a6fa002401a8e9f1d1e115a122ca450ace28fa0b2c335006901b634b806c80f70ccc01a406d97de383201ac035048a01ea01ac07b26fa003c0048165133e2b3413c93f51592086455f82ab0342079c99d854f11b2047c97d8c5d00da104464780348557267c9fa92c50baa234c11382ab143509e69be800902ca245c03d82790a9e15c46ae8a8284f34df40048165122e2b34007899f1592086455f85ad0ade2a4a0b2c07b26fa003c00482bb04f20bac0b242e185c24f120b2c5d5044e0b7c9e282e127ea0c6452880d524a607646d683a91b9e153c25c8fc9209e37440e386a51bae059439f4279a6fa))))) (q (q (q (ReplayFast.packedGroup 6 0x1f2c3eb8cab02da293c04e8a2701324354583819c81572b8c0628569283e2c2a047c657087a4164a5884630db21b7c2d2808e8143408c243409d9642027457180d5162a353c05488290ad2201c0508b0a813b027458580ab01f7159c57840ab813a2c2c59080ab1f1e2c5457f8d4f1d7e273204ec09d15e2036407bc0b712550276590866d06da0ac42b6856f15c624ac74f8a67013a01f2070cf8903ea344a06ac569161615b4578854128d503162b68af0816f15bc2b58af1193e2c2a056c3e10b8630849148661182210dc82040aba4520f8439784d520a22c2c2b5892b022e04c2054c1ff03f6299c00589b4814707fc7cf40a1a2a6423457883cd22cd0276513857d164e027442e857f01423fc456b40a18f960c9414693c8813b15cc2bc90c90e6501fe25c8c5080fb2b5c03c807f10ba01f49e08b211142432203fc325260a1f2c4138cab279205b4145855f0ac2293c36c86dd0dbe10b459085890c7a2c5451391c30eea0834066407d80fa2b5c9e193c10e7243242b986ce80fb423c864903e80f319a4336866f16420b0c58e406f817601ba03acfb7081501be057831e80db268c4df405b8b461e2c2af4053817e3c9a00fd42906f90036248869e801300344018008801b002405b800c8013007c38880530b820034374800926620b5c9184053801a002c00f8009253a1ba40298121024a016c262854f20ba02740ac92cc806b39e401f400980a6002400f8711001a1ba4475825f1f6e444438885c10dd2091c3bd81a88013003402981110242007c036800d00a6049474f801f0016002418c803500de01e496a406f842e003200fc00d1d3e003400f8075001601bc0834079829e09b2037c00d024a014a00fc00d003e4df403a807900dd01ee1e0825c80f3083c11187e517f901d6029800d00de007c107937d007e02b4005866107c22c0412f8ca501f60e440a6406f8666003202dc00900b60dac5b3405b8a1e279a029c3350019007e006801f0016002419a8125006a0dac0068335024a00242fc40359b3e23a200fc00d0e0e002c19a82370665003601a854f001a00243ad801f00a6016c331871121be44542e091fb07d20784501813d069a059a02dc01f006a1d6c006800900a601bc00f80350eb601d40f3800900a60f942b6805a80eb007c01a875b0012014c00683e100dd014e65b88b2806b003401a86630dca014c38885c123f630f488a4053801a00d4029801f23f601bc5b288c280df198c68785f080a7003401a91fb00a5018622d941a80b749449e24053803e4df402d8035001a198c02983e507ba0cf202dc36908ad01568fd80290442235a029c6df07e221aa01ac01f001232dc9be801f001222ca00fc00d00aa36f400680550622007c01a803d00a60854a5b945917e60a2420e841128a100d60068055006a08548ae817e80ab007c6d2800d00aa01bc0294055801a007c02a81450cc6085415f853f00ee1d8475580612885015600f8055015214fca2b80a301c2016c29d824f19220ffc654406f842a01d200fc00d003e08540378075a7e60132037c00d00de1d6c00f833b0326316c1848bfc80df003400f821526fa064c62d804d25e5018618981670372043c0ef401f8012014c3ad806100de007c03a856d14f501d6004875b00de15b45b640618012014c3ad8061125e0312030c053001a1cbc091405380a6007c030406fa71a2e4a030c0090c01014e53f8034803f0034004937d003e24741ef81a10bf2014c487401fa6fa002401a936b003e01ec02ac00926fa00d400f936b031500d60048060802b1b8c00a401fa7262f2a00ac7531c950036004801f001a005403f8cb6802b00546d2800d802a00349fa8055003e00d40068009003e015403c8cb6801b007c02a8009196e0034659806f11223412037c01f00aa003401ac3c700121d9465b400d802a153c00f80550492002465b800d0e2e12e458080352452413c3168417072615cc3ab91b11281015600a80550a9e01dc477919302fa221c18a8a1e80ab01bc00a854f00ee05f400f800d00fa1b9403a80550206058410d82090142076415a8169057e12345f988c30e52195451a84270b66173c57084a1078615cc11f89631f160a1c17e80ab096e1acc4198e4101aa14ac2b6848481ab4a8c4f98fda815737041d48e148143007c00a807d00de015421f407d80de005400f800914f601f4318856d271901f600f8009069101be03b80150a9e007c0048869097235e46b980a107be01f49c6806f121e14ac2688d67125e07646d5850d02d215cc3379400814301dc11880aa80fb0f7c029c56f2719007e00a84a700fa007c00a875b00a604041704053802a014c25c854f2452315c1f0842080fb007c029801501aa1d6c03e80a081ab014c00a801f0eb62c04050c2c12541014e00a801f00121d6c459401f803e369400a401f803e014c32d8c0900a623bc00a4053803e1b94029801502c203dc00a801f0eb621a44e18015003e1d6c07b80d50eb621a403b854f02fa0764189816b057e04143948655146a173c5f784a1098e08fc8718287050a05b40bd82fd03ee028435888350f8a15b40d740ff83920c4a07bc01f00aa005200fc0151b4a002400a801f01ee03fc5c9807700de00242a7856d16da12e421740ff919e005207bc0150c62007e00a8009119e007c4b440d59602) (ReplayFast.packedGroup 6 0x2bf2028c01500a200241af85e0808f05e42719056803b17b4232401582a21b8c09e80610126015400a8047003a05ec83680d31aae1c1c05c837f0466458441e82d50fa900760a88053008e04f4049809900aa018400e81f704664584037802900964384a30842d013e002430b892106c63be431487ba813f005496f869480df018409e809300aa005400e81f700a607ac0f681e921aa1d9c17e806f1d9e05548f386950c7e185c49083631df218a48a3401d8dc6199400e4053808e018404f401d81f202e43ba801d1aae014c173806f115a484c0c780eb0ab6154c0e287030e0a2aea04fc09f06b23452079c35914d5027e2b3835f00db0d644c84047827a024c02a8061008e01b404f856706be273a04fc05506be279a036c047027a024c00a809f1ac6015403080f5158201b408c8567137627c419386f901e627ac2de866d0a8603ec42e828b10162dec3ba84e70951046609e8093002a027c6b1806101ea01b456080470132505c332805513b226e437c80f3064e05544e9866d04d203ec30d828b0c061dd486a8703043a218c10040f586be011a079c099282e199407c8141043a082c3348118808f04f4049809f00aa018449083630c2e04f4049809f00c20c1431480f3008e3be2079c09901f210f487081f7076a0f3411d409f8132505c37187070666082c0af812708725182023c13d0126005403085bd013e202c41a86af0d2a19b402380c595e6159c586409f8bb617640fb824c8127024c0048ad8812701841af8356808f1c1c3718333066a011c12d406180c20024005815680c339e404980f3027a1b8c02a8665013201846f183b5086a027c6a1801d040a334c09485d302f2165c0cf87052779027e04f813c80c304f4030809f82ea07446ab4061895a26046a190d5003a0a4c04f806107a605e4669409f803a084c0b780550dc651840b184392532334c0bc93bd0e0a27ea049ce7906761c0c0798009027a1b8c049815d1dfa058436f85cd0b96309c04f80bf018a02ec07a40c5a60a157466981c5018905863088615093646520aec13d02f6057413d801f10890576145813d0ae6034c4f4860113be2b645b18b6881a705ec00f8d56812704f483c813d01e6034c98287030dc6057404982131b0d024e0ae813d001203cc069833b0e06002c371877513d218044ef8ad9165a2da42de86f90646024c37084cf107e21749a74093a60a1c0c0498c9881a7034c0aec20523ed034e38186e301a6172c0ae81790052334c049c09325ee0aba0aec6df0792355c2b190d5037610d46a140d38dc206a42ab821301a61eac15b40f5880e165a079c009027a1b8c32c889f05b61d4c07987030b9235340ae816101ea193a0b0c659052e0a6c0d4821301260b4c37088a50aae06720aec0f30b92002c09e816b02c20c3c277815681e7002c09e815d01e605840b5c213040a141a0b0c65905a63bcc049832a81e7002c09e82fd061e058426786df02d610f407984ef09220ed20b5c60113be2b645968b69138a1be4191866f0b76186c36941618aba4fe42208d4282bb196409e8157087a0ef436f84830329055e56c8359165905560aa82ed03c5055600e8ac521a905463718759215e3e6c033414f812a0fbc238414d86b217820a3c0090bc1051651585671459050637c838d0e6a21743e594a7171e3bd209ec0090b6a04f41ac8a00827b00242da800b06be178a02ac70f013201540879414822b05dc6e5880f022904de14c82a5057904c600484950262002c4ff4135852a0b3a099c1830265032637c80c882630024130412d80120552095c69705ee38e447a412380124ab2090c54d1a4d045e0049390822300242c091f515410416082904c820f2aac30d8aa4820b1d64953865b08323ffa081caab06062852080c1a5026903f6410863281ef03dc5f140eb863603ac23740f781ee07e45288a1a81f70dc43e787d1104a219431d93730d9a1cd44fc40f793ee07e452540d98cde1be4720881523660cfc1e540d5838e2262064c4af071a33ea062c445092e0d7205bc009131902b6004926a8157264c1ac89a881530024051c03f24d501f60048228808707ac32e84bb014601f41f1804308e5028e25d8c210b862daa04ec009007101fe004849480fb07ac116800b228501e65818af080e703dc03c8073164a17b403e87970f0d01f603c85ed15ae061c21e8073164a321c58e8b27184a1bd458a85bb0eda01f45138e9f0152299c192807f15e2135481087c71aa901fe5818079887a01cc5928c87163a195c450875d0a12325c2c38aff09d63f8451383cd01b2023c5338af115ae13446128b15014616ec29e880880e702dc495807300f21d5c2be807e80f302dc4958073011e01e2039c0731616159c1ef8af080e701cc05b892b162a10f432b9461144e02a483085ed15ae3a7c5338325013a342c5a080c9163a13ac57f8af10c36134445a409da0c22c2c22e80fa80e710f4056809d12560f842b2843d28c201ca04ec18708ed01f649580990cba01f404e8001087a0fb204ec4bb087501f6495809900160c44533885321aa2b5c3cb828b164e1db47c2807d01fa1f445858aff10ca263a03ed3f5125501e6351876d164e2b5c74f8a67015601e42b9807d16161d7c2ba8aff09b640ec04e8a270ace2784578407980f23a7c5338325277e1ce4145885d10ca)) (q (ReplayFast.packedGroup 6 0x3f8451b80ad0cba496c2f886df0116158c0848e4c8117216c1be400f8cba003c011808b1fc2397c2ac837e811712ec04540918e3e02b2045c00f0cba001c83c8dcc8047197421e8a4f0ece193409981810cfa1dfc0cc808a801f003c21e865d0122008a04bcca3015902462ac872d0dd2397a011c65d000e003c21e917f053e07cc0118e81086a477404b80911032378425f94210afe145c7a78cdd03ca302c65180dd0b6e4e5c207861528721c0c1d2814b007203dc12b80b51369025e32e859103321b043a4837c8123001c007843d0cba47742aa917f03e63a0421a84bb1e2a4cbc987400f8cba1cb432e92d30db215740d8800f0962130c4568cdd0cba1b0a00bc6e30dd202b2007c6d91b52001c32e8dc901ba3b2a003c65d018a001c231800f0e5a000400b82d3059a024414a8cdd03321b1a00bc0070cba003c3968463018a005c14a82c702c9005e000865d059e0dec048888903dd003e0078727000e03840488463018a005c44a837b11124cfa00bc0070cba12c405f87550e4e038404b846300120e946f188be801f001c39380e1012e003c0c184630cba0a6414a80290332378a007c563297605ba003c0c50cba156421a8007002e003c396401780024bb41be837f1132024426180ca801f10d4062800f25da2252007c007087203142ac91af0cba003c73b8cd300520874056400f85a6228c04b82990051001e21e80c50aaa10e421a85590cba008c00b85dd25da0dfc44c8895052a024426182d3001e3b2c39387550eba3794069848921da1c4c0a480ed0bca06fc00392d481a71d7497680170046177439387551bca4e0487687130bca069c0df40c5818a45e42b0855d0db2138409c80e1012e22fca4480d30616002458940d38ac2157427086d901c2025c32e928505c61cb48d780d301590386231865d08de0fb409a8198818b4a1410f865d1cbe10d421c8c9d018a060444a80d3043a13f2069c8bf00520de410588a28197197416782d3272e0a6461a40c5843e397c21c928506fe0a644ae80288173002453380091d3e24ac747856f15e102c67478014814714d496d404d9a12013204fc717012b00245264047808e10f432b846f076a070404a84ab03860a8423d4093a81a3c24456401b804e006c116408d819e3ff4017884c810f0904492407993320d644d7406f8e42028a033c89300c315f420f82f922ad017e05882ed29f5014e0658781010d008662c872c802b038402f80610cba0054194835f20b6014a00ac061027a0054158802108ca017c1af835900a629ac0f891230fa2219473c8873011a1c0c922867113b9018609e801505620084232805f00c20d7c1ac805314d619dc0f88327070a0a340498e79011901860058329027a0054158802108ca017c1af806700de014c5608327070a0a340498e7901cd014e02f8339004200e4086800b0559008609e80e10cae008400a82b1003a1e1c029805f06c20d6473c810c80a73f843a985fe8043038400a82b1027a0074070865700be0054158813d00c210f4023805301021a4c0a7802111ad014e09e80e1008e018400a82b100a601e411280f480c3017c0708015087a0184643809f010203ac55a87cd100e0d648b1808d0016039a04fc05f00f2002c079406180be0184005809f01e6017c05c8359011902e602f80e1028219a433782c306b2277204fc05f01c22cf45ef8081956a3c0428d406180be01e4030835f158101e602f835f00cd018602f806106be039a030c05f01c20504334866f05860d7c301405f81c20054158813d0012007403080fb12420c0c02f809f00160d8c18c80790c2e18a40fd861901023be407c8657087a1e5459180c5073e0e1c6e74079827a002402f809f01f6038400a82b10cc2249c2ff875300f214642304079801204f407080150562007403080c5070e0e7c07d805f013e002c18c892106063be4146866d1bd6394c6ff405f801203ec490813d01c20054158801d00c20c941b3807900be185c73c80d3018a3be41c380b880bf00241b2836306ce01e409e80e1002a0ac400e8061064a03ec490830303fe020407c87031cf21c7c062839f0e520e1c02f80b91df1017e21e85c91a9a2c8c674847b1b9e394402f4081802a002407d8921060604f407082b1003a01848c3861b0b760e2c40587a31df220d40408657087a348c35940fb8012038407d8363235e0dac03c40fb8012002c04f80e10cba0d9c82d807881f300245758567160903d600e80d281d72f542b38b9c81a7034c8ae40e1827a038474f8b2c81c300241ac8ad881a710f407040b9851a024a04fca5d0ace2962049c66d06e218ec3e886cd10ca150a037c9eb0ace274a033c9bb0ace26e2030cacf0ace2b42029cb3b165d00860e181eb0ecd00560048021002a2b749794021802a00842b38009255a01840108567002a00240298af080c300842b3801500ab0024956800b0915008600a80210cca04f4004805500721ebc2e88e010bfe08d40938027004a0f6a02ac07906b20434029c00b06be0ab2010c0150042091401f836715f9008600a8245027a019c00e81450042014c2b98147067200e481d86df04dd014e00a82450dda04f4033801d028a0e1c39b885d0f9600242f08ab50071014619283870dea19c42df909b0c7621743e5883f1956133c1b740158012014400a800b029a) (q (ReplayFast.packedGroup 6 0x4c340a1849d1db5024636c881c809f0d441bd874d008a2fbc66a400d8dc61a5c5f78d0280031b9c00085390029000602780910dc61ba4004800d0262000417e86d70daa1cac36c80cd00ce02543378d030a46234417682dd093604ac089912f1e86483a066c06300121b8c3748cb5019a282c06c866f1dad024637186e9001a04c4000861b0129003637186e900fe0034027c6e50dc61ba4030400d8dae1b9c0778001013a1caca0888f50c6a140430e80911a06003434f849b092e33dc23a8ce719de0edc07887df0fd60fec2268c3f058a013a078c8b919cd024600086e701de1b8c374809f0cde019a027c6d70e5618da000c6d50e4e1ba400080f101220c3465187f7009e44ba078c00101e2038c36a86d9002e0c3465180f50fee3d0a000c0011e1201dc078404f9056126c02740f58a2a20aca6e40f386a200e205bc0b701ed03c607986e30dd202b4186853f01e238d2079c0f329e60c5429f80f129b903ce9cc800123f214fc17480f300120942079c0f129aa328a078d4d7286d03be018801481db0c441d540eb80e62c82072c313025d02e63aa86c30e9a220c3a5406f806a1d54048406386be0d94031836b0171018e0318e8f01cd018e1b282550012039453392df0aa601bc530884114d2299410c8a5f00c6039e467801481cb095405b40e18f3e43ca06ec5f30c65034e17888b71219033605b89b4819739e405440c7891e0d2a019c6e902f641e43398115053205bc0198da91272074a062c015001229fc1144061822e018455b40b59c82208c39a937317f500cea5d8028805b00b4019899c805b00b44f685671b050286004884a811f001c5db406f801201ba046c2650119022e00483d681070024078406780123102032c0091341018600491ce803b1bbc00e405b8ca6019202cc009260d015e04f8ac880774b6c55440338012482a016c8cf140e002471b40138086004c96f8aa68027002402b8013006600ec5568621005a189455583ab0622265201dc06100ad00ce52e805700660164556808300b601645568aaf002600ec0338aab104a218488f4083810615cc02b803300b22ab400989950c46187c5558aa50eb2336438f86dd2505020e02b803314ba00fc55788ab10ba209c02c8aad00b6019e02c8aad0026227c8fd945903e200ec55593150516230c62d837f02ee241a01dc215007501660098621005a189430e8aab053a019c4ca4033955e297402b801300660164922885d0f9638ec1af828b132a018455686210c3a2aac033cc711549018652e835f132a17cc009805b23f608540e5405b9566041a02ccaaf002619a43378aab007e20143d740578086005402b8aaf15662aac337800914ba447c42e885f10c2202c406876b00c6151c55285bb01de1ab489083cd02e5015e73c804280270164556855300261c84557401380b22ab42a9805b1556040c0308aa700ae285437a866f00ce297488f83890026219401f81070fae01dc32a82bf01fe0eba033c05926fa2ab2030c05900c22ab202bc059155a015c030c9610029004e1c4801280af016c0308aa7020e2aac0f88aa500b22ab450a8057106a00546a990eb14f1018602c8aad00c6005202dc05915662ab202cc717008700243d7403f807e00244d58359132900fe004835f06ca2972019c00915a200fc5368043006500fe0058009007d010e0058a6d06b22b4201fcad106be26ea01dc75906220412019c35b137500c630980310a9e0d0a018c57d0eae00c401981db032251dc2b086dd00c20b9403340338afa00c4a4f8757006600ec12c84c10dba016a01dc0310afa05643ab8c7300761b74385855d28ee51ec01f85af17ca1edc1ca875101ca22c201fc15b006100ee018815b090d00ce6c282730afa1d5c93f803303b214946bd4031801215f40908031007600fc01d8043006100fe0dc803f0fc615f420f86dd0aba51dc72f839d017e397c62381d90991010e3428d7a807700c42be875722ae1d4436e86850d0e51dc0ee8c62806300c42be87570076495c8ab87511f521b74334855d28ee10b4a3d81bd036a077407285fb008616ac0848059271227f202cc4a1007204c4080803902162c948438d9680871d5c2be8f38807700ec17c8745051d00ee421841f0dba51dc0de857d255e00fc01d804180ee02b201dc03b0b56059a01dc7571e7100c62be80310a9e0282018c57d0eae00c420f87510dba06e4a3b8eeb113a077401d80c10a9e4a9201dc1d9017e0e543c580250fd21112018c059092e00c434d81dd03aa0392018c49700c21b74a3b869105f201648ad87e9088a00941bd81d90f1500ae01580311a71008e0a9808329c1007637a86fb1789003e00481cc800f003c011804320e20494007804320e21d6400380410076475c9cb86bf051202b2003c00f0eba010c26a80c7000e007432e808b07ed010e1ef80428117003c3ae87550e4e001c72f84350ab24dbc26d858d087a1564852871306e9010e00780238eba0052007c007001e19740218fe100462b1c1134043803a05ec0478e748047003c003808b0086008a045c08b016a003c003865d0ab20dfc0f5917e816b001c2cd408b800e19747f08e5f0b35003e003865d001e1b94321808b24b64a9c9e586df0db6171c8bf80cd03064a142b18381086a04240e384688117003c045818311ad022e32e800f0012) (ReplayFast.packedGroup 6 0x17e0068b7680b300345f04055801a2b32028c00d137901360068a1a808f003448b4043801a281201cc00d13ad009615e8f7300c100160068acd000a015a008c67901710036004803900221c5c03080250b3200342b8804306c20282012c0090e2e00440308039009a088c1078047004a2eba023c20f044600d42e186550546230c03d88748087002401c80110e2e018402686550086088c63440438e2e00240088061007219540568599057e0034087894f0ad2010a008c00904523a7c00480110452031438b80ad00ee236402a81a1008d013e04c86650472013a008c07d018a1c5c16f80550022011e2b6800c80231c5c004854f007201442ea8011097202b4023806880a301f406280510e2e02b42a7808880a3002474f8228808b0ca402c80450c62048a022c085008a0764028817b1aad01461948074808b0ca4a0f812300620024194808506b22b5c2b6800f01d601cc194806700120e7c022805903b215b400780511892355c0aa807f012a05d42a7866d07fa350c2598405086a017c24f40818ada020400740898012423c0344085865207642a7941f010a00242a7806900b1021609185790b6212e403ac56d001d01a60ec86f300ee046c5a181691b5618bc0de84b9227500ce01a817b20f240f46b183f9052a00cc2bd889326a2380a030c12d00160182000c00100e9014e00082da809f0004177404b8002440a020c001027100be0008c4a805700040fe402380023dda010c0012915006e00090a4802f0004396401180160314114879b0239003638b800f0016022a002c66d03e1000e725800180021b8c374804080031b9c0018001098a0052000c003000209f2001c01700020a1c00086e50dc61cac3748003000a27f4855800d19420b3405b400d80021b9439586e903d20042002c001051200240f480030dae1b5439386e30e5638e4a3782531806310c325803901ea0362001c04b183a000400694fd00060ac400b8085009633dc00d8d030c16339c21282550be601a43b787710fba1df4a43881f19de0ec40028189009e30fa00dc25505b21aa418387c10ee601a2001c017047a0954042804b001a1b9439386e30dce1cac37480910006182c67b8d0305b211f4354801b19424e948c2824b0056337c61f84730042341c22a8053013e008a00dc02f0dc61ba4354805705b21b943738d07003607fc3bc8b910ff2159c06b40038002003404894fd002e08f412a8085009617cc37286e919ee339c416842508f219a41e693a500063284017801b0ede1dc43ee87a7290e33bc0c48089197a0acc0469073040502460258c1c810b012c0008cc680970334000804b001a330c3528cc90c160212044c6451d01021600684290dce03ba027c0010dca1b9c374823d05124e940b882b1088e0222025c5f3001a000437286e70dd2013ca7e80850d4e1aac67c860b19c61094025823d05124e9415881b30ede1dc43ee877d290e33ac1dd818902e210c461c404b8122012c052409184e20004a7e86e50dc61cac3748c9b005e3f8c675818918720b4c15c818501ed021602785f304e21ba40d9809f01fa1dda027c00d182e1aac066400d801a000437186e91d5602b200dc265111500461158226801b00340788063009e00346098001197e033c03487771042005c004841329c60a1c66d81e921021c6467086a701ba03d2006c0170012000436a87270dc6012c206800d182a004401380250832006c1438ce719ca300c1298c430e320114666401b881a00046608419050e20b4120849101ca290c1d68c80801b012c206801700021b94373800d00361064143882d1832090424880851ebe0394521886e810b1b8c37486e7024612e409f80430a52044200dc0170012000420c8287183a30640f4946f0e3203d460f400d8096024400b800900021b9436b86d50e4e1b8c39586e90022009c143801b006e094c05f8d9d012a018403f809d0c36003200dc01700021b94053828708321ba4008801b05620ec4012804b01221034031872b0be60904416849101ca061c04280d301be0b1c26688af1f21039637386e90a0a03945aa816681a700046178c37187e033c23f818c814f005c1e9801180961ba400480010dca1b8c373872b07e610642238467097a12e4256828703d24e9415882cf19a6029c0088e3901a622ec09d8c3b027e30c4611871906820e3a048c6e50dce0eec22d83f2809f005c1e686e50dc61ba4027809100c212e402180c50dc61ba437381230dca018404a8001050e07a407c8d030c3604c485f882d0222104c2948cfe81f31b8c37486e702460254004800101ea42fc4168111082614a466286a719f903d636b86d50e4e1b8c3958e3904a6192c5f740f3813a2fba027c04f079a03c6373842701df153c00a40918dca1b8c37386e900c2048c1e7800e809f000414381e900124202000c001002d004660e80a7187d0006373800100ee013c008801480bf123c24c90fa802302f405980bf0966153c50f88f70021013e36b86d50e5602444ac854f177e013c02f8ae91f762d3c79680f280bf02442a780770e4e017a027c0910a9e2efc4ac80770e4e013c02fcd4303aa4f8ca78404f8dae1b5439386e30e562ba418e8fbb05a22d3c79688ad00be013a06cc04519a9033637186e901290246373801480030004048801700021b5c36c922b265e)))) (q (q (ReplayFast.packedGroup 5 0xbe08d8e6c804f014c019875e803300642b480588033017c003c02f000e1d7a002c0050031008674d803a800700040018069004d000e000802100fd000600180570562003c27c80010029000e351803d000601043af403d807a003a020c00f283e01cc2b681a100fd00f603f85690ada004ca0f8072807315b403940279a5a0052010c5690062004a00cc04300f6015406480188003013400084f9007900660048074801f009c00780410071003e2b8800f0032354401040418016020a01cc04706b20282013cd2d0043002401392730041009e010856f24d9008603180210016011c2b78072804301f42b780388033013c00a401180c60142000c00100120042000c041000200c42a4801480030004018875500421c2c00c80270d821c0402d84650cba0222013c0870d0a2aea00cc02100321b14071804500ee0c5a00cc03100020054010805b006a1d0c75a400180de008402d801916d60344043875504a64b0c01a82a906f62b0c65180c10d8a1d2472f855d1ada05bc000806b1b5d006606580190cb6490a00cc0cb25860344010808700321b140138071006d009e03392ed173d006606592c30042021c3aa831500ce164c000808500ee009c00c842507e615242144085803200c4010805b08ca026c01a8027011e197423740678eaa1d2c3a78397173d00860048021010e38e4042837b072a38d2010c0411f6600840498067075602ec0429003050602a2049c021072e1aec9768f6480cf00841cb80af0176019c35d8f65018e0e0403b809280cf1d547748066810b0e5c1bd406780420eac1cb837b0176400c14080a8804338d401080458d0e0e54746830d0151008601880150d0e0e5417d829f14e1004673c80a9008a010c329806700421b6c00840219136030c32986790c92110444d8755054200847b3859119461b2a010c89b0542194c33c86490fce1d1c2aa802080cf011402180ed015101160188045002a019c2b48d2d010901161ac8035012a0104043808d0b7e00c403a804d008a0c9c3f08669233d025601a8a54810f025433f80971bba038436289db05ea4c740434097969200d487980e10b1e025a04acb49015101a63328022806701a401984f9000e0222034c00709f2022427c8069007a0052034c8ff0029013e6968088807b01a404c80ad023e013c01e8205033e05e422840698012003c02283590ad2019a022c0130ad201fa021c00900d2018c1ac8043001607c2006c00d0089024600680b4811b0034098408b801a073a044c00d128902160068ae280ff0034541407d801a23c203dc00d14e501d60068a6680e700345494069801a2c82033c00d1615) (q (ReplayFast.packedGroup 4 0x3a7c1b6801b00e601d400a80310002015402680810009006e00793f50029006601c807e802f028c748800e8023265c1ac89ac8017002c00840038e52000c32b8024800f05ec00b801f0046001c06d8a190032138c1be837f00520bc420a40199432036c2af85a90039001e00180070dbe1b6c00d4007803e008c001802722f2158c1be837f1cea035474180031d020a2c1c184d50dba15e422f80070bd6058400c4027803e008c00b8003004e157c9d785a9033a0dfc8ba8e8311320df2013c01f0046000c270837f1cea39c4222829f026e3a0c4498061033a0a442f7402388be001c00180bd0af645b42af91790dbe136c22084350926125c1be837f06ea39d47388383051600ac2f58018803f000c2328023003e11048bc8563093a13b2011c7f106fd007e00184651432036c521801d908a066c014400780460054754903d0e8245b2001c01d000605ec74940038006001c81e858f000e0e54521401d802a001c01a801c8007001c01a8003001a45b400a400782f6001c0ec819d000e0dfc1638333003b003400140198086018404680f3003a02448e38809011606b2003c007006605ec3af801706fa009c0bd8019070641e414c82c9033a067c00f81b9007645e42b18f6b09c2138c017403b808610b4800808d0e22012c9588445260a) (ReplayFast.packedGroup 3 0x5c00c400d80c6002405540078002007c0058007001a152c3158063001600841ac800f11b90086031800911be15c469689a4800f000446780150a9601dc003401f80021394073401d80022acc39180010aa64b7c9bd807721f61b6c2158abb28f60ee405f80b3017a00dc010831d296e0ed47af8049036d006e3918000801b018c004800c803301dc6578abb016602f4010400780021c8c7318e99085223dc36e80068027002c032400f8ad6002c0028012801b01b44d3400b800a02c2003d47b0ab9001646780008007398c000c00f14fe003c0048001001a0052000c0010006002c03d4003800e000c74f80188003))) (q (ReplayFast.packedGroup 2 0x3c012801d1a5a13dc02e841b23d100760028014801f005c36e80230002007c0018025004201dc00780e9003a12b49c0855d28f6116c213401d84ee01748518c5f0ab9003e007801c80034b6c000402590820002011ce9b000100863908000803f1c9400040198aa6000200bce990001003e00089610a96) (q (ReplayFast.packedGroup 1 0x4007800500160024031800d002600fc01685751cfa00443b280148027018c03c401180c60042007c0050042004a002c0170dba008c002801b000e) (ReplayFast.packedGroup 0 0x19003e009400180070942)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34017 : (runProg 6 (evenMask 217) (s34017,get4 s34017 0) p34017).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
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
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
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
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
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
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h46 h54 h64 h69 h76 h89 h94 h96 h100 h109 h116
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s34017 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3719,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z885,Z5186,Z885,Z885⟩,⟨(R u100 Z1794 100),Z5958,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2651,Z7714,Z2651,Z2651⟩⟩,⟨⟨Z247,Z4254,Z247,Z247⟩,⟨(R (R Z1018 u92 92) u116 116),Z5370,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R u7 Z1992 7),Z6322,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2857⟩,⟨⟨(R u65 Z431 65),Z4935,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1195,Z5480,Z1195,Z1195⟩,⟨Z2189,(R Z6702 u116 116),Z2189,Z2189⟩,(R u121 Z3045 121)⟩,⟨⟨(R u109 Z641 109),Z5058,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R (R Z1499 u89 89) u125 125),Z5760,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨Z2432,Z7258,Z2432,Z2432⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3799,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z909,Z5215,Z909,Z909⟩,⟨(R (R u100 Z1865 100) u116 116),Z6030,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨Z2671,(R Z7830 u116 116),Z2671,Z2671⟩⟩,⟨⟨(R Z298 u69 69),Z4351,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1062,Z5388,Z1062,Z1062⟩,⟨Z2030,(R Z6394 u116 116),Z2030,Z2030⟩,Z2877⟩,⟨⟨(R u76 Z480 76),Z4957,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R Z1234 u96 96),Z5504,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2239,Z6910,Z2239,Z2239⟩,(R Z3120 u92 92)⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5087,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R Z1602 u96 96),Z5784,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2472,Z7337,Z2472,Z2472⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3837,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z950,Z5276,Z950,Z950⟩,⟨(R u109 Z1911 109),Z6098,(R u109 Z1911 109),(R u109 Z1911 109)⟩,Z2748⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4615,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5411,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2071,Z6506,Z2071,Z2071⟩,(R Z2925 u116 116)⟩,⟨⟨(R u76 Z525 76),Z5008,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u28 Z1347 28),Z5576,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u100 Z2279 100),Z7033,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3247⟩,⟨⟨(R u71 Z746 71),Z5138,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1698 65),Z5814,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2535 121),(R Z7484 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3547⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3884,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z980,Z5322,Z980,Z980⟩,⟨Z1956,Z6186,Z1956,Z1956⟩,(R u126 Z2815 126)⟩,⟨⟨(R u71 Z365 71),Z4910,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1146 7),Z5460,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6626,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,(R (R u121 (R Z2964 u89 89) 121) u125 125)⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z5038,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R u32 (R u28 Z1401 28) 32),Z5733,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z7196,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,Z3318⟩,⟨⟨Z811,Z5162,Z811,Z811⟩,⟨(R u100 Z1750 100),Z5852,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2592,Z7614,Z2592,Z2592⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3775,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z894,Z5191,Z894,Z894⟩,⟨Z1805,Z5974,Z1805,Z1805⟩,⟨Z2657,(R Z7728 u116 116),Z2657,Z2657⟩⟩,⟨⟨Z270,Z4286,Z270,Z270⟩,⟨(R (R Z1022 u92 92) u116 116),Z5375,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R u7 Z1997 7),Z6338,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2862⟩,⟨⟨Z460,Z4942,Z460,Z460⟩,⟨Z1209,Z5491,Z1209,Z1209⟩,⟨Z2207,Z6793,Z2207,Z2207⟩,(R u121 Z3055 121)⟩,⟨⟨Z653,Z5070,Z653,Z653⟩,⟨(R u32 Z1560 32),Z5771,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u109 Z2438 109),Z7272,(R u109 Z2438 109),(R u109 Z2438 109)⟩,Z3386⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3805,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z913,Z5221,Z913,Z913⟩,⟨(R (R u100 Z1869 100) u116 116),Z6046,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨Z2679,Z7839,Z2679,Z2679⟩⟩,⟨⟨(R u7 Z315 7),Z4403,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1072 u69 69),Z5399,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R Z2053 u36 36),Z6422,(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z2888⟩,⟨⟨Z484,Z4963,Z484,Z484⟩,⟨Z1288,Z5533,Z1288,Z1288⟩,⟨Z2243,(R Z6944 u116 116),Z2243,Z2243⟩,(R u126 Z3201 126)⟩,⟨⟨(R u7 Z713 7),Z5093,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z5788,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2490,Z7387,Z2490,Z2490⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3859,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z961,Z5300,Z961,Z961⟩,⟨Z1925,Z6118,Z1925,Z1925⟩,(R Z2766 u125 125)⟩,⟨⟨(R u7 Z337 7),Z4670,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1112,Z5415,Z1112,Z1112⟩,⟨(R u100 Z2075 100),Z6530,(R u100 Z2075 100),(R u100 Z2075 100)⟩,(R Z2929 u116 116)⟩,⟨⟨Z535,Z5012,Z535,Z535⟩,⟨Z1385,Z5710,Z1385,Z1385⟩,⟨(R u100 (R u76 Z2283 76) 100),(R Z7156 u116 116),(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,Z3257⟩,⟨⟨Z758,Z5146,Z758,Z758⟩,⟨(R u65 Z1704 65),Z5840,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2544 121),(R Z7499 u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3589⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z4058,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R u28 Z985 28),Z5326,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1966,(R Z6226 u116 116),Z1966,Z1966⟩,Z2825⟩,⟨⟨(R u71 Z369 71),Z4915,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1161 71),Z5467,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u46 Z2147 46),Z6650,(R u46 Z2147 46),(R u46 Z2147 46)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z5045,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R u28 Z1409 28),Z5737,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z7206,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3328⟩,⟨⟨(R u65 Z840 65),Z5173,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1754 100),Z5860,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R Z2607 u116 116),Z7631,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3782,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z901,Z5198,Z901,Z901⟩,⟨(R u100 Z1848 100),Z5994,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2661 u116 116),(R Z7785 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z289,Z4298,Z289,Z289⟩,⟨Z1046,Z5379,Z1046,Z1046⟩,⟨(R u71 Z2013 71),Z6354,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2866⟩,⟨⟨(R u76 Z469 76),Z4947,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1221,Z5495,Z1221,Z1221⟩,⟨Z2219,(R Z6816 u116 116),Z2219,Z2219⟩,(R u121 Z3059 121)⟩,⟨⟨Z679,Z5078,Z679,Z679⟩,⟨Z1591,Z5776,Z1591,Z1591⟩,⟨(R u109 Z2443 109),Z7280,(R u109 Z2443 109),(R u109 Z2443 109)⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3824,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z917,Z5261,Z917,Z917⟩,⟨Z1894,Z6066,Z1894,Z1894⟩,⟨(R Z2689 u36 36),(R Z7852 u116 116),(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨(R u71 Z321 71),Z4562,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1076,Z5403,Z1076,Z1076⟩,⟨Z2059,(R Z6442 u116 116),Z2059,Z2059⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨Z493,Z4974,Z493,Z493⟩,⟨(R (R Z1313 u30 30) u58 58),Z5546,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2269,Z6978,Z2269,Z2269⟩,Z3231⟩,⟨⟨(R u7 Z722 7),Z5098,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1659,Z5800,Z1659,Z1659⟩,⟨(R Z2502 u110 110),(R Z7442 u116 116),(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3517⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3864,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z968,Z5307,Z968,Z968⟩,⟨Z1931,Z6146,Z1931,Z1931⟩,(R Z2771 u125 125)⟩,⟨⟨(R u7 Z341 7),Z4699,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1127 u94 94),Z5424,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2086 57),Z6586,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u76 Z576 76),Z5017,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R Z1389 u89 89) u92 92),Z5714,(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,⟨(R u76 Z2287 76),Z7177,(R u76 Z2287 76),(R u76 Z2287 76)⟩,(R Z3261 u125 125)⟩,⟨⟨(R u76 Z785 76),Z5152,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1735 u36 36),Z5844,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u121 Z2551 121),Z7517,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3596⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4094,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z989,Z5335,Z989,Z989⟩,⟨(R Z1975 u110 110),Z6262,(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z2836⟩,⟨⟨(R u1 Z389 1),Z4919,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1169 71),Z5471,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2160 u58 58),Z6670,(R Z2160 u58 58),(R Z2160 u58 58)⟩,(R u57 Z3021 57)⟩,⟨⟨(R Z621 u45 45),Z5049,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5745,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z7229,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3352⟩,⟨⟨(R u65 Z853 65),Z5177,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1758,Z5865,Z1758,Z1758⟩,⟨(R Z2612 u116 116),Z7642,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3787,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z905,Z5204,Z905,Z905⟩,⟨(R u100 Z1855 100),Z6014,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2665,Z7814,Z2665,Z2665⟩⟩,⟨⟨Z293,Z4330,Z293,Z293⟩,⟨Z1054,Z5384,Z1054,Z1054⟩,⟨(R u71 Z2021 71),Z6378,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2873⟩,⟨⟨Z476,Z4951,Z476,Z476⟩,⟨(R Z1230 u96 96),Z5499,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2232,(R Z6879 u116 116),Z2232,Z2232⟩,(R u28 Z3091 28)⟩,⟨⟨(R Z699 u94 94),Z5083,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1597,Z5780,Z1597,Z1597⟩,⟨Z2454,(R Z7288 u116 116),Z2454,Z2454⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3829,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z941,Z5270,Z941,Z941⟩,⟨(R u109 Z1902 109),Z6082,(R u109 Z1902 109),(R u109 Z1902 109)⟩,(R (R Z2740 u54 54) u61 61)⟩,⟨⟨(R u71 Z329 71),Z4586,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1088,Z5407,Z1088,Z1088⟩,⟨(R u100 Z2067 100),Z6474,(R u100 Z2067 100),(R u100 Z2067 100)⟩,Z2913⟩,⟨⟨(R Z518 u12 12),Z5002,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1341,Z5557,Z1341,Z1341⟩,⟨(R u100 Z2273 100),(R Z7014 u116 116),(R u100 Z2273 100),(R u100 Z2273 100)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u71 Z739 71),Z5105,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1689 65),Z5807,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2507,Z7460,Z2507,Z2507⟩,Z3527⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3880,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z974,Z5317,Z974,Z974⟩,⟨(R u46 Z1942 46),(R Z6162 u116 116),(R u46 Z1942 46),(R u46 Z1942 46)⟩,(R u126 Z2807 126)⟩,⟨⟨(R u71 Z361 71),Z4722,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1139 7),Z5454,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2119 121),Z6610,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u76 Z583 76),Z5022,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5720,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R u109 Z2336 109),Z7191,(R u109 Z2336 109),(R u109 Z2336 109)⟩,(R u126 Z3301 126)⟩,⟨⟨(R u76 Z797 76),Z5156,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1743,Z5848,Z1743,Z1743⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7562 u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4150,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z999,Z5366,Z999,Z999⟩,⟨(R u7 Z1984 7),Z6294,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2853⟩,⟨⟨(R u65 Z418 65),Z4926,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1175 71),Z5476,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2185 u110 110),Z6686,(R Z2185 u110 110),(R Z2185 u110 110)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u109 Z632 109),Z5053,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1487,Z5754,Z1487,Z1487⟩,⟨(R u109 Z2428 109),Z7242,(R u109 Z2428 109),(R u109 Z2428 109)⟩,Z3359⟩,⟨⟨Z875,Z5182,Z875,Z875⟩,⟨(R Z1788 u36 36),Z5869,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2623,Z7698,Z2623,Z2623⟩,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3722,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z887,Z5187,Z887,Z887⟩,⟨(R u100 Z1796 100),Z5962,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2652,(R Z7716 u116 116),Z2652,Z2652⟩⟩,⟨⟨Z267,Z4270,Z267,Z267⟩,⟨(R Z1019 u116 116),Z5371,(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨(R u7 Z1993 7),Z6326,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2858⟩,⟨⟨(R Z436 u89 89),Z4936,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u32 Z1197 32),Z5488,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2194,(R Z6710 u116 116),Z2194,Z2194⟩,(R u121 Z3046 121)⟩,⟨⟨(R u109 Z644 109),Z5063,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1553,Z5768,Z1553,Z1553⟩,⟨Z2433,Z7261,Z2433,Z2433⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3800,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z910,Z5218,Z910,Z910⟩,⟨(R u100 Z1866 100),Z6034,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2673,Z7831,Z2673,Z2673⟩⟩,⟨⟨(R u7 Z304 7),Z4354,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1064,Z5389,Z1064,Z1064⟩,⟨Z2044,Z6398,Z2044,Z2044⟩,Z2878⟩,⟨⟨(R u76 Z481 76),Z4959,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u57 Z1239 57),Z5505,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2240,Z6916,Z2240,Z2240⟩,(R (R Z3121 u92 92) u116 116)⟩,⟨⟨Z705,Z5088,Z705,Z705⟩,⟨(R Z1603 u96 96),Z5785,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2487,(R Z7341 u116 116),Z2487,Z2487⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3839,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z952,Z5278,Z952,Z952⟩,⟨(R u109 Z1914 109),Z6106,(R u109 Z1914 109),(R u109 Z1914 109)⟩,Z2757⟩,⟨⟨Z334,Z4618,Z334,Z334⟩,⟨Z1103,Z5412,Z1103,Z1103⟩,⟨Z2072,Z6514,Z2072,Z2072⟩,(R Z2926 u116 116)⟩,⟨⟨(R u76 Z526 76),Z5009,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u28 Z1349 28),Z5581,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2280,(R Z7116 u116 116),Z2280,Z2280⟩,Z3254⟩,⟨⟨(R u71 Z748 71),Z5141,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1700 65),Z5815,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2538 121),Z7485,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3563⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3885,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u28 Z981 28),Z5323,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1957,Z6198,Z1957,Z1957⟩,(R u126 Z2816 126)⟩,⟨⟨(R u71 Z366 71),Z4911,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1148 7),Z5462,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6634,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u76 Z594 76),Z5040,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u28 Z1403 28),Z5734,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),(R Z7200 u116 116),(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,Z3319⟩,⟨⟨(R u1 Z814 1),Z5163,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1751 100),Z5854,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2593,Z7615,Z2593,Z2593⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3776,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z895,Z5192,Z895,Z895⟩,⟨Z1817,Z5978,Z1817,Z1817⟩,⟨Z2658,Z7729,Z2658,Z2658⟩⟩,⟨⟨Z286,Z4290,Z286,Z286⟩,⟨Z1023,Z5376,Z1023,Z1023⟩,⟨(R u71 Z2007 71),(R Z6342 u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2863⟩,⟨⟨(R Z461 u12 12),Z4943,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1212,Z5492,Z1212,Z1212⟩,⟨Z2210,(R Z6804 u116 116),Z2210,Z2210⟩,(R u121 Z3056 121)⟩,⟨⟨Z654,Z5071,Z654,Z654⟩,⟨Z1564,Z5772,Z1564,Z1564⟩,⟨(R u109 Z2439 109),Z7274,(R u109 Z2439 109),(R u109 Z2439 109)⟩,Z3390⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3806,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z914,Z5225,Z914,Z914⟩,⟨(R (R u100 Z1870 100) u116 116),Z6050,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨Z2681,(R Z7844 u116 116),Z2681,Z2681⟩⟩,⟨⟨(R u7 Z317 7),Z4535,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1073 u69 69),Z5400,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R Z2055 u36 36),Z6426,(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z2897⟩,⟨⟨Z485,Z4964,Z485,Z485⟩,⟨(R u28 Z1290 28),Z5540,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2245,Z6955,Z2245,Z2245⟩,(R u126 Z3204 126)⟩,⟨⟨(R u7 Z716 7),Z5095,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u32 Z1614 32),Z5796,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2498,Z7392,Z2498,Z2498⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3860,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z964,Z5301,Z964,Z964⟩,⟨(R u46 Z1926 46),Z6122,(R u46 Z1926 46),(R u46 Z1926 46)⟩,(R Z2767 u125 125)⟩,⟨⟨(R u7 Z338 7),Z4675,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1114,Z5416,Z1114,Z1114⟩,⟨Z2076,Z6570,Z2076,Z2076⟩,(R Z2930 u116 116)⟩,⟨⟨Z545,Z5014,Z545,Z545⟩,⟨Z1386,Z5711,Z1386,Z1386⟩,⟨(R u76 Z2284 76),(R Z7165 u116 116),(R u76 Z2284 76),(R u76 Z2284 76)⟩,(R Z3258 u125 125)⟩,⟨⟨(R u32 Z768 32),Z5148,(R u32 Z768 32),(R u32 Z768 32)⟩,⟨Z1706,Z5841,Z1706,Z1706⟩,⟨(R u121 Z2547 121),Z7508,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3591⟩⟩,⟨⟨⟨Z179,Z4062,Z179,Z179⟩,⟨Z986,Z5330,Z986,Z986⟩,⟨(R Z1971 u110 110),Z6234,(R Z1971 u110 110),(R Z1971 u110 110)⟩,Z2826⟩,⟨⟨(R u71 Z370 71),Z4916,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1163 71),Z5468,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u46 Z2149 46),Z6654,(R u46 Z2149 46),(R u46 Z2149 46)⟩,Z3018⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z5046,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R u32 (R u28 Z1412 28) 32),Z5738,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z7220,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3335⟩,⟨⟨(R u65 Z843 65),Z5174,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1755,Z5861,Z1755,Z1755⟩,⟨(R Z2608 u116 116),Z7634,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3783,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z902,Z5199,Z902,Z902⟩,⟨(R u100 Z1849 100),Z5998,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R Z2662 u116 116),(R Z7789 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z290,Z4302,Z290,Z290⟩,⟨Z1050,Z5380,Z1050,Z1050⟩,⟨(R u71 Z2016 71),Z6366,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2868⟩,⟨⟨(R u76 Z470 76),Z4948,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1224,Z5496,Z1224,Z1224⟩,⟨Z2220,(R Z6837 u116 116),Z2220,Z2220⟩,(R u121 Z3060 121)⟩,⟨⟨Z680,Z5079,Z680,Z680⟩,⟨Z1592,Z5777,Z1592,Z1592⟩,⟨Z2444,(R Z7281 u116 116),Z2444,Z2444⟩,Z3424⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3826,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z926,Z5266,Z926,Z926⟩,⟨(R Z1897 u45 45),Z6070,(R Z1897 u45 45),(R Z1897 u45 45)⟩,(R Z2691 u36 36)⟩,⟨⟨(R u71 Z322 71),Z4566,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1077,Z5404,Z1077,Z1077⟩,⟨(R u100 Z2061 100),Z6446,(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨(R Z514 u12 12),Z4976,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R (R Z1336 u89 89) u92 92) u94 94),Z5548,(R (R (R Z1336 u89 89) u92 92) u94 94),(R (R (R Z1336 u89 89) u92 92) u94 94)⟩,⟨(R u100 Z2270 100),(R Z6980 u116 116),(R u100 Z2270 100),(R u100 Z2270 100)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u7 Z723 7),Z5099,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1663 1),Z5801,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2503 u110 110),Z7443,(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3519⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3866,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z969,Z5310,Z969,Z969⟩,⟨(R u46 Z1935 46),Z6150,(R u46 Z1935 46),(R u46 Z1935 46)⟩,(R u126 Z2800 126)⟩,⟨⟨(R u7 Z342 7),Z4703,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1128 u94 94),Z5425,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2112 121),(R Z6594 u116 116),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u76 Z577 76),Z5018,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R Z1390 u89 89) u92 92),Z5715,(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,⟨(R u100 (R u76 Z2288 76) 100),Z7179,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,(R u126 Z3291 126)⟩,⟨⟨Z788,Z5153,Z788,Z788⟩,⟨(R u100 Z1739 100),Z5845,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2556,Z7518,Z2556,Z2556⟩,Z3613⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z4103,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R u28 Z990 28),Z5338,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R Z1976 u110 110),Z6274,(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z2848⟩,⟨⟨(R u1 Z392 1),Z4921,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1171 71),Z5472,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2171,Z6674,Z2171,Z2171⟩,(R u57 Z3022 57)⟩,⟨⟨Z628,Z5050,Z628,Z628⟩,⟨(R (R Z1470 u30 30) u61 61),Z5748,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2401,(R Z7236 u116 116),Z2401,Z2401⟩,Z3353⟩,⟨⟨(R u65 Z856 65),Z5178,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1763,Z5866,Z1763,Z1763⟩,⟨Z2613,(R Z7671 u116 116),Z2613,Z2613⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3789,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z906,Z5206,Z906,Z906⟩,⟨(R u100 Z1857 100),Z6018,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2667,(R Z7821 u116 116),Z2667,Z2667⟩⟩,⟨⟨(R Z294 u69 69),Z4334,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1056,Z5385,Z1056,Z1056⟩,⟨(R u71 Z2022 71),Z6382,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2874⟩,⟨⟨(R u76 Z477 76),Z4952,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1231,Z5500,Z1231,Z1231⟩,⟨Z2236,Z6880,Z2236,Z2236⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5084,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1598,Z5781,Z1598,Z1598⟩,⟨Z2459,(R Z7292 u116 116),Z2459,Z2459⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3830,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z945,Z5271,Z945,Z945⟩,⟨Z1903,Z6086,Z1903,Z1903⟩,(R (R Z2741 u54 54) u61 61)⟩,⟨⟨(R u71 Z330 71),Z4594,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5408,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u100 Z2068 100),Z6478,(R u100 Z2068 100),(R u100 Z2068 100)⟩,Z2914⟩,⟨⟨(R u76 Z520 76),Z5005,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u28 Z1342 28),Z5566,(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨(R u76 Z2275 76),(R Z7020 u116 116),(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3242⟩,⟨⟨(R u71 Z740 71),Z5108,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1692 65),Z5809,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2509 57),(R Z7472 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3528⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3881,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z975 28),Z5318,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1951,Z6166,Z1951,Z1951⟩,(R u126 Z2809 126)⟩,⟨⟨(R u71 Z362 71),Z4730,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1141 7),Z5455,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6614,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u76 Z585 76),Z5027,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u28 Z1396 28),Z5723,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u109 Z2339 109),Z7193,(R u109 Z2339 109),(R u109 Z2339 109)⟩,(R u126 Z3302 126)⟩,⟨⟨Z799,Z5158,Z799,Z799⟩,⟨Z1744,Z5849,Z1744,Z1744⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7586 u116 116),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3633⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4170,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1002,Z5367,Z1002,Z1002⟩,⟨(R u7 Z1986 7),Z6298,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2854⟩,⟨⟨(R u65 Z422 65),Z4927,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1177,Z5477,Z1177,Z1177⟩,⟨Z2186,Z6690,Z2186,Z2186⟩,(R u57 Z3032 57)⟩,⟨⟨(R u109 Z635 109),Z5054,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),Z5755,(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,⟨(R u109 Z2429 109),(R Z7246 u116 116),(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3372⟩,⟨⟨Z877,Z5183,Z877,Z877⟩,⟨(R Z1790 u36 36),Z5871,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2632,Z7701,Z2632,Z2632⟩,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3756,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z891,Z5188,Z891,Z891⟩,⟨(R u100 Z1797 100),Z5966,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2655,(R Z7721 u116 116),Z2655,Z2655⟩⟩,⟨⟨Z268,Z4274,Z268,Z268⟩,⟨(R (R Z1020 u92 92) u116 116),Z5372,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R u7 Z1995 7),Z6330,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2859⟩,⟨⟨Z440,Z4937,Z440,Z440⟩,⟨(R u32 Z1200 32),Z5489,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2196,Z6718,Z2196,Z2196⟩,(R u121 Z3047 121)⟩,⟨⟨(R Z646 u69 69),Z5066,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u32 Z1554 32),Z5769,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2435,Z7262,Z2435,Z2435⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3801,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z911,Z5219,Z911,Z911⟩,⟨(R (R u100 Z1867 100) u116 116),Z6038,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨Z2675,(R Z7832 u116 116),Z2675,Z2675⟩⟩,⟨⟨(R u7 Z305 7),Z4362,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1067,Z5397,Z1067,Z1067⟩,⟨(R Z2051 u36 36),Z6402,(R Z2051 u36 36),(R Z2051 u36 36)⟩,Z2884⟩,⟨⟨(R u76 Z482 76),Z4960,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u57 Z1242 57),Z5506,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2241,Z6920,Z2241,Z2241⟩,(R (R Z3123 u92 92) u116 116)⟩,⟨⟨(R u7 Z707 7),Z5091,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1604 u96 96),Z5786,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2488,(R Z7351 u116 116),Z2488,Z2488⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3854,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z954,Z5296,Z954,Z954⟩,⟨(R Z1920 u69 69),Z6110,(R Z1920 u69 69),(R Z1920 u69 69)⟩,Z2761⟩,⟨⟨(R u7 Z335 7),Z4655,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1105,Z5413,Z1105,Z1105⟩,⟨(R u100 Z2073 100),Z6518,(R u100 Z2073 100),(R u100 Z2073 100)⟩,(R Z2927 u116 116)⟩,⟨⟨(R u76 Z529 76),Z5010,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1358,Z5584,Z1358,Z1358⟩,⟨(R u76 Z2281 76),(R Z7126 u116 116),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3255⟩,⟨⟨(R u71 Z749 71),Z5142,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1701 65),Z5816,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2541 121),(R Z7488 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3564⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3886,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z982,Z5324,Z982,Z982⟩,⟨Z1960,Z6202,Z1960,Z1960⟩,(R u126 Z2818 126)⟩,⟨⟨(R u71 Z367 71),Z4912,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1149 7),Z5463,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2136,Z6638,Z2136,Z2136⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z5042,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R u32 (R u28 Z1405 28) 32),Z5735,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨(R (R u109 Z2347 109) u125 125),Z7201,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3323⟩,⟨⟨(R u1 Z817 1),Z5164,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1752 100),Z5855,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2596,Z7627,Z2596,Z2596⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3778,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z897,Z5193,Z897,Z897⟩,⟨(R u100 Z1845 100),Z5982,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2659,(R Z7732 u116 116),Z2659,Z2659⟩⟩,⟨⟨Z287,Z4294,Z287,Z287⟩,⟨Z1032,Z5377,Z1032,Z1032⟩,⟨(R u71 Z2010 71),Z6346,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2864⟩,⟨⟨(R Z464 u12 12),Z4945,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1215,Z5493,Z1215,Z1215⟩,⟨Z2212,Z6806,Z2212,Z2212⟩,(R u121 Z3057 121)⟩,⟨⟨Z657,Z5073,Z657,Z657⟩,⟨Z1566,Z5773,Z1566,Z1566⟩,⟨(R u109 Z2440 109),Z7275,(R u109 Z2440 109),(R u109 Z2440 109)⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3809,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z915,Z5228,Z915,Z915⟩,⟨Z1871,Z6054,Z1871,Z1871⟩,⟨Z2684,(R Z7848 u116 116),Z2684,Z2684⟩⟩,⟨⟨(R u71 Z319 71),Z4546,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1074 u69 69),Z5401,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u100 Z2057 100),Z6430,(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨Z486,Z4965,Z486,Z486⟩,⟨(R u28 Z1291 28),Z5541,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2248,(R Z6957 u116 116),Z2248,Z2248⟩,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩,⟨⟨(R u7 Z719 7),Z5096,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5797,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨Z2500,Z7400,Z2500,Z2500⟩,Z3505⟩⟩,⟨⟨⟨Z87,Z3861,Z87,Z87⟩,⟨Z966,Z5303,Z966,Z966⟩,⟨Z1928,Z6134,Z1928,Z1928⟩,(R Z2769 u125 125)⟩,⟨⟨(R u7 Z339 7),Z4694,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1124 u94 94),Z5417,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2080,Z6574,Z2080,Z2080⟩,(R u57 Z2939 57)⟩,⟨⟨(R u76 Z573 76),Z5015,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1387,Z5712,Z1387,Z1387⟩,⟨(R u100 Z2285 100),(R Z7168 u116 116),(R u100 Z2285 100),(R u100 Z2285 100)⟩,(R Z3259 u125 125)⟩,⟨⟨(R u32 Z774 32),Z5150,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1712,Z5842,Z1712,Z1712⟩,⟨(R u121 Z2548 121),(R Z7510 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3593⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z4082,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R u28 Z987 28),Z5333,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R Z1972 u110 110),Z6238,(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z2827⟩,⟨⟨Z386,Z4917,Z386,Z386⟩,⟨(R u71 Z1165 71),Z5469,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2151,Z6662,Z2151,Z2151⟩,(R u57 Z3019 57)⟩,⟨⟨Z599,Z5047,Z599,Z599⟩,⟨Z1447,Z5741,Z1447,Z1447⟩,⟨(R u62 (R u46 Z2365 46) 62),Z7223,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3341⟩,⟨⟨(R u65 Z847 65),Z5175,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1756,Z5862,Z1756,Z1756⟩,⟨(R Z2610 u116 116),Z7639,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3784,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z903,Z5201,Z903,Z903⟩,⟨(R u100 Z1851 100),Z6002,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R Z2663 u116 116),(R Z7792 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z291,Z4306,Z291,Z291⟩,⟨Z1051,Z5381,Z1051,Z1051⟩,⟨(R u71 Z2018 71),Z6370,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2869⟩,⟨⟨Z472,Z4949,Z472,Z472⟩,⟨Z1227,Z5497,Z1227,Z1227⟩,⟨Z2224,Z6866,Z2224,Z2224⟩,Z3069⟩,⟨⟨Z683,Z5081,Z683,Z683⟩,⟨Z1594,Z5778,Z1594,Z1594⟩,⟨Z2446,(R Z7285 u116 116),Z2446,Z2446⟩,Z3425⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3827,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z938,Z5267,Z938,Z938⟩,⟨(R u109 Z1899 109),Z6074,(R u109 Z1899 109),(R u109 Z1899 109)⟩,Z2719⟩,⟨⟨(R u71 Z327 71),Z4571,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1079,Z5405,Z1079,Z1079⟩,⟨(R u100 Z2062 100),Z6462,(R u100 Z2062 100),(R u100 Z2062 100)⟩,Z2908⟩,⟨⟨(R Z515 u12 12),Z4977,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R (R Z1337 u89 89) u92 92) u94 94),Z5549,(R (R (R Z1337 u89 89) u92 92) u94 94),(R (R (R Z1337 u89 89) u92 92) u94 94)⟩,⟨Z2271,Z6988,Z2271,Z2271⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u71 Z733 71),Z5100,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1666 1),Z5802,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2504 u110 110),Z7457,(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3521⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3868,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z970,Z5313,Z970,Z970⟩,⟨Z1937,Z6154,Z1937,Z1937⟩,(R u126 Z2803 126)⟩,⟨⟨(R u7 Z343 7),Z4706,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1129,Z5427,Z1129,Z1129⟩,⟨(R u121 (R u109 Z2115 109) 121),Z6598,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u76 Z579 76),Z5019,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R Z1391 u89 89) u92 92),Z5716,(R (R Z1391 u89 89) u92 92),(R (R Z1391 u89 89) u92 92)⟩,⟨(R u109 Z2332 109),Z7187,(R u109 Z2332 109),(R u109 Z2332 109)⟩,(R u126 Z3292 126)⟩,⟨⟨(R u76 Z791 76),Z5154,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u100 Z1740 100),Z5846,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2560,(R Z7520 u116 116),Z2560,Z2560⟩,Z3614⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4114,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z993,Z5363,Z993,Z993⟩,⟨Z1977,Z6278,Z1977,Z1977⟩,Z2850⟩,⟨⟨(R u1 Z398 1),Z4922,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1172 71),Z5474,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2177,Z6678,Z2177,Z2177⟩,(R u57 Z3029 57)⟩,⟨⟨(R u109 Z629 109),Z5051,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5750,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2407,Z7240,Z2407,Z2407⟩,Z3355⟩,⟨⟨(R Z859 u89 89),Z5180,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1765,Z5867,Z1765,Z1765⟩,⟨Z2619,(R Z7676 u116 116),Z2619,Z2619⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3793,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z907,Z5207,Z907,Z907⟩,⟨(R u100 Z1859 100),(R Z6022 u116 116),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2668,(R Z7825 u116 116),Z2668,Z2668⟩⟩,⟨⟨(R Z295 u69 69),Z4342,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1058,Z5386,Z1058,Z1058⟩,⟨(R u71 Z2023 71),Z6386,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2875⟩,⟨⟨(R u76 Z478 76),Z4955,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R Z1232 u96 96),Z5501,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2237,Z6902,Z2237,Z2237⟩,(R Z3118 u116 116)⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5085,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R Z1600 u96 96),Z5782,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2461,Z7298,Z2461,Z2461⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3833,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z947,Z5272,Z947,Z947⟩,⟨(R u109 Z1905 109),Z6090,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R (R Z2743 u54 54) u61 61)⟩,⟨⟨(R u71 Z331 71),Z4603,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5409,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u100 Z2069 100),(R Z6486 u116 116),(R u100 Z2069 100),(R u100 Z2069 100)⟩,Z2920⟩,⟨⟨(R u76 Z522 76),Z5006,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u28 Z1344 28),Z5569,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R u100 Z2276 100),Z7031,(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3245⟩,⟨⟨(R u71 Z742 71),Z5113,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1694 65),Z5810,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2512 57),(R Z7481 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3530⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3882,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u28 Z978 28),Z5320,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1953,Z6174,Z1953,Z1953⟩,(R u126 Z2812 126)⟩,⟨⟨(R u71 Z363 71),Z4905,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1143 7),Z5457,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2123 121),Z6618,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u76 Z587 76),Z5036,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u28 Z1398 28),Z5724,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),Z7194,(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,(R u126 Z3304 126)⟩,⟨⟨(R u76 Z802 76),Z5159,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1746,Z5850,Z1746,Z1746⟩,⟨(R (R Z2585 u54 54) u58 58),Z7602,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3642⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4171,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1008,Z5368,Z1008,Z1008⟩,⟨(R u7 Z1987 7),Z6302,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2855⟩,⟨⟨(R u65 Z424 65),Z4932,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1182,Z5478,Z1182,Z1182⟩,⟨(R Z2187 u110 110),(R Z6694 u116 116),(R Z2187 u110 110),(R Z2187 u110 110)⟩,(R u57 Z3033 57)⟩,⟨⟨Z637,Z5056,Z637,Z637⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),Z5758,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,⟨(R u109 Z2430 109),Z7247,(R u109 Z2430 109),(R u109 Z2430 109)⟩,Z3373⟩,⟨⟨Z879,Z5184,Z879,Z879⟩,⟨(R u100 Z1792 100),Z5872,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2634,(R Z7703 u116 116),Z2634,Z2634⟩,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3763,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z892,Z5190,Z892,Z892⟩,⟨(R u100 Z1799 100),Z5970,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2656,(R Z7725 u116 116),Z2656,Z2656⟩⟩,⟨⟨Z269,Z4278,Z269,Z269⟩,⟨(R (R Z1021 u92 92) u116 116),Z5373,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R u7 Z1996 7),Z6334,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2860⟩,⟨⟨Z459,Z4941,Z459,Z459⟩,⟨Z1205,Z5490,Z1205,Z1205⟩,⟨Z2198,Z6761,Z2198,Z2198⟩,(R u121 Z3048 121)⟩,⟨⟨Z652,Z5067,Z652,Z652⟩,⟨(R u32 Z1557 32),Z5770,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2437,(R Z7263 u116 116),Z2437,Z2437⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3803,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z912,Z5220,Z912,Z912⟩,⟨(R (R u100 Z1868 100) u116 116),Z6042,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨Z2677,(R Z7835 u116 116),Z2677,Z2677⟩⟩,⟨⟨(R u7 Z306 7),Z4366,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1070 u69 69),Z5398,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R Z2052 u36 36),Z6418,(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z2885⟩,⟨⟨Z483,Z4962,Z483,Z483⟩,⟨(R u57 Z1248 57),Z5508,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2242,Z6921,Z2242,Z2242⟩,(R u126 Z3200 126)⟩,⟨⟨(R u7 Z710 7),Z5092,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z5787,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2489,(R Z7381 u116 116),Z2489,Z2489⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3858,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z958,Z5297,Z958,Z958⟩,⟨Z1924,Z6114,Z1924,Z1924⟩,Z2764⟩,⟨⟨(R u7 Z336 7),Z4666,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1108,Z5414,Z1108,Z1108⟩,⟨(R u100 Z2074 100),(R Z6526 u116 116),(R u100 Z2074 100),(R u100 Z2074 100)⟩,Z2928⟩,⟨⟨Z531,Z5011,Z531,Z531⟩,⟨Z1384,Z5586,Z1384,Z1384⟩,⟨(R u100 Z2282 100),(R Z7143 u116 116),(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3256⟩,⟨⟨(R u71 Z751 71),Z5143,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1703 65),Z5838,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2542 121),Z7492,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3566⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3955,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R u28 Z984 28),Z5325,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1963,Z6214,Z1963,Z1963⟩,Z2821⟩,⟨⟨(R u71 Z368 71),Z4914,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1158 71),Z5466,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u46 Z2141 46),(R Z6646 u116 116),(R u46 Z2141 46),(R u46 Z2141 46)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z5044,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u32 (R u28 Z1407 28) 32),Z5736,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z7202,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3326⟩,⟨⟨(R u1 Z823 1),Z5172,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1753 100),Z5856,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2605,(R Z7630 u116 116),Z2605,Z2605⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3780,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z899,Z5197,Z899,Z899⟩,⟨(R u100 Z1846 100),Z5986,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R Z2660 u116 116),(R Z7780 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z288,Z4295,Z288,Z288⟩,⟨Z1044,Z5378,Z1044,Z1044⟩,⟨(R u71 Z2012 71),Z6350,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2865⟩,⟨⟨(R u76 Z467 76),Z4946,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1220,Z5494,Z1220,Z1220⟩,⟨Z2213,Z6807,Z2213,Z2213⟩,(R u121 Z3058 121)⟩,⟨⟨Z663,Z5077,Z663,Z663⟩,⟨Z1590,Z5774,Z1590,Z1590⟩,⟨(R u109 Z2441 109),(R Z7276 u116 116),(R u109 Z2441 109),(R u109 Z2441 109)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3823,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z916,Z5258,Z916,Z916⟩,⟨(R Z1893 u45 45),Z6058,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R Z2687 u36 36),(R Z7851 u116 116),(R Z2687 u36 36),(R Z2687 u36 36)⟩⟩,⟨⟨(R u71 Z320 71),Z4554,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1075 u69 69),Z5402,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z2058,Z6434,Z2058,Z2058⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨Z491,Z4973,Z491,Z491⟩,⟨(R u28 Z1302 28),Z5545,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2254,Z6976,Z2254,Z2254⟩,Z3211⟩,⟨⟨(R u7 Z720 7),Z5097,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5799,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R Z2501 u110 110),Z7440,(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3509⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3862,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z967,Z5304,Z967,Z967⟩,⟨(R u46 Z1929 46),Z6138,(R u46 Z1929 46),(R u46 Z1929 46)⟩,(R Z2770 u125 125)⟩,⟨⟨(R u7 Z340 7),Z4695,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1126 u94 94),Z5421,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2083,Z6582,Z2083,Z2083⟩,(R u57 Z2941 57)⟩,⟨⟨(R u76 Z574 76),Z5016,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1388 u89 89) u92 92),Z5713,(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,⟨(R u100 (R u76 Z2286 76) 100),Z7173,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,(R Z3260 u125 125)⟩,⟨⟨(R Z780 u12 12),Z5151,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1729,Z5843,Z1729,Z1729⟩,⟨(R u121 Z2550 121),Z7513,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3594⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4086,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u28 Z988 28),Z5334,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R Z1974 u110 110),Z6246,(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z2830⟩,⟨⟨Z387,Z4918,Z387,Z387⟩,⟨(R u71 Z1167 71),Z5470,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u46 Z2154 46),(R Z6666 u116 116),(R u46 Z2154 46),(R u46 Z2154 46)⟩,(R u57 Z3020 57)⟩,⟨⟨Z620,Z5048,Z620,Z620⟩,⟨Z1461,Z5744,Z1461,Z1461⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z7225 u116 116),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3351⟩,⟨⟨(R u65 Z849 65),Z5176,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1757,Z5864,Z1757,Z1757⟩,⟨Z2611,(R Z7641 u116 116),Z2611,Z2611⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3786,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z904,Z5202,Z904,Z904⟩,⟨(R u100 Z1853 100),Z6010,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R Z2664 u116 116),(R Z7796 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z292,Z4310,Z292,Z292⟩,⟨Z1053,Z5383,Z1053,Z1053⟩,⟨(R u71 Z2019 71),Z6374,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2872⟩,⟨⟨Z473,Z4950,Z473,Z473⟩,⟨(R Z1229 u96 96),Z5498,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2230,Z6878,Z2230,Z2230⟩,Z3071⟩,⟨⟨Z689,Z5082,Z689,Z689⟩,⟨Z1595,Z5779,Z1595,Z1595⟩,⟨Z2452,Z7287,Z2452,Z2452⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3828,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z940,Z5268,Z940,Z940⟩,⟨Z1900,Z6078,Z1900,Z1900⟩,Z2735⟩,⟨⟨(R u71 Z328 71),Z4582,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1082,Z5406,Z1082,Z1082⟩,⟨Z2064,Z6470,Z2064,Z2064⟩,Z2912⟩,⟨⟨(R Z517 u12 12),Z4978,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5550,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u76 Z2272 76),(R Z6990 u116 116),(R u76 Z2272 76),(R u76 Z2272 76)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u71 Z736 71),Z5101,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1672 1),Z5806,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2506 u110 110),(R Z7459 u116 116),(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3525⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3875,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u28 Z972 28),Z5316,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u46 Z1939 46),Z6158,(R u46 Z1939 46),(R u46 Z1939 46)⟩,(R u126 Z2806 126)⟩,⟨⟨(R u7 Z344 7),Z4707,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1132 7),Z5429,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2117 121),Z6602,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u76 Z581 76),Z5020,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1393 u89 89),Z5718,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R u109 Z2334 109),Z7190,(R u109 Z2334 109),(R u109 Z2334 109)⟩,(R u126 Z3293 126)⟩,⟨⟨(R u76 Z795 76),Z5155,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u100 Z1741 100),Z5847,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2576,Z7521,Z2576,Z2576⟩,Z3619⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),Z4126,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,⟨Z997,Z5364,Z997,Z997⟩,⟨(R u7 Z1981 7),(R Z6286 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2852⟩,⟨⟨(R u65 Z415 65),Z4923,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1174 71),Z5475,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2183 u110 110),(R Z6682 u116 116),(R Z2183 u110 110),(R Z2183 u110 110)⟩,(R u57 Z3030 57)⟩,⟨⟨Z631,Z5052,Z631,Z631⟩,⟨(R (R Z1472 u30 30) u61 61),Z5752,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2408,Z7241,Z2408,Z2408⟩,Z3357⟩,⟨⟨Z864,Z5181,Z864,Z864⟩,⟨(R Z1787 u36 36),Z5868,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2620,(R Z7683 u116 116),Z2620,Z2620⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3795,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z908,Z5212,Z908,Z908⟩,⟨(R u100 Z1862 100),Z6026,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2670,(R Z7828 u116 116),Z2670,Z2670⟩⟩,⟨⟨(R Z296 u69 69),Z4350,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1060,Z5387,Z1060,Z1060⟩,⟨Z2024,Z6390,Z2024,Z2024⟩,Z2876⟩,⟨⟨(R u76 Z479 76),Z4956,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1233 u96 96),Z5503,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2238,Z6906,Z2238,Z2238⟩,(R (R Z3119 u92 92) u116 116)⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5086,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R Z1601 u96 96),Z5783,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2463,(R Z7305 u116 116),Z2463,Z2463⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3835,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z948,Z5275,Z948,Z948⟩,⟨(R u109 Z1908 109),(R Z6094 u116 116),(R u109 Z1908 109),(R u109 Z1908 109)⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨(R u71 Z332 71),Z4614,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5410,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2070,Z6502,Z2070,Z2070⟩,Z2924⟩,⟨⟨(R u76 Z523 76),Z5007,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u28 Z1346 28),Z5570,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u100 (R u76 Z2277 76) 100),(R Z7032 u116 116),(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,Z3246⟩,⟨⟨(R u71 Z745 71),Z5114,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1695 65),Z5811,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2518 57),Z7483,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3534⟩⟩,⟨⟨⟨Z141,Z3883,Z141,Z141⟩,⟨(R u28 Z979 28),Z5321,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1954,Z6178,Z1954,Z1954⟩,(R u126 Z2813 126)⟩,⟨⟨(R u71 Z364 71),Z4906,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1145 7),Z5458,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2125 121),(R Z6622 u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u76 Z590 76),Z5037,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u32 (R u28 Z1399 28) 32),Z5732,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),Z7195,(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,(R Z3315 u96 96)⟩,⟨⟨(R Z808 u96 96),Z5160,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u100 Z1749 100),Z5851,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7603 u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3644⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4235,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1017 u92 92),Z5369,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u7 Z1990 7),Z6318,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2856⟩,⟨⟨(R u65 Z428 65),Z4934,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 Z1193 32),Z5479,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R Z2188 u110 110),Z6698,(R Z2188 u110 110),(R Z2188 u110 110)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u109 Z638 109),Z5057,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),Z5759,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,⟨(R u109 Z2431 109),Z7257,(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3375⟩,⟨⟨Z882,Z5185,Z882,Z882⟩,⟨(R u100 Z1793 100),Z5954,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2635,Z7704,Z2635,Z2635⟩,Z3716⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34017 ok34017)
