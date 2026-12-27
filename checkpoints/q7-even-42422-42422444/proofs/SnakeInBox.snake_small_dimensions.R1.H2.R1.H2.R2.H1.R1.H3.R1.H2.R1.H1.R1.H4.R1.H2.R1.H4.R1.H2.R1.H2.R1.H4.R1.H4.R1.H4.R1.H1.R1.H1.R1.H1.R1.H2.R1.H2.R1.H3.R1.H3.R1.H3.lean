import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s29847 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126453166161960) (lf 57349) (lf 57349)) (node (lf 55528357404677) (lf 7527109337371195686940) (lf 55528357404677) (lf 55528357404677)) (node (lf 44535120453641) (lf 8412634141893413404744) (lf 44535120453641) (lf 44535120453641)) (node (lf 974899) (lf 127555160703024) (lf 974899) (lf 974899))) (node (node (lf 918820095555379338) (lf 864793387331960843) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 103915460010125) (lf 981890277923356712) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040714443) (lf 7010501413119470108680) (lf 16040714443) (lf 16040714443)) (lf 3162391)) (node (node (lf 10268893331) (lf 1117021359509012586) (lf 10268893331) (lf 10268893331)) (node (lf 1499191) (lf 8486484153190006341676) (lf 1499191) (lf 1499191)) (node (lf 1843423) (lf 1044923084546768918) (lf 1843423) (lf 1843423)) (lf 3260743)) (node (node (lf 14966595743) (lf 8043645190834743672856) (lf 14966595743) (lf 14966595743)) (node (lf 12953575607) (lf 7527172402059630149686) (lf 12953575607) (lf 12953575607)) (node (lf 131407143526599) (lf 828753601907441700) (lf 131407143526599) (lf 131407143526599)) (lf 3416479))) (node (node (node (lf 1597579) (lf 1008900883591462956) (lf 1597579) (lf 1597579)) (node (lf 819750800901554310) (lf 8265060165114212745244) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99739700883462732043010058) (lf 8265123241897275113548) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 17181909176) (lf 1044949475510583358) (lf 17181909176) (lf 17181909176))) (node (node (lf 1433739) (lf 981890281211904064) (lf 1433739) (lf 1433739)) (node (lf 4228243495) (lf 1035947767908483112) (lf 4228243495) (lf 4228243495)) (node (lf 123709085556881) (lf 7674638242969750470664) (lf 123709085556881) (lf 123709085556881)) (lf 3326241)) (node (node (lf 12416458905) (lf 864774695634141208) (lf 12416458905) (lf 12416458905)) (node (lf 855785096552431766) (lf 1053942375476805684) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 6510288929) (lf 6272613645666841002010) (lf 6510288929) (lf 6510288929)) (lf 3277145)) (node (node (lf 87046200935750735069642768) (lf 8412697165899917639704) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 106115691421881) (lf 8634085132875273601078) (lf 106115691421881) (lf 106115691421881)) (node (lf 136355080077512) (lf 792723700276658212) (lf 136355080077512) (lf 136355080077512)) (lf 837753097467133963))) (node (node (node (lf 1122313) (lf 112159514787892) (lf 1122313) (lf 1122313)) (node (lf 90068884532267570048622602) (lf 837764092583575592) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1679437) (lf 9150612001129799385178) (lf 1679437) (lf 1679437)) (lf 2105593)) (node (node (lf 3288604689) (lf 1026932874555457612) (lf 3288604689) (lf 3288604689)) (node (lf 3288719401) (lf 1035922479140732972) (lf 3288719401) (lf 3288719401)) (node (lf 66526963769417) (lf 6051225687487578062860) (lf 66526963769417) (lf 66526963769417)) (lf 3391789)) (node (node (lf 120409073868947) (lf 9150359763266782461976) (lf 120409073868947) (lf 120409073868947)) (node (lf 1414164371814563866) (lf 1026930672914726964) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 7181492323) (lf 7674611231267590848538) (lf 7181492323) (lf 7181492323)) (lf 3424613)) (node (node (lf 123708011454609) (lf 981870486713860124) (lf 123708011454609) (lf 123708011454609)) (node (lf 1597507) (lf 8043699252721969889338) (lf 1597507) (lf 1597507)) (node (lf 1071986469458493610) (lf 8781442903887011250214) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 819740903416971292))) (node (node (node (lf 614411) (lf 837769590141796363) (lf 614411) (lf 614411)) (node (lf 26941055131661) (lf 125351036878888) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465227) (lf 6051207670890045292552) (lf 5436465227) (lf 5436465227)) (lf 3227913)) (node (node (lf 1237139) (lf 1026943869671735392) (lf 1237139) (lf 1237139)) (node (lf 3691421747) (lf 7527136367765052981292) (lf 3691421747) (lf 3691421747)) (node (lf 122060489179290) (lf 7010528436916257636364) (lf 122060489179290) (lf 122060489179290)) (lf 3440955)) (node (node (lf 103914654638221) (lf 8043600154838469885976) (lf 103914654638221) (lf 103914654638221)) (node (lf 12685107373) (lf 1117015860944044084) (lf 12685107373) (lf 12685107373)) (node (lf 15638241507) (lf 6494001599448057430048) (lf 15638241507) (lf 15638241507)) (lf 3408241)) (node (node (lf 11476983971) (lf 918820090991247388) (lf 11476983971) (lf 11476983971)) (node (lf 1876173) (lf 8412616123096857378880) (lf 1876173) (lf 1876173)) (node (lf 61030076833839) (lf 7453277332776530870314) (lf 61030076833839) (lf 61030076833839)) (lf 3489988619)))) (node (node (node (node (lf 548869) (lf 94561490010123) (lf 548869) (lf 548869)) (node (lf 125355869642914) (lf 8043645193033766928412) (lf 125355869642914) (lf 125355869642914)) (node (lf 1477229061658451976) (lf 8265123239698251857992) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 1859763) (lf 127556101013566) (lf 1859763) (lf 1859763))) (node (node (lf 253963) (lf 981886979388424203) (lf 253963) (lf 253963)) (node (lf 8707655931444491223180) (lf 918844280247222312) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1712209) (lf 1044925282630533128) (lf 1712209) (lf 1712209)) (lf 3293463)) (node (node (lf 12282224791) (lf 702645108243398680) (lf 12282224791) (lf 12282224791)) (node (lf 11437512780695877238806) (lf 8486511174787770613804) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14967070927) (lf 6494001593950499291158) (lf 14967070927) (lf 14967070927)) (lf 3490121)) (node (node (lf 12819095703) (lf 7527172385566955733016) (lf 12819095703) (lf 12819095703)) (node (lf 105015911309471) (lf 9150485880549023481910) (lf 105015911309471) (lf 105015911309471)) (node (lf 1071984270166999238) (lf 1044926384021225508) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 702645106632753163))) (node (node (node (lf 873787397950750854) (lf 1026915279751708683) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 26940786663461) (lf 8412697168098940895260) (lf 26940786663461) (lf 26940786663461)) (node (lf 129206509478091) (lf 9150566957436944203852) (lf 129206509478091) (lf 129206509478091)) (node (lf 2105533) (lf 1044949476315889738) (lf 2105533) (lf 2105533))) (node (node (lf 1433759) (lf 1035933474257109003) (lf 1433759) (lf 1433759)) (node (lf 12819243183) (lf 1117015860944044072) (lf 12819243183) (lf 12819243183)) (node (lf 941365585509941392) (lf 891813890416492552) (lf 941365585509941392) (lf 941365585509941392)) (lf 3227943)) (node (node (lf 1269787) (lf 1008889885857480728) (lf 1269787) (lf 1269787)) (node (lf 136901614297241) (lf 1026922976333217844) (lf 136901614297241) (lf 136901614297241)) (node (lf 141302345490641) (lf 6272631660065350516762) (lf 141302345490641) (lf 141302345490641)) (lf 3440987)) (node (node (lf 123705863954589) (lf 8486511163792654336024) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115557171377) (lf 8634112154473037873206) (lf 106115557171377) (lf 106115557171377)) (node (lf 1630363545429098538) (lf 101166076330020) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 981868290979348504))) (node (node (node (lf 79791760605864921497911300) (lf 123154362794036) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 102815948431523) (lf 981879282806915112) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027432139) (lf 8634103170363527299168) (lf 14027432139) (lf 14027432139)) (lf 17249018049)) (node (node (lf 10805715085) (lf 1117004865827602443) (lf 10805715085) (lf 10805715085)) (node (lf 4362477613) (lf 7379517379178834346028) (lf 4362477613) (lf 4362477613)) (node (lf 1549291054346862616) (lf 828747003226963980) (lf 1549291054346862616) (lf 1549291054346862616)) (lf 3211569)) (node (node (lf 8043618172539877081226) (lf 900803493190074392) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105016045559979) (lf 981896874993221684) (lf 105016045559979) (lf 105016045559979)) (node (lf 15369789603) (lf 936849887898239002) (lf 15369789603) (lf 15369789603)) (lf 3359079)) (node (node (lf 8265006124671624773776) (lf 6715389547731715719196) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1859779) (lf 8412697184591615311930) (lf 1859779) (lf 1859779)) (node (lf 15906726093) (lf 936849888703545382) (lf 15906726093) (lf 15906726093)) (lf 918820090991050763))) (node (node (node (lf 1663115) (lf 918834388870463542) (lf 1663115) (lf 1663115)) (node (lf 1351106279510458404) (lf 837769590141796392) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5302214727) (lf 1044917586049024008) (lf 5302214727) (lf 5302214727)) (lf 3178765)) (node (node (lf 12013723795) (lf 1117015861950873696) (lf 12013723795) (lf 12013723795)) (node (lf 3959873587) (lf 9150449846254446313516) (lf 3959873587) (lf 3959873587)) (node (lf 794701) (lf 828759097855049740) (lf 794701) (lf 794701)) (lf 3309887)) (node (node (lf 2214846487) (lf 8633895965198249279512) (lf 2214846487) (lf 2214846487)) (node (lf 12684992669) (lf 1117019159478976564) (lf 12684992669) (lf 12684992669)) (node (lf 15638241445) (lf 1044931881311010848) (lf 15638241445) (lf 15638241445)) (lf 3539313)) (node (node (lf 15235113123) (lf 1035913683047710748) (lf 15235113123) (lf 15235113123)) (node (lf 12027736546106405347334) (lf 8265060184905422045248) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 16040943791) (lf 101166478983210) (lf 16040943791) (lf 16040943791)) (lf 102258474024971)))) (node (node (node (node (lf 548875) (lf 837764098019508268) (lf 548875) (lf 548875)) (node (lf 1368103) (lf 7527172387765978988572) (lf 1368103) (lf 1368103)) (node (lf 128107132035271) (lf 9150566955237920948296) (lf 128107132035271) (lf 128107132035271)) (node (lf 7986798647) (lf 936859785516154954) (lf 7986798647) (lf 7986798647))) (node (node (lf 647215) (lf 1035930175722176523) (lf 647215) (lf 647215)) (node (lf 1433647) (lf 1035937872303685672) (lf 1433647) (lf 1433647)) (node (lf 5436448785) (lf 7305658325498614562824) (lf 5436448785) (lf 5436448785)) (lf 3195163)) (node (node (lf 48930482233367) (lf 8043483061248158040088) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015777091751) (lf 9150611975841031946284) (lf 105015777091751) (lf 105015777091751)) (node (lf 14967070879) (lf 792716003695263766) (lf 14967070879) (lf 14967070879)) (lf 3490125)) (node (node (lf 35736342749213) (lf 8486403077401597247512) (lf 35736342749213) (lf 35736342749213)) (node (lf 12819292335) (lf 8633995060882726027318) (lf 12819292335) (lf 12819292335)) (node (lf 136904835916005) (lf 7674611236765148987428) (lf 136904835916005) (lf 136904835916005)) (lf 774702701744422923))) (node (node (node (lf 73735) (lf 1116987274916986924) (lf 73735) (lf 73735)) (node (lf 1333091880732508196) (lf 8412724189696705167388) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 120410416439491) (lf 9150593979034708475980) (lf 120410416439491) (lf 120410416439491)) (lf 17248936127)) (node (node (lf 1187857) (lf 1008916277022687304) (lf 1187857) (lf 1187857)) (node (lf 16040452267) (lf 1117021358502264872) (lf 16040452267) (lf 16040452267)) (node (lf 6107586627) (lf 127555697967112) (lf 6107586627) (lf 6107586627)) (lf 3424553)) (node (node (lf 85231410240267290920763402) (lf 1116976278524985368) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1116998273120780440) (lf 981890277923356724) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 140752589668560) (lf 6272640667264605274138) (lf 140752589668560) (lf 140752589668560)) (lf 3244383)) (node (node (lf 106113677893785) (lf 9150638986443679940632) (lf 106113677893785) (lf 106113677893785)) (node (lf 141300197695649) (lf 8043645209526441345082) (lf 141300197695649) (lf 141300197695649)) (node (lf 131407546245291) (lf 127554355396644) (lf 131407546245291) (lf 131407546245291)) (lf 1053925884748972056))) (node (node (node (lf 900803498022609030) (lf 125351036878859) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 129205167022243) (lf 1116987273641295912) (lf 129205167022243) (lf 129205167022243)) (node (lf 13758980237) (lf 9150639026026098540640) (lf 13758980237) (lf 13758980237)) (lf 3318163)) (node (node (lf 11879456905) (lf 1008926172627337306) (lf 11879456905) (lf 11879456905)) (node (lf 106114751783085) (lf 8412535047308448284716) (lf 106114751783085) (lf 106114751783085)) (node (lf 6107521051) (lf 828752500785184780) (lf 6107521051) (lf 6107521051)) (lf 3391797)) (node (node (lf 2214830093) (lf 1026904284635496472) (lf 2214830093) (lf 2214830093)) (node (lf 105015911211163) (lf 1008926169741606964) (lf 105015911211163) (lf 105015911211163)) (node (lf 15772442819) (lf 7453376403172240179226) (lf 15772442819) (lf 15772442819)) (lf 3359083)) (node (node (lf 2617548835) (lf 8264916049926136627228) (lf 2617548835) (lf 2617548835)) (node (lf 1646787) (lf 8634085135074296856634) (lf 1646787) (lf 1646787)) (node (lf 15906480301) (lf 1071957877524906022) (lf 15906480301) (lf 15906480301)) (lf 1008892087766876188))) (node (node (node (lf 81000833945388945089052676) (lf 1008906381418037302) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390292645) (lf 1008906378532012072) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731143) (lf 6125039683181291503624) (lf 7449731143) (lf 7449731143)) (lf 3293453)) (node (node (lf 1286291) (lf 1035953267949748324) (lf 1286291) (lf 1286291)) (node (lf 12550824099) (lf 8412616112101741101100) (lf 12550824099) (lf 12550824099)) (node (lf 12913153249393756454942) (lf 936849886958714892) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3440961)) (node (node (lf 4228112411) (lf 7527109335172172431384) (lf 4228112411) (lf 4228112411)) (node (lf 35738356211759) (lf 8412553067204515938358) (lf 35738356211759) (lf 35738356211759)) (node (lf 13208400242012121219142) (lf 101165807894560) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3408249)) (node (node (lf 29140078370853) (lf 7379517370382741323804) (lf 29140078370853) (lf 29140078370853)) (node (lf 13893181639) (lf 9150566950839874437184) (lf 13893181639) (lf 13893181639)) (node (lf 7449747505) (lf 127554758049834) (lf 7449747505) (lf 7449747505)) (lf 119852807553035)))) (node (node (node (node (lf 77978150488493595035746308) (lf 900814492802809900) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 8486403079600620503068) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1044949476249747592) (lf 9150593976835685220424) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 206716307161176) (lf 127557308973136) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1302673) (lf 1116994971498381370) (lf 1302673) (lf 1302673)) (node (lf 7449485359) (lf 1008918473160097832) (lf 7449485359) (lf 7449485359)) (node (lf 123709085573325) (lf 6494019600652427411464) (lf 123709085573325) (lf 123709085573325)) (lf 3178785)) (node (node (lf 10805780631) (lf 774702701744554008) (lf 10805780631) (lf 10805780631)) (node (lf 100617327796375) (lf 900819985864507444) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332690018385) (lf 101165136805910) (lf 53332690018385) (lf 53332690018385)) (lf 3260753)) (node (node (lf 53330676293661) (lf 8265060162915189489688) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738356162593) (lf 8634058111277509328950) (lf 35738356162593) (lf 35738356162593)) (node (lf 1117020816129425608) (lf 7010555471708161441828) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 83572212269080))) (node (node (node (lf 1122439) (lf 105557411659787) (lf 1122439) (lf 1122439)) (node (lf 58826892337187) (lf 9150620974244193681436) (lf 58826892337187) (lf 58826892337187)) (node (lf 8634004080183119200394) (lf 8412724223781565628506) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 17181819070)) (node (node (lf 5435957261) (lf 981896874993221643) (lf 5435957261) (lf 5435957261)) (node (lf 1450033) (lf 918828887084269612) (lf 1450033) (lf 1450033)) (node (lf 1818774) (lf 1044949471886704648) (lf 1818774) (lf 1818774)) (lf 3195179)) (node (node (lf 120407194837147) (lf 7379472332187444281368) (lf 120407194837147) (lf 120407194837147)) (node (lf 1531963) (lf 1116998268757737524) (lf 1531963) (lf 1531963)) (node (lf 140752589553824) (lf 828755800259641370) (lf 140752589553824) (lf 140752589553824)) (lf 3490145)) (node (node (lf 123708011454621) (lf 837755296490520604) (lf 123708011454621) (lf 123708011454621)) (node (lf 9445602264933595545760) (lf 8265042167208377647162) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 131407411765419) (lf 828759099599880230) (lf 131407411765419) (lf 131407411765419)) (lf 774704900767711243))) (node (node (node (lf 1138699) (lf 128651921014836) (lf 1138699) (lf 1138699)) (node (lf 8633913990596238000266) (lf 109955995041832) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 130306155323533) (lf 5682227753418909384712) (lf 130306155323533) (lf 130306155323533)) (lf 3547567)) (node (node (lf 14027202705) (lf 1053962168901124186) (lf 14027202705) (lf 14027202705)) (node (lf 97318457409680) (lf 8264979109117012951084) (lf 97318457409680) (lf 97318457409680)) (node (lf 14899962058) (lf 1044925282898968588) (lf 14899962058) (lf 14899962058)) (lf 3359031)) (node (node (lf 10537361549) (lf 6863008534118911098904) (lf 10537361549) (lf 10537361549)) (node (lf 855787295844155546) (lf 1117012562409111604) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 23891583074) (lf 6125057710773940551712) (lf 23891583074) (lf 23891583074)) (lf 3539307)) (node (node (lf 11208532131) (lf 819740897712701468) (lf 11208532131) (lf 11208532131)) (node (lf 1876163) (lf 9150639005135377612858) (lf 1876163) (lf 1876163)) (node (lf 7449960527) (lf 1044949473899970598) (lf 7449960527) (lf 7449960527)) (lf 1053928084040663068))) (node (node (node (lf 112710479126669) (lf 1053942375476805643) (lf 112710479126669) (lf 112710479126669)) (node (lf 130303739125901) (lf 900822184887795752) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966989007) (lf 6125057697579801018376) (lf 14966989007) (lf 14966989007)) (lf 3244303)) (node (node (lf 84022336846697872777953286) (lf 1053968763756265483) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 20669964338) (lf 8043699245025388494892) (lf 20669964338) (lf 20669964338)) (node (lf 123710025195727) (lf 6272586621870053474326) (lf 123710025195727) (lf 123710025195727)) (lf 3547567)) (node (node (lf 6375858207) (lf 8486340027006813945880) (lf 6375858207) (lf 6375858207)) (node (lf 106115691405495) (lf 8043645207327418089526) (lf 106115691405495) (lf 106115691405495)) (node (lf 128108608643271) (lf 127554086961184) (lf 128108608643271) (lf 128108608643271)) (lf 3506553)) (node (node (lf 55528894308389) (lf 8412535038512355262492) (lf 55528894308389) (lf 55528894308389)) (node (lf 15503843527) (lf 9150620994035402981440) (lf 15503843527) (lf 15503843527)) (node (lf 202317522141232) (lf 127555698294832) (lf 202317522141232) (lf 202317522141232)) (lf 125351036780551))))) (node (node (node (node (node (lf 90117) (lf 128652189450280) (lf 90117) (lf 90117)) (node (lf 88255274378863047984037892) (lf 8043618171436002656284) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933166964745) (lf 8486421118188385828936) (lf 48933166964745) (lf 48933166964745)) (node (lf 811091) (lf 1071984266475061296) (lf 811091) (lf 811091))) (node (node (lf 918828891648401546) (lf 864793392365174842) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 130303739076749) (lf 1008911876090232872) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966972615) (lf 7453223270889304653832) (lf 14966972615) (lf 14966972615)) (lf 3211543)) (node (node (lf 10671562903) (lf 1117021358502264843) (lf 10671562903) (lf 10671562903)) (node (lf 34638307581975) (lf 8634058105779951190060) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101321375) (lf 6272631657866327261206) (lf 15101321375) (lf 15101321375)) (lf 3293511)) (node (node (lf 10671579287) (lf 8265006119719660945432) (lf 10671579287) (lf 10671579287)) (node (lf 12953575599) (lf 8043681236124437119030) (lf 12953575599) (lf 12953575599)) (node (lf 131407143526567) (lf 7010510435711887654948) (lf 131407143526567) (lf 131407143526567)) (lf 3383707))) (node (node (node (lf 1335443) (lf 1008900880973791243) (lf 1335443) (lf 1335443)) (node (lf 1035923583015338118) (lf 8412634117704157593628) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99740291179273090748661770) (lf 8412697194487219961932) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16712007864) (lf 127556100227134) (lf 16712007864) (lf 16712007864))) (node (node (lf 1695883) (lf 1008911876090232839) (lf 1695883) (lf 1695883)) (node (lf 7449600047) (lf 1117012562409111592) (lf 7449600047) (lf 7449600047)) (node (lf 123709085524113) (lf 792708307113869320) (lf 123709085524113) (lf 123709085524113)) (lf 3195173)) (node (node (lf 12416393353) (lf 900803493189976088) (lf 12416393353) (lf 12416393353)) (node (lf 855784546461073558) (lf 900822184887795764) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510223393) (lf 828750302701420570) (lf 6510223393) (lf 6510223393)) (lf 3293529)) (node (node (lf 87046201075363972919820304) (lf 8634058094784834912280) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115691389105) (lf 9150593966940080570422) (lf 106115691389105) (lf 106115691389105)) (node (lf 1925227) (lf 1044931881579446308) (lf 1925227) (lf 1925227)) (lf 837753102903230488))) (node (node (node (lf 40134926082057) (lf 119852807651339) (lf 40134926082057) (lf 40134926082057)) (node (lf 90068884532267569981440010) (lf 864785690750451752) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436448843) (lf 9150621008329054142554) (lf 5436448843) (lf 5436448843)) (lf 2105569)) (node (node (lf 5436088337) (lf 1035940071326973963) (lf 5436088337) (lf 5436088337)) (node (lf 4362477615) (lf 1053936877918650412) (lf 4362477615) (lf 4362477615)) (node (lf 53332287234073) (lf 6125012663782550487052) (lf 53332287234073) (lf 53332287234073)) (lf 3440941)) (node (node (lf 6862900449933387776138) (lf 819738698689445912) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1414162721943142426) (lf 1035937872303685684) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15504023779) (lf 8191120065332397817882) (lf 15504023779) (lf 15504023779)) (lf 3457381)) (node (node (lf 7084274890716363292816) (lf 1008892084880736284) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 5033746499) (lf 8265060181606887161914) (lf 5033746499) (lf 5033746499)) (node (lf 1062978719843958954) (lf 855785095410728998) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 837755301926486044))) (node (node (node (lf 1155211) (lf 837769595577647158) (lf 1155211) (lf 1155211)) (node (lf 24741897609229) (lf 126450682724392) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465223) (lf 6124994647185017716744) (lf 5436465223) (lf 5436465223)) (lf 3260681)) (node (node (lf 1269907) (lf 1035951066443415563) (lf 1269907) (lf 1269907)) (node (lf 3959857203) (lf 8043645201829859950636) (lf 3959857203) (lf 3959857203)) (node (lf 794715) (lf 7453250294686092181516) (lf 794715) (lf 794715)) (lf 3473723)) (node (node (lf 12684861581) (lf 8264961083723387158552) (lf 12684861581) (lf 12684861581)) (node (lf 12685107357) (lf 1035953265466703924) (lf 12685107357) (lf 12685107357)) (node (lf 15906676963) (lf 828753601639006240) (lf 15906676963) (lf 15906676963)) (lf 3441009)) (node (node (lf 12013854883) (lf 981870486713958428) (lf 12013854883) (lf 12013854883)) (node (lf 125358017413314) (lf 8633977051981774651456) (lf 125358017413314) (lf 125358017413314)) (node (lf 13503516619794991923246) (lf 7674638261661448142890) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 9328558120)))) (node (node (node (node (lf 548871) (lf 94567328546860) (lf 548871) (lf 548871)) (node (lf 15302172834) (lf 8265006121918684200988) (lf 15302172834) (lf 15302172834)) (node (lf 14027399367) (lf 8412697192288196706376) (lf 14027399367) (lf 14027399367)) (node (lf 1851570) (lf 936857586492899398) (lf 1851570) (lf 1851570))) (node (node (lf 385035) (lf 981886982677020730) (lf 385035) (lf 385035)) (node (lf 8707709976289488486540) (lf 981894675969933352) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436465229) (lf 8781388844198808289288) (lf 5436465229) (lf 5436465229)) (lf 3326231)) (node (node (lf 6715326495144419672198) (lf 6715317487938654404632) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015777091763) (lf 8634085127377715462188) (lf 105015777091763) (lf 105015777091763)) (node (lf 1827035) (lf 828753600967917590) (lf 1827035) (lf 1827035)) (lf 3162443)) (node (node (lf 14966579351) (lf 8043681219631762702360) (lf 14966579351) (lf 14966579351)) (node (lf 12819325111) (lf 8043699250522946633782) (lf 12819325111) (lf 12819325111)) (node (lf 1071984270166999206) (lf 6494019616045590200356) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 83565568262151))) (node (node (node (lf 872488965) (lf 1035922479140667403) (lf 872488965) (lf 872488965)) (node (lf 22542605918217) (lf 8486484144393913319452) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410282221763) (lf 8412724216084984234060) (lf 120410282221763) (lf 120410282221763)) (node (lf 1941693) (lf 127556905533514) (lf 1941693) (lf 1941693))) (node (node (lf 1695903) (lf 1116998268757737483) (lf 1695903) (lf 1695903)) (node (lf 16040468655) (lf 1035953265466703912) (lf 16040468655) (lf 16040468655)) (node (lf 1008921229322190992) (lf 909828288926007304) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3260711)) (node (node (lf 50029859676187) (lf 1026904284635398168) (lf 50029859676187) (lf 50029859676187)) (node (lf 136902151184537) (lf 1053944574500094004) (lf 136902151184537) (lf 136902151184537)) (node (lf 123710025113761) (lf 6493992588950267789338) (lf 123710025113761) (lf 123710025113761)) (lf 3473755)) (node (node (lf 123705863954585) (lf 8634085116382599184408) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115557171361) (lf 9150620988537844842550) (lf 106115557171361) (lf 106115557171361)) (node (lf 1630363545428901930) (lf 127555698196516) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 1008889888743620632))) (node (node (node (lf 79791760605869320014209030) (lf 123151745187851) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 129204227498147) (lf 1008900880973791272) (lf 129204227498147) (lf 129204227498147)) (node (lf 130306155323595) (lf 9150612004428334268512) (lf 130306155323595) (lf 130306155323595)) (lf 17248821441)) (node (node (lf 11879456909) (lf 1117004867103031372) (lf 11879456909) (lf 11879456909)) (node (lf 4362477609) (lf 7527091331768779194412) (lf 4362477609) (lf 4362477609)) (node (lf 12691900407449987383320) (lf 7453178237092054122508) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3260721)) (node (node (lf 1286173) (lf 918817891967991832) (lf 1286173) (lf 1286173)) (node (lf 103916399648939) (lf 1008918473160097844) (lf 103916399648939) (lf 103916399648939)) (node (lf 15772475619) (lf 101165405241370) (lf 15772475619) (lf 15772475619)) (lf 3408231)) (node (node (lf 8265006124671624741008) (lf 7379472334386467536924) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 13624729795) (lf 9150566947541339553850) (lf 13624729795) (lf 13624729795)) (node (lf 15906726061) (lf 101166210547750) (lf 15906726061) (lf 15906726061)) (lf 918820095219302428))) (node (node (node (lf 1155085) (lf 981884780365135883) (lf 1155085) (lf 1155085)) (node (lf 1351106279510458380) (lf 864791188308672552) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 6375989323) (lf 6272586614173472079880) (lf 6375989323) (lf 6375989323)) (lf 3195149)) (node (node (lf 12013756563) (lf 1117015860944044043) (lf 12013756563) (lf 12013756563)) (node (lf 12550856883) (lf 7527172396562072010796) (lf 12550856883) (lf 12550856883)) (node (lf 794653) (lf 792710506137124876) (lf 794653) (lf 794653)) (lf 3350935)) (node (node (lf 4228128799) (lf 9150404799263056248856) (lf 4228128799) (lf 4228128799)) (node (lf 864795044787617948) (lf 1117021358502264884) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 15906676901) (lf 855785095008075808) (lf 15906676901) (lf 15906676901)) (lf 3391859)) (node (node (lf 8338730055520019054755) (lf 1053928081825628188) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027736546106338197510) (lf 8265123235300205346880) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040911055) (lf 127555698245674) (lf 16040911055) (lf 16040911055)) (lf 102263909990440)))) (node (node (node (node (lf 286739) (lf 864785690750451723) (lf 286739) (lf 286739)) (node (lf 56628540153895) (lf 8043681221830785957916) (lf 56628540153895) (lf 56628540153895)) (node (lf 15638077641) (lf 8412724213885960978504) (lf 15638077641) (lf 15638077641)) (node (lf 2039929) (lf 127556906319946) (lf 2039929) (lf 2039929))) (node (node (lf 81605370723245044590002182) (lf 1053944574500093963) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288719403) (lf 1053952271081603112) (lf 3288719403) (lf 3288719403)) (node (lf 6510223433) (lf 7674593206973476683784) (lf 6510223433) (lf 6510223433)) (lf 3277083)) (node (node (lf 48929945346057) (lf 8264843990133075312664) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015777091735) (lf 9150620983040286703660) (lf 105015777091735) (lf 105015777091735)) (node (lf 1827023) (lf 1044931880639922198) (lf 1827023) (lf 1827023)) (lf 3178833)) (node (node (lf 35736342749209) (lf 8633977029991542095896) (lf 35736342749209) (lf 35736342749209)) (node (lf 12819292319) (lf 8265123229802647207990) (lf 12819292319) (lf 12819292319)) (node (lf 128108608659657) (lf 765702102512386084) (lf 128108608659657) (lf 128108608659657)) (lf 774702708119928856))) (node (node (node (lf 188423) (lf 100059182432267) (lf 188423) (lf 188423)) (node (lf 1333091880732508168) (lf 8486511165991677591580) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 129207314800843) (lf 9150611993433217990732) (lf 129207314800843) (lf 129207314800843)) (lf 17248805055)) (node (node (lf 1140957193) (lf 1026930675532202056) (lf 1140957193) (lf 1140957193)) (node (lf 12819226791) (lf 819749693805723692) (lf 12819226791) (lf 12819226791)) (node (lf 6107586579) (lf 1071957875511640072) (lf 6107586579) (lf 6107586579)) (lf 3457321)) (node (node (lf 85232590831888008332066826) (lf 774702702281457688) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 136351858475160) (lf 1008911876090232884) (lf 136351858475160) (lf 136351858475160)) (node (lf 123709957996704) (lf 828753601236353050) (lf 123709957996704) (lf 123709957996704)) (lf 3277151)) (node (node (lf 123705863938201) (lf 774704900767809564) (lf 123705863938201) (lf 123705863938201)) (node (lf 141300197630113) (lf 8265006138411358617658) (lf 141300197630113) (lf 141300197630113)) (node (lf 130307900334283) (lf 1071984265669754916) (lf 130307900334283) (lf 130307900334283)) (lf 1053925885017407512))) (node (node (node (lf 109960827576454) (lf 125353654517812) (lf 109960827576454) (lf 109960827576454)) (node (lf 6862972516324592599178) (lf 100059182432296) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130305886871693) (lf 9150621013826612281444) (lf 130305886871693) (lf 130305886871693)) (lf 3449251)) (node (node (lf 14026940553) (lf 1026940570868416602) (lf 14026940553) (lf 14026940553)) (node (lf 106114751766673) (lf 8633895976193365557292) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232909840411) (lf 7010501415318493364236) (lf 52232909840411) (lf 52232909840411)) (lf 3424565)) (node (node (lf 1279039888305635340) (lf 1035911484024455192) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 102816351084699) (lf 1026940568519524404) (lf 102816351084699) (lf 102816351084699)) (node (lf 15772442787) (lf 909811793030365210) (lf 15772442787) (lf 15772442787)) (lf 3391851)) (node (node (lf 2885984291) (lf 8412490002516081475612) (lf 2885984291) (lf 2885984291)) (node (lf 15369576643) (lf 9150593969139103825978) (lf 15369576643) (lf 15369576643)) (node (lf 1067481769849749676) (lf 855775194571587622) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 1026906486276390940))) (node (node (node (lf 81000834017446539126980612) (lf 1026920777309929483) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390292621) (lf 1026920777309929512) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449862223) (lf 6493974564656153624584) (lf 7449862223) (lf 7449862223)) (lf 3326221)) (node (node (lf 1286297) (lf 1053967664244621323) (lf 1286297) (lf 1286297)) (node (lf 12550824083) (lf 8486403088396713525292) (lf 12550824083) (lf 12550824083)) (node (lf 12913153249393756454942) (lf 127555697999884) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3473729)) (node (node (lf 6375596059) (lf 8043618169236979400728) (lf 6375596059) (lf 6375596059)) (node (lf 35738356211743) (lf 8633913996089433210934) (lf 35738356211743) (lf 35738356211743)) (node (lf 13208400242012121219110) (lf 999900283084193824) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3424633)) (node (node (lf 24741763391493) (lf 7527091322972686172188) (lf 24741763391493) (lf 24741763391493)) (node (lf 127007486189767) (lf 8412724209487914467392) (lf 127007486189767) (lf 127007486189767)) (node (lf 24696963152) (lf 891813893100847152) (lf 24696963152) (lf 24696963152)) (lf 119856096297000)))) (node (node (node (node (lf 1335431) (lf 918828887084204043) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 8633977032190565351452) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663051) (lf 9150611991234194735176) (lf 1663051) (lf 1663051)) (node (lf 25233924184) (lf 15570763864) (lf 25233924184) (lf 25233924184))) (node (node (lf 1433745) (lf 900825483422728199) (lf 1433745) (lf 1433745)) (node (lf 3154468903) (lf 1117004865827602472) (lf 3154468903) (lf 3154468903)) (node (lf 123709085573321) (lf 828755799051681800) (lf 123709085573321) (lf 123709085573321)) (lf 3211553)) (node (node (lf 10268893321) (lf 83566373699608) (lf 10268893321) (lf 10268893321)) (node (lf 855785096552530086) (lf 981884780365135924) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 53332690018337) (lf 127555698081814) (lf 53332690018337) (lf 53332690018337)) (lf 3342673)) (node (node (lf 35736342700049) (lf 8486421091800106762264) (lf 35736342700049) (lf 35736342700049)) (node (lf 175926223028272) (lf 9150566945342316298294) (lf 175926223028272) (lf 175926223028272)) (node (lf 136355080093924) (lf 7305703376888051138596) (lf 136355080093924) (lf 136355080093924)) (lf 819738698689216519))) (node (node (node (lf 1237127) (lf 109955995041803) (lf 1237127) (lf 1237127)) (node (lf 58827831877675) (lf 9150638988642703196188) (lf 58827831877675) (lf 58827831877675)) (node (lf 8634058124478226456714) (lf 8486511200076538052698) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 17181687998)) (node (node (lf 2214731785) (lf 981896878281670732) (lf 2214731785) (lf 2214731785)) (node (lf 26941189365801) (lf 981879282806980652) (lf 26941189365801) (lf 26941189365801)) (node (lf 1622166) (lf 127552476348424) (lf 1622166) (lf 1622166)) (lf 3244331)) (node (node (lf 102814874558611) (lf 8043555118842196099096) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638576050203) (lf 918844280247222324) (lf 34638576050203) (lf 34638576050203)) (node (lf 1859683) (lf 7010528444612839030810) (lf 1859683) (lf 1859683)) (lf 3514795)) (node (node (lf 106113677861009) (lf 864776894657396764) (lf 106113677861009) (lf 106113677861009)) (node (lf 9445602264933595480224) (lf 8412616119798322495546) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 129207851638955) (lf 7305703377987562766374) (lf 129207851638955) (lf 129207851638955)) (lf 774704907143184412))) (node (node (node (lf 106507) (lf 128652189450292) (lf 106507) (lf 106507)) (node (lf 8633913991695749628042) (lf 112155286732840) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15906480269) (lf 6051162634893771505672) (lf 15906480269) (lf 15906480269)) (lf 3383707)) (node (node (lf 7674638256168252833928) (lf 1117012562409111563) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 105564995960976) (lf 8412553061706957799468) (lf 105564995960976) (lf 105564995960976)) (node (lf 14899962010) (lf 6272640659568023879692) (lf 14899962010) (lf 14899962010)) (lf 3522871)) (node (node (lf 12684861595) (lf 7084369463003828371480) (lf 12684861595) (lf 12684861595)) (node (lf 846779546229620890) (lf 1026943867054456884) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 195719848542244) (lf 6493992592248802672672) (lf 195719848542244) (lf 195719848542244)) (lf 3285391)) (node (node (lf 11476967587) (lf 837755296490618908) (lf 11476967587) (lf 11476967587)) (node (lf 1679561) (lf 7527172407557188288576) (lf 1679561) (lf 1679561)) (node (lf 7449960495) (lf 127554489614374) (lf 7449960495) (lf 7449960495)) (lf 1116978477548142603))) (node (node (node (lf 112711552868493) (lf 1053942377691824182) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390243469) (lf 981886979388424232) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040730831) (lf 6272631650169745866760) (lf 16040730831) (lf 16040730831)) (lf 3260687)) (node (node (lf 10256524826167014998022) (lf 1053968765970890854) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 169328347856932) (lf 8265060173910305767468) (lf 169328347856932) (lf 169328347856932)) (node (lf 15101321435) (lf 7453178242589612261398) (lf 15101321435) (lf 15101321435)) (lf 3162439)) (node (node (lf 10805829787) (lf 8633913979596758794264) (lf 10805829787) (lf 10805829787)) (node (lf 106115691405487) (lf 8265006136212335362102) (lf 106115691405487) (lf 106115691405487)) (node (lf 131407277777095) (lf 1071984265401319456) (lf 131407277777095) (lf 131407277777095)) (lf 3539321)) (node (node (lf 55528088969221) (lf 8486322014807327686684) (lf 55528088969221) (lf 55528088969221)) (node (lf 8486430125394151096454) (lf 9150639008433912496192) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 24696717360) (lf 1071957878195994672) (lf 24696717360) (lf 24696717360)) (lf 125351036780555))))) (node (node (node (node (node (lf 155653) (lf 136347495235595) (lf 155653) (lf 155653)) (node (lf 125905692565667) (lf 8264979100320919928860) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933703852041) (lf 8633995070778330677320) (lf 48933703852041) (lf 48933703852041)) (node (lf 811059) (lf 909831590682116158) (lf 811059) (lf 811059))) (node (node (lf 7527046286980976582794) (lf 900822189384204346) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 6936768500368374268044) (lf 1026926274868150312) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040714439) (lf 7674584199774221926408) (lf 16040714439) (lf 16040714439)) (lf 3227927)) (node (node (lf 12282175639) (lf 1117021359777448042) (lf 12282175639) (lf 12282175639)) (node (lf 11437512784544503578662) (lf 9150566939844758159404) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101321423) (lf 6493992586751244533782) (lf 15101321423) (lf 15101321423)) (lf 3342663)) (node (node (lf 12819095707) (lf 8412580072309605793816) (lf 12819095707) (lf 12819095707)) (node (lf 12953575583) (lf 8265042165009354391606) (lf 12953575583) (lf 12953575583)) (node (lf 127008828350631) (lf 7674593222366639472676) (lf 127008828350631) (lf 127008828350631)) (lf 102263909990407))) (node (node (node (lf 1597587) (lf 1008900883859898412) (lf 1597587) (lf 1597587)) (node (lf 1035927981061849222) (lf 9150503880653881835548) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99740291233317385855918090) (lf 8486484170782192386124) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 140754200363192) (lf 1044949476047454278) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 1433735) (lf 1008911876090232843) (lf 1433735) (lf 1433735)) (node (lf 11879702699) (lf 1026943867054456872) (lf 11879702699) (lf 11879702699)) (node (lf 1008921229322191048) (lf 1044931879700398088) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3162407)) (node (node (lf 101715631349897) (lf 918817891967893528) (lf 101715631349897) (lf 101715631349897)) (node (lf 106115288719513) (lf 981886979388424244) (lf 106115288719513) (lf 106115288719513)) (node (lf 53332287299617) (lf 7453205266386399789082) (lf 53332287299617) (lf 53332287299617)) (lf 3342681)) (node (node (lf 87046201075363972919787536) (lf 9150566928849641881624) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 106115691389089) (lf 8486529194683838267446) (lf 106115691389089) (lf 106115691389089)) (node (lf 61030076604459) (lf 891813892295540772) (lf 61030076604459) (lf 61030076604459)) (lf 864774695634010119))) (node (node (node (lf 79790579942186610048679940) (lf 119856096297012) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 102816082665643) (lf 900814488306286632) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535388921869) (lf 9150639022727563657306) (lf 44535388921869) (lf 44535388921869)) (lf 2105537)) (node (node (lf 5436219409) (lf 1053954470104891403) (lf 5436219409) (lf 5436219409)) (node (lf 35737416605737) (lf 1116987273641361452) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526963769369) (lf 6272586616372495335436) (lf 66526963769369) (lf 66526963769369)) (lf 3457325)) (node (node (lf 8043492070650799079562) (lf 837753097467363352) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11584834533905444192282) (lf 1053952271081603124) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15772459235) (lf 7453277323980437848090) (lf 15772459235) (lf 15772459235)) (lf 3506533)) (node (node (lf 8264866511433774596240) (lf 1026906483658653724) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1630403) (lf 8412634134196832010298) (lf 1630403) (lf 1630403)) (node (lf 1071985919098699946) (lf 891813892429758502) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 864776894657298443))) (node (node (node (lf 1269899) (lf 864791188308672523) (lf 1269899) (lf 1269899)) (node (lf 26941055082509) (lf 128649974415400) (lf 26941055082509) (lf 26941055082509)) (node (lf 6376005711) (lf 6493929528659879837704) (lf 6376005711) (lf 6376005711)) (lf 3293449)) (node (node (lf 1466515) (lf 1053965465221333003) (lf 1466515) (lf 1466515)) (node (lf 3557187619) (lf 8265006130714777223212) (lf 3557187619) (lf 3557187619)) (node (lf 745549) (lf 765688908372852748) (lf 745549) (lf 745549)) (lf 3522875)) (node (node (lf 846764701413228684) (lf 8412535036313332006936) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12953559213) (lf 1053967664244621364) (lf 12953559213) (lf 12953559213)) (node (lf 15369789605) (lf 6494019613846566944800) (lf 15369789605) (lf 15369789605)) (lf 3457393)) (node (node (lf 15235080355) (lf 1008892084880834588) (lf 15235080355) (lf 15235080355)) (node (lf 1630279) (lf 9150485886046581620800) (lf 1630279) (lf 1630279)) (node (lf 16040943847) (lf 792726998811541546) (lf 16040943847) (lf 16040943847)) (lf 100059182333963)))) (node (node (node (node (lf 155659) (lf 819749693805658123) (lf 155659) (lf 155659)) (node (lf 125355869642914) (lf 8412580074508629049372) (lf 125355869642914) (lf 125355869642914)) (node (lf 15638012103) (lf 8486484168583169130568) (lf 15638012103) (lf 15638012103)) (node (lf 8121147495) (lf 108863999901766) (lf 8121147495) (lf 8121147495))) (node (node (lf 647179) (lf 1008908580441292858) (lf 647179) (lf 647179)) (node (lf 8707709974640019669132) (lf 1008916274136809512) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436448841) (lf 6494001586253917896712) (lf 5436448841) (lf 5436448841)) (lf 3490073)) (node (node (lf 1253401) (lf 6862891440528599253016) (lf 1253401) (lf 1253401)) (node (lf 101717107957927) (lf 9150593961442522431532) (lf 101717107957927) (lf 101717107957927)) (node (lf 14967070879) (lf 7453250300183650320406) (lf 14967070879) (lf 14967070879)) (lf 3195211)) (node (node (lf 14966841503) (lf 8265042148516679974936) (lf 14966841503) (lf 14966841503)) (node (lf 12819325103) (lf 8265060179407863906358) (lf 12819325103) (lf 12819325103)) (node (lf 1044962122311188646) (lf 7010528450110397169700) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 83565568262155))) (node (node (node (lf 2483101701) (lf 1053936877918584843) (lf 2483101701) (lf 2483101701)) (node (lf 26940786663433) (lf 8634058096983858167836) (lf 26940786663433) (lf 26940786663433)) (node (lf 129206375243971) (lf 8486511192379956658252) (lf 129206375243971) (lf 129206375243971)) (node (lf 17181802684) (lf 127557308186704) (lf 17181802684) (lf 17181802684))) (node (node (lf 1695919) (lf 981894679258415176) (lf 1695919) (lf 1695919)) (node (lf 11745452199) (lf 1117018059967332392) (lf 11745452199) (lf 11745452199)) (node (lf 1008921229322158224) (lf 936849886690279432) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3309863)) (node (node (lf 50031738724379) (lf 1035911484024356888) (lf 50031738724379) (lf 50031738724379)) (node (lf 105565532897432) (lf 900825483422728244) (lf 105565532897432) (lf 105565532897432)) (node (lf 141302345490593) (lf 828752501724708890) (lf 141302345490593) (lf 141302345490593)) (lf 3162463)) (node (node (lf 123708011454623) (lf 9150593950447406153752) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115288670369) (lf 9150639002936354357302) (lf 106115288670369) (lf 106115288670369)) (node (lf 1630361895557480490) (lf 7674737337554715590692) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 1026904284635267083))) (node (node (node (lf 110511187435657) (lf 123154631229492) (lf 110511187435657) (lf 110511187435657)) (node (lf 129205167038635) (lf 1026915279751708712) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912724082829) (lf 8634112177562782056544) (lf 114912724082829) (lf 114912724082829)) (lf 3195139)) (node (node (lf 14026940557) (lf 1008926169741606919) (lf 14026940557) (lf 14026940557)) (node (lf 4362477585) (lf 8043600165833586163756) (lf 4362477585) (lf 4362477585)) (node (lf 1794139) (lf 828750301761896460) (lf 1794139) (lf 1794139)) (lf 3309873)) (node (node (lf 18143888236557) (lf 981868287690702872) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911276715) (lf 1026932871938015284) (lf 105015911276715) (lf 105015911276715)) (node (lf 15504007363) (lf 127555698114586) (lf 15504007363) (lf 15504007363)) (lf 3424615)) (node (node (lf 8265006124671490523280) (lf 7527046286976412385308) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 15235342531) (lf 8412724206189379584058) (lf 15235342531) (lf 15235342531)) (node (lf 15906676941) (lf 999900283486847014) (lf 15906676941) (lf 15906676941)) (lf 981870490002604060))) (node (node (node (lf 42334217805837) (lf 981884783653765174) (lf 42334217805837) (lf 42334217805837)) (node (lf 1351104630041640972) (lf 918834384642424872) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7449731147) (lf 7453178234893030866952) (lf 7449731147) (lf 7449731147)) (lf 3244301)) (node (node (lf 10537345171) (lf 1117015862219309152) (lf 10537345171) (lf 10537345171)) (node (lf 12282388643) (lf 8043681230626878980140) (lf 12282388643) (lf 12282388643)) (node (lf 630813) (lf 1044931879968833548) (lf 630813) (lf 630813)) (lf 3375425)) (node (node (lf 6375612447) (lf 7084387477402337886232) (lf 6375612447) (lf 6375612447)) (node (lf 1564735) (lf 7379535399074901999670) (lf 1564735) (lf 1564735)) (node (lf 1062977070778040484) (lf 891813892027105312) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3252619)) (node (node (lf 1351717) (lf 1116978477548339228) (lf 1351717) (lf 1351717)) (node (lf 13490512067) (lf 8412697187890150195264) (lf 13490512067) (lf 13490512067)) (node (lf 16040911023) (lf 1044946175633473578) (lf 16040911023) (lf 16040911023)) (lf 105557411561483)))) (node (node (node (node (lf 548883) (lf 900814488306286599) (lf 548883) (lf 548883)) (node (lf 88858040197222780681601030) (lf 8265042150715703230492) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027399305) (lf 8486511190180933402696) (lf 14027399305) (lf 14027399305)) (node (lf 206716307161176) (lf 114361558040656) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1187979) (lf 1053944576715079738) (lf 1187979) (lf 1187979)) (node (lf 3288719399) (lf 1117002666804314152) (lf 3288719399) (lf 3288719399)) (node (lf 5436416017) (lf 747672310840082440) (lf 5436416017) (lf 5436416017)) (lf 3293467)) (node (node (lf 48930482233353) (lf 8412417942723020161048) (lf 48930482233353) (lf 48930482233353)) (node (lf 101717107859607) (lf 9150638997438796218412) (lf 101717107859607) (lf 101717107859607)) (node (lf 1826975) (lf 8781442895090918227990) (lf 1826975) (lf 1826975)) (lf 3211601)) (node (node (lf 35736342732825) (lf 9150485864056349065240) (lf 35736342732825) (lf 35736342732825)) (node (lf 7084410014100092207262) (lf 8412697182392592056374) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 136904835915977) (lf 1044928583044513828) (lf 136904835915977) (lf 136904835915977)) (lf 83566373568519))) (node (node (node (lf 319495) (lf 100064886702132) (lf 319495) (lf 319495)) (node (lf 1333091880732491784) (lf 9150593952646429409308) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 129207314768067) (lf 9150621000632472748108) (lf 129207314768067) (lf 129207314768067)) (lf 16040845503)) (node (node (lf 2214731789) (lf 1035937872303685643) (lf 2214731789) (lf 2214731789)) (node (lf 16040452263) (lf 864785690750517292) (lf 16040452263) (lf 16040452263)) (node (lf 14966907031) (lf 1044943974328483848) (lf 14966907031) (lf 14966907031)) (lf 3522857)) (node (node (lf 87421711769747) (lf 6715389545532692463640) (lf 87421711769747) (lf 87421711769747)) (node (lf 1116998273120780440) (lf 1026926274868150324) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 140752589668512) (lf 7453232287984164061210) (lf 140752589668512) (lf 140752589668512)) (lf 3318163)) (node (node (lf 106113677893777) (lf 85765396955164) (lf 106113677893777) (lf 106113677893777)) (node (lf 7121298999747529801888) (lf 7527172404258653405242) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 131407411962059) (lf 828755801064947750) (lf 131407411962059) (lf 131407411962059)) (lf 1116976279800709144))) (node (node (node (lf 109961364447366) (lf 126450682724363) (lf 109961364447366) (lf 109961364447366)) (node (lf 8633859947400709554314) (lf 102258474123304) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15906513101) (lf 9150639028225121796196) (lf 15906513101) (lf 15906513101)) (lf 3482023)) (node (node (lf 11879587985) (lf 1026940571136852058) (lf 11879587985) (lf 11879587985)) (node (lf 864788446912544912) (lf 7379535393577343860780) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12765570287405265141786) (lf 7674584201973245181964) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3473717)) (node (node (lf 10805813403) (lf 1053925882802372632) (lf 10805813403) (lf 10805813403)) (node (lf 855787295844221098) (lf 1035947767908483124) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 8634112179769926238370) (lf 8191264180520473935898) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3441003)) (node (node (lf 2886000675) (lf 8633850931400998748188) (lf 2886000675) (lf 2886000675)) (node (lf 1679555) (lf 9150611983537613340730) (lf 1679555) (lf 1679555)) (node (lf 1957999) (lf 7674737338654227218470) (lf 1957999) (lf 1957999)) (lf 1035913683047514123))) (node (node (node (lf 81000834017453136398098442) (lf 1026920779927552054) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 130304007577771) (lf 1035927976698888232) (lf 130304007577771) (lf 130304007577771)) (node (lf 14027448523) (lf 828750301493461000) (lf 14027448523) (lf 14027448523)) (lf 3162383)) (node (node (lf 10470228114) (lf 1117018059967332363) (lf 10470228114) (lf 10470228114)) (node (lf 837769598262853778) (lf 8633977040986658373676) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1576312652513787934) (lf 127552744783884) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3506497)) (node (node (lf 4228112407) (lf 8264979098121896673304) (lf 4228112407) (lf 4228112407)) (node (lf 96111964126363120197550110) (lf 7379562420672666271798) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 13208400242012120989734) (lf 127555698163744) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3449251)) (node (node (lf 55528357437477) (lf 8043600157037493141532) (lf 55528357437477) (lf 55528357437477)) (node (lf 15503794375) (lf 9150593972437638709312) (lf 15503794375) (lf 15503794375)) (node (lf 24696963120) (lf 909828291610361904) (lf 24696963120) (lf 24696963120)) (lf 123151745089547)))) (node (node (node (node (lf 1204363) (lf 981879282806915083) (lf 1204363) (lf 1204363)) (node (lf 127005875298467) (lf 9150485866255372320796) (lf 127005875298467) (lf 127005875298467)) (node (lf 58829174317131) (lf 9150620998433449492552) (lf 58829174317131) (lf 58829174317131)) (node (lf 141303956185273) (lf 127558248497246) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1695889) (lf 900825487919087680) (lf 1695889) (lf 1695889)) (node (lf 4228243499) (lf 1008926169741606952) (lf 4228243499) (lf 4228243499)) (node (lf 123709085556937) (lf 828759097586614280) (lf 123709085556937) (lf 123709085556937)) (lf 3244321)) (node (node (lf 12416393367) (lf 819738698689347608) (lf 12416393367) (lf 12416393367)) (node (lf 855785096552530070) (lf 1008906378532012084) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 53332689952801) (lf 1044949472826228758) (lf 53332689952801) (lf 53332689952801)) (lf 3178841)) (node (node (lf 53330676293657) (lf 9150503878454858579992) (lf 53330676293657) (lf 53330676293657)) (node (lf 175926223028256) (lf 8412724203990356328502) (lf 175926223028256) (lf 175926223028256)) (node (lf 128108541542600) (lf 7453277329477995986980) (lf 128108541542600) (lf 128108541542600)) (lf 819738698689216523))) (node (node (node (lf 1368199) (lf 109960491499572) (lf 1368199) (lf 1368199)) (node (lf 90067113590792198824411146) (lf 94561490010152) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8634058123378647646346) (lf 8634085152666482901082) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 140753462083774)) (node (node (lf 3288473609) (lf 1008918473160097803) (lf 3288473609) (lf 3288473609)) (node (lf 35737416622125) (lf 1008900880973856812) (lf 35737416622125) (lf 35737416622125)) (node (lf 14899789974) (lf 1071984263790706696) (lf 14899789974) (lf 14899789974)) (lf 3309867)) (node (node (lf 120407060603027) (lf 8264916047727113371672) (lf 120407060603027) (lf 120407060603027)) (node (lf 1414164371814629418) (lf 981894675969933364) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6913040483) (lf 7305676349792728727578) (lf 6913040483) (lf 6913040483)) (lf 3375461)) (node (node (lf 123705863905425) (lf 900805692213231644) (lf 123705863905425) (lf 123705863905425)) (node (lf 9445602264933327044768) (lf 8633977048683239768122) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1071986469458690250) (lf 792724799788285990) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 85765396856843))) (node (node (node (lf 221195) (lf 136347495333899) (lf 221195) (lf 221195)) (node (lf 1417261) (lf 119852807651368) (lf 1417261) (lf 1417261)) (node (lf 1062963875027697804) (lf 6272523563778688778248) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 3178761)) (node (node (lf 1204243) (lf 1117012563684425818) (lf 1204243) (lf 1204243)) (node (lf 105564995944592) (lf 8633913990591875072044) (lf 105564995944592) (lf 105564995944592)) (node (lf 122060489179290) (lf 828753600296828940) (lf 122060489179290) (lf 122060489179290)) (lf 3359035)) (node (node (lf 10805813389) (lf 7379517368183718068248) (lf 10805813389) (lf 10805813389)) (node (lf 855786745484361882) (lf 1035951066443415604) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 195719848542244) (lf 828752502127362080) (lf 195719848542244) (lf 195719848542244)) (lf 3342703)) (node (node (lf 12013838499) (lf 864776894657495068) (lf 12013838499) (lf 12013838499)) (node (lf 15369609417) (lf 8043681241621995257920) (lf 15369609417) (lf 15369609417)) (node (lf 7449927759) (lf 1071984265803972646) (lf 7449927759) (lf 7449927759)) (lf 1116978478823964700))) (node (node (node (lf 112711552966797) (lf 1116992771199516683) (lf 112711552966797) (lf 112711552966797)) (node (lf 130304007577765) (lf 1008908577555300392) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893198023) (lf 6493992579054663139336) (lf 13893198023) (lf 13893198023)) (lf 3293455)) (node (node (lf 10256632915856673923078) (lf 1117019159478976523) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 169328347856932) (lf 8265123224305089069100) (lf 169328347856932) (lf 169328347856932)) (node (lf 123710025195679) (lf 6051252714582900473878) (lf 123710025195679) (lf 123710025195679)) (lf 3211591)) (node (node (lf 10805829783) (lf 9150422813661565763608) (lf 10805829783) (lf 10805829783)) (node (lf 106115691405471) (lf 8412580088802280210486) (lf 106115691405471) (lf 106115691405471)) (node (lf 131407277777063) (lf 6272640672762163413028) (lf 131407277777063) (lf 131407277777063)) (lf 3187075)) (node (node (lf 29140078338053) (lf 8633895967397272535068) (lf 29140078338053) (lf 29140078338053)) (node (lf 1646665) (lf 8043699260418551283784) (lf 1646665) (lf 1646665)) (node (lf 974947) (lf 1044939578966261808) (lf 974947) (lf 974947)) (lf 125353654517800))))) (node (node (node (node (node (lf 286725) (lf 136348770959400) (lf 286725) (lf 286725)) (node (lf 11544076450) (lf 7379562406379015110684) (lf 11544076450) (lf 11544076450)) (node (lf 1477229061658452038) (lf 9150503904843137646664) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 1666396739890462770) (lf 104465953390654) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 139275) (lf 918836587893719098) (lf 139275) (lf 139275)) (node (lf 8707709976289488486564) (lf 1116998268757737512) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040845519) (lf 738665111585325064) (lf 16040845519) (lf 16040845519)) (lf 3277079)) (node (node (lf 12282159251) (lf 702645107438092312) (lf 12282159251) (lf 12282159251)) (node (lf 11437512784544503578646) (lf 8412724198492798189612) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101321375) (lf 738672808166719510) (lf 15101321375) (lf 15101321375)) (lf 3457353)) (node (node (lf 14966579355) (lf 9150449835259330035736) (lf 14966579355) (lf 14966579355)) (node (lf 105015911309487) (lf 8633977046484216512566) (lf 105015911309487) (lf 105015911309487)) (node (lf 131407143297191) (lf 747687704002871332) (lf 131407143297191) (lf 131407143297191)) (lf 702645106632753159))) (node (node (node (lf 1597603) (lf 1026915279751708679) (lf 1597603) (lf 1597603)) (node (lf 1035927981531652230) (lf 8265123215508996046876) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 120410416455883) (lf 8634058123372137234508) (lf 120410416455883) (lf 120410416455883)) (node (lf 2105581) (lf 127556637098054) (lf 2105581) (lf 2105581))) (node (node (lf 1695879) (lf 1026926274868150283) (lf 1695879) (lf 1695879)) (node (lf 11879702695) (lf 1053965465221333032) (lf 11879702695) (lf 11879702695)) (node (lf 8265082710607389065360) (lf 8781442887394336833544) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3211559)) (node (node (lf 828750302635278472) (lf 981868287690604568) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 136902151184567) (lf 1008908577555300404) (lf 136902151184567) (lf 136902151184567)) (node (lf 12986944728738332016672) (lf 6125057707475405668378) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3391835)) (node (node (lf 106113677910173) (lf 8412724187497681911832) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115691323553) (lf 8634103147273783115830) (lf 106115691323553) (lf 106115691323553)) (node (lf 1630363545429098570) (lf 936849888569327652) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 900803497686532120))) (node (node (node (lf 79791760533807327459983364) (lf 123151745187847) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 129204361732267) (lf 918828887084204072) (lf 129204361732267) (lf 129204361732267)) (node (lf 1495239061920104460) (lf 8486529217773582450784) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 17249018081)) (node (node (lf 9731940489) (lf 1053954472319729740) (lf 9731940489) (lf 9731940489)) (node (lf 3288703017) (lf 7084369473998944649260) (lf 3288703017) (lf 3288703017)) (node (lf 66526426767385) (lf 6493947545257412608012) (lf 66526426767385) (lf 66526426767385)) (lf 3522861)) (node (node (lf 8043618172539944263818) (lf 864774695634239512) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105016045559987) (lf 1117002666804314164) (lf 105016045559987) (lf 105016045559987)) (node (lf 15369789635) (lf 855785094605422618) (lf 15369789635) (lf 15369789635)) (lf 3539301)) (node (node (lf 8265006124671624773784) (lf 774704901304713244) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1663171) (lf 8265123232001670463546) (lf 1663171) (lf 1663171)) (node (lf 15906726117) (lf 909828290939273254) (lf 15906726117) (lf 15906726117)) (lf 900805692213133323))) (node (node (node (lf 1400971) (lf 900819985864507403) (lf 1400971) (lf 1400971)) (node (lf 11068262641749675245580) (lf 136347495333928) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 7449747535) (lf 828744803935240200) (lf 7449747535) (lf 7449747535)) (lf 3326217)) (node (node (lf 10403111059) (lf 1053965467436007520) (lf 10403111059) (lf 10403111059)) (node (lf 3557187603) (lf 8412580083304722071596) (lf 3557187603) (lf 3557187603)) (node (lf 745501) (lf 1044928581433901068) (lf 745501) (lf 745501)) (lf 3244351)) (node (node (lf 2214846491) (lf 8486322012608304431128) (lf 2214846491) (lf 2214846491)) (node (lf 12953559197) (lf 1117018059967332404) (lf 12953559197) (lf 12953559197)) (node (lf 15906709733) (lf 828759099197227040) (lf 15906709733) (lf 15906709733)) (lf 3482023)) (node (node (lf 12013887651) (lf 1026906483658752028) (lf 12013887651) (lf 12013887651)) (node (lf 12027628456416746422278) (lf 8043699256020504772672) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 16040943823) (lf 1044931881982099498) (lf 16040943823) (lf 16040943823)) (lf 100064886702120)))) (node (node (node (node (lf 286731) (lf 837764092583575563) (lf 286731) (lf 286731)) (node (lf 15302230181) (lf 9150449837458353291292) (lf 15302230181) (lf 15302230181)) (node (lf 13490512009) (lf 8634058121173113978952) (lf 13490512009) (lf 13490512009)) (node (lf 8121147447) (lf 127556637884486) (lf 8121147447) (lf 8121147447))) (node (node (lf 385055) (lf 1026922976333217803) (lf 385055) (lf 385055)) (node (lf 8707709976289488437388) (lf 1026930672914726952) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6510223437) (lf 828753600028393480) (lf 6510223437) (lf 6510223437)) (lf 3162395)) (node (node (lf 18143619768329) (lf 7379400274593406222360) (lf 18143619768329) (lf 18143619768329)) (node (lf 101717107957911) (lf 8486529189186280128556) (lf 101717107957911) (lf 101717107957911)) (node (lf 14967070927) (lf 7305703369191469744150) (lf 14967070927) (lf 14967070927)) (lf 3391821)) (node (node (lf 1318945) (lf 8412616101106624823320) (lf 1318945) (lf 1318945)) (node (lf 12819325087) (lf 8412634131997808754742) (lf 12819325087) (lf 12819325087)) (node (lf 1071983720075411622) (lf 7453250307880231714852) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 83572212170776))) (node (node (node (lf 2483134469) (lf 1116987273641295883) (lf 2483134469) (lf 2483134469)) (node (lf 26940786647049) (lf 9150566931048665137180) (lf 26940786647049) (lf 26940786647049)) (node (lf 129207314784459) (lf 8634085144969901506636) (lf 129207314784459) (lf 129207314784459)) (lf 17248936159)) (node (node (lf 7600842271574581133446) (lf 1008916274136809479) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819226795) (lf 1117019159478976552) (lf 12819226795) (lf 12819226795)) (node (lf 1008921229187940496) (lf 101164197281800) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3408169)) (node (node (lf 50031738740763) (lf 1053925882802274328) (lf 50031738740763) (lf 50031738740763)) (node (lf 136352328261814) (lf 918839882200645684) (lf 136352328261814) (lf 136352328261814)) (node (lf 141302345375905) (lf 7453223280784909303834) (lf 141302345375905) (lf 141302345375905)) (lf 3211615)) (node (node (lf 88521223381137) (lf 9150611964845915668504) (lf 88521223381137) (lf 88521223381137)) (node (lf 141300197695665) (lf 7379562422871689527354) (lf 141300197695665) (lf 141300197695665)) (node (lf 131407546245323) (lf 936838888352776228) (lf 131407546245323) (lf 131407546245323)) (lf 1026904287253135384))) (node (node (node (lf 83572548509830) (lf 125351036878855) (lf 83572548509830) (lf 83572548509830)) (node (lf 102816082649251) (lf 1053936877918584872) (lf 102816082649251) (lf 102816082649251)) (node (lf 15906480331) (lf 9150621011627589025888) (lf 15906480331) (lf 15906480331)) (lf 3252619)) (node (node (lf 10805715081) (lf 1008926169741606923) (lf 10805715081) (lf 10805715081)) (node (lf 91880723694654925561987088) (lf 8264961094718503436332) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 6107586635) (lf 6493992581253686394892) (lf 6107586635) (lf 6107586635)) (lf 3375413)) (node (node (lf 2214830107) (lf 1008889885857579032) (lf 2214830107) (lf 2214830107)) (node (lf 105015911276699) (lf 1053954470104891444) (lf 105015911276699) (lf 105015911276699)) (node (lf 15504007331) (lf 7453340374375221149722) (lf 15504007331) (lf 15504007331)) (lf 3457383)) (node (node (lf 1335331) (lf 8043555121041219354652) (lf 1335331) (lf 1335331)) (node (lf 15235375299) (lf 8486511182484352008250) (lf 15235375299) (lf 15235375299)) (node (lf 15906676909) (lf 127555698212902) (lf 15906676909) (lf 15906676909)) (lf 1008892084880637963))) (node (node (node (lf 80999653353768227677749252) (lf 1008906378532012043) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1351106279510409228) (lf 981884780365135912) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6375989319) (lf 6051252706886319079432) (lf 6375989319) (lf 6375989319)) (lf 3260685)) (node (node (lf 1253523) (lf 1035953265466703883) (lf 1253523) (lf 1253523)) (node (lf 12282388627) (lf 8265042159511796252716) (lf 12282388627) (lf 12282388627)) (node (lf 1826911) (lf 855785093665898508) (lf 1826911) (lf 1826911)) (lf 3408193)) (node (node (lf 2080595991) (lf 7379535382582227583000) (lf 2080595991) (lf 2080595991)) (node (lf 35738356244535) (lf 8264979114614571089974) (lf 35738356244535) (lf 35738356244535)) (node (lf 1892455) (lf 909828290536620064) (lf 1892455) (lf 1892455)) (lf 3375481)) (node (node (lf 55528894275619) (lf 7084369465202851627036) (lf 55528894275619) (lf 55528894275619)) (node (lf 127007083520195) (lf 8634058116775067467840) (lf 127007083520195) (lf 127007083520195)) (node (lf 1076488969238724782) (lf 936842186887659562) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 112159514787880)))) (node (node (node (node (lf 548899) (lf 900814488306286603) (lf 548899) (lf 548899)) (node (lf 88859811084653856798556166) (lf 8412616103305648078876) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638012041) (lf 8634085142770878251080) (lf 15638012041) (lf 15638012041)) (node (lf 25233924214) (lf 999913478834339920) (lf 25233924214) (lf 25233924214))) (node (node (lf 1187975) (lf 1116994970222805003) (lf 1187975) (lf 1187975)) (node (lf 4228259887) (lf 981896874993221672) (lf 4228259887) (lf 4228259887)) (node (lf 101553310987325458780586000) (lf 1044926382142177288) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3440925)) (node (node (lf 1261056276323049480) (lf 9150287705672744402968) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 105015642841239) (lf 864791188308672564) (lf 105015642841239) (lf 105015642841239)) (node (lf 1843297) (lf 936849887629803542) (lf 1843297) (lf 1843297)) (lf 3244369)) (node (node (lf 53328528777241) (lf 8043699234030272217112) (lf 53328528777241) (lf 53328528777241)) (node (lf 1581121) (lf 8486484158687564480566) (lf 1581121) (lf 1581121)) (node (lf 136904835899593) (lf 828759099465662500) (lf 136904835899593) (lf 136904835899593)) (lf 83566373568523))) (node (node (node (lf 581639) (lf 102263909990452) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 9150611967044938924060) (lf 1400875) (lf 1400875)) (node (lf 8043708269824413548682) (lf 9150639015030982262860) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 17181819102)) (node (node (lf 3288473613) (lf 1117002668079775816) (lf 3288473613) (lf 3288473613)) (node (lf 16040583343) (lf 900814488306352172) (lf 16040583343) (lf 16040583343)) (node (lf 1818822) (lf 936823495189987336) (lf 1818822) (lf 1818822)) (lf 3162411)) (node (node (lf 102815008792731) (lf 6862963498122637312024) (lf 102815008792731) (lf 102815008792731)) (node (lf 136352328261784) (lf 1053947873035026484) (lf 136352328261784) (lf 136352328261784)) (node (lf 1153045214564843680) (lf 6494019610548032061466) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3342687)) (node (node (lf 123705863938193) (lf 819740897712603164) (lf 123705863938193) (lf 123705863938193)) (node (lf 9445602264933595545776) (lf 8043681238323460374586) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 131407411962027) (lf 7453250308979743342630) (lf 131407411962027) (lf 131407411962027)) (lf 85771235426332))) (node (node (node (lf 900803498022609030) (lf 126453166161972) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 8633913991695816810634) (lf 105557411659816) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14027432077) (lf 9150639029324633423974) (lf 14027432077) (lf 14027432077)) (lf 3514795)) (node (node (lf 14027071633) (lf 1035947767908483083) (lf 14027071633) (lf 14027071633)) (node (lf 105564995961004) (lf 7527109346167288709164) (lf 105564995961004) (lf 105564995961004)) (node (lf 122610245001371) (lf 738667310608580620) (lf 122610245001371) (lf 122610245001371)) (lf 3522869)) (node (node (lf 88521223397517) (lf 1116976278525083672) (lf 88521223397517) (lf 88521223397517)) (node (lf 855787295844221082) (lf 1053962166686400564) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1876069) (lf 127553684307994) (lf 1876069) (lf 1876069)) (lf 3457387)) (node (node (lf 3422871587) (lf 9150359765465805717532) (lf 3422871587) (lf 3422871587)) (node (lf 15369609411) (lf 9150620990736868098106) (lf 15369609411) (lf 15369609411)) (node (lf 7449960551) (lf 936839987864404006) (lf 7449960551) (lf 7449960551)) (lf 1053928081825431563))) (node (node (node (lf 95118293082253) (lf 1035927979182309430) (lf 95118293082253) (lf 95118293082253)) (node (lf 95119232770189) (lf 1053942375476805672) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448519) (lf 1044923083607244808) (lf 14027448519) (lf 14027448519)) (lf 3211535)) (node (node (lf 1237015) (lf 1117018061242564708) (lf 1237015) (lf 1237015)) (node (lf 169328347856932) (lf 9150485875051465343020) (lf 169328347856932) (lf 169328347856932)) (node (lf 15101321435) (lf 6051225692985136201750) (lf 15101321435) (lf 15101321435)) (lf 3522881)) (node (node (lf 6375596055) (lf 8412553050711841521688) (lf 6375596055) (lf 6375596055)) (node (lf 11732412989545260630046) (lf 7527136373262611120182) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 131407277777123) (lf 1044949473497317408) (lf 131407277777123) (lf 131407277777123)) (lf 3473785)) (node (node (lf 29139809902597) (lf 8264961085922410414108) (lf 29139809902597) (lf 29139809902597)) (node (lf 15503777987) (lf 9150611986836148224064) (lf 15503777987) (lf 15503777987)) (node (lf 202317522141232) (lf 101166881636400) (lf 202317522141232) (lf 202317522141232)) (lf 123154631229480)))) (node (node (node (node (lf 1335435) (lf 981879286095626284) (lf 1335435) (lf 1335435)) (node (lf 127005875364007) (lf 8043699236229295472668) (lf 127005875364007) (lf 127005875364007)) (node (lf 58829979623499) (lf 9150639012831959007304) (lf 58829979623499) (lf 58829979623499)) (node (lf 17181909224) (lf 130857454469230) (lf 17181909224) (lf 17181909224))) (node (node (lf 1302667) (lf 981890277923356683) (lf 1302667) (lf 1302667)) (node (lf 7449468971) (lf 1026940568519524392) (lf 7449468971) (lf 7449468971)) (node (lf 114912724066449) (lf 7305703361494888349704) (lf 114912724066449) (lf 114912724066449)) (lf 3277089)) (node (node (lf 10805780617) (lf 837753097467265048) (lf 10805780617) (lf 10805780617)) (node (lf 828762948696850582) (lf 1026920777309929524) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 6510288977) (lf 127553415872534) (lf 6510288977) (lf 6510288977)) (lf 3227993)) (node (node (lf 53330676293649) (lf 8265123213309972791320) (lf 53330676293649) (lf 53330676293649)) (node (lf 175926222913568) (lf 8486511180285328752694) (lf 175926222913568) (lf 175926222913568)) (node (lf 136355080093896) (lf 7674638258362913259556) (lf 136355080093896) (lf 136355080093896)) (lf 837753097467133959))) (node (node (node (lf 1630343) (lf 112155286732811) (lf 1630343) (lf 1630343)) (node (lf 90068884478223274941366282) (lf 819749693805658152) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8634058124478159274122) (lf 9150593986731289870426) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 15973728446)) (node (node (lf 5435957257) (lf 1008918476045942860) (lf 5435957257) (lf 5435957257)) (node (lf 35737416622121) (lf 1026915279751774252) (lf 35737416622121) (lf 35737416622121)) (node (lf 14899789974) (lf 6272568601973985820684) (lf 14899789974) (lf 14899789974)) (lf 3375405)) (node (node (lf 120409073885339) (lf 8412490000317058220056) (lf 120409073885339) (lf 120409073885339)) (node (lf 1414164371814629402) (lf 1008916274136809524) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 7181475939) (lf 7453250302382673575962) (lf 7181475939) (lf 7181475939)) (lf 3391845)) (node (node (lf 123708011454617) (lf 918820090991149084) (lf 123708011454617) (lf 123708011454617)) (node (lf 9445602263833815416992) (lf 9150485882748046737466) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1071986469458690218) (lf 1044931881713664038) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 85771235524636))) (node (node (node (lf 352267) (lf 136348770959412) (lf 352267) (lf 352267)) (node (lf 26941055131685) (lf 123151745187880) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 6493884492663606050824) (lf 1695823) (lf 1695823)) (lf 3211529)) (node (node (lf 1812127763) (lf 1026943867054456843) (lf 1812127763) (lf 1812127763)) (node (lf 1466419) (lf 7379562415175108132908) (lf 1466419) (lf 1466419)) (node (lf 14698496154) (lf 828755799320117260) (lf 14698496154) (lf 14698496154)) (lf 3391803)) (node (node (lf 12684894365) (lf 7527091320773662916632) (lf 12684894365) (lf 12684894365)) (node (lf 12953559227) (lf 1053965465221333044) (lf 12953559227) (lf 12953559227)) (node (lf 23891583012) (lf 738678305724858400) (lf 23891583012) (lf 23891583012)) (lf 3375473)) (node (node (lf 15235063971) (lf 900805692213329948) (lf 15235063971) (lf 15235063971)) (node (lf 1876169) (lf 8265042170506912530496) (lf 1876169) (lf 1876169)) (node (lf 7449927727) (lf 828759099868315690) (lf 7449927727) (lf 7449927727)) (lf 94567328481320))) (node (node (node (lf 774704907479523466) (lf 1116992772475125814) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 130304007577741) (lf 1026922976333217832) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966972619) (lf 828752500516749320) (lf 14966972619) (lf 14966972619)) (lf 3326223)) (node (node (lf 10256632915856606773254) (lf 1117019160754192486) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 20669964324) (lf 8412697176895033917484) (lf 20669964324) (lf 20669964324)) (node (lf 15101321423) (lf 828750302432985110) (lf 15101321423) (lf 15101321423)) (lf 3227975)) (node (node (lf 12819112095) (lf 7379562404179991855128) (lf 12819112095) (lf 12819112095)) (node (lf 12953575611) (lf 8633941017687197483062) (lf 12953575611) (lf 12953575611)) (node (lf 128108608413863) (lf 6494001601647080685604) (lf 128108608413863) (lf 128108608413863)) (lf 3219847)) (node (node (lf 55528894341157) (lf 7379535384781250838556) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933703852103) (lf 8265060189303468556360) (lf 48933703852103) (lf 48933703852103)) (node (lf 974931) (lf 1044949474571059248) (lf 974931) (lf 974931)) (lf 126450682626059))))))
set_option maxRecDepth 524288 in
private def p29847 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bac39b47258dd61c9238dc6eb0e351c863ad87208d3f1d6c34f46a38efe1a8a793c0351e4d3d060638ecc9d13019c74444af80ce12ba166c067059939a606b8e68886f01a421b408380c6020a110c03d044110e60348438887b01a421e4225807a0892111c03d0445089e01e822684b7019c12d425380ce094a12ac06704a9095e03382569c8b019c722425980ce0962724c0671c910fee01f83fa821700ec08540578072015a040c063010102160318084828b01940a2414380ca050a78ec11d1e393cfe321862c9e7b17343164f21822a068275fc17d0076046475f4ed18a4a10147904eb18aa200a239ac6d50d8b1d9c36246c9876218b42e682088d731b2435c46e9818e00e476846e7821a0cb2354c7350dd10a56150803502e20a5475883bd8d521db437343b5877a18a41da468f8efa1a3a79dc05b016e0994017806e9e73038c0144f3783f2390a399c17d015d19ee1fa84ba8127024c33d875b0e6613c2723c0671c8d014e01c80529e6b120c2c74f338cf6024a798c0d91e5f11e40574edb9db601ca027c11b009d3cb624284be9e571bec32e4f298ed21be437b839e9e4f0a6c758470d8efe1c32792c067054a02ba21dc06908753c8e06a81c4887f01a421f4f2180963bae77581a49da7027405682d8800f0c0c0034ebd805601ca75ac09d05b519e604986790cc2012233fc67f012503ee018810f01f51dae04c80a905b119d633a80928d5b3ad410b46078f021dac3034375806208ac0168044852b0cec1ba4013821e02ec1168295000f00c476987350d5a085400980071d793b4e01886650d123b4a763c031021e03f2761c0931d860692326c09901520b6a00cc01901263b1c32646bd8e6a1af2765c0671d951a560b8805d0d293c7e0ed828a9e3b038477947058dd61c1278dc15d1cfd1a561ba81310dd21cd434a4edb9db6024a78cc1db040d19de33b809285ab032c16a4f1782420cda78ac6610cd908f619d823c9e27017c11e4f1184621acc3bb4e9d858a0e7a358ce9d0d613c3e37b861b0df21dea36fc7810dbd3a96342869c85fb3a9417e4f0d81aa0b6a785c71b0dd619ca338c6bd0e6a19c203fc063019609ec03f4f09837e14e2783c7730de13c1636a86b38ece1aca773c2e303e23b9a393c7810e4d3c0e34286ba9e030b2c1cd47738eea1dca33ec67d01253bfe17182f88dbb0b8c19f465b8736196c36e4efd83720eea77dc2e305ed1a0606486809df31b743c1876f0c2d3bde23d80ae9deb031c76c4ef380760624189810a9de30b8c7734eef847e024c76386b88d6f1df435b4eed8eda1aa2775c69d0cc31db43304ee9806603ea327c0330c9d3b9e17b8e9b067d3b963c186dc9dc70bdc770cea50c2d19ae3bf866a9dab017c01a81d51daa08fc3538edf8efe1ae276ec1b9077d3b6e33a877d0cd13b66031807e9daf19e404946ff8eda1bfa76ac1d5042d3b4e022800501f11b263bf86c88d9b1b3404946858eda1a12366c6850eda19e2327c0930cf2193c34280fe8ca31944366468180c6057403f41fb8efa1a020f9c1f303f607dc55f4ed1821a013a767c033005a02ec0878eb9808a1d9604987650cb91a4e3ad86928d4b3ae43524ecd8072013a348c77f0d213b2e0ed825a8df71df437d4ec9812619e432786ff07cd3b1e3bf86769d8b1a640d04ec38eca1a620a3c065028d3b0604986790c9e1a1407d4ebf81c2042a75ec0f9008a3aee3408eb98efa1972759c0671d6539be0348e6e9d6f194435647538f021d4a75ac6ad0126194433e4eb3855e095a0a4c06502913ac60ea82148293039c0a447658efa19d202ac03900a9195632a87649d5f034416c4ead80ca0522755c3e509751b6e192810505da0c7232cc6590db53a6e74d86dc83c7078c0f2860a9d0f0d9c7434ea98b2a187a753c105063d3a4e74986dc9d4b1dc4368c7810da1194e3b986530de20e6a751c649064e1882376ce710051196e32d86ec9d4306741ce4e9f8dda1b663c186d89d3b194c3784e9b8f061b3a74cc2e105f13a5e2718afe9d2b0b8410983048d1b03ac30546578cae1a32749c7830edd3a460dc85389d1f0d5c1ac82f104a93a36745860a8d2f1a5c369c7750da53a2e01180250aa93a260f482b104a93a1e0da807902c90b36157825283370b340cd839e895f0ab412a44a5894a02742574e8586ae0d6c03381db055e0952741c03901a2013a72ec3cb1cb93a06034847d079610fa73fc1191cfb038407a46258c8e189273dc36106b539e63228e7786ca18b265ac3ff1969014601c80cf023e0142343c75b0d0d39d61fd8e738af2182a053c0a3014e00a2738c1dd03be182a737c47f087d39b609080f49cd71924312472d819e00e4092804e839b1df439641c7839a02640e34e698a56399e23c84ac9ccb02a40e44e63807203440294e618072105c0294e5f892e1bec3be87129cbb01a423e84369cb714bc31645298a5218b272cc64b0c59394603483c71ca1395e23b803f08160f141fd4e558072034c20a80529ca700e4069841500a139462248475086d393e30784c50c3139361b4862c9c970d9c3164e498b62391e15882569c8b07841294e438c2e156c720c7710e7f1e0439f4e3f8ba218b271ec49b094602ba71dc4c10c3538e630786189c6f0b242fd4e3585d20dbc19e4e33859209a2718c213046138be24684931861) (ReplayFast.packedGroup 6 0xdbc7c6888ca0770ab40f08222a0630a9c8185039820a12e425d84831f2540de0f381e90c1540d631482f12067182c0f4835aa0630764111502f9fba0da40404f93878a3e4a816c4db087d40ae030846b0ce940a608980fca04f05fc057502581aa0604057502388ee12a2810c1db04a50aa60bf82a9074e0e5280fc55f1c82185a212c03b0849407629f855ca0374054057806506b51be637c83349f7b3ef42d450198bea405e32a87768df305fc37c4fb19f620f9a7dcc5c50b9210da37cc1cb0c8e19a61968620884b00fc25e4243890a18da097c02b088a01c2005c46d0b4a0a7c05c844500e219a435b86f90846109400580171f7204bc121501580ce0abc05750138b9216fa808c0eb069e142c756500f8a0212e2806c0eb1d593b060198ec0a01715a41054f1383a6098c78950098c8618da803c54d0c15401616983650ba201ec14546b985260b3c35c8f12a0070a4c0e9825f047d3f9623e8fe48d9b05a436680fca00306141a882af07293ffe1b6823706a93ff613f82dd8196020a16bc2dd01360b5a7fdc6d30de10a06143828105153fe61bc82eb06a93fde1df8f770a713fd629e855a9fe71d2439e4ff18c9218b27f7c0e302853fb6323861e9fd7165c30f4fe9819a12aa7f3c649065618827f2c3cb07f53f8e2e7862c9fc319542fd4fdf8d821d827eec0cd01053f6e0c785349fb318142ac4fd780b6017c7e94fd58ea21afa7e7c13f1f8b10bc26f4f07885e3e8a47ec4f709b523be37086d31dfd238e082831c91af093473d48c38a8a16f245ac1b907711f5608284b886831f54370871f0ee60d0432088fd0c86238c27488c307c20f6c47788b5098218542fe8558915315242a380288fab1f54454850b11ad1f563ea88d711530d0432184e311c51f561a0864311c6017402f84eb0faa136c09f8fc4912304fc26d45ab80c2017c2d5485586c218b2415cf0707391ffe0db81a9015d0d0642a88e30a02017402f8fcf0ffe235c7e888c309da1f5426d813f11220d0442a88e30a023f3c3ff88d71fa2230c26c84ed0faa1b8c362882b0c5a16bc31b482b80b6017c1b38369115220ac7e9c2c904d53f4621784d88fff017402d805f09ce13943ea88c30b921ffa7e7c85511c618ec31b82b70bde11ec2984fcd856e17ba1a0c3411f970db431d4fc9856e18ea47cc24d0b7d215647c805d00b6017c27587d50fff18b41b4836310aa20ac44882e306861b8c362826d03e21ffa7e3c24d06a93f1644888551f870b8c1a14fc183b609527dfc06100be3eea47cc06100b6017c27488c30ba217242e6882b11f223bc29f85ad0eb21b1c13681f50ffd3ef63b987549f7714fc2d64703890217ba10bc0350e061bfc75b8ed7001e085a7dcc06108da19d27dbc063019202ba7dace8706ce02bc03181648dfb19ac37e4f2f8302035c7974fb38a9616f27d8cf2b008d3ebe1558fad88f617ba7d5c50909b13ea60c180e702853dce0378f7303413e9e0c18fa5823a042a7d1c4f709b13e86071817b02aa050a7b7c5c71edd3e7e26c81469f3b01f40b24eb18aa63ac27cdc5810c153e662aa860a9f2f140429843cd879a182a1bac47707f508560e883750d4a08527cac0d905b53df606a8f7c9f2710341fd4f9188ca19d27c7c5690b413e3632185010c753e2e78a80709f13038408e80f49f0f062c0854f858b92170a7c1ce9f07353e060688f5a8e6700ec3994f0d874e0aa47864f7f8c8a18e27bec3a705b53dee0c6839482630cec0b881309ef30df40574f77855206347984f758a4a125a7b9c66b0d353dc618b860a9edf15142e14f6d85c60cf27b5cefb1d360cf27b4c65d03f60a227b3c2f71ecb1b44377839a9ec739c410544a788ee129a140c283050218b27b0c02707c53d7e00483e69e9717247a54ea59d4a3ba2762c6751d893d760a580f49eb7048c76647838f06012a7acce7104193d5e33080489eab12147a9c3c507f51dfe3bf86ba9ea30e5415b86369ceb0c4c73a4f4f83123d36070810a851305bc06f8ee8850b0a2431582849e97081c0ef85c29e931c4c24b4f478b9218b27a2c3c507c53d0e066845701053bb623186749db7172c1454ed58792182a768c28308b6020a767c1730ce93af632086209ceb3bcc074835b072a0adc65ac6430a0218da3c1c65d0f0307ec77446ab8db21b3a08fc0cf023e3b3207fc6ab0d0e03fa3bfceed1e4d1df606f80fe8eeb00c4768476d80b63b6a356c0350d591d9e01f8e748ebb05a4767423d80be08f207dc16901f5004e0b480128eb7016c75e474d85363b523a0c405196901260188048808b00c402240478062011a025c031009504c602e8130842b00d410a407380b601ca11fc05f047d04ce02e813280df016c037442380c2108a1f3c03707cd0fae01b83ea87d300dc1f44219806a086210dc0350435085e01a821681ff00cc07f40fd806603f207cc03301f110860308420884b0184212407180b601c203ac05b00e9090e02f82428483017c120404f8076013a39dc7750e991c7e3ba87408e1f1e0438746c18f021b02385c76d0e3d19d63be86748df31df438546f78df21bda372c6f90dc91b5e37c86d68d8f1be436346b58df21ad239cc73b0e711c4639d87108e131cec38447578ece1d5a3a7c7670e9d1c1e3b387068e871d9c3a147518f061d423a4c7830e911bae375875c8e6f)) (q (ReplayFast.packedGroup 6 0xebc3ec8fe310c61f0427384e110d9218e00f88768fb3007c43187d910ef082c69347d990ee17442e587d909c213b427388ba8fb3183c3e987d911cf185c29f88d98ee2231e39f855890ef0d940318067003e082c146486390820ebc1b28fe290830d9441bc06300ce0a2c14285cf1ad91fde2ad87f38e861b523e1c7c309c2139c44547ef85c21b2617d86d70ef61eda1d0c28119ee0e8436488628fd703cc19947e786ce018c03287f68f6f183c30b46c98fd6183c41b81f105c23b8a355c6d31df50eae307860d10ed0e8607b828120a209740348067003e0e841d683a50e5a1aac364823b0fe6414c1d582088d93028400f822100ce019467c8d311a6e34ec63583030d911aae82886ab037e0cca364c22d0fcd0eae7b787d9075601a4033801f04121b247b784ed118d1aae1d583b1074a0eb4050801f04420974034806300ce081c66087ef0f6e0cec3558f6f108232023f7c4eb10e11ede12e801f040e018c03388e7108218b42e687ef00da336c65f830319c10e8607b828119ee414446c83a11986331c67787b7025a138481e47b780ce1f043db87d10c1e0b1c30b8d650eee148c7f04cc784ba028404a904d0d560b6466346ab84761aaa663c4e100d2019c7b78cc7199e1724322862c999f1f2c09688ba998f139466788d48d5713843554cc384ba007c6618cef0fe6081c8294cc38142097404a806300ce0194662904d1a52099416c8d368743018c03380650752330c1d090550fe7018c032826304be331a1d0c3a107521fcc6604cc387420ea4660825d003e081c82987f3825a1fca660c25d003e081c050822100c6019c3e087b70f7e07c482988e70676320666982611b3123661408cf720a223643e087b70f7e183c0f88ee11df5236646c80f709ce1fce12e801f040e0ea41d080a1044202547ad84e110da1fcc6818844908321040f881ff0ff921063f181f510a51fbe3f781f1108123661408cf720a2192c46c862c98b301a403284fb09b9236627080951eb6007c12e820701420884031806519021f043f3886d025a2364434806d18b2330246cc7e70142007c110825d012a17342e4887505b22362640c4e1012a3d6c00f825d040e192c6408cc319de333c3e587ef117604b40fa9052999f018c27287cd0fe601b416381f5199d330e00f825d040e02547ad84e101420b64640806900c6019c03283bb06da330c7b788c10fa61ff446a806d025a0b1c6634cc380c601946c5823b0fb2200c46386ab00da414c62cccc3045631626c5c2e90c1e3be419e4d838ee6185a640c25d014202542e685c905b2320446c8d7d8fa6139c46a4c818f6e139c3f948d980ce07d482986ab0476362c63d822d1af91aae35587d88fef06e40b2428181ee028404a806900ce007c324832b1d9a088482c836710220eb41d281b920ba1fdc41b87e30502081c40588d903ea214c7b7885b047618b442680a3012a019c2e688410956123c1638de291b3019c6404281875a0d9c03388d905011fde1b3881103720eb432484e10c5a1fdc46c881f09c6209246cc01f1a4e173c10547f785c2007c12e820705f21b543a187f711b1340e03381f11903414c473833b1b0632041168d9891cf363468183031af91fde034806709ca138c44687f7117e07c42e4905311ce134411d8d8e91b31fcc46881f109d222ec2e685c911aa407446c505d90e2416e27084e310d94166195801d01e9415e1b68f8c99ef226407b8cf720a21f740969044a0ab33141328d36a0a7018c0338065198234a41308d2aa0a30d9c031806502ca3b9e0d883329a4f0d9c031806700ca0a141d6816499ef33dc69388071dce217a67bcd2710fe028400f806520a208844038cf703e2217a828c25d209b007c1034d2790fe028400f883106ca4134110880710be349c105904f8b9e39e2693c06300ce019414685cf11ee07e467bcd27060633da826c36500c6019c403885f1de207b40fc828d0b9e23da825c7dd09ce2372823c02b00891e16322863a81ef03dc3c2801d013e042c08e9046a0930b6c14250479d7a1f74273904589c22372821c7570dc5410614580a1012a0b6a6b9c5430c1535b600f820a8d5704b446c46598c1e0c1c30c812b8cb21dea07bc4e10f0a04ac07b8d7306da41046b686ab09ce1efa820c86d0d56211281fc5010a6935ce27087851ae61f347c6903d89d623426b9c78509ce35ca764c4ad08b935ce7c684e30fa135b627387c089c301a403284e09ad700ac0238f150eb5351e1b381b102c91aae30782e905f21aac1834d2383620ee2408c06300ca0592095c12b0f861e1600e809f01e6042a095c7850256191443187850256333444c860f01ee20441b686170ede1b6418382e1106d33be12e8cd18142025416c48118f0a04ac04f801d0216334440881bf09d62232408c8370fd6007c1dc83651022081c0f88d5c99a31fac031801f00ca063c1dc8365106e204410381f119a205346964ccd8c921882441cee105f11e1600e809f1f4904ae0958ebd113104ae4418863003a027c08580a1072a01a403287850256138628584e08f0b052c04f80a1072a02547c681c88257018c691878506de04ac445478599de05346b5412b9a4604ac3c2806900c601641b88f8d111a06646668d6f09a635cc08d84b518ea35c46b680b309820f0c2348ec89a4701946918d470332) (ReplayFast.packedGroup 6 0x43fe24985f2a1fb14fc86450fb8da60bfa87cc10b097d3c3e787839ea1ef1b343b850f580520bcc30550f39ff60e7a878c3f5216143be00d80a504b543b6169828e9f8702a40e54e9b9f863a6c77d50eb8dae0be283ad0751c7143a64158e38a1cf0a9416d4985832e2612872c6d71dfd1a5e34b82fea1c7067448450e183c20ab412d4f57817e3d5a69dc4c51a753dce05a8f728eeb02fc3ba5051817e4142790c0bb1e41437e0c69010a173035485c50a78b96429a846c02f211943760d98534a1b7190c81f423d853a08f286cc187213140be066902e9f4f039c7d3475b81661d6a861c6452185230e2e388c29d13191c31045b78b6e3a2286bc6410c7139161568e449173138c27488b8a1ab017402f8fc2a1a7121c15880aea1a307fc13650cfa19e20a42e3882ca19f173c2e588f2a19b06e429b50cb8b22187a864c1f90ab5431e7df853f0eaa1c7c2ac50c586fe18e2861c3810c7143063e9839aa17f07d47fa50bd854e089a85dc023041542e61d681c8a16f00441f350b58a8a171c2b6409181220fa27dccfb90b7d42ce2fd90170c351be61d286f89b1b07546c650b18a1612da841c50b09b5389e321863a8e83389c65c87411975389e8418e26a15f21ec2fa420983b608227f7c1871fdd42b63058ed52157153c01450a98af63f62779c4ff0ffd12be0f084ae93a7039c77949c58b92154421685bc936b26d44e289c703f2274a4e2c1f103ea279a4dac9b3138a07fc4da4fa581c20c3c7d250a7849a0a1a852c1b121470d9c32283b8a143078c1538222a13f1bfc1f3509d882e015a0e1c1c51986070a46cc60d0a7a236430b509b8ca6186a84cc4d70289425e0b480c11d813e5e3218f96a12b05dc774509385920e7a003c175000d05860b0862ca1233e8c0a2508fa02e17ca846c26500e5422e3bb861aa1131bdc1cd508786c60512842c4011c29382e2028e0aa107100c2008e2ca10307fc83fc2ff20fb1fcc2af42158456085283dc11102d20692770cee11d3141e62f28638a0ef04fc17583569083210477f50758ee21b4474c4e279c4a101471347018e021bfc3438ed7001a3ba282dd05b192d41ce29e8558800f0a8400346cd8da20bfa181c30305421b32838c3c308410ebe1d7861aa0df07fc2af506d8cba1bec1f346fd8dfa01c2735c3271cd541ae1968ebca0d30ca475e4f6785c23d9a833c2cb073d41960fc9060a0c708a41158ca2a0c33fd482fc7f305ed41762f988c7918e1d8201fc03f007612ea633ccaf0222319a07fc0ff0435416e1148ca4a0b3190430f505586fe0d7c1dd403d807a00ec1c582eb0645414e116822b1b2d4146331870108020f9c0048046a07b0d841ab4f57892e3d5c38b500f818e015a7fcc0a707f53f6624283fa9e97152c2e24efd88a23be61e384369dc7078c1104e5786c618b23bec16f0ef9387e01981770cf9378e1e7860a9b33025c04a8d8f878e00a26c6c29b0435362e0ac8fee9acb109c7d54d47818e014a69dc19d1056186a696ccef0c1534a60e084a10a6d349e1b48d0382ca33de0718eac99df12042da83cf087133862808cb51f1a190c81f900f0a623afc18b84b71f36395a66dc7ff0a6d334e1af8ff8999f00f4111801f015d331e1af862c9987192c73b4cc18b3a187a65fc60505f5320629f855891f70e043c248f189b23f9425f48dd91ba1d0c2ad85fd0c0a3b8a46ec6d50eee21fe17d86010c2d21d631586271df921c6315886d8106059242bc6d30e3e3f6417c48358bae15042d3480386d2174403e828a8ffb0f4c01443ab8502333405087c30f760d9414080a300d2018c03387fd0b363dbc2e785ef05160a3415c81ed075520066da8dc70b4a37421d5c0a1003e08841d588ff10fe201c48282130bae37421d5c3ab0c2e1dc43bb86d10d663bec41a88571c621f8a3fec7bb06ca0a04034806300ce237443688011ede172c2e187fd05160a342e0853b057207b42ea85f510f6156a400c8010146028440185ef0bae387a436c3ab0f760d9414080a3014201a4033886d1bd6384c30b87710e7e21c42f788fb0b4a387a438c06900c6019c7b785cb0b8623c4146853b03da156a436c0a1003e08843dd83650502028c438886d10ea17ba436c0a1003e0884438886d1c3d21d6436806900c6019c7b785cb10ea0a2c14682b903da17d47fa887b8e3e1d8a436c06900ce17542eb886d10f52376050801f04420a0447f887f100e21c61098dce90db172c2e048698c92187a3ecc54307ea16323ddc7bb0f871f6444687e70f851f6627184e111151f366f58cf304c237e23ddc2810f9a192c31087cd0f761f6462c88dc8fb31f9c27387dc8f9b1eec3e688ed09c2138c46e47d386da18e23e6c28119991f2e0fa855e8f8301a403284dc8f7f0f0c00c47bb85021eec3ec88710f7e1f04270886d025a01a4031806700ca34e4664823b00da098c43d88691e9634b23dfc7bb0fb221c43df84e70fb2138446880f7201d1efe27087cd0c1e1efc27287cb07c21f4c0ff901e90ef127429c48718fce21c430787e7109a3b8477f48458c8a3cf23ecc06300ca416c3ec8d4709d6138427187cc8fb3138427187a9108a0ebc72747bb89c2207c27384e30f761f9c41243af8ee20e863688efe85030a0467b83a1075e1fac3ec87ba90c70be4420c6d70ef618623ecc4e109ce207a1d7c3651082))) (q (q (ReplayFast.packedGroup 6 0x1f2a8b4c1ff22d1498e9318768a4530b24914526786c600fc74b9032a4c71bdc84952598a7e16a292bc1f90e1146c68d8901ca4a307c4555524f865218828d8c6c70e8d3f2e21591ea873b47dc1b1875f24a20e748ef8065027604dc01f8fe702162fbe5f7905907aa46a42ce4ea183ea246a74bc3d523d52fbe320861f0e57103425d439d81e60e7237ac7f319010e7692c92510ebe47dc9338bef073a3a8474b82c909c6302c4d08493098606741cf86f30dea195439c85f70e56149a750c4e30c82114c49d8aed1606130c0ce849319021d143a387390dee149c7e58ea08e1344ec3f9901c88a707fc1648453092638dc3b0873f0da240748d8445393161c240ce90f2873b190472b8363027e495c16f924f09be0d64229836d02ca063c931839c97df499c3af91f7244a2fbc2718bec97df138c5f78b7915c649c6170926f83fe417e82f901ca4cf4964912926709c62cf44a68abb09260674936c2c91e533ca42fd526b859238dc934d24b073521ee43d85faa49f0bc41a6924ea4cf138c59852659d42498e7fd82f8a4c3150430885d724bf084c2b9525d8c82435c92dc4870c7549661ed9250a4af0d8c819d03323010fc61f885eea4ab04fc26f4709970644f457644098e8a1c242045253819e015a928c64123ee0d8c2e9862ca49f435c1588254a49b165c82c524b8caa1bca395c5d509de4682394c7290e561dcc3ab86170bfa16a2924c2cb21653f2e2778fcaa48f1754922c36d21ad490e1658adea4830b241638a80a47f0b1c2fa523d858e42ca91dc2cb149148e61948622a2670b7c8995237859217d28ebc2cb1bed1d7e1b182eb071646cc8eb90d68e931d243af5235858e2a32919c2c9058e2a0a918c5930b1548be1b1813f23bf0dfc8ef522d88fe10e22c4c589056a0882915c1db23c148a60ce839ea44f041419152258a162242911c2c90ca53ef67de8616a4432a748e28afca43f3a0425b5157858e455a90ec2c704d1486e170860f0609486675f84b8a42f0b141cd418d813e0632764c06300d202540518ec8a42b47ac1aa5213803607ac12780ae814b02948f74fe19fc21dda908c065003e4602907c84d109247ba906c4c11291482e2478493167548262638b3e887710ec903c47f09024682902d1f92305480e2a085d70b5148062748b4ea3ff138c59e51fd891e17ca8fdc2c714bd02960528254a3f313a42718b48a3ef0f641b180f3239e00fc8f7806523e20dfc8fac35706b2019c8f551f380ca019c1ac51f1812a027c0e58810a3df0d8c8f5802923db04ec8c051eb85e20bcc0144215854208528c7c3630c8a0dfc8c7815523bf0d6403391dea3d30dfc1dc51e7892638da4cbc4e909c6265a8f2c4e909c62e2a8f1c2c9073547861528254a37346e457e51df8c8a0dfc747835923bb0ac431c51db8c4e18e28ecc35523af16dc30551d589d230da8e9c3e123a30f1c21c51cf85e2152430551cd87b612b28e5c4c5098203cc4c951c98b22188a8e3c1b5077547160f882f6a38715242a18ff8a383150c8ad418d8152063474751bf8b9a395a8decb9309ca2e328ddce71040d46e62728afaa36f0bac1c58356a36b08dc8d9c2eb07160d528d8d13b173146be0f8913aa35b0b2424990b2a35717542fa51a980520bc485651a78c92331a8d2c4e31889468e1e3843ca343190431b519f859207fc7b3519d83fe407c837919b8c02417a8ccd0f70c35309e8cc84e909c6309a8cccc3d232f1394617512386da194a624cb0b189207fc89183db01e6305c26389aaa24731448918b5ea32b13a42718c22a32707fc0fc8a4aa323464427284e31861464661f84e91851463e19983b8a31b153c305518b9882138c625518983fe07e4528518781963b628c2d185187e139c51a518589c613ac5175183969613945a8518186b60d5c1578254a2ff2d4c2718b5aa2fb45f44f284e716a145f627184eb13c545ee5ce84e317292fa68bd8be909ca2faa8bdc4e317cf13a45f35179985645de2728c38a2eb07fc524517389c62702505ca0909c6282a8b8c60906a90bee36982faa2df07d452d516d878e0f8a8b5c1f1154945a68a4901ca2cf1fdc17f516596c213ac4f6516385d60e1c1aa4a25a2c628942748a34a2c713b42758c30a2bf457c27484eb1445458627689c2a2bf30ac2768a3093c327845a584ed13c9278627484eb13c145765a684ed13cd456e175860aa2b31b4c89d515783e209a2329c6530c2d45560fc8f66948707fc0fc8a42a2a7008c12a515185d6334c1bc8327095e0c6a8a7c327063545363a4876ea29714f43068e42a2931fcc17f514783fe0bf617e8e38a28b3fec17f514387ea12da8a0c199032a253a89fc60d0c2d44f60ff913b85c20bda89cc35f05d60de41ab513788ea14c289ac4890a6144ce0f682f6a263050426d512f83f23fd2896c475087144ae1c5863aa2530f2c23e843885fb0b8417e51279dfe0be41708b70a24b06640ca89a6a24743dc30c4985930a2832890d11d223f304c26389a6a23b1304262898e9e7301a41e38f38a237009421f511986ca3fc288bcfa10a6943a61b790e8a22b190431d5113854a096a888c6470c59443e3a8875ea21b0f3c21f510b8c8a18da884c481056244223e9c5d50fa5442612d8027087d441e0c180e70289441606b84aca2070bf430d478586fe1e12880c4e316b1) (ReplayFast.packedGroup 6 0x32bc6fb822d1b9545de2ea85bea28f0acc111448389060fea88fd2171ff63bea053c13d014e440691684de814f136426d8439027a029a09cc13909b5414e819860a9893312463f90531b0143fe0f88230a1bb07c477d50ab861e12ea81fc5450b863c642b6503385da40ca79bc0ab07f5312679b8c48a0670bbc0144fcb856a088a7d3cdf11c460cec6ab4f7982b2137a6d4cdcb1b5208ac6574f37845e08a46474ef3996237e474bc22d1b9d3a46177860a9c8703c40144d5d80fa1172626c105064131266dc9053193930ce17a8ed4985f03943054c1f813a02ac0e54bef830e0592581c60b01d212ea480c07702c923a63ff80af00ee349a469c36f1ecd025e1b485450b9609342df8097027e136c31a8358812f234c43b85450b9609342e180690b7e0da403e8803085a0a34155820505b6025c06a802902760592469c5cb0a8a09342e185bf09023be243bc5cb1cf10dee1bd8f7890c7172c661485b8c9606e481f4859859238dc1cf8489031e14e2424c1ff22cd208683e82f68fef12ec7c384b68d9304fc36444199d9a10623d9cc0509ca303a3d8c5a11c351e4e4d284e513391be658981ff16d11b262708fcb09bd186667080188c0f14c47798538899f14fc2d344b387163e32258c5d5196906de3238501036e3e321cec37f1f190df627b889085fb192c748423983ea42ba0dbce8921ba14d40db86f8831b0d8c09b818c8403191c43b40c5871a47741aa403d894212640574019a3ee0e7400c80c5189600f47d380f307b6447a01ec01923ee03141ce8c4b007a0b7c1758b5b173a183c431403d803203148fb8b5b073a312c01e90751739031627180c5003247dc912919511aa234c74b40c5818a00641ce91f706fa138c8ca8aff22fe03cc1ed89a1041e2a7c2d08055181607c40218c88818b031400c91f7244a03cc8ca84e307b62fb457f8c0b223a46b2062d1f700320e74912918a814b13a46194019873a029416f82eb018a00645af8c5116162e840ff86c88033031405282f305e20b7c3c9801901e608049378821104a24f401484c707a22bba100c0a5003203cc3c980c505e2253c90784c707a22cfa00cc0190f2614fc06280a505d640cc0ff8e4e8033029406292250f260bac16f839d003203cc17e4019963a183c5a8884b108e2af429f8b330c321dc43bb877b0ea6181c32a86f7099e12c425985a71f760b2471b85d90bb608e40798bef073e030c4a78201032600623c9c39d018a029447488ed05e60bc4912919107aa00a2062c0a505e60bc41ce80c50f2603cc3fb91cb098a0f443d887b323d51fde4828901136200a426183d1183d1e4e06280a505d61e4c3fb922509c62e648a38b028fef03141ce91a5018a0e744808905014a0bcc178813f09be00a4274842b186d1e4e0628453014a031442c885b05e60bc409f84df005210ac900445389c62d5a062c0a505d60bcc17882df1092114c9128c2f01e6031426084c5007e49bc3c98c4912710bf6175918e818b0ce4322837f0c72175417e84e301890bf60ff82fb05fa138c3b191e521fe1fda617d22508a6212405282eb05e60bc41b191df00ca31341bf8f7f0baa138c8fc83db167a43fc58d90171c71114e42480a5244a30bc17584e30a7e114c79b8acc88a703cc2294c2f985e138c55d4c2f85d6138c6174c4d81e61304262803f129231261e88028985f03cc6264849814a0b7c1ce92251092417c0ff84e316092126912839d2201029642480a5073a47dc9128d5d187a31442728c2f1892183c01e8ba09abb35740528e43007a40ce5678f378c1e239a721cd5d0a7e21240ff8e432336156a2a6c54d21553576052839d10922c340ff803d0e122e8a424cd5d014a47b41b19211109242b4742c8d916b93576052839d16c1029627183631aba0292727d08b0ab50296052803d807a182c1b19211236607a476a91ee8fef0f6c5c140a5814a393c07992250fee2b3449d860f05c2131443147f781e64894305853b08a71fdc5bc91e507b6114a3fbc1ff05c21fdc17b4e4f814a03cc9128abb189b2cc458d894d1c9e47e43bb83db0caa479c59e46b9859238dc291839e814b138c1ce86b906fa2d645828c4503fe1c245cd8cd3154640dc58281ff06c6484417f80a50daa401c3a18c4c9abb0dfc8ec8f7e8d730e7435c922522ea2d6235cc39d01e60cdc8fb820f06c640cc0aa813f1aba2fc40ce89a486fb0d8c908813f06b63a148c084af06c604fc1ad81e9004e0d5c1be88910a12137c9098e87087107be36086ee818b17541cb8b03159a14fc3078f370c321dc43bb8bef0ea619540f792590be617d406286b8a1171d0c8454e418a2618da626d0bf18852fbe30a8e4120391d7e3a386b51c610e768fb839d189a1d7c5f78c2b245e45da3afcc4d073a47dc3af8fa7985648948bb4c4d873a3e9c5af918322a22e841708649161607fc7f389ab05ee418436a8c4d0d663aa45538c17058e010c11a5183873a3e9c9128c3d0ebe465a7d3cbef244a0e748dc916923052fbe3af8fe722a20d8c8fb91df00ca04ec09b810b007e2fba3afc75f0c820d8c079803f0c420f6c8f8905907aa499c8f58fa7097212ec2898766a15f0b2c857901ca4f31d1c39f86f70ec20e6c93bd2470be947b61b1802323d949d654c84e5153949ce1968622a2eb07e48ba515983fe4562204c0430812)) (q (ReplayFast.packedGroup 6 0x1c72987c13f22713cae795929ca61b06e429a530b849a334a982c1090971397e72f929ca603115c04046fd81724a7422286fca5ef06ac28185349057183c41552f192ae07fc4d7525f837a14e28d8c2e31fd308ec1a1458b8b16163c1fa85a09f7b172c2a585be9ed723ec93e90c29ecb184492f49ab8a82175c7de49a79e0a43fa3d5c54b0e7b17942df4349869217944d5873d12c64bdc4d3892924ae253a1a4cf650c821cf497b89a712520d243d586391ed624f41638fe906fe0cb27f4c929127a07d44ba8fe9135645468d88de49fd3152c95f85be9ed71cf41a4832d0f5639e27b2c73d06660d224c1c2b91fd11cf697b89a712524c144a7892906921cf44d585e52186260c19b82cb21ae0db47b28f6a8e7b4bdc4d383490a7e407439e87470ea21b5c77d8975071645448d982370b52175486b90c3066d45461a4836106be24f44c18337059249e21a4c7ab25ee269c97889ad0c8224a44a781f90c5a0d244d5901d0e8e1b5c92b8963134e24a44a781f91df625d41b09151127a083c16b89830592365a7b5c38b26010d2697889ad0c821eac31692f7134e24a44a781f90a9617942df90d7046e0db41a4897505c63daa984c1e10b1d4c1e0fa901ca5e3253c97b89a7260e23726d6c4df1fde13623d5d2f7134e1eac2e8893d0b9226ac4a7926f0f5617442e4862b0c4e0b7c17182e112ea258c8d980c5206e09524ccc2491cf51eae4cc92f7134e36b44d69309129e0f443d589630c1e4674473893d0b9626aa3d5c7ab007e4bc472184ed12254c2697b899907c60f1485884e5133d36be2ea90c29b5b4bdc3138ea91ec226644c6848d094a269c1f183c51b5e4164805892900aa253c0fc8c85080636b26d7c6271d5226342468daea60f07e44944dafa5ee269c82c900b125236bc982c1f9129d08860138220a60707e446e52f787c20f7c97b52ff8bca430a97bc999131a123497f854325f626b497b85faa6033bec4ba52ffa5fe260c49482c7209e24f297fc2cb12514bf62e7856ca5f7190486552f9891a17ea97bc7610ec61b443b987b712c6456c4a78eff12e949f6243927c90f721ec2af52f58a2a18ea979c5e50b154bc60138023252340cc856505b84264a42644d2f120b63222978d2f1045a08ac6d152f19b1208bc6df42e585ca0be2977c51d03454bb601880bd05263cca975c62b02c9006e013801f00360d8c90a52e9820a12ea973c5cb049a0d641aa860901d643642e152e581c6136a971c0b300914b860b580c30cfd496e92d85eea5bf0ac412d52dd8c22084c947465b9c6a0dbc32d52db9b5637e41148dcea5b3191493d863aa5af14c406b853494cf2ab453381ff14a14ae60f881f516cd2b4695c8b1f03e22b4295cc1f903ea2aca8c7c8f7106207fc42f4ee3805a4ae268cc02d008d34461598ee28d971a7c3654c6798ce04540878d189a0f463c07a4ca3994604540878d109947328c6324c6198c204546834ca38222328a630cc870222318296ac1e304454b4e01083e2a5a300ac03752cf985e03d2966c0df02654b2e1b38164a59340dc12952c788fe135c77c52c5830a0d447cf52c388fe3be2960c26105260b3a95fd03705994af630985a0a5770a5c76152b9845e011295bc69f03494ad60158046a567026405584a8a3a311d48e8433f85d20cfa958cf2519a60cca957c05f00ba3312106c565041930ce013802518650ab6323853883c3078415682208d5b004400b86ac9eeb0ffc7ba52ad878e48b294cc5c725314aae15a8226a26f13e489b84d8a553041409352a789b6137c1e7922ca54b11fc21b528d8b923fc282ec48d20b9487e21a84d89fd314fc3a18757251a156a737ce6f243d11362268fe8a547142c26c52a183da0a3a01dc03b23ea039c0144f2f9e5e11dc25b4679806219e294fc1e304491f7e0338063050a1f7a94ec46907860f9a94dc51b02da3c8294cc5450b7d4a4e94986ee9a0f043c68352978a9623e21abc13f06c60d5a94ac5b908714a4e36f86dca5230ba4182528f85d20dbc182528da4b207b411b8286a517163430483229f8f0d847e3528986fe3dfa943c8f9049a45c247cc5cb11f14a162c38fcaa0a3118c82851e98c8a47a2866c64b219944262dc9108a14f0d84853508d816e4232375c6410dd547e62e791f89f63191c9274303806a0c0a73ac1891ce91c06019870081f7043c82884010d0e03ec00a80051f6143ce8798efea5070b4c16880ae8a6f190c29b4fc98e861f2a375cfc90c6d178e33f86eb0bc54a062f68638a4ff0b2c7f0cfe10c2d3ebe7d7863c905720ac30b527d8556409293dc385070602ba43ac643070618e415588748a6f13ec29b51e986be47a2933c27107460d62876c07721d948be08392278976120c25c5213820e0c7a908d211098213143d352118f56131c458520f81e647c28fcc549040a15b27e1c09b1f8547de1778eaca3df00a409d91f4a2ef36c465d822b1bb5448e8919226a23f13a452d4de5847609a26c9c1f1223d2f065e08bc709ca2f0a5e0c4e309d22f026c7c23722ed33ae032806706b533960348d8e99af335c6f28ceb04c6368266bccd704be09946724cd799ae09846c951ed8636489c19b51df827a136a8eec2a5055616fa8ecc23b067946b60ed8258a34b0774103519b8306039c0855197830a3ab28c7c023040d460e157825aa303) (q (ReplayFast.packedGroup 6 0xb5c1658c491f9637ea0c9c6090a762adc40a832715be29141658d5915e235cc2a28af315ea175c2fa87610ec61da436887530e761bdc17c82ff05ca20d4901819b20ce0e6c30082e703ee064c14e87bf0ae14eee27589caa7730c7418f82b325a94ede6b18d0b021e323a9cbd3970c754ed61f183c9078a12dc25d818b1f4a182a9d9c5d526254ec60f18fcaa75f16442ca8af0a75b172472b53ab86fe4e5c3c253a9823e31222d3c36d0b4d4e9e28587d4a74b142c7e853a38baa3dfa934c1ff24d11bd637a8efe9d4f0c9475340fb88c603ea9d0c16903413a2e74580f490430b8c410539f8c96191c198539d8afa4aaa9cdc505273317ac31b53978c8a0ee41db927d0c714e561598f7aa727192c6634d23864a348a988c46f0a360f9c98884c8a7233d4431d538f823a3c7497a810aa71b2ee40ce8baea71711d421b47bf80c21efa9c4c17f0392026c1ca5387812a027c0e453858476480a9c0c4770979410e2d4904306794dfe2e5911887db0fb481980ef1d4e078c014537d81c605120bdc0e302f605129bdc0c90101459e2e1828d09023bf227ec4fd02713586013825304b20ac44e24d5983f2459a639c55326b531c66ac8c7118e608ac6b04c71845e08a46384d599ab631bc1168d58a523172c1268361051949a639f86d1197e156a6eecddd1b6608ac65e522196a6297455d90bf16a940161bf925c9e2344e4669837901ce40ec19148d18c2e0b2c788444388862d4422188d1133e2a7430085fd05f21b5436b87430ef6432430d8c39098e0f7c60448d18c1e110c5c9860d187623446cac03f19db4ba407783f72521169e11b833c8887110c65a433b9c1237ac19d8d4c888717543078ced19c22e4c2d38c091b2a110c322862f17d64dfc3bb861b098e1f541a44d958c1e2e4c1c08beb26f6183c5c9838117d60db43abd2690be9110e67685ed1b2a33842f58c3d0baa2d442218beb26fa180432a938488872d4497a860f1726180422193848b4f33b46ca8ce1187a183c5c985eb0bda175430093810c5e14549108beb270e110e468803f015e17f43ab86550b52169c2f9823719a62f1c11d8afd200a110c61052218bfa48849c487430caa17d41648afd0b9e156461c53898c024e1e5a893858daa0be2910c62d26fe180436a9221144e0f6c2768c20a4430da49108b50a70711741e3843ea703450c676537f8caa4df62fa937b85962a72257c4af0645421e843835499db18346764d958c1a1794676cce11875339e01280f499b336546768cd904be339a9bcc1871d5947de17591f6a6ef3ee421f53759f9616fa45ac64b06ce22d29b9c54b0a8a1662733c5510c1531d606c8e6698cf319c63a426784ce4dc639a82f6a6df175c2f9536d8baa4a629b5c1f9164d42261659088a6d3172c12685c2a6b710bc7c2534f8b92174400c4d5d8ba235728d1c46502f219d2813c2b7204d3e4622891a29dc70d9c1dd4d959b2a379c1318da29b2b09941308d949d77030c7c840f981f23aec77144f58a3a13d210cc401269d012610c802d00913b06231816902220ffc9ad80111d814d6e08883ff02d24d6a67fc3c519fd40ae0b6902a9def036477b5001a2164002356c5b925bd085e10b86ad07d5095612d903d04a9160e2c1860aa6cf12042da902ca31b0bb48c65365855602bc16d848711f54d8e23382a31dad4d8624b84411cba4d7e26684f09def0aac77b535d81760454023535b8e020f9a392c68b0e4a13229acd03704b54d5e22484a88e6715fc11143e98d161c141f446a5817e19e2242c0d50e650ad615a84850bdd03fe006800f01fd012635280488b0b1614305403980720344057535582d60a5c33a535380be0a7476b53519daa00a29a7c0bf00914d3623883e8a697103c02951d1889247429a4c4d71d014d1e47786dca68b09ec7a14cff881a42a263acd7118ea044c67f4a8386c22a0a9a1c16901f935ae0598d6aa6830cdc18e4ec19d821c0499fc01507cd39ee6d58dcf045632c2541ce7b030a0d524ddd3230c1524864908a83033a065c4dd4a83950606544e14921925224840cc8906a52703ac0a1526794ae290c5424e9381a2015a44ad29307350a061b28065064a499c140488b9c723a4c71a488780c60194965441f9116221c20f8894917f138445dd33f117e138c45d533f89ca13a44684de1883e378299ec06300ce3b6a99dc62923e14ce61af8ceaa08b1394822533787023e3299ac5d11c993d2e03480671e95196e11d865aa6670b6c41b533184160a123dfc4690f7d23b62e78cc28fbb1f7427588eca65f17341ee8ec8a65b0bac6754c5d86d2204262dcc5d265a316c12f8c5ea65b09841318c7ca657028404f87bb07294ca60a681a0a5c31c14970532780ce019464c532580ce01941b0835899330d7c1ac4c5d98ba31ec1328c9886eb3f941ba845ca647009c01282f4a643150c98450eb9902239c3a3860121d543be146828f21de3c9298fc9dd219226ea8fad1f5178e13ac50151f589ce138c5024a0b941613ac2738bea82830d840a0824924290506014814123e9109e21384f909b14c7627484ed14094c6e03380691edd4c661268361214e4c5e14680cb01014c561a9860aa627142c31b4f2d8a263cb431b519382961bf20ebc1d103ae0bda10cc1d1045608628b5ca5f16b607d455e4b07a32645ac58353118df6) (ReplayFast.packedGroup 6 0x4f2e2758b50922734c41b4891313821f4451789e306c2280c1718a05145207e477d905f0d9e28b42d3cee50b4d281631490ca92271f446708d3106d20d841b2862914164f2c2718a0513ca28d4754924f142a244c4e1804327b6432c51853db83f23bec36a86b3279f0b2c11a53cb8c520d941b083691a6233843e88a0b09c628144f289f7146a0dbc30f8591138628c48aac2cb22a94b46307888299db4ba49ef87d48fa34b449ed93cf05c634c43e88a331106139c2214a339dfe1b5c3bd8e3a8fa34f6c9e78eff0dae1dec968803f27960b8c670836927ca1f444fb88830c3618342638a3319da244a9f2d3db279e3bfc36b877b1c764b46698836925a213ac9f283db09c613a450f53e589c6284a9f1c48f0bf54f8651884e718714b469ed93cf05c6338469883691106110c27384e525a14f7e1e28482a7bb4ba41e292b49f6717947d953db86d234c49eccce122f94f5e81980290aa6182a9eac19920cd4f4e2cf90b48b4f18a42f286390b4e3ef23b6c0b90ed94f462a2860aa79f34c41b0836919c247d29e6c481086d4f2e30782e911054f2658d84e713b14c162819304a553395495453c7934a4f162738916a77b30bc3764f518a023d42235c05d09a611ac04946cb81820b3c36581a4a08f02cc823476d888a11843b651498af23e4a86dc17f25e93e5e31d8f972292436a9bdc36d268d28065e184eb14014bb605a8072867f0dbc19f4d3186d20d841b286290a16420c31d92ed26f531ae30493b8802734dc6908d3119f2004c635538f9f960c8a976c6290a164c4c841863b25da0e4426c84811f5216d49c784bea73713dc98053978a164c029c7c5810bdd4dee0c29390a6cf18847c484baa6870a8414e8db4a6530da4967530d921e281c0ce8a14a603136c7d484b8a5e733bc26c52ed8a16420c31d860b030a4a4a88bc8fd09ee445a973c50b2626420c26c8fa9097e23c42f291288487144c12152e38bca3ee2968ca1507b62882960d10b0c7e02ac05680a323d640cc1ca52b581de00a2747d1f31d1d2d5e0b38b568bf3152c2fc514981ae4522590d3ad16413c461778f10a55f03849c743cf879e4d9a760c0c31d8149de08893429d8f05a4763526d816e4b02900c36125cd471e1b391c6a3df017c97640a78046029a876c36721d941c623490709a23036468851c38c964c3215ac5870569450e2a592f2841b077c106513581664ad27fbc02b25c5113623a844c9ceb190c9cd4e3982ba4dea0bdc15502f534a602d92ae8293060c0a44b6b819a4c025b2c36323dd274e4e98e748eeb04543ba45478a8e470a5afc64b1a51129e20584a696af02d49944b4f84c24b425a2c18520292cde15885b91f812cae27981cd0d31114e3238530856703c42a642278566089a204c40908a52b0e2858955a16244a426c440992aa2dac5ab8b5f08122cdc0ce84c50c361ddc3bc86550e7213a45a783db168a124c29384ef1a7617cc1b685d50c7d27ae9da862092ab19045ab8b5f240227ac5ab8b5f266a2b0c2048b3701e625540ce83db168a124c9364b21964200624f5cb5716be13ac4f54b218ba2395a229d3bd12a910265ab8b5f081244d47fb8b4487e3191431d9143096e0e0c1f8440996ae2d7c229864508122dac9e289eb244a142c26d8b2b0c7623ec094836d164238e43b886df067d2996322939688134f1c1ed8b5716be2d142498fe712aa4f144f593c706ce0f845b28a65081249dc7f853c7969e2d5c2748b5ea78b2d5c2758b5e8447088c81885490ad94f0e1c083b6a26b2d5c5af84c1098644d45b553c18d8a09ba9dfc12909bd348e1b38d22a77b2d5c5af84eb01e627aa89acfe712a93fde1ed920083d708740f54b578a022d5a7edc64b06ce3fdc45a4fb1a032185a5abc6431f622cdc98689eb09ce14c49de8b569f633f6c89a8fb11e514ef68e884d8a75f174442a52778ba22b0a8d3c53d1ec9423e847861aa29311ec8134fb185962992777c5950c453bb696b84a90a6138c60ff90609a2311ec25648358636042a40ac42f0f7f189c2e0862f09b1143e28785e72215143628681388bf317947d985c50b9639122b8c54b0a9e096a212c05f1ddd08ce27084f711fa3e8c071842523a212e42998ebf1f5212dc17590ad1fc907de90c853483272adc0c98ac903ee41642b88fe715be3bfc36a86cf0caa1b645228ab725ba2bcc9d781f9046515c62b8819320d515d606a81ca8ae3064c0fb893900aa0ce4184857126460f322b8ca451d7a41640c98ab72152435c8d08d111e3a0e8c1d2848318e24ebc0fc8c60861312ec07087f685cb42c467f931283ef2b54522905905ca1b543a18ab703ee4ebc0fc855e860b09440f542e786fe179486b4233956e0b2c93b8f6683ef0b9436886ef0d9e1b6436a86550e9e1acc55b819315920b8440a881715e61674109861124c20c241828af502ea0db42e391a715be0b2c1b8839f1c6208cc86b81f70176043c2ea80470aea17e4776865c85cb2adc0c98e991591064e0c98ab720d2291417286d50da2195437782e706da0e047808ade85cf291449c864121ae17547518adf0596419c2fc818f033a122429c8aee85cb3bfc8ad8ad4833745247fa419383263ec457780f32775064e55b819315e214ec6ac8a44832724e40c986091ae615142a48af315ea175c0cd8ea315bd066e1cb8a4500aa))))) (q (q (q (ReplayFast.packedGroup 6 0x51562748aeea207301c2748c1897c3186c3b886d105f22eee59f84e916752bc65dd8c1b17c2304c4c78b410c360674171877b22061bdc0f684e921260e7c6008af10572502a60ed45911ba2efc60e82e320c106260798188a87f51545a34f3786d250fa0c4c0f106625174376802903c640dc79b84b90fee3d348cd80990312015c31f857b1cf6516a79bc4b90fee3cdc7a6545d81e24c8c1e684bf215a399c7a680a9015606242f7863e9f373e6c7ec545b867629e2a2ccb4722962d0aa2bcb3b09ca2cf2442c06500ce0cec442545583fe2bda9dec26514893cc68e186070a0e3cc2042c0cb010900fe01f93bca05700fc81553f5807e4fd29d5c03f27553e5e01f8f96a7bf00fc9ef50f5807e43d29eec03f27b94f5e01f93d68ddb00fc37653cf807e4f3a95ac03f25694b0601f92c0856700fc1594b45807e2d127edc03f1fb5299601f8a6487db00fc1f6454d807e15329a8c03f26a13bde01f8ef6a6cb00fc9b25027807e409a0a0c03f028122a601f88a8a56300fc9584f6b807e3daa96cc03f25b1485601f9214a50700fc941527b807e49ea797c03f1e5d49f601f927c96cb00fc5b24ce5807e3392829c03f20a50dee01f837a9c8700fc721403d807e00f2819c03f206523a601f88e88d9300fc36451eb807e47aa8d4c03f23513ce601f8f38a15b00fc85647fd807e1ff2792c03f1e49409601f9024a02b00fc80a501b807e406a7dbc03f1f6d1ffe01f87fe9f6b00fc7da4f77807e3dda798c03f1e6102be01f80ae9c7b00fc71e4029807e00a28a2c1ff228a424aa29c5d11e7d51460cc9092a87300fc2809438a7df06541cf53af8c82140489581b691c70bac1c588e291f33ac447c4607807e190c30352b3a75e4eb430c4f519f1a13f47a841398c82142c9d28d65262604e437591150bde15ec2bb93ee9f3f49a43b044dd9f3e137266dc03f01564acc66d544f8ba239e2a26c39b046e0ae4401544b967e4c0c54654498a1623eaa23c03f1cea4b6212dc25b25be0abc31c544586ce4a3239ec5c90e79510e59f8a8d24ae305a88cc5d1223151062e48fb2a87f174403e828c930719544c185f4a87b08ec719543b8a9617942e254399f2e32d2a1bcaf303fe2d0aa1ac4ed09ce2ff29fdc36127f545c6126917126d10b568ee82d4a86750cc1a88fc4a867172421786350b8150c61659278869715141a58f46a85f1d8491b52c5885e4d6c96284dc86974d6c1a5860aa85b167c2b6521f807e487c01445b589f613642da9008a857277c0ff8a168f7f172c12688550f7e20548b654259d62182a9e8c03f0c82187c27093df27a2182c26f91eb069e0f64a1290d6a8530bcc07a542789c23ac495353d1807e13841e3842f23d64f448b64eb1807e3ac29abc4fb0c864b5c89b84d926ae14c262cc03f09f631647cb9008a52f179494b500989f64022925d093249648daa12c5e50b394db611b936ca3fb179431b5017a02e47f2852c3812149508e27d86430a694e462e5862c8273190409c9390a843142c25c541f86c60da456a541d8a9617942df86270c6d19c62ce9058847b13ec5ef40f9817a03e2017c02f04c6074c03786710479439e06a90e69dbb192c1b38edca837183c7f05419858e3f82651c3810645318e6388ca3022a0444630822918c5505e2eb9236a0ef0d8c83b541588c60f9aa09c06100ba33eaa08c5cf1c99503e306940e997f1cfc3688cbf2191503e2eb8fb0a5a30b84968540d8b2a4162a05c36900fa1744147540986d2173c88854078c8618e27b4cf692269156e29e92790ab550160b681a0a807152ca00c5e50b1d4ffe1178c94920306d448053fd84a20d6a9fdc5cb049a235c1ac86090c5a4fe631888f8a7ef182c1a992c8a7570d7c1bf91f327554fd693d8a6494eb18343078a74a7e716f42e182b125914fc61579358a39f491c1cd4749a4c21d242fa50f5a39e43d29f7cf71097d416e2a481d90ad904ae1b7905b025644fa8b5c4450eb52c1e583916a87d316946fa40fd87d203f29f6c0e309ae0d72665c05b00c2332a1aed1f706ba3ab27a4c51d1e914fae1b083549e17118422284971e1601ca9f4c64325012a1e1ef820a94a329441648a8687d311c41f44f978c863e5a4d5c60d13554f9e9b4848111f145862749160a52b06f406d41d583aa0a6c11f50878b96154c12585be8f07044c3c14edb86c2093476d435da10e0d72869c481252940ae03390d29d9f01747674f4988c2030c8158f48a52706141a79292a7cb364466a82611b3d4f7e2a8855325694f6e2cc8e1a8b6716cc26f53cf8c7249f431d53cb80be0a4c76b538381b212b29b3c64506fe3b8a782cf0504694b761269298a4cb07b477d50e583f22082698c4fb1c4d1f4624084388b4f0da46988ce10fa2169c8c2505fa16a0f742cf45a78b4e0da41b0862914093e0e8728746940b187c82f924f26ce28146198f82a0bf4d9c5028ce71f0710342414bc786de3e0c96e49138c564e0a2d3c7d119c234c41b491851226139c2d34a058c423e2425c49a386de49922d3cce11a620da41b28a0b0c523aa44898ce11a620d849e585a709d62f1c6048a9d1dfe010c36a8a050d6630e40fc93ce8b4f338431483611a62244c9e593db124e169c86589a08b4f0d844b982e303f23bec82f86cf0b4e268a9edd24f0c3e16442758bc717262a7461c836f22a9) (ReplayFast.packedGroup 6 0x3c1c119414f829e20aa549c64b03723b8a50dc1b90fce3f6c8e14259a06e096250bd10706451d7e3af90be8abb14fc370871f0ab927fe20d93be937b169c31647bf8476496201dc9bd09ce13ac01d87bf152627fc50b8ce105ce2cfc604911905c22bbc0ff9061182a2a44a2149bd80761efc54989ff142e277c67082e7142a446427189cb142650ac89e90fb0daa1b0c3a189bd24ae432490e8a1b0a7608dc9ad49ff8f7e2a4c01d8a1715ee0b9c53c944f064e430c9d585d513fe13ac59f8aef24d21d8491a85f493ff27fc4ef89cb2856208257bcc591d460dd2547c32514c927c692d86388f7f00ec3df8a0709d6139c5ef935717b91efe5c4803b0f7e2a4c82c859d142e190492789f109d62a3c62c8a7927a2510a547c9f109ce0dd45458b3d0596495c0fc8a8f181d27c64ef89f1137a0b2c92b81f914362a3e7b385e52489285e50b84eb09ce304c62c8c0a943b497c05747bf97121efc3208ebd20b20cb42ce838b0c7215dc8ad47bf80762e246708a1d151e13ac2738c19167e302488e87bf21d6305a50ec1c7261a287457b4b89807633845c48a1509c64e5c5094a1d943a243c2628a14971313ac273939718112bde2d08d7895ab190c88b4a1189ca2842549c03b19c22a3c5498ad509d6306256ac4eb28952a4e50e89df260626f2547ca1709d6304a53cc9f109d62e124ffc9ff09d62ee21bac9f109ce2e0a173c2e709da13ac5ff42e7942a13a45084279813639920c6c6290c71055e2f2863e807700ec32283670c5a0dd41bf932714b24d9c0c6900521ae19c40ab82ab05ce3cc400c418d80760dd452c936723d2191413c8a7916424eb407991c30a72063428284a1256129e601d837514b24ed48f4427986ce1914316827914b30dfc32281b5034e05543c28c99205618e20abd36706fe4c9c0ab92cb131f04dc94148b18a2602ba13cd1e926ce09d407991b30665055e1bf827f04f24d9c0ab8c9886eb00ec32283751fce22c4a2291190ce23a8c75e87bb041e0154957819314b2263c5478c6114f219140da81a7074a497494080ae94f329e46af811319f92a3e0f881f5168129e66308c6e94b32a3c52c8a7915260b8c9374a458c8a0e9c9e7498f931e25244ae92571325036e06d927a916300ec1ba88ad8c8a27aa1bacaf700760dd496580f301e2191444e850b11f6466c25c437580760dd40288fa1034e06d457b80f115aa0d9c322862d289e3d6484183d51712144c5f086391c92291445684e31161291601480af279e078c9408a4497c30e04995927a971323ec90c4a458b3233646448a4495ef00ec1ba8af186ce191422d862c95ab0d9c322862d03721164965844b232e3ab4283863a889713ec29b844b09b11f468cb8ead0a0e389a22cc7e700f2116486685050a0e21d405743bf8a264e621bac03b06ce19143168ce106ea174c07883bf0fa20d9c32288bb113a3ac40b2860b036a069c56a863b0c72144c2f480ae95ab0e0493d93230a26179c96043bf81e20d9c322862d00c6056471c80831ffa3ac4841809b013a3b8c1df860b25920e0478e93231f7218d425c488595e229623e8d2a30b5e4c4a1bac0f300760d9c322862d0b960dd4270850b25464c4c47d945d0fa10dd6078803b06ce19141ba889d259622149da93c3168d221616885a1110922768cb92f51d5922163228f7d075a22149e7437580760d9c322862d00c638e403b827f07760efc78e8f2d24f5062675692ca82731414283838311d100ee09c803b0c82062459089ea831304e49d7803b81e604e401d836319c20064907818901e20f5475882e5a3d6182a0c4c18928b2440a0c4c189182500ee09c836319c2483c17291b7236604ec124803b063b0f54014403b82720d8c1c582eb241e4ed418e8ed500750b9609c8ce106c6483c172807d269e03c418483c523520dd2172cf45061106262748c00827303cc1728ce102722cb45ef8b8915be2ebc171889d09c613a45ee8bdb17c249bc5f1413999c20b940c48ad517122bdc67081890c8241644f5813923fd2f9611d85d72406443c91b4be19f8a10bc2e48bbf827a3ac49f94b898312190499a89ea968f30cc1f14ad58c8225bc5918bb9271a13a45da9335228a2b5257bc82121ca2bc60ff8a4485cb06243208ce11826187c17284e3181522de1c893e891673e5c8d0418999c2062445b88b3241e20f41b4919d103106260798188952310bca20418999c203c40c48bbf17ca2d1c60c8995033a43cc27482b90592301c57b940b13470f543764189934633840c48af101e22a44285899707aa1bb48198029215a40dc60e8f3711b250da4cbcb89098a265a5c4cbff09ca3022548c9a319c22bc460d83e31daa0b7c5f049a399c22a445df8be5168e30644ca8b8905c6268a548cce103122bc40788a910a26142c3fb8c3307f61bb401483e3215a0acc81b82df1e6e4b8c88e84c5239625249378938a23b2cfc8ce8aee952333841988af101e2186c3b8873f0da24f6c61990ad190200a41f182df206e0be48ff8c73081106260c48af101e612dc25c80f1078a0f8c72186ed231a078c81b8599183a3f641fd8f370c7e0274a1f8f1d00ae236473d8a90983703c41ea90330dda390c30590ad206e14ec60e8f370ab2422ca1f4af199c2306c6098af101e64472578cce101e62bc28ffd1ff167d51665dd919d15d6)) (q (ReplayFast.packedGroup 6 0x407417f8b1e8f0f29cc51f919d14a512c63c487870b1227e44f789b70962186a4dbc9b709da26e24f7c61b0ef61bdc4f790670f1527e630d87710e7e27e44d949ef832a449208bc22f022d26ce8a087d90bb21e2e53884eb136d1e263c38589162e29ac4f785d916fa13b43c447878f161e1c2c48613066a26cca20878a89f3224492a84f923a526ce30d877b0dee26cc4dc83e113362e324dcc3e114d926ce2748a7105964924a07848d173e164c5c2478b8f0e16243c58ce10c361dc439f89b319022c7a4d9c61b0ef61bdc2ec8b9d13370674833478b8c361dc439f8c8114e51e1e2c4878716fa173c1b48f3f0b121e1c5be8b7b09d21e261f08b768f0f29ac58b85d98a7e07e472745898bb216243c5860f0c2a1dec37b876f0db21ddc32a87710da21e1c27587892182510a3c6c5d514191e2674c894e8f0f24243c489070f0e419c90d82cb2492148c061837306e235c42fa478ba0ea251a351c9b309d6292a2c9c5931c35176635185890bb2338430983350c1e18543bd86f70ee21b441ef878b20ce3a64871478b838e183c30a87710da2184c49090e91aea167c2a1860b0f163a649c6478ba85226e22ecc6a30c1e18543b886d10c260cd49b783df1d3247ca2c4c6a30c260cd498f8b2f0b120b5c8eb814b0c1e18543bd86f70eee19543c691e90f16246400c9093059248dc71b85170736030c2ed85d906e63b122c4c60f0c2a1ddc3a787710da20da42e7944b24c2492479f945907ba16244cd5459a8b20d242498e99129151664d484931321266e4d4848f1335512e30786150ee2510e3688e991235486e307913b0ca608a490d50e7a816439c79b45898b261622a20c369286f173c79f531f99c22cbc351860f0c2a1dec37b87710da24c7c92482cb073e067474c83e107be2d2c9f8c48d17754c7e351907507c20b72597cce1165d47ce5968043286d2cbe351860f0c2a1dc43688e9907c22cba860c2cb0bea175432190c0a227176c6b8c5d91d891a8e67086a289631ddc32a82cb096217d25f9c28d22260a3a351c613066a47cc0e386a317e624546b84bf38c260cd49f881c72606438c6b846a38c1e18543b886d10e7e1a8c9b7853f263e13ac5f951f38c260cd48f987b0a87f148c8334bf397e643f4599543780aa32ba9f8c1c7124235c29c6c4eb14bd4dbe74c8a56a3d3247c8f489189487290c93381f5156927e6640938d13f24d561ed8af693e70f7c1f0823313e54c9628684f71e9a12e298cc49315f54bbe249936ea48b42c47f292a29f9b50e40518fcc9857124c61551f38c260cc470d80f1081a1fda458c51511611a8e74c8b3484071a8c10149f3a48a27cc27289f4a28327642758b1ca1c745048714cdb8152336a510d0750811287e5108a1ea24b50dc4f749859d32102248ac915224a26145f942a7815a0a9a5f0c37f17c124061b28900825718340954b4f81662d3a07fc08b01fd08ae232822a9eeb030c7ba5171818647ca07dc0bb01f5140e982850288631384218516786c245c2053c025014d332e02e8cca9e5f0d349f84ebba2ce16fa75cc0311d710a9e0518f2e84470a9c11140ff811203fa060c0c126a913d60b68eba845705b427a40498456012290ac5cb26313dd62318f74a3e705b4977503f8b8e40fa0a0d325028128c68f99214941b0db4a034915941a24540ce8a30a86f27dc0ce890aa1c7438c4f25435891a38da8bccc27190246548bc525da4ba23f2a15c3f50fed4fd62f593f4a7d3138c2758a2893f327e42738b94a7b700941fb87f6a7a327242758acea79f1304263834884bf097c92c501b871e0e3480d53c39efe144c93d53bf86fe27c29d7c1b901c64b2a9ccc7eb143548d60aa8532a23f0db469842dda23e297a13dc27b05b9288e51184ed24693c263258f089443138c510538d971e13b44fc4faf9f5e0eea7e6cf8d1f9a32d23eccb9d09d627e22c4c3f523f2150c2c487d8a6eb03840934ba58c1e18345d2535781e645861fa8308a1f314348ef90f895334d5c27584ed171926fe8b08a9909d626fa9abc9f309d227da986c4f703ed4bde60a84e918054bce27284e918754b8e064828aa58308cc50852af967613b44ef528795d61394576525d89f6497292fc54321eb0f6487a525da526389a281c50303ed491627684e71715288e51484e5144548d62738c22a433173479f5203825201ac96551ff9f1a14045af927aa3ef173488151e98476222a7a8c643244a3d42597cb3309d22cba8e5d1f70645469627d92f32011451694c8f6f0bce10da88ed28303820d941dd51179152182a478c50b11e143961ec90e4a207192c7254c6f9f4644a463750e58a86414a852d22f01e941de81d9374a00b02041454fdb8c1246942b641c9813a02ac0e44f9787a2390a7bec08325953d9e8ba8a5c895f0bac1bc80192272334c88384ae87130e440574387870e0e240574f2d8b4e0a32781c3d52569161e2c384bc943b39d445b8a1c9ccb23ec24390c29abf0c948524cfd820e12ea637c4f7096d287632192f71c7a2872218c3d12569109e27c84d9084e43342188433225931861c59076986717b42f580ae951f0e045474c1d87ea4ba260dc361250d2846a1a8a111425304e15c8c12982f305c2748c0498270db454949cb9396139c5764c0b9d322cb2600cf0305112f7e21a85bc97132ee42748bb495ef) (ReplayFast.packedGroup 6 0x32be37585ee96e72dcc01d4c2b891a30aa655ca3909da30d2654d145078e3dba64dd12921f132462838394990f391c75986389907051c0c281870c750866016821897bf0a7414d8dd2973f3ac45cf80288f5f29cc0338eb117be00a2381c5590f5e1314470442b89c210aa26ecd31260a13ec80483910e06137251ac54b0bca3914a0e85bf272a476a507ca0f067d1966174836f0cb116d627d85b5258a389a507c1291f8906560ca8a0f033a28d263dc35b185a4df2507c987032a283a637c91709d626b2616c355030a0d6a612cfe51eaa16f2605c4550ba52e665cc891697ff104c29c4b41968214d25d4ce1b1aea044468d4ba7827e10d426f4ba18aa22e7e6b0842c850f4c5c143448f906208ec44c41979c5e123a0cac197032a2fd25ccc9ad0332261a5c8c4e709d630825bfc57d0b7d2df62f38e4096f704546ba442d885a3e12219c4331f550fce1f9854b1f71149e249852690033d543a043e987d220025bbced327052dce2cc89c295a3120c1fd8ad109712d0623c84a8965f3a043fb80251cdd2c5e0c384bc95ef152c3054ad181563d32247cc07091e306253bd27b1f5d279e4f38a76958f07849ce9298880310046474ab39b96044c6854a838d4a19e40598cf094ef38348428cae880337142008dc885630ac41294a738b7e17040348eb094e335e465d810f1a3d29b65369063190e08b46d04a6d9b7a4ffc6c34a6b9b4a10046d34593816a3b0a1f4c3e9045a164a1f4cddf07d237ea529ca5319260ffc6484a53880610146ea4a21813602a40e24a0d84e248aa4fec477270527e66418c8b0b4a31ea4f9c0bb034927be941828493cf279c65683ff1951279e2018e0a93b30f8425249c3996238642008e0e9373035c25549b7855617ba18fd147063d26ce7f6899b881a0c224b4c8a920a5259e8a6861692cb4bcc61284e31859258e27484e509da289a119cc6f07b63e8c47e84f70466474491a496189c235f2183c307078e137a4afc9c309ce2a722a6d0070a9a414a3c4d40b1e6e0a949ac442ba546420c215813d0051045e67081170f121e2c4fe84eb17411f6606187d8822f338408b495b93ee139c5c94117822e0f844ad47d982d63b1208bc95b0f12045c4af80f312c21f648758b1c92c3130407983db14f1257e07989b292b71e2408b80f3153124d68f291bc923b019c03190408f370474a1047898c1e185c3b886d1130a1e6c1f087888f371e243c5879b0c1e185c3b886d107b62bdc74c88e712172d4c27389e690a7169c79f482b90a650e23cec06700c60a323cdc60f0c2e1dc43688e9911ce2d6c27589e68f13338430786170ee21b443c4878b81e6045a3c4ce9913c11e1e96f8f2f0c71195e1b78f0084ab026c12a4593995632cc2d28c9a896303cc1b08ceb09624ad227cd25d0c1512c6178824906b62a0c9be4307a202136a08bc117060e12c44b484c7170e45841ef8ba911b22e9a258c3070c1e3b842044307860e12c408b84f907c2257c2c984ed1215164e1f0895f07be257426084e512c64c944b044f9860e12c44b290eb128512c608b8307098e13142588ce107be2e12258c117060e131c2628ce1173a2e148b088d9173d0c1e27c83070962183c2c986170ee21ddc368865507be0f8474c8933129650d44a445d9929a13944a545938c1e3b844a344f9860e183c30b87710e7e1b4474c8656860f12c408b84c7098a13e42c9830719c20f841ef8bb917fe00642768a148b2713e408b84c70c1e0f7c30b87710da2302a258c5d90962183c30b87710e7e4b4448484ed12960f8432b44b18962045c26385d90b260f7c1f092c08b27183c30b87710da21cfc6408e9916820f6c8ae44b1822e183c30b87710da2164c25845d9822e176430786170ee21b441b487871d32239ca1b89508f0f183c30b87710e7e4b444a784c112920f7c32bcc8112a10c1e30786170ede1b64174836f060e044441545d9822e183c30b87710da20da427c85cf1e7e164e26284c707be3a6459f44f9822e3384258c4c50c1e185c3b886d10e7e3a641d7cc8116b5045e25884090962164c08b83af16e5045e258859312d229dc5bf861b0ef61bdc3bc86570ee21b4427c89fd032a4fbc08b840889f312c420484b10b262dfc4b48a770c361dec37b85d907c22e4483384e5033a2e6427c8ba08bb312c42c98a7726062e9a2c9c4b1144116260fc913a89631624258895b123a186c3b8877b0d821bdc2c98935058a3a742ec890b02a209bc0f889428bb31624258895b123a186c3bd86f70b2624d490b8e9d02d61ddc32a879d0f36052c92492370186148c88945938b1212c44ad861b0ef61bdc48e8613066a0b2c92484890b26242c275839f09ce258c0c7853712c1164e165940f12ce49241b485d912ca173c79f859312c6124c4ae45d98bb2250a258c9b70b1212c44cd87870f16186c3bd86f70ef2195c3b886d113720b143c493ef13b126e64e48ab3032a4fbc08bc11705fd1e2e4f9878a936f12c42c489b6933712c42c489b7133626e430d877b0dee1ddc32a8ab31d3a485c91b819d06da1754a038b1c933726e430d877b0dee1ddc32a87710da2430400c899b1d3a43740ce8b6e9337266c56749b98c361dec37b87770caa28fc164923721260e6c2ea819d06da501c53849b794d62c5c563878983e246623c3c61b0ee21cfc368878715a2))) (q (q (ReplayFast.packedGroup 6 0x3c2c7bf85e507564bd470541e1810a32642c581e10442021464c86130bca17a42cd92ab142e181c5c883330746048c6448a96942f088430985e919320d9c322822505b206d41dcc7eb077107860428c990c8a078416ec5d31c9507860428c990442191430985e70bca17a4648837f0c6a2f8496b82dd142e078419942dd94ea0b74534888283c3166c0f083a3142d324630985e906ce191411282d9036a0ee43cd83328443021464c82210b17174c21942218b06021464c86131efe0e0c1bf86072216162c1998221172302143098a17152d162e0798c988443152c648858b04424a9250bc2270b36285c75792da8c0f0dfc9958383070a06247ee8606942f166c5c845838c8a4c4a122d0c3070219149858cd305d6091492d8583142d326667089bf19c232649818fd89f73480431d4fad960e13ac4da4a6985c20b8c5344fab8bca32d27d1c5e5280d3c2e2e590a7252243b4031898f06f64f9c3048eb10276235a773d36927ce10da64cc08522bd263e12691671932306c240898e9a6318043b086d123892d365a684e916b51fce3f9906e98d74b841f34b91844e39ea0f0c1b103c24b6c0918c88844b0d9c7718ee7076d07860f082252556089c0118ee30c4e29ca026c4a3009a4a5215bc2b7077522ee9918de2814f33849084085810a029c49a90e519c222ea49ac4e121c9158e1b191b2814f0f7c6988c6b0ac6021430980a706d2483c2cf92fd115203cc5c840a79a6231ac04280a701e63e8a053c9351a6231ac00c80850c3622fc3b886d107b240cc78580a7222d3e8e9088e069efb041c9dc4f0b978248147d590dd152d34c67d18fcc8a6f13848048d3109f614dc26c839109021ffa29bd0091a6214dc1c88fac9c4f02e47854c6b87be389a5c8c10718d5287e5c88a1e98d70cdc6354e3d8fce38f417e4c4d8292472a2b1c3df0ac51b6e36d8c4d250a12ea703c3d9245e37a61ec89689abf39946af9139026e4ac49d5435d87460eb496580f106b936a604181889a9706e47be4a17a892285a14acdcb1b52352c6f482951c0d158e67080850ac622fc87241eb85da07aa58bc02907ee12fa2b1ce2706ce2c5c0428645070227c431680a107b240cc2b1860a9c4f02146ea8ced0109375667390a499ab0e044f8418983724ebc0c44b17810a2a6698d85450ff928d658b8eac926b184c9e947fd87b2414a3c5c38114c9055e079920d129d02160ab8cd5126a2a6404280f3193510ce3228e4a82af055c042878b0c2602140ab8097086615142e78369146a2ba498d90b51baa1ff42cf4433a16a42c4219850b2106389c7c94a35a09e055e66a8a35152e02140ab8cd5146a183c00c86170ee21b7c18381291dc2102452a82e91479055e66a8a3502ae2a5a75dc2511c85055e85a8613158e055c75d859e99ab02147d18cd49f5f08dc94c4fab9f5646e251ad2d114693eae27484e315f11ff63fe840d16053e661b48f3e8f17173c73c878a9d7710348584a35810a2a643c5904f1532183c7cc8a3507be3aec9f894191f7128d654c8f99146a2ae45a5923d07be482a51aca991f320f7c2748a349f33021466ac78b0c264e625c6c5cf22052a6698d90b5010a0f7c1ec8e4301e640dc18490a9253128d67d58b3e93ef142c3c2408587be02142e78e79146927369e086d4810b33844e68fbd19c212947cc89cd1532021415c8fe91f5e2b3c5c689f7170a07c4246806d19a93ebe30786170ee21b448d78fae9fd33aec58e93f1283527366708f99139a3f6667089e095333e6467089e1139a2a647d7cfaf1f7b13041734a9999c2129430982c703e2365c6cf833305ce10140918c7c939b186c3b886d1153227347d74fb9956e130455e4faf93a213b457d4a99a35e2a627d5cabd1696123491e4f9999c226fa75dcb4b09822cea74cc6d31d3128d61f08a349c8f0d841268eba8d1b10bc9ad824b00521a3426f46cb852e0e643654a35822e391c90a9397022e42d451a840d1c8e151498d8ca904962c0c3fe4a35822e391c90a9397022e391c90a90b50c26167c2e385451469391e08b8f99216a2b1c0ab8faa9c1b497c9cd41579d66142c7238157069a38327d5c3e11f32045c85a8ac71187151446194009f474c6ca1c4f99822e35c685a86131ae1230e2bd8e5d1185285e50b903c99b347841d1835494034c745004ae984963aea528cae914a1333e04f8067012a02840518ccf1d9a33622c3ccb50a02161a7c0c579097533660318cd89edf025405082db26793b4e0338063012a02848244cd999b232243ef4ec3803e00842aa4eb38bca4a62737cfe51fb21702727d10709712ba61658ae89c8f152c2f291431ce6163a720c26903de485a717ce711f31389ea0e81570bca4002706d41d257e055a705c5e90bce02ba174c2e91fd1369e6d38bce99374a8c2858c9a9b4f369c5e84a97952e49d26eac54b0b9628d62f28a351f6639742c7425ba06e096a6e9c64507064a02648c54b0bca17e42c54ae9858e2ba251ac5e503c23ef451a44f9a34a13e21f9cc91022d0fbe1f783f29b4f1edc8a692609b4b38f429c4d878b8e0894563905a9afb42d46b8c3df0b3d273627584e9139935866ed8db122ee08a47c08e00952f138c2748a9699e30b1c7d840db8c8a036c1dd4ceba7d24f82659c49d2715324632185e51f7a47f4a0382471921275e4eb84eb1619) (ReplayFast.packedGroup 6 0x390a4b1c2eb1f8d15462a89226850f40dc143493d85d60e2c7e348f192c6287a44ec90709ce249a420c1ff1d41055e0ab84c524111b6e08290c307021b6a40ac55714850aa615491b08f63174413e8c988f5f019c031828a8b1b15c4870858c88973384225445984963cda225c225022e053c2ab844b08b20da48f8863d2176216231ec07d06d217248738f3728160594123824b1f2a038c16d8d9908b9133e21785c91c9a13647e288150c5e04f412587ae88b30894309844b0662155c22c83db0f611166225814f0aae0f6c01d84c70982055c840893c889703cc0a743bf8b923f3c2178bbf1f8909d68ef82748773446c75642258c7a513c112438388aa440a112c63d029e0d9c32284331e8e4acc11281b908b212642258507031108960a7863d0c8a4acc3dd861307720e0c52282248707053c1dc81b50362069c31e864525661eec1b38f470aae0e0c93d88b10486263c25f43b9829e0efc30983670c8a0ee21dfc14f0c7a191495983671e8e155c1c1838501e63d3c1ed803b11e20efc9e78fb50c361dc43a980f1113a4a8c989841b0baa133c204884124d2183c56948f187b610cc47889c501e2465a4e2c36708b60592420c40924d2210456e498f821603a41df8e8c90b316d43764855931e3b6a3f5c9c52026094401444998fce06e43258367219a2d7ca23849914ed18f62ab82959ec600ba09cc13905a20a522dac027041504e60dc87e723862a4ca1193670271162e4ea8b648853083c01743f3885e36b20a7c14f25a20fca0a7c3f30c1e1fac30b877b0dee1ddc32a863d022e17240a78429274a139c8be8b310c86215442c8aba8853053c1f9860f0fd6185c3bd86f70c7a045c4ee93d90b9216d421782211f6623642c5414f8fd60fcc08b863d0852183c30b87710dbe27242738b2516620dbc0a7833e9393183c30b87710dbe16d42758b27141e2cca214c3f30c1e1fac08b863d13ba276c30b87710dbe283c9ec43f38fd627a48ce81170c7a0fcc4e488dd03da27ec03d84e7159901ee2e48361049a4a4403d842d00c647ac5188c2d2036382c21485c093f746743f581170c7a16d411093d093931fac31e81170b9227241b082211e7e1cf21f9c7eb13fe27ec50b84e70e7a0fcc46c8b96942f1fac31e93a5022d27ee3f58a170e7a0fcc4fd4a178c7a1fac08b85c9085e3ecc4fdc8d913f527fe3f589e9233a18f408b85c906d63cfc9e849e98fd6045c31e93a5279127561288a308fd718f4a2789d519c246743f5860f27a1275667087eb0c1e45023f5c8e70fd527464ff8fba8fd71faca27863c92bf0dfc7dc495b8a9617943d583f526111fae670895b12be46743f584eb1615257e8ce863d274a1e1a4adcce1081218f49d2917c8fd710248ce89d4844310bc11091668e7b256c275873c8f87257c27591728f0f1e1c27184e713a11e1e57e84eb139d1cf627189f48e0700940a2463d9fb232640f688dc860b0bc418243898c860e22303c5dd0ae50e269828e0b0c6e18e428283888863463421845b1a606291a2c5c9e9158251445ae4583899a39721c6c38d0c790c162a983048abb079c3c3454f804a48ba0f5c54f03d514462a5873c885b154421643ed87da4ba2235c0952239117e0b9846a855307fc2ae42958fce3cc213ac7c1243d0886a198fd083c3061c9f6402f810a191464c836703c223ec11082a908be393413f802f034e2fba017c0851932078411082a908be1914726827f04ea399416990c30556184c6af88fb070214442c184ab02964d941ae8065052a38246d58e191bd6353467980b9005d0a560428c9903c2430c11082ab0552117c30982d31abe23ec32283811a4614442c1936500ca393413f827506ba3b3415c85d506020e5c2be82950b16185c2fe85f50ec21cfc381458ba186175480c45839cca1f9c98288e88a231444270936488bf430c2f2858a8553078486182210556399464c8367136e0aa42e5845f1ed6069c7db80670519117e16990c3055623ec62e88b0855307847328221218626dc1558645070232641b382d919a21dac0658a650552117c7258e4906b91206850832288bf430c66985b108650aa6a2481e0844319140f08381010a326473288fb21863b8c8e381a7205608846e985e51f6e0a142c54221810a32640f083810c8a471c47d90c31dc6069c8158d230c26166c6678e0b0b16057414241e18c8a021464c836703c208841bf84810552184c2c1860707460b4c31a838506ce052c1cb84cd10ee1f0450b8ef727ea117c2cd8e1d1aea38640b6851d0bd72cac8b844818442160c1bf81e119320d9c41b84810bca17ac93d8ac30f8512060428c9906ce078430988370442160c31a837f0b364aac24087c325b211ec8668a751932184c3f54481870621dc2f784812545285e1bf838506ce49ec032806325d643ba2c1c64519320d9c0f0822106fe160c50b82a90c0f393413f860702c9285e64c81e104420dfc2c187c306ce191441b927b077e160c11080851932184c2cd8227142e1fac53ad2db152d285e3f58edc8f8706d4876807725d6181e0719196844307840428c9906ce191430982250c0e0884726827501e60ccc5328065003a1f0c19d942b0b41181e3098c9903c2191411282d305a24c9c458863a8443184c64c81e10c8a0894168822124b63dfa110c1e10c263264322822505a6)) (q (ReplayFast.packedGroup 6 0x2e5c07681e084ab045c5fd8bad06de2f620f0c5cf1f32513c1b4932f183e078479e83d7087e10bc8fc8b97027a477c28686330aea072c0728255100510bea27837d8ad2439a0f0cd5d01ae35741ee84ac825b13ec0f08bd7025a10bc1be8018885f04b462781e117ae23fc21784e31886137699a83d51c8604fc81a442f825a27221bec12d189e07845eb89c909c63f3c621412d96d2415c2178b1306fa30d40968bf905920e6c37783e124d2314a217c1e117ae0d8c1be945318690df60f08bd709ca0df462141e1825a2fe45b481e1085e2eac1b784fb09ba313c36e8c3509ca3d4462144dd83c213ec0968bf9085e2eac1b78b690a2e1b744e4442f867210bc29b8a3909d6139c62784dd188514de0f08537067210bc47f83e107aa1e248198e2e8a6f10bc61a89c909ca14dc621442f885e13ea36eceff0d9e1b4477286ef289a3db227dca3909d63384627442f83c2172c1b48f3f189e2724267842e83c32da40968bf9162613ec62986f91df61b5436886c50caa1bbc1648e332126379413788d3073608dc0c7815118ae01ac5d5836d147207842ea923683c318e431f86270c5217040f0816489f72c4c5b4812d17f20b241f08c351392139462184fb09b604a488f889487430e6c1d086ee825b04b462186dd06ca191471f8fe8825b1b741b286451c7e2724322812d26191d4616391af03e2273236ec6dd147240344e88c570ea2314c589812d175649c45b449d18dba32ac36e8a391e0e40123a8c3e120021b743a88f0719551d465898c570ea22f5c11d812d17562da417088fd02520d0c74c86e08ea3192c36e835f1e7a32aa36ec6dd025a4e6236ec9c9189e23fc2718c43077e313c2718c43025a2eac62b801917ae1b744228c528dbb2c4c11d8b6905c21be417d86e10eaa2744174427f85c607c48e282c70db904b63a88bd7025a2da477f86d50e8609fc3228aaf13920d9c4228f4718a643f462b427f96d209fc6298c7318ae14fc6ac8aae98e709fc629875117ae2da477f86d50e86218c8378b1284ff04b45af812d16d2315c13f8b130b9e10ca13fc12d0ea209fa217c4e3188504b6655812d06ca3c442e49018825b1d445eb8b6907c2314c7888a390df204b478885c90ea22f5c8098c4318e63f149ad842f02523ea430485c11de20db49c7501389ce28e2096c2371d3604a40968fc5188540162738c429e231d445eb8c571e222c4c5b48735155d3c4651c83650ba2404a3a8cb690ea20d7c5578f1103f2314c2e79005203328e4809ce59201b13ac62750058ea2173c98791031886138c6274f1185fe2abc7888fc718ae0bac47f86d50e8643f488b8c52a003310c7f4c4e518691d467e38c5719a608dc1bc8b13155e2da416381f104d21b0c35f86d30ea2471430293a30b5109fe5eb82e304fe1b8436991c5155d09fe171823b23620cf4094836d152606e41b38165019601ac15c864b04fe2c4c0418f3d18a607fc4e682fe84ff2a4c0dc836702ca09fc88149c5938a12e27eec4d725493f6659982c915793f3626383db007517862f084229f973f1c00c4aad829a33ca533caad14cd3f1e17592ff1e224ce4a124aad955a4ae48c48ac4955b2ab495c8b109f7b0f5c042484586ce21127ddc2df27d5391e2e78545012e0934723935b24293ee61ec8ad106113e5669189b69efb16447f64f6b864e1e2a7b3c64128213d3e04b8fb8934f0b1c10989a7235d34c608b91b5135530b6934942e95cf33c4698923e8e6b0b1c39a471f83f2487436186d30e3e471430290c88e6b07c46f2873521b906368d9838b03192b5697d803a950b30b454282c715cd14c673a9305116e02ba198c30b06610e360af836a8357190c27d942315aa4b5c298913109b244dc44883c701ea06ac057912d1c160e32102c2050051120630484809e6b414c0854f318c1639c40758ce49e1702ec0254f0981c23b543764815902a499c59a81f115cd3bde1af8a049dbb164497e45b18b6245bc55c45b1a33a16c24ffc225022d22164ff88849d6b018c034845c9d5f310c5cd8213154531de088811318ed2156322837f10aa3ee2750c8d70c124da2720d1330c1538262a2824d085a0b926f5c1ff05c604a48d882fb0dc136b64a0823b12f936661f08c4b15522d846bdc1f920fd0a0e8178fdd050614a2633c09b01320e5205bc0b72795248e0938c6712450d3e1a7900c88df07ec37d846f267e4252631cc6314d9357e1628e409a4702b475a4227844e4aac86b4ced99ce03d4819921299a3123498c4ccfa5e22502657c4871e6932466e2846f1b99123e247890498bb40c41454c2d85960b245264bef9aee35ec2f88d6897c332bc8d04bbfa28e3f2c86b4b97a3f200a25c8d0331efa00a25bfd2e320091a362a2868c96cb190499a4adda60a22dc73a803d15ba02ba50bc1bf142d2d7e2e3910295bb01e44894ad3926a381a3c5c3670f152a5e1f0808494ef365467641d983b241da53acb35033a2542532c54b1c8a2dfa522c3d72065290e2cd8da2943f0b5c50f463d83da18f250fc5a11b45285e9548f08941f0f6c8c849ff83f207d455b49fb86ca1e2a4edc40903f2276a4f4cf6722ea07d455d49dd85da0bbc7cb80f493b710240ff8a4e9083210448c81f912651b7636a86cf0d8a3b9413792030db9275617792129393313c2748c34938b041c9eb498f87aa) (q (ReplayFast.packedGroup 6 0x1c5437f866b06a24a746e343518162026c2dc8673211a36040ed8fc10d5a09741a8892300e919ce22083c721a5178632880cd1b9202c424b8441088a22bc6e345df82da03346e484650ca202c404e84f30e2e1cc424b8441088a371c9af8ef889e700ac32886611241090601b80cd1b92119432880b11ba209046dc80d51ac613cc6e383c3088a125c7a487170e2a1adc38685e089e737441208db901a2035401b8673048236e406a8d6302da03346e484650ca202c404e85df0d6e1c5c398849709e611042668ef88d6f194437f934c8ce7323c0158d6300b603346e4865109ea1974490448588e237146e684851b9a371c1e180c91ac605b40658db9006e03346e484650ca202c43398db5213e4f2a339cdc70196031c0668dc9013619cc10c82771f8208242b4903e8433323c62482191b0119ce1e180cd1b921194328906c890b03246b1816d019636e401b80cd1b92119432880b1090a197433386610df61c6c9e58673092e17c46da83c10882434c6e844858192358c0b680cb1b7200dc0668dc908ca19440588485092e17c42208dd1115e36d49e586b70dfe19ca457cde321a51ade0648d63018e323c3288009124119ce32880cd1b9211941f344858192358c01b80cd1b92119432887170e261bfc24290b709e912160658db9013a0a641498dd11b6a16e42288de3087111c66e684850d6e371c1e5847119ba032c6dc8299052637446da845121a511c66e684850d6e371c0668dc908ca274433686730cc21c6c2388db901aa03444578c8e93a3373424286b71b8e0f2c04a89d1191e03446dc8299052637446da90d30b721104740908d1b024b940ed802893a31adc6e380cd1b92119451c8db901aa274251cc3cb0ca20a6414984711ba236d438b90d30cc211047fb82bb0eb5274635b8dc7011e03346e484650ca202c4457865d0cce073438d93609247053469948af9ac600ac32889208d6f03346e484650ca222bc38b86610d6e36e406580d501a233746b18c8f005624869ae8dca915f19440668dc90162125c2228cdd019636e435bc2990d6d12160668dc90126337406588ae88e319440668dc90162125c22080cd1b9217c46968dd0812703346e48dcd08ca1944058805b08e2342c0198177012511c60668dc9013a026c04a84711ac61214457cdb90be21ade6e88cff1b9d1996647802b006236e402d80cd1b92119432880b10136111471384971eae09741308713189236d476791a3204234cc1a88dc288e337340b6805b019a3724232865101621994049c67501261c4c2668497088211142384665831e19440668031191e103c29988ae8ca303346e48dcb080a0ffc6478dc51b9e034467f8db90b0317c46e844a38946371a238ce5d1b8d090606685f11b9106462f88db881b30f1c869843907c636d42d1856920063602066c0b101b203340698cdd191e00ac0c88dd108e2090402390470b024602120c1911ba2034c64782411b961606201849f9b9e33fc6e242418322374406b8d63048205b40b58dcd0c6a370a120c1911ba2034c0668cdd01ae358c06c8db90162248c120849e8947052c0a68d3301c6426224fc65f0cd61984647803123a239442dc8db527962d3c648814d09ae34ca239cd6b211a09741308d8108232cdc6da42418322374406980d701b202541e582411fca42a431185811de630bc54a8473094200ec376808484830f2c33286510cbe19ac32e86b7032237440698c8f01ae358c0668cdd01b236e404c84110946127c77991d121a6168c6da8293169e0984936814b029a09041cb89211a660ce49ba81429247371c7958dc50816371c7958dc503223744491802501ca3e6a491cdcb0cc61a7c23881911ba2034c64780d71ac6033466e80d91b7202644e889230a2e2d5c7908d33029642424e8ccff1d2d248e06980d708e7372c6b18923151a12d428d8dcc88e3034c64780d71ac60b3e08a8dca832303646dc829901a6323c01880cd19ba00ac02d80d71ac602c42398dc508e2372c201935d0cba197c33286fb0cea19ac328816702d234cc68589d11b023cec132819118920b3a4e8c0e7012a0f9c1e086ec88e7102c06c8db90532034c64780cd19ba00ac02d80d71ac6372c08a8473096a342c4e8846d1b8e112472884f7094927460b483c50162025475c909718920374376447381a6323c06b8d631b96045406c8db9053200c40668cdd00b602c46e6851b08e605b47628093029605342668e4f1a6527367a693b6939319048d08f7b0c7102f634c80bd0a4a0b2c0d248ff8c822c8244ac36d0daa435c32a88038baa48fa37cc2c703ea1d7a355cde50d561b0a346c2c703ea4542326c13f27f514de290851f8a46147c7874521a166148479443439dfe1b3c77282e306d23cdca05823705720d0c8798129031e3e7227dc36f0db912b69d28d650a162f8221fc6d50da2195437786411e020db48d58638885f3f3c00c434b86960f5c346836a86fb07c4366876086370e1497a42499bba3e5464441e1a0660c6a076c0ed06d23e74071806503c2092479b41e181da0da47ce80e300ca0784124c3d70409078607683691f3a038c032944f281607841eb802904920df20f0d40b054a0da40768f9d01c6078409f935886fb193475640ed81da07842a28c2e83c30f5c98d820508b200a2076d44f06fa0f5c0f081b3265e) (ReplayFast.packedGroup 6 0x1bc0ee807320163bca039c0b700de077404c809b013a3edc66e805b019e323c01580d51b7203346e4804d1b9a11943288ff71506197c14b8299052619ac6e18dd11b6a3cbc1a682530b7209748b58dc680df026404d809d1f6e337402d80cf191e00ac06a8db9019a37240268dcd08ca19440588c491b023fdc54182650cbe0a64149866b1ba236d48b580730ce6371a00bc04d099a136c00b814b019a37240268dcd08ca02dc04c80eb2526050c6e1835305d605e46da806f19ba031c06580c9191e36e46b191ef0a3a0e6434f89f3021a2732037c0b7002e052c9498dc301d602640a183531b6a01346e68179019a372423280b100de36e406a80d11ac6323c01884f326a501be05b8017029603ac04c814306a636d402f92931b864d0c0268dcd02f203346e480b1057209840378c8f019e358c28e817107320694086942880df03346e4804d1b9a119405b86090ca20104018802b0d4a1db46248f311b8d005e0668dc9009a373406c80e71ac60354067813319ba01346e6806f011e024c3328dc5002e371a037c0b1019a3724328804d1b9a11940998cdd01ce358c0678c8f01aa36e4278802b0e621cbc330866b1fee0b1c03740e7819a37240268dcd08ca02dc05880990a3a05b40ba8dc301ce342c27887370d4206840888dca82eb01346e680cd1b9205c48b883991b720344647929b1b9505c60268dcd02da03346e4851d08ca2caa099c0cd1b9201346e68465016e02c404c80cb019236e46b1851d02da02f40738dc3073217aa073c0e902da0c5c08584f1021a1cdc35081a0817b03346e4804d1b9a03246b1851d019636e406386510162027468593b727421a7434c866108de02f46e285f11f2615ec6e840c181ce2aca026c0cd1b9201342338463093e374205ecc8f0ca244d47858cdd01963bca026cdcb009a02dc0608c8f017a04545598d63062e3afa060c0cd1b9203440bb8db8817b013432880cd1b92323c05e8d630a4a030468584b51b8a414439084c8818303346e480bd1ac614943288725016e0a2486f8d32817b02dc328809d0132026c7db8cdd226a197437d81fb017a342c14490111a6502f605b86090ca203346e4809d062e03a425a8f871b8a06f40dd81af282a4a749c486350782371c1a690b126ed013605b86090ca203346e4809d013602546e180bd19ba01346b180cf204a323c6dc8297018205c40ba8d331a1612d46e280e7226a197437d9415253a0f046e38fdd1e62110410c40e7821a466c1758fa08183323c0158db900b602dc32880b10cf23a5c62481dd201501366e1818f0182323c06883b51b96030464780d11b720e6414b816b017a337402d80b70ca203346e48099012a1494026810d0222342c25a8f4d1b8a40cc01b83c118d5013602d85931146226c02687a4818305ac05e8cdd00b602dc32880cd1b9202c4018802b1b96149408a80c126ba197433181fb0cea1a7c9a1837116ae3c848148d330296342c1a98fa8817b19440668dc90162031c06580c9191e36e46b1839902d6372c3ba80c1000602f2060c525022a3bac9ae40b78ca203346e480b11b96039c647813319ba032c0648db91ac6149408a80c1016e4d746e18663073205ac95b40b7826633740668dc9019636e405b81778be218d46e840c1826633740648d6301ce323c0668dc9012a00140168d81018237440bb8dc501f63c246854177826633740648d630196039c6478dcb016e194405884b519fe342c77981690f0503060998cdd019a37240658190817b0454018816b018202f2099c177012a027405b809b0266358c8128db901ce323c32881a31ad6097413282611b0236d410485691b9d09062308dc6834705dc04a809d016e026c0998d63204a039c64780cd1b922acc07084b51daa1bb410c8dc482ef025404e80b7013604cc6b190251b7203346e48581088203346e484451a5a371a099c0e7191e00ac6e580b70ca203346e4852526ba045432f86630cce19ac34f871b16ae34cc0998441088a05da099c651019a3724058809900e2125c23084a281cf039c6e2809d078a103c3b38dce81cf031c66e805b019e358c0688db91b9602dc0668dc9016202540738441088a371c1e392ad25863f742668d33029a059c0d1813301ba50920d1c463006e1494349868f1e661a6416181a281cf03346e48463019e358c6e580b70ca23dd438b87150dfe1c343358f5f018e33740678d630162026403880e702960534266823fa6fa34ca10ccdb91b02086478a908c839f34cc0bbd2c71b8d039e058809900e241c425140b7819a37246e680b701b314646e540b7819a37246e684650ca211c46e2848519ba03646b180cf01aa323c6dc802b002e371c22286651c4e0aec7ab4017819e323c01580d51b7209040668dc908ca19440588017092e3d5c38a8c490cd61d6c12e82610821005e06a8db9019e323c02d8037019a372423286510162027404c8095088219cc6778db5078e0a4c21c85a3002e1aec76f86bd0cc219dc70f913502e6342c0868d3301ce3cd200bc261052600dc11f81cf002e339484f80b702e605dc69980e71a150366120805b006e03346e484650ca202c404e816d06a213d476b86770e2613cc76f8497191e110422280d11b8e36e46e7841701b10d4612080cd1b92119432885df191e03446dc82970526370c6da85e10e2e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x323a00bc1b3016600c428b800b0a5639446e68dcb1b8e005c22f84d31b8a0a443d484770ffd0366005816f01b214ac6e682890d061a4496684cd09a639446e340d981be05bc00587811b92323c005865d226a03562028dca819b033406c8dc900e603540008dcb0296145c00580e71b8a0ffc231804f8222013c685411182d24e8400a869881cf103c079805681b303cc72940d5817202d46e48d630366394a064d13501663e2a060c699057e069205ec487015d005637d81fb07ce005477440ab8186002c01591350cbe198c335869f00e204bc5ab8441039d023e2d08dce80e7002c05e8dc91b9602ac0478d0b0182032464780bf00e626340798127167e28540c784c90e3a1c840fd8663051244d468c869702a501ce0398dc5078a02f46e480c9191e02fc6e580ab011e342c060800b0002149428c8d631b9a060424180d51a660a243438663226a346466e8d8100c6057473892b503890356032815501c646a47f740c98156000402940c180021014049c053191d023e0558dcb017a3724000808f080a323c08d8056811f372c05e8dc900e63714055800b096a373428c898d0992046438e8d63039a08aa039c0ab1b9602f46e4800b00020f941ff8eab01c2030429285191ac6373402881811e36046475f8c8f19ba1e9c0e2802b002e052c0498dc7206601cc04740c19b9602f46e483ff0156002c4c684c902361c848288c8e8157373c1fe8dcb017a3724005800107b610346e280c101e603c484e83d1191e414434387210992149428c8d631b9a38e40c0815519ba34cc00b82891b8e342c03480ab284e3cd2060c0bd1b9e10346e283db07fa372c6e4800b0002020466e83d1082e323c82880170d0e1c846e384c90a4a14646b18dcd03023f740e28d3302320a2468540ab886e10f495280ab27ae3d3425e40bd817a00040608475095503060608415191e0ff405e8001094e37146e58dc70192373423c84aa81930f0c0059311002e358c71c8cdc8183129405ec001017a371423b91cc817b372c0058457089233746e380c1017a046c72940c187c20f6c0608dcb000200ec6e780c90806427464740c98002398409340c19b96002c22b83db089233746e38051017b323c00bc403078611a483691348017005c6b1800b1b92030405e82a7220902f600b8d630016372405e8c8f1566030408680e101ea057c72d852f0a5611541538eec8183005c6b180bd191e2acc75f80e102fa002c6e4800101aa126c06080c900ca05541c38142819303646dc80171ac602f46478ab302fa002c6e480d50936000406090151b6a0a4c2958dcd0a2e032466e80b3006234cc47e845f1b8e0f1c65940c18016372400b8d6301aa14ac6e6849d0a2e03646dc80bd191e2acc070817d019233740598031021a370c41a84b7052e030206cc0171ac602f46478ab302fa002c6e4800101aa127424d8f251e1a002c6e480171ac614ac6e68517017a323c55980e102fa032466e80b3006204346e18835096e4d0c060c0c109b63974699845f1b8d035600b8d630016372415383db1371033608f8d628193005c6b186e90191002e005810d1e820332064c0c9191d0336647800b002e358c064c001021a38e40ae868108b6070c0be8ab2801702f40058ab3191d02f608680011d9901be2228e5e8017005c6b1817d021a3d344ea80171ac601bc66e810d0002373c84e80b700e6019403380691a6636d46e38f5d191e00ac05c8489025e002c3368dd10dfe33fc6e28401253902de647802b09120f1c1e28dc71b8a10048c98e7e80e73c340f0406f99ba04340008ecd191e00ac037814b1b96101404980731b9d024e1e383c51b8e1bf46e24073802e358c0378001021a3b346478dcb15663afc0af80e1080a052c66e802b017201cc2068dc50dfa371c0349033011f01a46e284b70dda509410c8441255901ce0a58cdd191e00ac03983e3088201c433686611fee312403acd6d10b101ce6dc8cdd0ad2159c6c08c49051e4ef2037c001021a3b346478e7d1565013623384651ba249f46e64017821a00041678ecd191d000604a809900de000466e80c700e6052c00b810d19da273200bc00119ba031c6478031019636e40268dcd00de358c0b680cd1b92147400b8465016e19440588099011e36d403a825d04ee312478586cb0cba198c6e1869f069e069469982c31d9d023e018816d0a3a11948f793cb0d3e19840d282cb1e1501d60008cdd018e323c01880cb1b7201346e6806f1ac605b40668dc90a3a119405b86090162026c0f3825327ee0d346998dc300ba0e6495d4073800233740658db9018e323c0268dcd00de358c0b680cd1b92119432880b100e61a7434f866123de36d46e780751a3236042b48277041101d605b800119ba031c64780cb1b7203346e4804d1b9a11940378d6302da01cc34f91ef1b6a079c05e80e90132026c08689cd05d6094c03b80f480e7000466e80bd019636e4063804d1b9a01bc6b1816d019a372428e80b7016202648b881a1073204346e18317139900060268dcd00de358c0b680cd1b92147423286510162016c03984970e2a1c4c38c866b0d3e023c8b881a100e20434000802b09ea323c7418db9057a01d2047c06f1ac6005c04c814b029a08fa039c017019a372404e8441088a3be46e3406f819e035400b804d1b9a02dc0bd8d3302e6) (ReplayFast.packedGroup 6 0xcdc6cb8815005a0e7c26286ef0de22c1c36887730c2e180417c882a8057001c2d08035150a083c16b802b066e365c0168115082e3272016c93f12a207c4495402b800e16841fe859b006a2a14037820f05ae00ac018802d008231f4209840d023a367c6cd80fb1a09010640a804103e629340fe8a608083010405880c3016a02ec0cf8ca118be2c1c24e808280830ff4016811d0ade0104022804918ca329c64f857d24ee3234344868b03a23adc3828091043501262b7935d009219740fd80710afa49dc68a4071a4ee3422022c56f0af615fc65380491b8101061fe802d023a04342b7804118ca05a407e83f5193d01061fe935d0cba07ec1fe811d081a01047638d0e80831bec2b7934c805b15bc1078d97193a00b405d935d0092197400086fb0afa15fc6fd934d1be500c610783010c1e0cbc30b8d97193a1ddc3bd8815006200b405d935d0caa1bdc96886610736298455f885102d633c49b18e368057001c20b85a0800f00d4542806f041e0b5c6d18df9102a0cdc1978007008200ac091820f191208740798c9912c23c0a015cdf9041e368c5268a6103fa00ac180810d1bf202ec03880451a2619740fd8ec680830b5c5428df91e2e35a2003c20f1b46001c1cf86f10ee6185c3068b0f24a22d8a003cdf9000e00ae0918ca4800f04346fc820f1b4600c401680bb00e2344c0b4800704220c4481d8dfd1bce017c14e804100e62d8c3068fb11fc21774202802a80e7074c0f88b0f0c1a44fca0788830eee1094302874f0c0d0106555875d0c1a17747d84007808232246df8aab000e1834329407186020c541898dbf042a37f201aca8505ae00d419b8df6806b2a140378071102a0b5c01a85a11c0100d61fe810d0c361dec37b839f213605ac3bb86550d661dc436090b30bea148c23382a300fe3f5c0398035109e43fc3fc4073818601ca03fc0c3104e20a4039c07f0cfd01c6542820f05ae3682037c2d7041e29445338a1f148601bc0388a5105ae365c19b832f00e620c450e407394a20b5c6cb832f066e01cc8408b3880e701cc4038a1c80ff3b1438d84ed092d01ce6d08517060204341fe856f00e6139c26587231d6e01fc2188b5880ff49a438f86af1b1a08c2039c517021a01fc934871f0d5e08d402f803100e501fe07989ec80e749a4616871f0d5e1bbc3b0829f046a424c90b8e37017e05ac2338ec480e329441078a6705ae287c6cb833700de0cbc52188f7143901be16b820f14a2299c6cb8337143e0cbc5218431141d014655a8a3d009f0b2c29b404d94d20be2025cc892762380c65e822f1b65011e9e1910a806f2474819402b80621d949ae4017802e436425c40179fca03ac25c8af7269100060008dc9005637146e58e55191e100c0008dc91caa323c00b8b6b19ba002c89a86630e42372c039851700161322000c02b1b8a372c1ff8463002e01cc28b8001006e0f1c1ea8dc70102337405c806e806f37146e583ff08c601cc28b800b09921c7438586fb0e2e4a746e384b709ee11fc9528efd0882337405c8496805700ac01b8c8e805701cc0158dc908163a2402383e1011d011e2058477000212a2015c04719ba00ac00b8073009611042228dc700d211f46728e5d1b9e10347c98e0d1ec1012e0058dcb080a44d4333871b0cc61a7c32f866b0166005c0398517092e119423384611b9a37446e390d900d211cc6998db916ae01346b140479b96005c00580011db202045b58451088237246e38461006e323c05f8405009e1c5c38a86610e1a3464023804b1b02002403f827708463bcc67f83e8806f00049a5402b8016000406e80e101c6342c699816f0056337401b8ee90d161c6c049804f802e2dac6e480010102372c0398517017e10140554037881a373a015c0e11a16038c69983c5001600ac1fe840f1ed2323a015c0e11a16038c699816f01ca03746e580730a2e002c77486850d0e1a743318b571ac601446479135080a37246e784770ecd005e00b8cdd02ba358c0ac8d3302ce052c03980010056115c03880371caa323a01bcdc50a2e002c05d81a10d3a1a7c33080371b0234642018dca806f3d0c22b934504ee0a0c6dc8db5192247ba015c01719ba05746b181591a66059c02e814b00e6145c0058dc90186068434e86a10cc21c6c0158dc5006e118c762804f191e10047858d1901560b046c0827b1b71013e6e4802b1b8a118c00b8cdd02ba358c03985170016052c06180011b960ffc027402b800200ac9a58c8e8057005c66e815d1ac60564699816700e6145c005814b1b92030c0d086a10e361a743308163000201040158f0b1a3236047689111015609ec779840d1f1d02ae22084510482125a015c0d51b91005e039814b0a2e033464780171ac600ac6e480d50166002c89a80ab0cc6373434f9404805702dc699815b002e358c0668c8f00e6372c03280b30296145c0058001005601c46e28403226a197c331866b0d3e068494d816b1b9a370c23c8b451eee36d45a78db880e3102c811402b805602cc220845500e214a43378dcd0d3e4a6a05bc0171ac60334647802b016601ac039814b0a2e002c000812916ae059434e869b0c521984335913500e20ff42208b410a71005e0668c8f0056052c039800b02aa34cc06c8d0b1d7e23f400b8dc9016e039c0648441088a371c034843d25862712073cdc901aa)) (q (ReplayFast.packedGroup 6 0x50e9918e6682672df42a591fd2876144428589bb086d04be1bf86390f0a179428584ae81d71efc3e991d881073c1477d4049964e01241ef808317990126075800b17a6012408fc1ed152d01265dc8a7d00162f4c024811f025e2f3c30686150eee1acc0998235008625d41188211164e1dc436882f705be050c8918bb282873a9c4ba4133826603ac2e78a7d1cf20b2c5d94133964e002c5e98bb914fa012408f812f179e2b64163860d0c2a1dc43688ad9238a0b7c3bb86b3046208d4108804312ea04cc7538bb2826725d430686150ee21b448e282df224504be0058bd30092186c3b886d1164e002c5e980eb0a86049e7208a96823f002c0938bd2801703ac08f8bb31fce3a8c005411f823e03ac1f08a7d16de03ac97d8bcf04260b2c5dc80491786129424685fb0ec61cec9308bd11b0e375a024c049023f223407583e115a62f02024c11f17a603ac097800b92ea223453e804900162f3a097c0eb07c203cc500411f9772131c4ba811f024f2dbc07583e1010a07b43f78b26823f223453b411983f20b2c11a8cbf0d5d03f60fc907d0b1103ae5e68b27010735ec53e400b96de084c2b7810d01062f4c1998da71b0e002a041c10d16de084c2b780eb010503ee97d8bcd16de2ecc07d85d521ae0db407e40fba5f62f345d980fb17a24dac85740fb8bca03ec2e5854b0b7e044612389c881fb455459340fb95b24bec5e68bb316de2c9c6169247233d03ae1ef810d00aa29f45dc80431d460f845e18b6f14fa0f7c5dc888d00922f3c2528213091a4a7c64940e781f603ac07340fba14603ae322863907b603ac45a8367036a22fc9fa40eb81ce0eb40da81a706ce10cc2f28c3307be20dc2e940e7910e03cc33d916101e204247d2854c81bb137c227830681ab0cdc18f40c9980a2ed457587351675030e62081f9154502e670588f8811f4ca479e404181ba01041f0895081070cb4113800080a30cb4113805080e7191482a40498b2247242a1861f0c920f64829832c808301244ab8799008250e402489570c82253c05c86688093184c024807312a633844a780d50baa03244a583db12924f3c249908e80930124064894b152223644a94049929a138c06140419236020c4a980c9129601042ea8ebd064e250c8d3874b0e7e42fc88c8932808301244a480c91296190431090d7074a0804020894e81070124a06894880931e640248953123603244a5944f12660b1c041894f092617ec3b0873f260e1024a228a9122f9020e6e9808f11660ab4283803c80930374320804912660d9471f40498ade19040248083251a511477b4083929e09742048083128a13ac00c890881bb03244a540d98a02468205cc7990a2e02e420484e909d6138c4a58909129a2d941df40b9929e02e406c85d5008103664a78641128a03644a380dd24b21d643a984e909d61bdc3b0894b12124cd435c893281bb253c11d893309d213ac4a58b65121103663cc8f6b09d6242205cc94f01724894271894c81ab010465a894e80e7255c3068072819b3f1c11240c989d2030e670894e817f469c7f99072817302e448484eb09ce253c9aa894c8173252c2768908816f0c3c19940b59a9a2ab46ba40ab849e458a016c8410059024e4da8b0703322052048ca671b55023e0e081ad1ba639d40574083a70a443c97740459ba60112040c3dd010901fe1928a1680e7239c2044071821603a4746406f81c6056407a405184260002024c799287101169648eb2808301143cc84eb09c624244a68041289e2d944ab83d5099e045c8198c610c161e240ef842a808313ac48484e3129a145c0228799126610bc1df8041128a10244ab8049128e01444a892fb17ca254a028c9451266246c42082c522a1012642289510d1a246a020c4eb1212138c4a68799008a0efc0208845218627fc4a8404189c6253427589090a2e10bc3cc83bf04b2045c1f089511eb20104306895303d610aa022c94b0bb213a4804894e8083251c30b87770caa1dc43a984090a7e045c49992370baa01042d68237047606344a24041928e102430b87710eee19543bd86f7126648dc36087970f2a11b42d292231fa6424c71b86b90bb602e40b581511d8900d630689670ae500c6202887a8057175c1658748800f0b5c107806f000e00ac018919d0082365c19b82d7041e00ac018806f000e467401a804185920b1c52b40359b2e290c50f8c1d065d00c6107806f000e00ac018914b008200d419788dd156a2b041658a1f01e610c44e384e7157500d6107806f000e00ac01882d70069010616b8337006b365c16588dd156900c646e8a3c8057205401582c9059600c458382d7041e1f7ca1c4031800e01bc01884e907b616c2018c517102a00ac16582c9000e01bc2d088850982386c19b80f30d4500ae003806f05ae010401581f510160144018402b80de001c40a82d7008228f401587e3006900ae0158521160d010640a820f233a07e43ef8537006100d628f8031a8722c1a015d05724d5001e037820f05ae2a1401a802b006201040038f171ab5001e0378035000e00ac16b8a850b3600c40208815073e1bbc37887730c2e1804368820f023a3c5c09182f914c231c43cd858722fd0106542820f05ae365c6b38815073e1bbc37886d10ee6185c300860f0d020be46748a61157e2c7c13188e31bbe39149d44031841e) (ReplayFast.packedGroup 6 0x3ec1f08b5b07b6058c0b840fb87c22d6c07d844b16c103ee000815f16ba17440888b65166603ec52f41118bca1eac94b811082ef06840d14167a10e30bc0144163967e057c5ae884d098e36544a7415f82ee2d6c0af83e11695023e927808e82bf05dc5ad81670092057c59f8b33091a05e45b08a5f05962cfc24680010bf61da437b839b06de3d9c0b18b1c82f32ccc306927f14bd05de0af8b3f000214f40bb8b4b20e641743a185d713c21ddc2048369272219040bc417782ce41cc3a1877702ee05e689f8b6082ef15bc000864116ca28120b3c15f167e00041b0816716b605e45a581ad081238fc3208176835b000403d822103da3fd43a18777227e2d845b2917c82f314f4246907320ba1d1439f85d50bae1c443b084090bf6172c12682b90b823b6c20d806b088d059e000836102ce2d843208fe282ef34c45b041678c1a2ccc0008a5f0596503c7d884090baa4b720afc15f16c223641ef8b5a82bf06f45998a5f059649e4839400182be2c740e08b5d02ce00042a28b5b14be05e494f8b07041e084c5998d89038616720afc1c116ba059c000854516b6154c3048abd02ee2d8452f82c7217e2efc0af92791665057e1c0914e80030004599815f167e3f6455e81c116ba05dc5b0864114be49e485f81ac82bf00040e68fd903822d740b3817716c2190430f924f16fa2c7452f82d7044e084c6de815f07fe3e4c6dd41cd838200040bb8b610c820ff4426906b0ffa3302000ca5f00022cfc0e1c17716c2192431081c116ba05dc5b08649157a0c9c58e86f9035b3fac5ad4001957a0b1c0e08b5d02ce05dc5b083fd035a070c58385c7216a3094000832706562c74563804100aa084c0218c8d192a2ddc529400182ce06b40e18b07216a171c0e08001158e41dc176860a800300040b381ad03862c1c0e08b5d04262a6458e41ad83822d740b3817716c2083c2e381d9035a00041098b1d0ad239aa0d6c1c1041e2d740bb8b61064e0cac58e8041042615a40d641c387fa070455e82c702ce05dc5b081cf1b4607342ce81c3158d073e1fe81c102ce05dc5b08b7703a60744735859d0b8e309473181ce83a30ff45bb81c1217a398c0e841d387fa07045ae817716c20c9c1958b1d217a01047498213008631e20e8c3fd0382059c73d859d0b8e30940e7ca6b18fd073655e82c703822d740bb8b611afe084c58e81c3864e365a0e0c17716c24bec0e68595167e07040bb8b61039a165459f92fb14be2af416381c31d7907360bb905916c107065ad8fd905ae2c1c1078da1006207020e2c20f1b45070e0bb8b610656010452f80430383297c55e8b5b160e08d4357873f0f9506f69268b5a82cf070400c816716660d7c0bb8b610c9206f455e8a5f058e10242fa87610e7e4c1c5ad8f3d13c107060e0817716c2059c5998abd14be1024024868d16b6192486541c194be2d740bb8b6102ce2ccc0de8409157a3a8c58e92610e761d8c91f4167837a2af452f840903822d742a094170ec61cec7b28167163907062048abd037a297c11c8b5b02ee2d842c8839705ae0b1c1f083df1696129459f848d1bfd06f652f840902ee2d8455e85d50bae2d7432092fb0c722d6c1b6868d00924c1c1bf874721122cca0b3c40902ee2d8455e8be502ce01220d6c3fd0086015464b4179957a297c1628557157a297c583875e82ef05dc5ad81791d0905de0d6817713ca05e45ae860d157a185c3b886c122fa4e945a5808500da07b48fd826e835b05e45ae860d157a10240d68b330c2e1ddc32a9416835b06b42e68645157a10240bc8b5d135608ec6638048835b27840bbc17916ba05dc0bc8b5d0c1a2af40d685c7152e10cc0f68b330377185c3b887770d8206ce32a81af9c664db491b41ad82f22d7455e84090032012411d89aa82ef05dc5ad4179834a2d6c0bc82251666112c5a589ff0b462c743078abd0ade211c4258fd924463f847d8837106e6122c24885e282f3184c0d28b5b157a297c00381790c8a04bc204868d009105e65ad8179000d01162f29289008906968dd8a96834721342a1861b1d220f84042820507a60fdc59f92e9279d068642685430eee19542fd83df167e123482983d71695067e5ae904f218617543068abd19e2297a0c8cb5d2186175429e860d14be3ec401a8229229505f65b08557109a0e0432290c311f6278401781ed041e452c5ae817d04fa392a0bec3670c8a471c1dd8181186505e62ab817902f74bfc5ae417996b62d840bbcb07229505d62e4843282db05b42ea81751902435c3a3836d2112297a0bacb6113c2175c5ae853f109a05cc8c68f9682e7055c0b8d08b0ab105b629f8a5f0596231c2fa41638c82493c871906714bd03ee1cb82cb163a1024320816d157a05c42ea85f50ec21d8c3b4873b0dee4984780905916ba0db42bd85771606058c32b80fa82c74bd4204836102c608dc71f8ac3028a0d620b8c641262645f20b6c2cb24f219049838b5b02da175c97d8b5c82db0b2c2fa87630c3e1cec2c8926116b9059e00c8abd0c820e2c86b85d5249e438c92541638ea649647f18b5a82bf19045998a5f05962c7493c85fb0ec61da482c873b0dee3c0432b836d0092435c2ea815f16ba17942c883af0811057e93091a708122d6c1f085c71cae27820a8c15f03fe0b2413782ff0da21bbc0a8909282bf07fc0a9d0fb0d85))) (q (q (ReplayFast.packedGroup 6 0x39cc25d422b8c923334751832b0c3e0c242bd90d6844f116c9754223991632142f88c7c83f719240fd4221842a088210ecccd04463a8c19586490c3e266c10e41fb8c3e16440fd42238c92187c2c88ea9199a0cac02083671d4606dc01d80bf0086130c24980551fe207f465b4221999a0cac3248ea3043b187c7dc859c84330d9c3248f3c842b3a8c666832b133621a2104c0e1244d08164cd859c840313a405f41fd88aa12920f9c163058e490a0f3d2331495074e77d804882df4074204414d858a010c0ce82350d623a72098c13b085a4eb475885c9146218c42df40b39c3602cc68f830f00ce37c418a831317be01947d3806319ea007c18081310c16159410541319bb636c46b0877f1e2502ce0318cf500ce37c40328d57003a386c180877d01be1a0c34880b30622388c098814b029a39b46bc40b380ca355c3be86891d6e1a0c3358edf02de037c0348e2b00c633d40338df1012a016400f8ddb05363c9c6b082071eb6097465d81d501661d6c20e864e82671bbc3b086b880a3014402487a3287101460e9805109d225c2028c133009e12b402841e183fe156a0eec369272104ce02781dd12f61904754804b25f61e8c24981e113d604cc81b898e83c3013c0ee897b0bca435c1b6864125fe25b493584e9126e4cd44b841dd83ba07844bc41dd809e1904754804b03e625dc0fe8b65126e077439f876103cd07f60f9804f0c8207ee75489ea83e74bec02741e7892617ec16380ea83c301442b785a3009e4a8c285920717c1077698380ea80a3138c4b9404f92fa0104028804f12ed01464be804100a20f8404281ed011d07463078d8280a325f4020805125a22562028c76300a225cc0e88971289225b462c804901d6076616593e283a301444b98c590092074449b80ed03a713ac48641d180a225cca24896d18b201243b186f10d71014602881d109ce24320e8c7630de21e843cf814b108a03b44b689370592424c91b8e370736119c15185230fb10146272897080970104025803a809f4c0c075404b80a2265408f80eb0096264c2e38051132a074431686450c8625fc027898c83a301444ca808f0d86012c4c985c703a21b5c3bd913f13221eac11b85a7243a24e20e8c051132a1fbc4ae804b13263bec17b896f0c023f1c1b0897f037624e2047c6d30ee621fa028c051011e3a8c4ae408f80a2010432480eb011e24e44d38991219600ea047c04b13264dfc028c08f00764bec4c8830100a203aa047c04112fe012c4c9895d011e24e401d854501d6456c4b790dd112a364a0e6c80321ad023e4ae803b0c823f8c1b4890f0c8200ec02589930a8a13ac4c68c59011e2842025c04b039a00ea025c0eb009624e491f837d008107360e885d703a5012e025904f0075012e01d804b03a216443d381cc809703ac4bf82cb0b4607644c885410bae17d43b086d10ea616a411b80410eae00ec1b68055009607b477d82f71f7625ba025c5cf0492088c02541d995aa07420e9d2fb1321074601d81d10b4626543d381d31316138c272898d1312190c422921901da46fc4bf811715ba24e44b78be51321074e62c898d09d20f844c441d1921e13ac273898d18b2262a06ec13f01b906ae67380f507c6158461740eb8f1e03ac49284e909ca24a40d5892681d71e3ca1c81cf0c8201040e1892b0f1e24a427584e3120e249c47f8b65123e246401683bf05c624bc17d86e10eaa03aa0e7c931038624ac0e788d91259073e0e781c3008224ac49890eb125d073e4988041038624ac46e81ed005a179484385cb0f1e073c548898f1139073e4928c9909d20da479f8928838733840e141cd87be06847dc41c392520f8427489248383152c2a841778c9605da0decc590fa106b62a18edc8347019c75d41a187be381a0cfc3f1221506461d48cd882fb172c574417b813e336a0bcc8c3228505de04c846a82db3fb4744860b1f1212ec0b6914882e706e41b3864b021a140c29c8a1b1e9a0e0c1998fed1366444425d85671e8905c676a90371c8505b627f938108a5058e0af8a8909ca13a45458c591519057e1f0803a82af192c29a91c31cfe12e205fc1570002057c5b080bf044a413c5ad40bf96c202fc204815702f6055c2b78191033e2d6a0afc0bf081200049bf8156817f055c05f815f1d462d820afc15f16b602fc000815706ca2134309817d0ba22a3c86180411f9a175430d89830eed02fe05f8b5b02bf00048278156817f055c1128b610aae02fc0af88ad02ad057e0ab944f000102fe0ab822516c2192458e8ea914be2d742eb80be82af057c5ae81630c82432c5ad8a5f02c6055c2048b33059649e4640416382be2d740ab840901f62d2c599800116c2045c0b68b5b0a8602140d18a5f03da1ddc16586b30caa08c42fd85f504224fc42ea923082af03ec4f080010b9603ec5a58b3302be2d74726815716b60f7c04b8b3f14be012416592f90ed21bdc32b8b1d0c8205dc5b041578002172c726816302e2190407d8b4b27e200041b48b6102ae05cc85985fd05724a8480f417181f62d2c0b193f10002172c0af8b5d00d605c45b081571f66186c20d87710e1e111a0b8c0010b9619047264163800221340af8b5d0bca421c7cb40fb8002174407d8b61022319044de40fb87c22d6c0af8b5d0002213407d853f08121794548908716a2139c4c789e481f7) (ReplayFast.packedGroup 6 0xdc05181110c163b0c7458f97206e334c05d81491202166c07384b511f5039e1ed841919c2069a051c17f0cf6041c01b854d02fe19ec08380eb0b4e019403180a101461e7407a80e725d505fe0d5817f0ba2044401b900707c506ae0d5817f0ba2044405d859919c200ec25280550e8106ae01b811102fe17441e683e282ff05fc0c0c5a70f3a00dc25d84b9078a120c305854d056600920bfc5a70f3a044401b81071daa0f8c01490371e6e027a05dc0bb0223173c01b85a70c1635cc2b2879d034102ee8348ce1006e027c76a8ebd00163d8c7698e43206e3cdc1f181110c4e187c20684bb1e3a4fac07584b7255a02ec1428f7902fd042605f8109009105fe5e0920502133bfc36a874322f102ee01b809f1daa3af40058f631da6390c81b8f3707c60444313861f081a12ec78e80eb01e2153469189b721ad027e01280f480eb15547178286806f00dc17782ed19ca01d403180291bd20f541e283d125d2403c67081091d4616d401784a50b42027c0cb830f061a0c2c65c8e291c4238946bb8d1d1bb202ec0308469021e0c0a084c2ed05de01d40318029078a042425d830f1d79042617682ef00ea018c0148de919c20f441e292e9201e0f5419b809f894a16844e1803a80ff02946254075806e0bbc17682eb01d6169c03a93050466349c07a93dd012a028403f933280eb0bb4177810900520f1425d830f063203ac175807507a21294974809f02fe16d402a8c4913ce058a0bfc2ed05de042401483c509760c3c18c80eb05d601d41e884a525d2027c2d385b51d262fcc4f3862702c618842d08e7a8213027c07582eb05da0bbc03a80370b4e4b4c084881101e90426050809501d6169c082867b106e0b6c3228cd4813f00dc17782ed05d603ac2d385cf1bd20f7c5f984e10f5e15a4059891d1d46221c04f82810db5027e908904a80eb169c2e8831d07c235b45f9403799c20bb403a809f27ba3f0c01b809f05da01d49ee8c1f01d6042417782ed0c1218dc31d85ef1ee22c5a084c1090b9e0bb417580eb26b2027c03a93dd183e06047db90252661042604f80750b4e00dc71f82eb01d639340e3827903921f549ac902516fd027e03a89fb1d46027c17682ef00ea00a42d380371c7e0c3419283ad0e5a16d401780f51f2e16846448aa909d22a6a04fc07505de37a203ac0370b4e027c03a82050212173ca0887af1e4642e436d41098b4e00dc71f8075040a3a8c27082eb01d604242d08837074e0eb40d5410981460284073d0c3070217bc33d80e71cfd01d6050809f0042169c01b8e3f05de3f8c1f180751c7a06fc07a407585de01d476940378b4e189c084864b0a5a12dc1e280368213189c2d3810920661ebc1d982048213189c73c82ed00424f740fe862705de0bac07585a7038e08540ae81b7015204240c0817f26b20c8458b8c5c836f072c2ba809b036d0856176802127ba071c31382eb01d6169c10a41fd85de0bb42d383b1040a07f4014421597e61e2471c4205a41e4e1a0fec2ed00420ec49ee81c71f2e0bbc1ea8de9276903ae07582ed05de3394075860905da0bbc2e585a70b7a170c0338029078a4e4431784b6832b16fc9e685c282db00a48f880f481d703ac30585450b96169c03a879d284903ae0788025820e12e4280802481ab041c177802301aa4d02012c0eb00462a1c01280eb020e12ec20681fd07b632640b69059022905b664c800b14490096075810709761034205867b03fa05b408384bb004a0bbc011838106464a1496a8a2117dd00960838025003a008c7488b91074612020b6c107004619ec177816d20b203520b6c1c71d22041c33d802309760bbc1918481250a2fba08ac195173103ae0758115004a153c1778d7307c5045601183e1041503ae0fe81070976375410282ef0b0a0c8c0b6810705de12ec6ea8585064639cc02a8205042a322408a80ea82db0e9478b816d038d08561d19059066d04565388c7702290816177858513a907f6012801d00464ad20fdd2a3232d06de9ac828a835701a403380650676107c70941a7895611ec0234173834e3b8a05ec1810179045663481151a0101363f9913c8017333419581fb0c923a8c30f800b009a0c241ed8214809b192430f8ccd065601342cb81aa809b26fc666832b1d4626cc456400b80163a8c3248ccd0656187c4cd81fd13d5002e02681b70c92333419581fb01d63a8ca22821907b605cc5528b21154e1bd4005404d8c92187c666832b1d46266c324861f199a0cac751804d115a07f62c88fb8809b333419581fb01d6058c2618517036e19247518b210926013436a870706120f9420341b783f606dc52d8201043a3334751832b02e603aa0dbc1fb043a3a8c10c81b7199a192410e8b2114aa02fca22840906ce0cac0758ea3040a298c75481630926130c99a8ff1147a08ec0fe82591bdd081630f856f04090876666821d06563a8c4d983db137d087666686490c3e0cac7518309042b087411041fb9d46333419582150c92187c0fd8309043b15e49674215842a0872110cce715a108760fd8ccd065608741e2820901e90876666832b1d460c220fdc21d044207ec1158b65199a192430f832b1e3a08bc75187f7199a0cac1b383a50c92187c2c88ea900aa0e8c78e820f1fe2089c094881106da0fe42bf8c63005a3bc40288b2106f6128417e422f81ca)) (q (ReplayFast.packedGroup 6 0x232471f8f3d105e05fc47a416f90ba05b43ed816f105e06540c0835f112e43540a1c6e30d8a050a0cac5c909da23220c0ce59020105be431810082db05bc080816d10c6240a0b6c85d02da065447a8fbf0eb21b9486a8180832b05bc5c6810082df05b4417816f1206201442e805b00be07c40ca86bf04d9065602e8ee5236206061bf889682ff016c02f8fbf1faa43420b7c16f100905f686891590d8505be417810116be23d402f871f10b905b67c68100822b46bc402410182020454005816789c6236a0aec8ef21a9053e27584e90f910456080800b022a13ac3ed414380b6017c86888f509da0f84464411590ba27dc44b90d50dc61b1402d805f022a23d4868882f289e042a08ac845021713a44644101801623aa07ac89f18b22292074c01d00f60894074844b01ea2b945678aef0c1e185c3bb865519a217ec16581e681eb13a40a7807b044a112c4ff85a3003a03a45758acb15f6183c30b87710dbe1dbc36c80f509c6489457c40f58982183c5708ad711164a3c19f836f0cb2075469d8c0081df38d494786570e9903a6038844b00f603a455c8acb0fde07e452340e98c26155c11289ff01d213a403d88d9161103a64ad85cb000d01ee2ab807b04ba02f6309800680f703a4112919d00f603bc30d407b844a467486185d50ee21ddc39f87530caa48fc2fa80f525fe01ec8a58a6280f707b411290c30baa03a48ce87710e7e1d4c3bb86550bea03d42f480cd05720e0447d864500f6138c05e89e307e6326205ec3671dc6471c7a388bf017903d6204825f02dd03be26280e7008103a68ce80be81cf0c9436d40a38aae001a03dd19d09d602fa039c0411dfe0142023c4e91339007603d85a7003a03cc67080470b9610cc8f8803700e6050c078806f02da1bb41258f2c80f7169c00e80f319c2011c2e5843323e200dc0398143210603c40b686ed08b203ba00ec5a7008e007499e803700e6050c9cb807b02024ad203dc047006e01ec0178ce100e2028c967401d806e01cc023807b005e172c67080710b4e039c9cb810101ea0cd431680a30c16007417a40a38a8a4dcc051401d803a00bc02385cb19c201c430591dd184a03a425f85150a2618bc63a80390b7e2dcc1388d7c81eb169c023807301ce4e5c0808037028601c410480f4820339c42a9817c81eb050c17a81010382182a073c037008e01cc0a185e51e96152c0b340a3866a071c6ba8115029e245203dc877008d01ce02385cb00e61914219895e80e7011c12692970b96338403880370b4e01cc7a393a500f610b47388a311cde3b247818e430c66039c25f4073808e09342e585a70146393403988d706b218249fc4073808e028c91280f50c1201cc77340f5814604ec02385a701e633848f8942481cf093488388d706b20bcc1c7810a8147011c90a8e710146420c79c92a28147011c12680710b4e31ec65483e30c1201ce1e39368808f0084017c6410b4e38fc0388fe313d5008603880370b4e008408b86451c7e00bc023850b0f0a4b9a023c021006e00bc08b85a70c8a38fc051402f8b4e00dc01081170c8a38fc01780370042045c32285a7282238fc219807104fa01cc4ff8ce101e6045c0da804711c213a4460404793fe3384890861b0eee195401d8117008e175461585f280ff19142d38e3f005d008601b807f01e6008464d92250f1239c4215407d9a2e32b40898e148043008403f807d01ce338403884a5281603c44d140e799c201c403e8c7513fa12da03ec07f19c2464407980370ba201f4597845c81b70ccc70c4073a89e413c038803700e62d1a010c07f01e6338403885a7004247c4827944f07c501fe67087dd00fe036c67080e71e062892073c0710046009c17884b1215a491206dcce1272e461205dca310e060d6203fc07f01c603d203fcce121064612038c0370176458403f887700fe00dc322807105a20b4c0cf93bf075622c2038c07f0c8a0f7c05d80370b4e067c28a851300e212ec205840f02fe039c4438ee301b601dc93d40e781e200dc1ef807f0c8a0f4452c815d04b60a1473880e682ff02ec1ef80f501ca3a32083cf1f051d01fe67080bb07b600dc2d3807f02fe053c08b91f11f2e03c49c89087020e18bc286810b097105fe0bf80bb006e0f6c8c88a250a1a03c4085942080ff05fc1ef83db006e01fc5a6818109d22e947708b9c83034b445c7417f817600dc0058141861210349394111803e00740b64107804e03ba080c101220e00a46728ea101ed03be2e58553020d02ee07785a701764e442e583d101e60f6c08893df256a092c84381950c6205049cb41118b9600dc032806700d23a8453980f70c5e12e2084c5cb0416077c083c24b0329039e17a8e2e817703cc1ed8ac3014733844784075805247ac4cc403780ea044401b8e711ada42ec9a8407581d602ec05180f3020e326497483c5020a042433d80370222039c20585a707da182c09080750c4e14e45124109820e028c0888f6125a64f72083c0a3020a0f6c2e881808147044405d803701d605fc1ed809f01e20f4405180e70052338456190370ac604248c88c27240a43ac8ca40e79d86182a051c09f01e200dc8568ed301d6028c08880370c163b0c0bf83db1d163e5c81b8cd301ce143495389551b1614244f740e781d6028c08880370c163b0c0bf8e8b1f2e079465180eb02fe) (q (ReplayFast.packedGroup 6 0x42c00181eb001e02a405680c71a7234f418a833707d633e40868700818f004c01783970202045a056c06100be3a043998dec8153004c0178397022e185c306830100c2017c063814902023a0468680ff1b6d003e009802f072e045c30b860d06820174030805f015202b41c885ed043e313408a8d3e8007004c0178397022e4384001935901520e446264003a1c2042c009802f072e045c30b860d06820c0409e82570ae2000c74091090b1d000e12e800f0006022c02e8061199634bc69a8273043635143538229040504f6009802f072e045c30b860d06820c04043808d0112022c02e8061015a0e4415285ed0c7e04546978d451a6a03fc1148cfb042e12d46a8410b802600bc1cb81170c2e18341a0810b03b643848d68ecb25be460c13b80a9015a313466581159d0244342c7410b802600bc1cb81170c2e18341a0805900c2017c063814902020fdc7408ded1f02414a080c14919fa28d2063c05d00c2016c02f8cc51f2234fa062c7ad098a237a017c013005e185c00980c5018e0174030805f0bfe183c3068341020220cc42190c311f64bfc2ea84ef02161022080c0130c1a0d0430785ff018a031c02e806100be0574080886b10c21e141bf84ef1efe13542ea85e50e5221e2080c15d002618341a080c70202191499b8037025d04060638101002617fc062805d00c2017c4448893218623ec2ea84ef02171ca426a41018026183497f8340818b031c009805f018a04042fe86010c1e18341a0850b221619144fb863b23fa1754430836d208621e2080c013005e185a062d449018d011642890d5111d00be3b880c7002600bc1128045018a191412e90cf1ced03163a9806100be16b42d586030c0a175439386df00ba018402f86450c6e18e4277836d06fe13541a293131111011600982250ee21d4c36f805d008a16ac2ea80c510e620a41748645218a223a062c013023e1b4436080cd018a2032066c05b00be09b2022c7710da201144c28878808b004c11280451052203454b87710da207b4062d13b1011011600982250ee21b0402d805f04d609b416381ed0ff601146b8402f80261dc436080c700b6017c06280cd233a00bc3f040cd8ee21d4c06380c51f7e1b7c00e80cc81eb102486a8892819b004c41680cd101e435440440c58ee203d4360805b00be03143f0904f005e2022062c77101ea1b7c86a87770caa031486185d50fd248fc827880e818b0d7c1758cd322720de47e386452186031492d8543262903d63a986df10a243544478fc711e636bc2d540c7907203d4409801300b6017c8ce88a7018e1dc4360813d04d9031e063810105d6004c30b860d1ae60d02080c14301eb00dc063c83910ca004c02d805f003a204c06388a703a21b0c08f826c818f016c02f817c8027004c080814f018e139c07a40c789d6053a017c2c704d5004e0a7802f0026338427588228027053c00980c703321fd40a78c5909ce1fc2009c05b00be0b14009811504d5004e00981f1029e066405f810b0c8e004c0f881f510a23fac41d817f07c220fa009c1530025045636286f31d39004e0a784eb002602fc62c811482a7016c02f81531fa505660f88266829f338400981010f8a1f3c01787b900b6017c0a783db0f8e3f4c363876923cd00be017810a822b210c27387bc8217004c3ed810b09d613b447593551191042e00981810fb5004e009810b11b6045427288c90d860f8447a885710b9042e62c810a822b004c00e882f02023f5c455410b802623ac0b38013021621f408a8c61112d0456009815d10b9042e009885d002623ac02c8115105e042c44b84e909c6232426e88da8217004c08088ab09f6042a08ac013020222ac02d805f022a05b436a4013820205bc009815911fe069c45c88ce834f004c47f84e309ca22f20b0ce051ade0e646fa4159802604fc00e8019174e0d8c02c86410c5a16cc17241439026220402e805f10723a6c09ec1f10fd9031e02d805f0285004e00e805900ba017c3208161240e04f40ac911523421bac1e780c71a86004c63388bb204e34848168d2900ba017c2d7844d05aa350469b851d114a0b2441140138726004a063c5b9190d004e02c80af0602017402f8d291a723edc06380cb06260c44009415982c2007409e81591a52481c2858efc82b319040ac413d82c2190400e813d02b3321c2dc92bf21ad04f609e864102b618b209ec16102b204f426b818581c64de209ed20700b2016c02f911523421bac0c285af072a0ee409e8cdf061615342f74161803a069c0ac81ab003a190402c805d00c2017c69f8c87059a0abc011802702c24f5c4e4416180c2017402f8d3f003a06ac16681db1a5e07a47228d350c82321c0d386351c9235540b082d51a4a35141148d530a361fd20d5c01d034e190402e806100be435c0d58d3f1a9e391464382b11c9216dc69a81db02c20b546978d251a8a08a41cc87ec835700740ac81a78c82018402d805f19c6321c0d390d71c9216dc9f941a780b6018402f8ce319960b3401181fa833f235c12682f306b20e3c05c419598b210ea0bfc05b00be12347e982c91fbe17ea0b7c059287105b63628fd282873f4c0f790928203002c0b687db032a20bc0b78903020205fc02e939310ba225c0a191b0832b05fc66181008303139c46d417f82de240c0b687db0202192c315885d09da) (ReplayFast.packedGroup 6 0x49e45984029a48200a454f8aa103c22a02014c965004642fc93c8be717d5008e61c84e91845005e1188efb03ae0a841bb83bd04350056249819d1e51004e16581f900620462004c3cb00d2102c22491d11e8a151c01f90b4800b351c6798053013202c406980d1019e38646fc801500aa043408d8013000235d468d81690066386c2928cf3000a052c05a937d002e13347098461088a002434d8677058641ea004c70d0cd6108400492ec800b05a47b993a1000a3a9200ace0f00aa014c0698e1908c6033c6ba80d11bf202c40868e1b0a4a0ffc0b1811b1a363b040b480150181004e12e82650f9a3c646d5400f98b2312a006c0bb028d000e00189ad008e000c00789870052003c4c3944f12821914001800d136226bc0098b2100a21a34498400380462674001800d0046003c4c3864b006a00bca0883070082250400689b1025204fc0288dad23621b8c3629157126100d64d7800f130e00344d880410f6a00bc21384fd006a04a409f805105522504941937b152500d647e802f8f26008e017800f130e47dc011402f8082003c4c3800d004600bc4a089b1199e186417f80511b5a1b5436782e30d8a3b946f28c13067900be3259334804731649e3400d801a26bc2e38023001a0f844d7402380462672014c84518dd00360178917001a00d40178917152200a201ac041006a25ac1708044806b003c4c3804125fe3f1c096805105c64194498402f801e261c020802f00a20b8c01a92ff008b04b483281ce806b01044b580351282011409689a71261011601a8941005e014400789870c8a1ed42a585e523fa18e41b6804524f632bc23f85f8808b01040da827f039d00d600789870c8a0772017c00f130e19142ab80410f6a0dfc7e3896b05c200bc667906120f204b2017c37f06ce191442a824d0c76306c03b8359030e382a014c4e71349008e007898709da13a448b91031359003e01189b1008200a44d7802f001e250466782c902a21aac48b8619009d003e00789a50ba2138c42989ac805f003c3c9402980520f844ce4029801e13944d24023801e1e4c00789a5278a0e5c01a863d006a03b44d7802300520db4028804105c6003c4d29061005d00d6011802906da014402082e3001e26944a083e1135e38c4017c12d09c63e8c1a4402980a2010436e894105920e6c37786d100e5008e00789a50046138c4d6402380260d8c2e48f3e80274f1c007c00f135e31644d683e1008d003e62c89ad008e010400780510a163f4426d89b11bd600844a0400f98b231bc44886c9164218cc1ab400d89da2672001c4ed122d0006009802f0006003437787610ee2185c30d860d0682008c12e802907360db47d1800f073e00042928e36801f004c00687710c2e008c014800f0c02016c02f811f04cd00a601782c90045003e0118013001a1dc400786170c1a0d0430d80031f5601ec46f84c509821eb460e803a8047004c0068771001e185c30683410c36000c0118fab104613142608791183a205a011c037001f00343b880130f6e1f940178013001a1dc489f8341001e000c02d805f252e0b2c3db8617106620343008158801f00343b88013001e00343b880130f6e00343b880030026017402f88331d3607b430b861b0c1a0d047d5886f01d21304439808110cd003e3db8860801b007400686c1005e016c02f8fd310110036007800d0dbe008c1f080448047003436686df21aa008a007c00d0dbe43543688003001e203c014913b01d62182014c6df21aa003400981ed010a0114011c1f90fd1003e36f86c10026016c02f90d1019a047c022400d801a007400986c100b6017c0118085001e434440d84e5103a13a462c882280471b4436081ed041a44ec8ad80cd1019003600e800d07c2083a006c3d50da2007404380590006008c128802905c20034044805d00c203c407180e105fe00d43408ef5230e022c692941318da351408780f88117000c2dd8c2e806b016400182510052038c95a802f072e004c309805d00b6332c66485bb22b60cd2011c2e10c0a004c02c808b08a234a40718029152e008c01a408b8006016402e806100be34fc7c280e31d6100d6009844b10e5008e009800300b2008c182855303d61fac10883410baa00d2043c6d105f101be723801183da0bfa007c6c1005e016c02f8fd31051000e00190c7002600bc1cb8117000610248ce80371059000e007834100061dc436f801300be00444d580f480230044007834100061dc43608013005e016c02f8fd3135620b486783611e7e239427584e90fae03b44624011801e0d04009805f135623ca007c0030ee21b7c009802f072e045c007806f008a0bac008406f802600bc1cb8117010e47046b98543002600bc1cb81170c260184176806f21c215749ac92df0c860a947e1858f0c7e0cdc0b0850b1d0101be009802f072e184c19b805d00b6017c0374087802600bc1cb81170c26017402d805f07160e446b99359066201be66f806f1a71004600187710ea6018402f860b1ae614ec2d688f2801f004c0178397022e3074009802f072e045c02c8a768007004c0178397022e185c30d860d068205bc007800305d6004460e8d73002600ec71d88de8023004c00883df018900466b99120801f43c49d389352241000e009802f072e045c30b860d0682184c0438011011a0224045805d00be))))) (q (q (q (ReplayFast.packedGroup 6 0x1409c80050852009c0128cb4804f19141c2876b02e5009632281b906ce009c3f3803d05f90036002836700e61914732838111f6430c00687e703722a4c2599305004e4a0c214876b030a3ed2006c04b0ef21ce43b886d111f613bc861800500e610cc012801d08523f2c724800d006a063c1ed803b0982149a01ad0c307020d9c32288111dc61dac9b280cb06b90096002838106ce19143c583b7012a02846b6807f05b10036583805e800b0014038842907b60016039800521860894322802506ca0222002c005193216d41f14005806a00941b292bd007619142e8800d075a3cfc6888eb5000a436c1219282801b00942e8803506ca1ebc0068e6908f6035c96c400d804a0d942e887af006a003495e803b00722a3c9298800807300347aa8035001a4af401d8613000a0ccc0928800806b1914039802506ca009c00680350bde39940454035806a00942f380391932014c6b6928280a700941b280730c8a0eec1c0808a8073513c01240358c8a0c6a013c2ab056d0096013839d001a00941128ba50c2e1dc43688073121608948934027804a01cc0434025801a4cdc01280271baa0e0473283250069009e732800d257a009c7a9803b000a0c94673402780764af40068e6507f60014192805500764af4732800d07f61d02002c0051385009621490c305564cdc68880531cca003495e803b004a009c1fd8038804b020401240398ed600e43a04081a7563f1c1758190804b430c15580530702003432289f1004a2e7a029d337257a00ec02984c1016500360409337011a02046e980730136179404e835f06fe1e1474785070019027604680810f7601cc1128e7523fe288a04dccb5010102360408e751ba602341b28381260a05dc05788370f6239e2046c36500e61914045c225011338fc511408180e60204043c22519d5020695e803b00e619141cb838121864bfc040808d1906022415a83230642157419293cf010d02263228073257a0234641803b01024bfc1c08dd3072e4a2c870808b064a0222046c645048a04ba045c03b279e320c2c6808681130cec8fa40878602388c68f8d571f4e37c406f8049053a13ac34a408191f64bfc1c08dd300e6441c25a91390b1a04149e78fa723e901ce28580811fa201cc04080870a1e022421480990f820d9c2e5928300ee041c13a40898a1e1f0496c408791f60894039808118b23f448af4081810204a426d4081810e0204a2788fb0c8a18ec88585d506da08944fb807318b24d1c0248b71178a183c80b8616810f0204a2788fb044a01cc62c8b4c810301cc322808105ba02043228e4b089e1362040c9f7260101ce3228073010a211479e835f272d01ce039904f0c8a15ac7258d0680e72a5c03986450ad6331a039c64501e60f841ef92e680c307b40d7405f83a602fa02ed2690265016e8d78ffb1d3901661b1858a807f0f6495a8549007e15b2025cce1006e186c30b860d00b2012c073805d00b6305458483df00f6311a02dc059006e016c30d86170c1a039c02e918d21ca3d6401d83db1f2e326202dc61b00b2012c073803700a60f7c053404b80b200dc30d84c1098a039c02583df07b610a202cc61b00b20f7c1f086170c1a016c9088ad3132e017626084c7279e26a202dc05907c203cc9d388f080b300dc05e40018d520002029c82500f62382023cae7011e17543618046801b05148a9800c8003000433e404f8192058a023c047253100d688283b480673a247c68501062612e2009c01d006a00cc009893b001626041649269185a1bbc8e74013806a19049278fe705ae004c5408b7915c644f47e486d4802727a47f3802f0aae083c6d0801b002649e48378a48806b00cc0208fe716622974165801d13d249e42af4033801600cc6708b31003602fc00a82c9003a2aea019c6410c42002c3738033064e3384540801b153a005400e802e80673384086864100661884005832c8067006c021811903f2155c751801d17d60b5c107802f0986368200dc01d003500c604d809d11d1005e0148c11006231141ef8c4100662fc455182cb215e495c87e85d70e8e1bdc35a86d720ce3c040b58016806700a40188c1107be030a00dc029003600cc60883df006901169b88e32806b00a40034033803601140188033005200bc01a816303e22b9c04787ef0baa1b0c5c18269046e0632023c23722ad011600d8aed15c6011457f802f07ba2be4274844315fa194c3c68fb0808b006c01480a2806700a4019803587be001a019c0290062304401d8aed17ba2edc164803303da1aac60781bb0a6e110a019c02918222a5c01d401b806200a40198c110076006c5db8045023e0b8c50982f70dae13ac01a404585c600ec4228bfd010a07b417b86d709d200d63bd84430c2d006e01d8029182219141bf835f0c5a17342e380851422006c00c403387be00ca00dcb5f1526283400d8206806700cc5828aa318820b1c38f823724d21abc87f8211006a2e6c7579257188a17941f79402806b1c7c11b8cd317960b8c39a9065188a4bfc0964033806627a446e4033953e2bfc0f88ae70fde17548618b9480632cf41ed8b4919c20802017d24124762b8a014c01d0c8200a455d8aed07be3aa457f800b16022924897943115c500a6014803b07c233845fe84e9181100a632083df1d52002c920802f07b63384014402fa442) (ReplayFast.packedGroup 6 0xec000802f000e4c6c2e3804715c62aec1cd836d0022016c0f690b520be3ef4522805914ca47b202dc2ff15750046014804b0ee21b440088084808f00ec003802900961ddc32a87710d82011c02d80610109016e014804b0ef61bdc01d802f008e0e6c1b6805b0001011e01d800700522cc40238a8080b7001c98d804b0eee19543b886c1035e48dc0f685d51f7a4a6452280591c8a47b2029c03b0aae013e00e800680770014014402ba5f2006a014c029185233842748c3e8053006c01d80290c8a190c5f88c3f0926013c3b0802b0bf5013e000804f160a03b46208b5900da2a8a027c01b007600a43218c3f092619145f88b590592013c1f08c40809f3e7c2fd403b99c230fc5ac8bcb00020f84620803b160a513c5f8834303da013c551403b87c231046708c3f16b22f2c171800100ba49bc5f88175188900a6959800199c20002012d0f7009500060128a0b22fa000401484eb1406006c01d8a33145d00ee01484eb0052006c4e082cb00760054488403b802628a40008a0325f627043208a2b178e493c4fa402b85962a8a014c0bf005230e4009803b187d00a651384ed07c23082000c053000200a454e802b002630e2015c02517d602fc02d913b235e07b457e8e47035a30f40158c3a80b700945f582cb087d00a627580288003000439e405380021cf4029802900b601bc96880be80df1edc3bd86f7004a4b449ea8b3080b701cc029802500522fc45ac8c3f03324f5402d86ef160a1b44036806f188101ce0128001022e4612029c02909d62a72014c00113c627d401492d1145d00a600089f5138200a44f180251412004c3208a2925f628ac4d38053139e0db47a74029804a28244e089f5145a00ac515801325f628a2000c001230a23c400983e119d5000601b83390036012c3bd86f70eee1954180802514161e1c71b92372126478c8f38467092a0a8c0b58377119a0002012c025000a00a2036c1f9197d017e55d807b16a500ee98187c2804b3a8c0124029804a4cdc8c24025800a002c0128c4117362d6407e8aa2804b002c0028b59173628bc0128b0515461d4403683e118510096005800511da461200bc029002e009402f803b18b230340398ebd065a03cc2738a1880bf00a40198024809f0b2c65f86ef0ec250fc2fd4029805200ee56a8024805300ec00b83e125ed005e012800b002e009401d864128220f840404017802e00948dd8192802f00ec00b802918b201fa014c03b07c2515a00bc04f007600943208163002e18b402f8075175e44ac1b18a0709d6139c11e802880eb005c39a90dd17c61b542a286c50caa455c6c7923e80bf058c02f837d03e20094320803b247e505c2ea863906da364c6af8faf1779017e012816307160df40e6404f802e00940b1804f15922c645ba803b0c8207c4316805f06c62db439a90dd170e1b5436281b280bf29e462c8374809f058c00b80250076190431681f3009e269c40c8adf00562f1c57a941f01020d2c4e5404f804a005c320862d007620f4596802b178e102459183630102277c1a584e70035005e02780170812171c01d4017809e18ac313802500763f8c2e680170bae4bec5a14017809e01cc5968ab70592168c00b805f0032018c05f89df0bee0664931405f809e20f4a1c4017802e173c01d4017807600942e685c700e6013c3138613190e2cb45918ab708122cec11d82c91776065462c801705ae3782027c0730c56189c01d85c71fc6013c56f8be300ea017c5d7407580761734039804f17b6171c27284ed17ba0374503404f80ea021c012862b007617343138fe30b8e01cc30980810112316400b84e5170212cc0274089982e006402f8b88810f00ec2e6862b0c4e3f8c575928709d2316457740758076173403a808185ce13e450840758c56009401d85cd0c4e3f8c2e380730c26058c0f98087134e020403a8c591efa005c2728c02810f058c3158025007617343138fe30b8e2bac57a802b15e63df4a2a40818cb6305c62c87b280ef189c4f5407580322e22039c00b0049018e90580be804b338400e80750076018c012804b0ee21b44040808700ee01cc17f408780320f8404292651711020601d807f87c22eea012c075004a018a03ac075007501de9dd8aee80eb018c03a807700961ddc32a87710d822a5c0f68163247e4db490e404783e2011a03bc54500ea01dc031804b0ee21b440934077803a2ada03acce100ea018c03b8b85003a2b24164853680ef018c03f808503da183c03a81bb00ed01fe0318075072e058c3db87710eee1dec36886550dee419c03b91af1c6e148c07d407780ea058c03187b70ef61bdc32b8a9703da1fbc55b8077164501d6031807500fe4b44596407f800a018a03bd31b012e38249574075800a2dd2031c15f180e13a4272806280e707c40b140639822316460c405f8e6a058a029c6111e023a7c74a404585e24ff201cc363004a00142e580970c9a093401c828d123a16d485d8109026201d201cc36300c601dc0cf813b026e02e2018c93d260a31640188388804f0b840224025800a045a006c20f01210016002904f000a0f8400291bb01090016322831b003a10a40068225004a00140398027036200e41ed9120804f01cc0028367004a007401380191a062bc40024039a2f641d48bf403599ee3a1a013c00506ce19147a38294804b)) (q (ReplayFast.packedGroup 6 0x1140398e42802b007421983631e7e483c00c8015017e012c16480f3000606740488039010e3ca2048c54521e9023e00e83631e7e4cb400c91b702760baca12408b894a01b40458e10811b216c00580128117385c2698d4881130f441ea84a480af392c19a401787be2762004c6250006005c7298cb11c3602245bd81131c1e14ac2978d1b03ee3874070809f00120554709803309a6353200bce19002e32c40428e1a802f3864312800300ae033c70d85331752005c25a8e0e80a3138c2728050802f0ffc00b40898806005a021c043002d021e2498016810b101400b4083899a10f2040c4cd1d59000626f800080e710d4000406f89ee000202fc13f0001017603381708027338402e801307c20012009c01d002601ec039806f03fe066a009c05d07c2001400e806f00ba017c548801322d201ca03fcadb03e229fa026c04d005d003e2858000800b0014007400d800a0032001c005000501ee002812c80f300142474075800a3662039c00522c901be00289d680db00140cb406b800a4112030c005231d017e002918480bb0014512405b800a232a02cc00510bd014e0028bf480a30014618404b800a2ce2024c0051551011e0028806807b0014586403b800a20c2017c0051745009600288988043001454d4015800a2b12009c005002600546284013800a004c2758a3a802b001462c80010026139c51d4013800a00840128bfb007610240178b15002600545d68255233e003a017c005004200945fd8c5100762f64204801309d22eb427d8c36804b00140108c5123aa0014322802118a200ec5ec8409108a4cd40078b1503fe3bec36a84e30caa0f6c000801709264ecc2f94021800a00940108bfb108a00bc62c803b007a352c6d48135037900f60028c5900422fec1b3803d005e2c543218409007602640c4806b01960eec1c08bad0ea22ac2010c005005e2c54204803b17b20e5c164802104aa0e8201ec005005e2c54204803b17b2063c0dc8bfb059243ca012c005007610240178b15001e07fc62c8905007a2fec88180250ba500f6002840900762f6416488d300262eb2017c00518b200043219335005d00ee912803b000a00042718c50807700140008643256600be2728c36804300ec009c0050026005462c800109ca0f8461b4015800a31442748c3707b603b400b8b1501e60b2400a800280270014204800f0026314402e80211629004e0028bd9120a3164321800109ca30dc99a802f162a004c096403b87163e3401b801880733e5c7ac81e3060900d627180be800f00dc0034005803a001430981a5000d00ce26c80008063136c000402f9cea22dc9828c590a621ffc01e802e80472c3c5b187351555003e0078022805f01e44898d02801f3384007918a804b19141b38f470c5a1264282850710ea00d4057400f805e2fdc912800f003a03cc5888003004a48a2017c02f003a03cca248c4b066602941ed85a1001900be28b800e8057420c000402596ce1bbc3688eff17a9008e51b84eb19c2312a00dc01b0a0212da00dd05919fe0362009c01317ca1022009c2e317ca38c462a4011a156182a000c01300560004196801b0c42004200dc6410021004e00580108003004400580010026006c59888a1003a2b8c8408e0717d9004e000801100262fb42c883e11fda2fa200dc3fd003500060088001072e00ac83540018002004c5a983e116920094100401380260042000c00101e6008a014c4c3002d008e008801300460e5c8354023804600bc01480310022207c32390cb034100c6017802900025024008402f804600a400e8011005e493400b402f95fa0e5c015893b005e0052015c0f3000100a6011801d15fd008e01180110592006c54f8025153a41a400a81c280470044164801b0c8209741cb800103e2008c0128029249e006c0f882c90002267c8f387610d821b4413490dd046e158c028402983e20b2412e814d008608d404186af0d6a01243608769035e0062012c0330021008e16b801b002223541078d971b420ca44d084c3287230e2008c01d0076001c0118011005600a401d8025022d00ae08f8028804700a401181ed152e00a401d8011022e012c3bd86f70eee19545988abb00be478c3c692368047008c014803b0022045c02587710d822cc42048abb287a2c92011c0290076004408b804b0ef61bdc3b886c100020d8c1758b31157638cc7ff91e2802300a4008802314de4b4452e40238052008c008803b00622de43db87710da200ec0148001166246bc57180ed012e02140f6802a806300a4011801100022a5c0f680310c1e1fbc0dd88d11576084410980ed02f22d52018c00100522a5c0f685c71636023c3618763035e2b341b480ed1e7e2e2c0ec8b92804700a4008802301d2000401883690b963cfa018c03b000d008e008803b153e001c5ca80290f6e1dec37b876f0db21dc436f860f00762fb42d1825d00462f2409580ee8047000401c80288023000401d804706d23dbc029802900961dec37b87710da200445f68a9f16a60b2c1cd836d12c62f2477d81ed00620d0c01140118002011c014804b0ee21b440768097010a07b4008802b80762cc477d8bb0802300a402587710da20004076808503da00ac16580108057297477d8a7a802300a4025800101da1ddc32a801100562d22023c02900961dec37b87710da2) (ReplayFast.packedGroup 5 0x27c078800b006e3384017803305ae2a1401681c48067338401a80371eb2001c834809f01e200bc025800f00160b5c542802d1b2e1874015862d056600ca016ca85102a2c1c016819d21e601fa01ac0371eb2001c834809f01e23384017804b001e002c314815b0c4200ac15983c90b3a0f6c01c82d7150a000401a84e3160d00d669584d11b39009630482b307923ac42aa805d004a00d41c68bff0b3900d67f68037222200ce2ce83db0ba50096304836306b602ac1aa81551b4a274c913400f99c2001c007853b22b614fc834809f004a1024025806500d200d4000402b8c1600441e29032804b003c3028007006e14ec8ad82f90daa1d0c29f802b0c42187c012804b0022019c0348cff0b8900ae079800f0a76456c29f8007001600dc99d804b004b276c2af400f806e083c670800700160094019809f005600a4159867119c2001c01580bf0c82187c20684b709c6003a014c007006600a44ee860a8053001c0198041017e027c014860b05da40cc4c7808900c64ed470a404b81e200dc9eb8eb117420f1c1e8807727e500be8ad8eb1003100ae00380370016338410780250066027c0158d59005e017c84085591f062902019d2e92472103453b402b99c23564015802f806e42042718a4a804b0b5c0328069000200d46ac88490fbd001e003802f002603c40258037004a00cc7d0805300c201bc1e893d7245a0142037c061005e004c078804b00663e848b6805180a20002030c02f002600dc078804b0066014c01280f300060f6c18e8075005246342cc8e69010e38b2029cfa10062014c0284033806e00bc009802501e2012c03084b7078a4f5c037912900a200ca037c01301e200dc017802500c212dc1e28e4300960f6c03a84e3006646347f24061806e00bc009802501e201bc030800e80df0d9c01b8099030e062c43684bb07b60f5418e918d09050186017801301e20d9c04092cb0702191421983bb08b63ff2029c4e300e9012e1b38037260a055c0dc82fd00de3d0c0408164804b0014012806110420162017c02f0025011601785c7002900e6041922d006100be02780f3005d0036199800c805f00bc01c934f002900e6017801d1f960ccc00e8039003a00bc7e593db22c20f8a01cc59b001900be046804e804f02640d4813710e10056047801d06c63cfc00c8433002a1eac7d985e5004e4c841e581a2804f007400c8039006a00740028237003200e402281ff09c6014c013802e808b007400c8045007100561b18f3f003a00642198039002a0116271803c802b0d8c79f8433002a023c022801d0032138c01c404580f600bc4d3804880730d8c907805f0002))) (q (q (ReplayFast.packedGroup 4 0xb5c00d80011f5a3d14316845b1e8e007c7978c0b0046088a012c34706d5008e66b8021810a4f9200fca4d147e28f43848a4e8023004400f86210c3e0474395401f8c8e01c40078011041e002c16b83db01e6000400f8eef0c464a7c20b8c49137d007e3238071001e0044107800b05ae03cc1ed80010c3a0474091867b253e32244df4011801600040a0400fa5f6003c1ef80011f71003e005800f219616442a186270c5200fc2b6891d2099003e1ec80f307be489c7c48ebc8003000400780210b2240e4007802100020f7c2c8854f00160f642b08969003e3fe40088e890c4218a408840218002003c00580371fda48e430f86270c523f6c1ec81111ae60682007c02101ce003a010c001006e000c01183df00aa0084000800f013e03c43f38de880430f841ec83df002e01b401091c10a86463412c9053040e016401d8079008e07c46c8402180da167c65c8043009213a4010402395320002007c001001e03946b9800f000e0352007c00107c200041ec896900d6016a003c0f300250006007800700ca01a40008ce109c62382003c037000e002c01186471d124c147f69069013e03c4012802a8047003c003800b005a2cd401b8abf017e41a453a8a611d3a1bcc32a809f01e200bc0258409165200a4a0b82b3004500b6007800720d2) (ReplayFast.packedGroup 3 0x4408e80b68023004400080e10c520034005800f01e6056c7a68f87061205ec01885830115006e0058001002218ac07b80e1001a22a4a16401180160f8400080f701c222a400880071e9900460008ebf0132060c08192cf003a21b2006c001001a4d5c007c00b00250036005807107be166c0058001000e0032005c00b000241ac0798011001e002c00d8ebd0c82007482c91bb023a048409182d70b3a12ec2bf857b1ce618e4012801f18e2024c3168a6d001e27ac7a38c0b08b6113c7978021004632146c2822d1b3d008e042852513f22c2a010c02118b5007e005801d20b2003c008859d1ce619042bd8639004a)) (q (ReplayFast.packedGroup 2 0xc00685a080070f84007800b000e000c00680010ad215ac00880db002e00249cf80568023002c0068ce100d9003e001801d1a0e001e00580068007003c005800d19c200041f0806d094a03cc008800300aa0ccc03e40118016000400883e1001e00740798015008a3d34013801880230f84005801b1ae6) (q (ReplayFast.packedGroup 1 0x21c00740078016004c00480070022115421940118016000c0274009800e003467084a4800f001c00580010666002470c400f817e013401e40098016) (ReplayFast.packedGroup 0 0x2c0018005001a00040038ce1003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29847 : (runProg 6 (evenMask 217) (s29847,get4 s29847 0) p29847).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h56 h64 h84 h90 h106 h107 h108 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u42 := (R u106 Z2136 106)
  have u43 := (R u107 Z2189 107)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u105 := (R u121 (R u107 (R u106 Z2112 106) 107) 121)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u98 := (R (R (R (R u106 (R Z2183 u105 105) 106) u108 108) u110 110) u122 122)
  have u74 := (R (R (R (R u106 (R Z2185 u105 105) 106) u108 108) u110 110) u122 122)
  have u66 := (R u98 (R u74 (R u65 Z70 65) 74) 98)
  have u10 := (R u74 Z440 74)
  have u34 := (R u98 Z1712 98)
  have good : Claims4 f s29847 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4172 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z883,Z4968,Z883,Z883⟩,⟨Z1825,Z5657,Z1825,Z1825⟩,⟨(R u57 Z2941 57),(R (R Z7728 u52 52) u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z295 u66 66),Z4371,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1119,(R Z5119 u84 84),Z1119,Z1119⟩,⟨(R u71 Z2019 71),Z6797,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3422⟩,⟨⟨(R u107 Z523 107),Z4714,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1341,Z5287,Z1341,Z1341⟩,⟨(R u127 (R u107 Z2433 107) 127),(R Z7200 u52 52),(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,Z3647⟩,⟨⟨(R u71 Z740 71),Z4830,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u127 Z1586 127),Z5443,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2651,(R Z7491 u28 28),Z2651,Z2651⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4226,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z964 u84 84),Z5005,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1893,Z5725,Z1893,Z1893⟩,⟨(R (R (R Z3120 u108 108) u122 122) u123 123),(R Z7789 u52 52),(R (R (R Z3120 u108 108) u122 122) u123 123),(R (R (R Z3120 u108 108) u122 122) u123 123)⟩⟩,⟨⟨(R u71 Z325 71),Z4440,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1146 7),(R Z5167 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2071,Z6834,Z2071,Z2071⟩,Z3475⟩,⟨⟨(R u74 Z584 74),(R Z4755 u84 84),(R u74 Z584 74),(R u74 Z584 74)⟩,⟨(R Z1392 u123 123),(R Z5323 u90 90),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R u46 Z2467 46),Z7295,(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3729⟩,⟨⟨Z780,Z4877,Z780,Z780⟩,⟨Z1633,Z5490,Z1633,Z1633⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7518 u108 108),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3995⟩⟩,⟨⟨⟨Z141,(R Z4272 u90 90),Z141,Z141⟩,⟨Z1047,(R Z5059 u84 84),Z1047,Z1047⟩,⟨Z1924,Z5826,Z1924,Z1924⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨(R u7 Z342 7),Z4532,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u56 Z1189 56),(R Z5203 u90 90),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z2259,Z6918,Z2259,Z2259⟩,Z3528⟩,⟨⟨Z644,Z4782,Z644,Z644⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5357 u90 90),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u57 Z2518 57),Z7338,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3778⟩,⟨⟨Z804,(R Z4913 u84 84),Z804,Z804⟩,⟨Z1659,Z5534,Z1659,Z1659⟩,⟨(R Z2769 u125 125),Z7587,(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z4064⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4315,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1079,(R (R Z5082 u84 84) u90 90),Z1079,Z1079⟩,⟨(R u7 Z1981 7),Z6750,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3353⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4652,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u57 Z1239 57),Z5236,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2347 u105 105) u125 125),Z6973,(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩,Z3593⟩,⟨⟨Z692,Z4805,Z692,Z692⟩,⟨(R u126 Z1535 126),(R Z5401 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u98 Z2589 98),Z7412,(R u98 Z2589 98),(R u98 Z2589 98)⟩,Z3827⟩,⟨⟨(R u65 Z849 65),(R Z4941 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u106 (R u98 Z1755 98) 106),Z5592,(R u106 (R u98 Z1755 98) 106),(R u106 (R u98 Z1755 98) 106)⟩,⟨Z2838,Z7637,Z2838,Z2838⟩,(R (R Z4127 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4191 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z913 u66 66) u84 84),Z4983,(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨(R (R Z1844 u34 34) u52 52),Z5680,(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R u121 Z2962 121),(R (R Z7739 u28 28) u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4391,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1125,(R Z5127 u84 84),Z1125,Z1125⟩,⟨Z2030,(R Z6804 u52 52),Z2030,Z2030⟩,Z3428⟩,⟨⟨(R u107 Z538 107),(R Z4735 u90 90),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R Z1365 u28 28),Z5293,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u107 Z2438 107),Z7216,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3658⟩,⟨⟨(R u71 Z748 71),Z4838,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1591,Z5452,Z1591,Z1591⟩,⟨(R Z2660 u123 123),(R Z7499 u52 52),(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3975⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4231,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z971,Z5030,Z971,Z971⟩,⟨Z1900,Z5730,Z1900,Z1900⟩,⟨(R u126 Z3203 126),(R Z7835 u52 52),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4451,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1163 71),(R Z5176 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2079 u120 120),(R Z6841 u28 28),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3501⟩,⟨⟨Z599,(R Z4761 u84 84),Z599,Z599⟩,⟨Z1430,(R Z5334 u90 90),Z1430,Z1430⟩,⟨Z2488,Z7308,Z2488,Z2488⟩,Z3737⟩,⟨⟨Z788,Z4884,Z788,Z788⟩,⟨Z1643,Z5499,Z1643,Z1643⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z7527 u28 28) u108 108),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4020⟩⟩,⟨⟨⟨Z164,(R Z4286 u90 90),Z164,Z164⟩,⟨Z1054,(R Z5065 u84 84),Z1054,Z1054⟩,⟨(R u98 Z1951 98),Z5839,(R u98 Z1951 98),(R u98 Z1951 98)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u71 Z362 71),Z4547,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u56 Z1197 56),Z5210,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R (R Z2264 u42 42) u43 43),(R Z6922 u28 28),(R (R Z2264 u42 42) u43 43),(R (R Z2264 u42 42) u43 43)⟩,Z3546⟩,⟨⟨Z651,(R Z4787 u90 90),Z651,Z651⟩,⟨Z1475,(R Z5365 u90 90),Z1475,Z1475⟩,⟨(R u121 Z2542 121),(R Z7357 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3784⟩,⟨⟨Z808,Z4922,Z808,Z808⟩,⟨(R u98 (R u65 Z1695 65) 98),Z5560,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R u126 Z2806 126),(R Z7592 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4079⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4328,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5088 u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),(R Z6762 u52 52),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3372⟩,⟨⟨(R u65 Z427 65),Z4666,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1248 57),Z5245,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z6982 u28 28),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3611⟩,⟨⟨(R u7 Z710 7),Z4809,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1546 126),(R Z5410 u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u98 Z2602 98),(R Z7442 u52 52),(R u98 Z2602 98),(R u98 Z2602 98)⟩,Z3832⟩,⟨⟨(R u65 Z856 65),(R Z4947 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1790 u43 43),Z5601,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u127 Z2866 127),(R (R Z7648 u28 28) u108 108),(R u127 Z2866 127),(R u127 Z2866 127)⟩,(R Z4135 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4200,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z917,Z4991,Z917,Z917⟩,⟨Z1850,Z5685,Z1850,Z1850⟩,⟨(R u57 Z3033 57),(R Z7754 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4403,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1129,(R Z5133 u84 84),Z1129,Z1129⟩,⟨(R u56 Z2046 56),Z6811,(R u56 Z2046 56),(R u56 Z2046 56)⟩,Z3443⟩,⟨⟨Z553,Z4743,Z553,Z553⟩,⟨Z1372,Z5301,Z1372,Z1372⟩,⟨(R u127 Z2443 127),(R Z7244 u108 108),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3677⟩,⟨⟨Z761,Z4844,Z761,Z761⟩,⟨(R u127 Z1597 127),Z5460,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2694,Z7507,Z2694,Z2694⟩,Z3983⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4248,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z992 u28 28) u52 52),Z5036,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1908,Z5736,Z1908,Z1908⟩,(R u127 Z3246 127)⟩,⟨⟨Z334,Z4488,Z334,Z334⟩,⟨(R u71 Z1171 71),(R Z5188 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2100 57),(R (R Z6846 u28 28) u52 52),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3510⟩,⟨⟨Z620,(R Z4766 u84 84),Z620,Z620⟩,⟨(R Z1443 u90 90),(R Z5344 u90 90),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R (R Z2501 u108 108) u110 110),Z7320,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3753⟩,⟨⟨Z796,Z4899,Z796,Z796⟩,⟨Z1651,Z5513,Z1651,Z1651⟩,⟨Z2749,(R (R Z7562 u52 52) u108 108),Z2749,Z2749⟩,Z4034⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z4291 u90 90),(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1067,(R Z5071 u84 84),Z1067,Z1067⟩,⟨(R u98 Z1957 98),Z5848,(R u98 Z1957 98),(R u98 Z1957 98)⟩,Z3326⟩,⟨⟨(R u71 Z366 71),Z4624,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1210,Z5216,Z1210,Z1210⟩,⟨(R u46 Z2304 46),(R Z6949 u28 28),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3564⟩,⟨⟨(R u46 Z667 46),(R Z4793 u90 90),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1487,(R Z5390 u90 90),Z1487,Z1487⟩,⟨(R u121 Z2550 121),Z7377,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3801⟩,⟨⟨(R u1 Z814 1),Z4930,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u106 (R u98 Z1740 98) 106),Z5568,(R u106 (R u98 Z1740 98) 106),(R u106 (R u98 Z1740 98) 106)⟩,⟨(R u126 Z2818 126),(R Z7596 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4096⟩⟩,⟨⟨⟨Z269,Z4344,Z269,Z269⟩,⟨Z1103,(R Z5095 u84 84),Z1103,Z1103⟩,⟨(R u7 Z1996 7),Z6780,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3378⟩,⟨⟨(R u106 (R u74 Z473 74) 106),Z4676,(R u106 (R u74 Z473 74) 106),(R u106 (R u74 Z473 74) 106)⟩,⟨(R u121 Z1279 121),Z5252,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2423 u43 43),(R Z6996 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3616⟩,⟨⟨(R u7 Z719 7),Z4815,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1558,Z5425,Z1558,Z1558⟩,⟨(R Z2634 u52 52),(R (R Z7449 u28 28) u108 108),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3859⟩,⟨⟨Z875,Z4954,Z875,Z875⟩,⟨(R u107 Z1796 107),Z5630,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u56 Z2888 56),(R (R Z7683 u52 52) u108 108),(R u56 Z2888 56),(R u56 Z2888 56)⟩,(R Z4159 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4208,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z941,Z4997,Z941,Z941⟩,⟨(R Z1869 u108 108),Z5691,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z7761 u28 28) u52 52),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),Z4416,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1139 7),(R Z5141 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2058,Z6818,Z2058,Z2058⟩,Z3469⟩,⟨⟨(R u74 Z573 74),(R Z4751 u84 84),(R u74 Z573 74),(R u74 Z573 74)⟩,⟨Z1381,(R Z5315 u90 90),Z1381,Z1381⟩,⟨Z2459,(R (R Z7253 u28 28) u108 108),Z2459,Z2459⟩,Z3692⟩,⟨⟨Z774,Z4852,Z774,Z774⟩,⟨Z1614,Z5484,Z1614,Z1614⟩,⟨(R Z2713 u120 120),Z7513,(R Z2713 u120 120),(R Z2713 u120 120)⟩,(R Z3988 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4263 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1030,Z5049,Z1030,Z1030⟩,⟨Z1920,Z5817,Z1920,Z1920⟩,(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩,⟨⟨(R u7 Z338 7),Z4523,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1182,(R Z5197 u90 90),Z1182,Z1182⟩,⟨(R (R (R u107 (R Z2238 u105 105) 107) u108 108) u123 123),(R Z6876 u52 52),(R (R (R u107 (R Z2238 u105 105) 107) u108 108) u123 123),(R (R (R u107 (R Z2238 u105 105) 107) u108 108) u123 123)⟩,Z3519⟩,⟨⟨Z629,Z4772,Z629,Z629⟩,⟨Z1447,(R Z5350 u90 90),Z1447,Z1447⟩,⟨(R (R Z2506 u108 108) u110 110),(R Z7333 u28 28),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,Z3762⟩,⟨⟨Z800,(R Z4907 u84 84),Z800,Z800⟩,⟨Z1655,Z5525,Z1655,Z1655⟩,⟨Z2761,(R Z7578 u28 28),Z2761,Z2761⟩,Z4055⟩⟩,⟨⟨⟨Z194,(R Z4298 u90 90),Z194,Z194⟩,⟨Z1074,(R (R Z5076 u84 84) u90 90),Z1074,Z1074⟩,⟨Z1966,Z6715,Z1966,Z1966⟩,Z3339⟩,⟨⟨(R u71 Z370 71),Z4636,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5228,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R (R Z2342 u105 105) u110 110) u125 125),(R Z6957 u52 52),(R (R (R Z2342 u105 105) u110 110) u125 125),(R (R (R Z2342 u105 105) u110 110) u125 125)⟩,Z3572⟩,⟨⟨(R u74 Z683 74),Z4799,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R Z1497 u125 125),(R Z5395 u90 90),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58),Z7398,(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58),(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58)⟩,Z3809⟩,⟨⟨(R u65 Z840 65),(R Z4937 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u106 (R u98 Z1746 98) 106),Z5582,(R u106 (R u98 Z1746 98) 106),(R u106 (R u98 Z1746 98) 106)⟩,⟨(R u56 Z2828 56),(R Z7625 u52 52),(R u56 Z2828 56),(R u56 Z2828 56)⟩,Z4108⟩⟩,⟨⟨⟨Z288,Z4355,Z288,Z288⟩,⟨Z1112,(R Z5103 u84 84),Z1112,Z1112⟩,⟨(R u71 Z2012 71),Z6793,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3385⟩,⟨⟨Z514,Z4695,Z514,Z514⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),Z5260,(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58)⟩,⟨Z2429,Z7176,Z2429,Z2429⟩,Z3620⟩,⟨⟨(R u7 Z725 7),Z4821,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1580,Z5435,Z1580,Z1580⟩,⟨Z2642,(R (R Z7484 u52 52) u108 108),Z2642,Z2642⟩,Z3863⟩,⟨⟨Z879,Z4960,Z879,Z879⟩,⟨(R u107 Z1808 107),Z5645,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R Z7695 u28 28) u52 52),(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩,(R Z4165 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4176 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z887,Z4971,Z887,Z887⟩,⟨Z1827,Z5658,Z1827,Z1827⟩,⟨(R u57 Z2945 57),(R Z7732 u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z296 u66 66),Z4372,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1121,(R Z5120 u84 84),Z1121,Z1121⟩,⟨(R u71 Z2021 71),Z6800,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3424⟩,⟨⟨(R u107 Z526 107),Z4715,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1358,Z5288,Z1358,Z1358⟩,⟨(R u107 Z2434 107),Z7203,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3649⟩,⟨⟨(R u71 Z742 71),Z4831,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u127 Z1588 127),Z5446,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2652,Z7492,Z2652,Z2652⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4227,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z966 u84 84),Z5006,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1894,Z5726,Z1894,Z1894⟩,⟨(R (R (R Z3121 u108 108) u122 122) u123 123),(R (R Z7792 u52 52) u108 108),(R (R (R Z3121 u108 108) u122 122) u123 123),(R (R (R Z3121 u108 108) u122 122) u123 123)⟩⟩,⟨⟨(R u71 Z326 71),Z4441,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1149 7),(R Z5170 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2074,(R Z6835 u108 108),Z2074,Z2074⟩,Z3489⟩,⟨⟨(R u74 Z586 74),(R Z4756 u84 84),(R u74 Z586 74),(R u74 Z586 74)⟩,⟨(R Z1393 u123 123),(R Z5328 u90 90),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u46 Z2469 46),(R Z7297 u28 28),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3730⟩,⟨⟨Z782,Z4879,Z782,Z782⟩,⟨Z1637,Z5492,Z1637,Z1637⟩,⟨Z2719,(R Z7520 u52 52),Z2719,Z2719⟩,Z3996⟩⟩,⟨⟨⟨Z161,(R Z4283 u90 90),Z161,Z161⟩,⟨Z1049,(R Z5060 u84 84),Z1049,Z1049⟩,⟨(R u46 Z1926 46),Z5830,(R u46 Z1926 46),(R u46 Z1926 46)⟩,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨(R u7 Z343 7),Z4535,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u56 Z1191 56),(R Z5204 u90 90),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2260,Z6919,Z2260,Z2260⟩,Z3530⟩,⟨⟨Z646,(R Z4784 u90 90),Z646,Z646⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5358 u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2535 121),Z7340,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3780⟩,⟨⟨Z805,(R Z4914 u84 84),Z805,Z805⟩,⟨(R u1 Z1672 1),Z5535,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2770 u125 125),(R Z7588 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z4068⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4316,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1082,(R (R Z5083 u84 84) u90 90),Z1082,Z1082⟩,⟨(R u7 Z1984 7),Z6751,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3355⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4655,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u57 Z1242 57),Z5239,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6976,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3594⟩,⟨⟨(R u74 Z695 74),Z4806,(R u74 Z695 74),(R u74 Z695 74)⟩,⟨(R u126 Z1536 126),(R Z5403 u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u98 Z2592 98),(R Z7413 u28 28),(R u98 Z2592 98),(R u98 Z2592 98)⟩,Z3828⟩,⟨⟨(R u65 Z851 65),(R Z4944 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u98 (R Z1761 u66 66) 98),Z5594,(R u98 (R Z1761 u66 66) 98),(R u98 (R Z1761 u66 66) 98)⟩,⟨(R Z2851 u63 63),Z7638,(R Z2851 u63 63),(R Z2851 u63 63)⟩,(R (R Z4128 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4192 u90 90),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R (R Z914 u66 66) u84 84) u90 90),Z4984,(R (R (R Z914 u66 66) u84 84) u90 90),(R (R (R Z914 u66 66) u84 84) u90 90)⟩,⟨(R u98 Z1845 98),Z5681,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R (R (R (R u121 (R Z2964 u105 105) 121) u122 122) u123 123) u125 125),(R Z7749 u28 28),(R (R (R (R u121 (R Z2964 u105 105) 121) u122 122) u123 123) u125 125),(R (R (R (R u121 (R Z2964 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨(R u7 Z309 7),Z4392,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1126,(R Z5130 u84 84),Z1126,Z1126⟩,⟨(R u56 Z2033 56),Z6805,(R u56 Z2033 56),(R u56 Z2033 56)⟩,Z3430⟩,⟨⟨Z540,Z4736,Z540,Z540⟩,⟨Z1368,Z5294,Z1368,Z1368⟩,⟨(R u127 (R u107 Z2439 107) 127),(R Z7217 u28 28),(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,Z3661⟩,⟨⟨(R u71 Z749 71),Z4841,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u127 Z1592 127),Z5456,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R Z2661 u123 123),Z7501,(R Z2661 u123 123),(R Z2661 u123 123)⟩,(R Z3977 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4235,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z973,Z5031,Z973,Z973⟩,⟨Z1902,Z5732,Z1902,Z1902⟩,⟨(R u126 Z3208 126),(R (R Z7838 u52 52) u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4463,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1165 71),(R Z5178 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2080 u120 120),(R Z6842 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3503⟩,⟨⟨Z603,(R Z4762 u84 84),Z603,Z603⟩,⟨Z1439,(R Z5336 u90 90),Z1439,Z1439⟩,⟨Z2489,Z7309,Z2489,Z2489⟩,Z3738⟩,⟨⟨Z791,Z4885,Z791,Z791⟩,⟨Z1644,Z5501,Z1644,Z1644⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z7529 u28 28) u52 52),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4024⟩⟩,⟨⟨⟨Z166,(R Z4287 u90 90),Z166,Z166⟩,⟨Z1056,(R Z5066 u84 84),Z1056,Z1056⟩,⟨Z1953,Z5841,Z1953,Z1953⟩,(R u126 Z3306 126)⟩,⟨⟨(R u71 Z363 71),Z4548,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u56 Z1200 56),Z5211,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R Z2268 u42 42),Z6926,(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3548⟩,⟨⟨Z652,(R Z4788 u90 90),Z652,Z652⟩,⟨Z1478,(R Z5366 u90 90),Z1478,Z1478⟩,⟨(R u121 Z2544 121),(R (R Z7358 u28 28) u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3786⟩,⟨⟨Z809,Z4925,Z809,Z809⟩,⟨(R u65 Z1698 65),Z5564,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2807 126),(R (R Z7593 u28 28) u108 108),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4080⟩⟩,⟨⟨⟨Z247,Z4339,Z247,Z247⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5089 u84 84),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1992 7),Z6767,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3373⟩,⟨⟨(R u65 Z430 65),Z4667,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1274 121),Z5247,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z6988 u108 108),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3613⟩,⟨⟨(R u7 Z713 7),Z4811,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1547 u90 90),(R Z5413 u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u98 Z2605 98),(R Z7444 u28 28),(R u98 Z2605 98),(R u98 Z2605 98)⟩,Z3835⟩,⟨⟨Z859,(R Z4948 u90 90),Z859,Z859⟩,⟨(R Z1791 u43 43),Z5625,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u127 Z2868 127),(R (R Z7650 u28 28) u52 52),(R u127 Z2868 127),(R u127 Z2868 127)⟩,(R Z4136 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4203,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z926,Z4994,Z926,Z926⟩,⟨(R u98 Z1856 98),Z5687,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z3071,(R (R Z7757 u28 28) u52 52),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z317 7),Z4407,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1132 7),(R Z5134 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u56 Z2047 56),Z6813,(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3446⟩,⟨⟨Z555,Z4744,Z555,Z555⟩,⟨Z1373,Z5305,Z1373,Z1373⟩,⟨(R u127 (R u107 Z2444 107) 127),(R Z7246 u52 52),(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,Z3689⟩,⟨⟨Z764,Z4845,Z764,Z764⟩,⟨(R u127 Z1598 127),Z5481,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2695,(R Z7508 u108 108),Z2695,Z2695⟩,Z3984⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4255 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z995 u28 28) u52 52),Z5037,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1911,Z5741,Z1911,Z1911⟩,(R u127 Z3247 127)⟩,⟨⟨(R u7 Z335 7),Z4492,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1172 71),(R Z5193 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2102 57),(R Z6847 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3512⟩,⟨⟨Z621,(R Z4768 u90 90),Z621,Z621⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5345 u90 90),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z7322 u28 28),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,Z3754⟩,⟨⟨Z797,(R Z4904 u84 84),Z797,Z797⟩,⟨Z1652,Z5514,Z1652,Z1652⟩,⟨Z2751,(R Z7566 u52 52),Z2751,Z2751⟩,Z4036⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),(R Z4292 u90 90),(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨Z1070,(R (R Z5073 u84 84) u90 90),Z1070,Z1070⟩,⟨Z1960,Z5855,Z1960,Z1960⟩,Z3333⟩,⟨⟨(R u71 Z367 71),Z4626,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1222,Z5218,Z1222,Z1222⟩,⟨Z2310,Z6950,Z2310,Z2310⟩,Z3566⟩,⟨⟨(R (R Z673 u10 10) u30 30),(R Z4794 u90 90),(R (R Z673 u10 10) u30 30),(R (R Z673 u10 10) u30 30)⟩,⟨Z1490,(R Z5391 u90 90),Z1490,Z1490⟩,⟨(R u121 Z2551 121),(R Z7384 u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3803⟩,⟨⟨(R u1 Z817 1),Z4931,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u98 Z1741 98),Z5570,(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨(R Z2821 u120 120),(R Z7601 u108 108),(R Z2821 u120 120),(R Z2821 u120 120)⟩,Z4100⟩⟩,⟨⟨⟨Z270,Z4347,Z270,Z270⟩,⟨Z1105,(R Z5096 u84 84),Z1105,Z1105⟩,⟨(R u7 Z1997 7),Z6782,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3380⟩,⟨⟨(R u106 (R u74 Z479 74) 106),Z4679,(R u106 (R u74 Z479 74) 106),(R u106 (R u74 Z479 74) 106)⟩,⟨(R u121 Z1280 121),Z5253,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2425 u63 63),(R (R Z6999 u28 28) u52 52),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3617⟩,⟨⟨(R u7 Z720 7),Z4818,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1559,Z5427,Z1559,Z1559⟩,⟨(R Z2635 u52 52),(R Z7450 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3860⟩,⟨⟨Z876,Z4955,Z876,Z876⟩,⟨Z1797,Z5632,Z1797,Z1797⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R Z7690 u28 28),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩,(R Z4160 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4211,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z943,Z4998,Z943,Z943⟩,⟨Z1871,Z5696,Z1871,Z1871⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R Z7764 u28 28) u52 52) u108 108),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),Z4421,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1141 7),(R Z5146 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2061,(R Z6819 u28 28),Z2061,Z2061⟩,Z3470⟩,⟨⟨(R u74 Z574 74),(R (R Z4752 u84 84) u90 90),(R u74 Z574 74),(R u74 Z574 74)⟩,⟨(R Z1389 u123 123),(R Z5319 u90 90),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2461,(R (R Z7255 u28 28) u52 52),Z2461,Z2461⟩,Z3696⟩,⟨⟨Z775,Z4854,Z775,Z775⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5486,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2714 u84 84) u120 120),Z7515,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3989⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4267 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1032,Z5052,Z1032,Z1032⟩,⟨Z1921,Z5818,Z1921,Z1921⟩,(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩,⟨⟨(R u7 Z339 7),Z4524,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1183,(R Z5200 u90 90),Z1183,Z1183⟩,⟨(R (R (R u107 (R Z2239 u105 105) 107) u108 108) u123 123),(R (R Z6879 u52 52) u108 108),(R (R (R u107 (R Z2239 u105 105) 107) u108 108) u123 123),(R (R (R u107 (R Z2239 u105 105) 107) u108 108) u123 123)⟩,Z3521⟩,⟨⟨Z631,Z4776,Z631,Z631⟩,⟨Z1461,(R Z5352 u90 90),Z1461,Z1461⟩,⟨Z2507,Z7334,Z2507,Z2507⟩,Z3763⟩,⟨⟨Z801,(R Z4908 u84 84),Z801,Z801⟩,⟨Z1656,Z5526,Z1656,Z1656⟩,⟨Z2764,Z7581,Z2764,Z2764⟩,Z4056⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4300 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1075,(R (R Z5077 u84 84) u90 90),Z1075,Z1075⟩,⟨(R u98 Z1969 98),Z6717,(R u98 Z1969 98),(R u98 Z1969 98)⟩,Z3341⟩,⟨⟨Z386,Z4643,Z386,Z386⟩,⟨(R (R Z1233 u84 84) u120 120),Z5229,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R (R Z2344 u105 105) u110 110) u125 125),Z6959,(R (R (R Z2344 u105 105) u110 110) u125 125),(R (R (R Z2344 u105 105) u110 110) u125 125)⟩,Z3579⟩,⟨⟨(R u74 Z684 74),Z4800,(R u74 Z684 74),(R u74 Z684 74)⟩,⟨(R Z1498 u125 125),(R Z5397 u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7400,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3823⟩,⟨⟨(R u65 Z843 65),(R Z4938 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u106 (R u98 Z1749 98) 106),Z5587,(R u106 (R u98 Z1749 98) 106),(R u106 (R u98 Z1749 98) 106)⟩,⟨(R u56 Z2829 56),(R (R Z7628 u52 52) u108 108),(R u56 Z2829 56),(R u56 Z2829 56)⟩,Z4115⟩⟩,⟨⟨⟨Z289,Z4356,Z289,Z289⟩,⟨Z1114,(R Z5107 u84 84),Z1114,Z1114⟩,⟨(R u71 Z2013 71),Z6794,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3386⟩,⟨⟨(R Z515 u43 43),Z4696,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R (R Z1312 u10 10) u28 28) u58 58),Z5261,(R (R (R Z1312 u10 10) u28 28) u58 58),(R (R (R Z1312 u10 10) u28 28) u58 58)⟩,⟨(R u127 Z2430 127),Z7182,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3642⟩,⟨⟨(R u71 Z733 71),Z4822,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1581,Z5436,Z1581,Z1581⟩,⟨Z2645,(R Z7488 u52 52),Z2645,Z2645⟩,Z3864⟩,⟨⟨Z880,Z4961,Z880,Z880⟩,⟨Z1814,Z5648,Z1814,Z1814⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R Z7696 u28 28),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩,(R Z4167 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4183 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z897,Z4972,Z897,Z897⟩,⟨Z1836,Z5659,Z1836,Z1836⟩,⟨(R u57 Z2946 57),(R Z7735 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z297,Z4376,Z297,Z297⟩,⟨Z1123,(R Z5121 u84 84),Z1123,Z1123⟩,⟨(R u71 Z2022 71),Z6801,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3425⟩,⟨⟨(R u107 Z529 107),Z4716,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R Z1363 u28 28),Z5290,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u127 Z2435 127),Z7204,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3651⟩,⟨⟨(R u71 Z745 71),Z4832,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u127 Z1589 127),Z5447,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2655,Z7496,Z2655,Z2655⟩,Z3918⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4228,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z967 u84 84),Z5010,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1895,Z5727,Z1895,Z1895⟩,⟨(R (R Z3123 u108 108) u122 122),(R Z7825 u52 52),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R u71 Z328 71),Z4443,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1158 71),(R Z5172 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2077 u120 120),(R Z6837 u52 52),(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3498⟩,⟨⟨Z589,(R Z4757 u84 84),Z589,Z589⟩,⟨Z1426,(R Z5332 u90 90),Z1426,Z1426⟩,⟨Z2472,Z7301,Z2472,Z2472⟩,Z3732⟩,⟨⟨Z783,Z4881,Z783,Z783⟩,⟨Z1638,Z5494,Z1638,Z1638⟩,⟨Z2735,(R Z7524 u28 28),Z2735,Z2735⟩,Z3997⟩⟩,⟨⟨⟨Z162,(R Z4284 u90 90),Z162,Z162⟩,⟨Z1051,(R Z5061 u84 84),Z1051,Z1051⟩,⟨Z1928,Z5833,Z1928,Z1928⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨(R u7 Z344 7),Z4539,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1193,(R Z5206 u90 90),Z1193,Z1193⟩,⟨Z2261,Z6920,Z2261,Z2261⟩,Z3531⟩,⟨⟨Z647,(R Z4785 u90 90),Z647,Z647⟩,⟨(R Z1473 u61 61),(R Z5359 u90 90),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u121 Z2538 121),Z7347,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3782⟩,⟨⟨Z806,(R Z4915 u84 84),Z806,Z806⟩,⟨(R u98 (R u65 Z1689 65) 98),Z5536,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R Z2771 u125 125),(R Z7590 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z4071⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4319,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1088,(R (R Z5084 u84 84) u90 90),Z1088,Z1088⟩,⟨(R u7 Z1986 7),Z6753,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3357⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4659,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u57 Z1244 57),Z5240,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z6978 u108 108),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3596⟩,⟨⟨(R Z702 u110 110),Z4807,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u126 Z1541 126),(R Z5404 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u98 Z2596 98),Z7423,(R u98 Z2596 98),(R u98 Z2596 98)⟩,Z3829⟩,⟨⟨(R u65 Z853 65),(R Z4945 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1765,Z5596,Z1765,Z1765⟩,⟨(R u127 Z2862 127),(R Z7639 u108 108),(R u127 Z2862 127),(R u127 Z2862 127)⟩,(R Z4131 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4195,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z915 u66 66) u90 90),Z4985,(R (R Z915 u66 66) u90 90),(R (R Z915 u66 66) u90 90)⟩,⟨(R u98 Z1847 98),Z5682,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u57 Z3020 57),(R (R Z7750 u28 28) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z310 7),Z4396,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1127,(R Z5131 u84 84),Z1127,Z1127⟩,⟨(R u56 Z2042 56),Z6807,(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3437⟩,⟨⟨Z546,Z4737,Z546,Z546⟩,⟨Z1369,Z5296,Z1369,Z1369⟩,⟨(R u107 Z2440 107),Z7232,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3663⟩,⟨⟨(R u71 Z751 71),Z4842,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u127 Z1594 127),Z5457,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R Z2663 u123 123),Z7503,(R Z2663 u123 123),(R Z2663 u123 123)⟩,(R Z3979 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4239,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z976,Z5032,Z976,Z976⟩,⟨Z1903,Z5733,Z1903,Z1903⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R (R Z7844 u52 52) u108 108),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4484,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1167 71),(R Z5181 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2081 u120 120),(R Z6843 u28 28),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3505⟩,⟨⟨Z609,(R Z4763 u84 84),Z609,Z609⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5340 u90 90),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2490,(R Z7310 u28 28),Z2490,Z2490⟩,Z3750⟩,⟨⟨Z794,Z4887,Z794,Z794⟩,⟨Z1649,Z5504,Z1649,Z1649⟩,⟨(R (R Z2744 u54 54) u61 61),Z7547,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4027⟩⟩,⟨⟨⟨Z185,(R Z4288 u90 90),Z185,Z185⟩,⟨Z1058,(R Z5067 u84 84),Z1058,Z1058⟩,⟨Z1954,Z5843,Z1954,Z1954⟩,Z3319⟩,⟨⟨(R u71 Z364 71),Z4621,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u56 Z1202 56),Z5214,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2295,(R Z6936 u28 28),Z2295,Z2295⟩,Z3550⟩,⟨⟨Z654,(R Z4791 u90 90),Z654,Z654⟩,⟨Z1484,(R Z5367 u90 90),Z1484,Z1484⟩,⟨(R u121 Z2547 121),(R (R Z7360 u28 28) u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3787⟩,⟨⟨Z810,Z4926,Z810,Z810⟩,⟨(R u65 Z1701 65),Z5566,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2815 126),(R Z7594 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4092⟩⟩,⟨⟨⟨Z267,Z4340,Z267,Z267⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5091 u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),Z6773,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3375⟩,⟨⟨(R u74 Z467 74),Z4668,(R u74 Z467 74),(R u74 Z467 74)⟩,⟨(R u121 Z1276 121),Z5250,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z6990 u52 52),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3614⟩,⟨⟨(R u7 Z714 7),Z4813,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1553,Z5419,Z1553,Z1553⟩,⟨(R Z2608 u122 122),(R Z7446 u28 28),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3854⟩,⟨⟨Z864,(R Z4950 u90 90),Z864,Z864⟩,⟨(R u107 Z1793 107),Z5626,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u127 Z2869 127),(R Z7676 u52 52),(R u127 Z2869 127),(R u127 Z2869 127)⟩,(R Z4139 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4205,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z938,Z4995,Z938,Z938⟩,⟨(R u98 Z1857 98),Z5688,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z7759 u28 28) u108 108),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),Z4408,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1135 7),(R Z5136 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u56 Z2049 56),(R Z6814 u108 108),(R u56 Z2049 56),(R u56 Z2049 56)⟩,Z3447⟩,⟨⟨Z564,Z4745,Z564,Z564⟩,⟨Z1375,Z5308,Z1375,Z1375⟩,⟨(R u127 (R u107 Z2446 107) 127),Z7247,(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,Z3690⟩,⟨⟨Z770,Z4847,Z770,Z770⟩,⟨Z1600,Z5482,Z1600,Z1600⟩,⟨Z2700,(R Z7510 u52 52),Z2700,Z2700⟩,(R Z3985 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4256 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z996 u28 28) u52 52),Z5040,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1914,Z5745,Z1914,Z1914⟩,(R u127 Z3257 127)⟩,⟨⟨(R u7 Z336 7),Z4495,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1174 71),(R Z5195 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2233 107),(R Z6867 u52 52),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3515⟩,⟨⟨Z626,Z4769,Z626,Z626⟩,⟨(R Z1445 u84 84),(R Z5346 u90 90),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R (R Z2503 u108 108) u110 110),Z7326,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z3756⟩,⟨⟨Z798,(R (R Z4905 u84 84) u90 90),Z798,Z798⟩,⟨Z1653,Z5521,Z1653,Z1653⟩,⟨Z2757,(R Z7568 u28 28),Z2757,Z2757⟩,Z4044⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),(R Z4295 u90 90),(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,⟨Z1072,(R (R Z5074 u84 84) u90 90),Z1072,Z1072⟩,⟨(R u98 Z1962 98),Z5858,(R u98 Z1962 98),(R u98 Z1962 98)⟩,Z3335⟩,⟨⟨(R u71 Z368 71),Z4628,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1229 u84 84),Z5223,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2321 u61 61),Z6954,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3568⟩,⟨⟨(R u74 Z679 74),(R Z4795 u90 90),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨(R Z1495 u125 125),(R Z5392 u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2556,Z7385,Z2556,Z2556⟩,Z3805⟩,⟨⟨(R u1 Z823 1),Z4933,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u106 (R u98 Z1743 98) 106),Z5575,(R u106 (R u98 Z1743 98) 106),(R u106 (R u98 Z1743 98) 106)⟩,⟨Z2825,Z7613,Z2825,Z2825⟩,Z4103⟩⟩,⟨⟨⟨Z271,Z4348,Z271,Z271⟩,⟨Z1106,(R Z5097 u84 84),Z1106,Z1106⟩,⟨(R u71 Z2007 71),(R Z6783 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3382⟩,⟨⟨(R (R u74 (R Z487 u66 66) 74) u90 90),Z4687,(R (R u74 (R Z487 u66 66) 74) u90 90),(R (R u74 (R Z487 u66 66) 74) u90 90)⟩,⟨(R Z1282 u90 90),Z5254,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2426 u43 43) u63 63),(R (R Z7032 u52 52) u108 108),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,Z3618⟩,⟨⟨(R u7 Z722 7),Z4819,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1574,Z5431,Z1574,Z1574⟩,⟨(R Z2638 u52 52),(R (R Z7451 u28 28) u52 52),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3861⟩,⟨⟨Z877,Z4958,Z877,Z877⟩,⟨(R u107 Z1799 107),Z5636,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R Z7691 u28 28),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩,(R Z4163 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4223,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z958,Z5000,Z958,Z958⟩,⟨Z1874,Z5700,Z1874,Z1874⟩,⟨Z3115,(R (R Z7766 u28 28) u52 52),Z3115,Z3115⟩⟩,⟨⟨(R u71 Z322 71),Z4424,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1143 7),(R Z5165 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2067,(R Z6829 u28 28),Z2067,Z2067⟩,Z3471⟩,⟨⟨(R u74 Z575 74),(R Z4753 u84 84),(R u74 Z575 74),(R u74 Z575 74)⟩,⟨(R Z1390 u123 123),(R Z5320 u90 90),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2463,(R Z7285 u52 52),Z2463,Z2463⟩,Z3725⟩,⟨⟨Z777,Z4857,Z777,Z777⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5488,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2715 u84 84) u120 120),Z7516,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3991⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4268 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1044,(R (R Z5057 u84 84) u90 90),Z1044,Z1044⟩,⟨Z1922,Z5819,Z1922,Z1922⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨(R u7 Z340 7),Z4527,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1184,(R Z5201 u90 90),Z1184,Z1184⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),(R Z6883 u52 52),(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,Z3524⟩,⟨⟨Z632,Z4777,Z632,Z632⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5355 u90 90),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u57 Z2509 57),Z7336,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3775⟩,⟨⟨Z802,(R Z4909 u84 84),Z802,Z802⟩,⟨Z1657,Z5528,Z1657,Z1657⟩,⟨(R Z2766 u125 125),(R Z7584 u108 108),(R Z2766 u125 125),(R Z2766 u125 125)⟩,(R Z4059 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4307 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1076,(R (R Z5080 u84 84) u90 90),Z1076,Z1076⟩,⟨(R Z1974 u110 110),Z6719,(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z3351⟩,⟨⟨Z387,Z4644,Z387,Z387⟩,⟨(R (R Z1234 u84 84) u120 120),Z5231,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6961 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3589⟩,⟨⟨(R u74 Z689 74),Z4801,(R u74 Z689 74),(R u74 Z689 74)⟩,⟨(R Z1499 u125 125),(R Z5398 u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R (R Z2585 u34 34) u54 54) u58 58),(R Z7401 u28 28),(R (R (R Z2585 u34 34) u54 54) u58 58),(R (R (R Z2585 u34 34) u54 54) u58 58)⟩,Z3825⟩,⟨⟨(R u65 Z845 65),(R Z4939 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u98 Z1750 98),Z5590,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u56 Z2831 56),(R Z7632 u52 52),(R u56 Z2831 56),(R u56 Z2831 56)⟩,Z4116⟩⟩,⟨⟨⟨Z293,Z4363,Z293,Z293⟩,⟨Z1115,(R Z5108 u84 84),Z1115,Z1115⟩,⟨(R u71 Z2016 71),Z6795,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3388⟩,⟨⟨(R Z518 u43 43),Z4703,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R (R Z1313 u10 10) u30 30) u58 58),Z5285,(R (R (R Z1313 u10 10) u30 30) u58 58),(R (R (R Z1313 u10 10) u30 30) u58 58)⟩,⟨Z2431,Z7188,Z2431,Z2431⟩,Z3644⟩,⟨⟨(R u71 Z736 71),Z4824,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1582,Z5437,Z1582,Z1582⟩,⟨Z2646,Z7489,Z2646,Z2646⟩,Z3866⟩,⟨⟨Z881,Z4962,Z881,Z881⟩,⟨Z1818,Z5655,Z1818,Z1818⟩,⟨(R u57 Z2939 57),(R Z7703 u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4168 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4184 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R Z911 u66 66) u84 84) u90 90),Z4979,(R (R (R Z911 u66 66) u84 84) u90 90),(R (R (R Z911 u66 66) u84 84) u90 90)⟩,⟨(R (R Z1839 u34 34) u52 52),Z5661,(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7737 u28 28) u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z302 7),Z4380,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1124,(R Z5125 u84 84),Z1124,Z1124⟩,⟨(R u71 Z2023 71),(R Z6802 u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3427⟩,⟨⟨(R u107 Z535 107),(R Z4733 u84 84),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1364 u28 28),Z5292,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u127 Z2437 127),(R Z7211 u108 108),(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3656⟩,⟨⟨(R u71 Z746 71),Z4836,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1590,Z5450,Z1590,Z1590⟩,⟨Z2658,(R Z7497 u108 108),Z2658,Z2658⟩,Z3973⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4229,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z968 u84 84),Z5029,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1899,Z5728,Z1899,Z1899⟩,⟨(R u126 Z3201 126),(R (R Z7828 u52 52) u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4447,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1161 71),(R Z5174 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2078,Z6838,Z2078,Z2078⟩,Z3500⟩,⟨⟨(R Z597 u108 108),(R Z4760 u84 84),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1427,(R Z5333 u90 90),Z1427,Z1427⟩,⟨(R Z2479 u64 64),Z7307,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3735⟩,⟨⟨Z787,Z4883,Z787,Z787⟩,⟨Z1640,Z5495,Z1640,Z1640⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7526 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4004⟩⟩,⟨⟨⟨Z163,(R Z4285 u90 90),Z163,Z163⟩,⟨Z1053,(R Z5062 u84 84),Z1053,Z1053⟩,⟨(R (R Z1947 u34 34) u54 54),Z5838,(R (R Z1947 u34 34) u54 54),(R (R Z1947 u34 34) u54 54)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u71 Z361 71),Z4540,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u56 Z1195 56),Z5209,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2262,Z6921,Z2262,Z2262⟩,Z3534⟩,⟨⟨Z649,(R Z4786 u90 90),Z649,Z649⟩,⟨Z1474,(R Z5361 u90 90),Z1474,Z1474⟩,⟨(R u121 Z2541 121),(R Z7353 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3783⟩,⟨⟨Z807,(R Z4921 u90 90),Z807,Z807⟩,⟨(R u98 (R u65 Z1692 65) 98),Z5559,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R u126 Z2803 126),(R Z7591 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z4075⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4323,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1097 u30 30),(R (R Z5086 u84 84) u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1987 7),(R Z6754 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3359⟩,⟨⟨(R u65 Z424 65),Z4660,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1245 57),Z5241,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z6980 u52 52),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3609⟩,⟨⟨(R u7 Z707 7),Z4808,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1542 126),(R Z5406 u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u98 Z2598 98),(R Z7434 u28 28),(R u98 Z2598 98),(R u98 Z2598 98)⟩,Z3830⟩,⟨⟨(R u65 Z854 65),(R Z4946 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1787 u43 43),Z5600,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u127 Z2865 127),(R Z7641 u52 52),(R u127 Z2865 127),(R u127 Z2865 127)⟩,(R Z4132 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4199,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R (R Z916 u66 66) u84 84) u90 90),Z4989,(R (R (R Z916 u66 66) u84 84) u90 90),(R (R (R Z916 u66 66) u84 84) u90 90)⟩,⟨(R u98 Z1848 98),Z5683,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u57 Z3022 57),(R (R Z7752 u28 28) u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4399,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1128,(R Z5132 u84 84),Z1128,Z1128⟩,⟨(R u56 Z2044 56),(R Z6808 u28 28),(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3441⟩,⟨⟨Z551,Z4739,Z551,Z551⟩,⟨Z1370,Z5298,Z1370,Z1370⟩,⟨(R u127 Z2441 127),Z7241,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3672⟩,⟨⟨Z758,Z4843,Z758,Z758⟩,⟨(R u127 Z1595 127),Z5458,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R Z2665 u123 123),Z7506,(R Z2665 u123 123),(R Z2665 u123 123)⟩,(R Z3980 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4247,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z982,Z5034,Z982,Z982⟩,⟨Z1905,Z5734,Z1905,Z1905⟩,(R u127 Z3245 127)⟩,⟨⟨(R u71 Z333 71),Z4485,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1169 71),(R Z5185 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2082 u120 120),(R (R Z6844 u28 28) u108 108),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3509⟩,⟨⟨Z615,(R Z4764 u84 84),Z615,Z615⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5341 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2500,Z7314,Z2500,Z2500⟩,Z3752⟩,⟨⟨Z795,Z4892,Z795,Z795⟩,⟨Z1650,Z5509,Z1650,Z1650⟩,⟨Z2748,(R Z7557 u108 108),Z2748,Z2748⟩,Z4028⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),(R Z4289 u90 90),(R (R Z188 u66 66) u84 84),(R (R Z188 u66 66) u84 84)⟩,⟨Z1060,(R Z5069 u84 84),Z1060,Z1060⟩,⟨(R u98 Z1956 98),Z5845,(R u98 Z1956 98),(R u98 Z1956 98)⟩,Z3322⟩,⟨⟨(R u71 Z365 71),Z4623,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1203,Z5215,Z1203,Z1203⟩,⟨(R u46 Z2300 46),Z6948,(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3563⟩,⟨⟨(R u46 Z656 46),(R Z4792 u90 90),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1485,(R Z5369 u90 90),Z1485,Z1485⟩,⟨(R u121 Z2548 121),Z7364,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3789⟩,⟨⟨Z811,Z4929,Z811,Z811⟩,⟨(R u65 Z1704 65),Z5567,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2816 126),(R (R Z7595 u28 28) u52 52),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4095⟩⟩,⟨⟨⟨Z268,Z4343,Z268,Z268⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5094 u84 84),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1995 7),Z6779,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3376⟩,⟨⟨(R u106 (R u74 Z470 74) 106),Z4675,(R u106 (R u74 Z470 74) 106),(R u106 (R u74 Z470 74) 106)⟩,⟨(R u121 Z1277 121),Z5251,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2401,(R Z6992 u28 28),Z2401,Z2401⟩,Z3615⟩,⟨⟨(R u7 Z716 7),Z4814,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1554,Z5424,Z1554,Z1554⟩,⟨Z2613,(R Z7447 u28 28),Z2613,Z2613⟩,Z3858⟩,⟨⟨Z873,Z4953,Z873,Z873⟩,⟨Z1794,Z5628,Z1794,Z1794⟩,⟨(R Z2874 u120 120),(R Z7678 u108 108),(R Z2874 u120 120),(R Z2874 u120 120)⟩,(R Z4148 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4207,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z940,Z4996,Z940,Z940⟩,⟨(R u98 Z1860 98),Z5689,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7760 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),Z4415,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1137 7),(R Z5140 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2052,(R Z6816 u52 52),Z2052,Z2052⟩,Z3454⟩,⟨⟨(R (R Z572 u10 10) u28 28),Z4749,(R (R Z572 u10 10) u28 28),(R (R Z572 u10 10) u28 28)⟩,⟨Z1379,(R Z5314 u90 90),Z1379,Z1379⟩,⟨Z2454,(R Z7252 u28 28),Z2454,Z2454⟩,Z3691⟩,⟨⟨Z771,Z4851,Z771,Z771⟩,⟨Z1606,Z5483,Z1606,Z1606⟩,⟨Z2706,(R Z7512 u28 28),Z2706,Z2706⟩,(R Z3987 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4260 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,Z5045,Z1023,Z1023⟩,⟨Z1919,Z5748,Z1919,Z1919⟩,(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩,⟨⟨(R u7 Z337 7),Z4508,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1175 71),(R Z5196 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R u107 (R Z2236 u105 105) 107) u108 108) u123 123),(R Z6874 u108 108),(R (R (R u107 (R Z2236 u105 105) 107) u108 108) u123 123),(R (R (R u107 (R Z2236 u105 105) 107) u108 108) u123 123)⟩,Z3517⟩,⟨⟨Z628,Z4770,Z628,Z628⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5348 u90 90),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R Z2504 u110 110),Z7332,(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3757⟩,⟨⟨Z799,(R Z4906 u84 84),Z799,Z799⟩,⟨Z1654,Z5524,Z1654,Z1654⟩,⟨Z2758,Z7572,Z2758,Z2758⟩,(R Z4052 u84 84)⟩⟩,⟨⟨⟨(R Z192 u84 84),(R Z4296 u90 90),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1073,(R (R Z5075 u84 84) u90 90),Z1073,Z1073⟩,⟨(R u98 Z1963 98),Z5864,(R u98 Z1963 98),(R u98 Z1963 98)⟩,Z3337⟩,⟨⟨(R u71 Z369 71),Z4631,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5224,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2336,(R Z6955 u108 108),Z2336,Z2336⟩,Z3570⟩,⟨⟨Z680,(R Z4797 u90 90),Z680,Z680⟩,⟨(R Z1496 u125 125),(R Z5393 u90 90),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2560,(R (R Z7393 u52 52) u108 108),Z2560,Z2560⟩,Z3806⟩,⟨⟨(R u1 Z825 1),Z4935,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u98 Z1744 98),Z5579,(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨(R u56 Z2826 56),(R Z7623 u108 108),(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z4107⟩⟩,⟨⟨⟨Z287,Z4352,Z287,Z287⟩,⟨Z1108,(R Z5098 u84 84),Z1108,Z1108⟩,⟨(R u71 Z2010 71),(R Z6791 u52 52),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3384⟩,⟨⟨Z493,Z4688,Z493,Z493⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5256,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2428 107),Z7174,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3619⟩,⟨⟨(R u7 Z723 7),Z4820,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1579 u63 63),Z5432,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2640,(R Z7481 u52 52),Z2640,Z2640⟩,Z3862⟩,⟨⟨Z878,Z4959,Z878,Z878⟩,⟨(R u107 Z1805 107),Z5641,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R Z7693 u28 28) u108 108),(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩,(R Z4164 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4224,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z961,Z5004,Z961,Z961⟩,⟨Z1879,Z5703,Z1879,Z1879⟩,⟨(R (R (R Z3118 u108 108) u122 122) u123 123),(R (R Z7768 u28 28) u52 52),(R (R (R Z3118 u108 108) u122 122) u123 123),(R (R (R Z3118 u108 108) u122 122) u123 123)⟩⟩,⟨⟨(R u71 Z324 71),Z4439,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1145 7),(R Z5166 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2069,Z6832,Z2069,Z2069⟩,Z3472⟩,⟨⟨(R u74 Z583 74),(R Z4754 u84 84),(R u74 Z583 74),(R u74 Z583 74)⟩,⟨(R Z1391 u123 123),(R Z5321 u90 90),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u46 Z2465 46),(R (R Z7288 u52 52) u108 108),(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3727⟩,⟨⟨Z778,Z4876,Z778,Z778⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5489,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2717 u84 84) u120 120),Z7517,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3993⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4271 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1046,(R Z5058 u84 84),Z1046,Z1046⟩,⟨Z1923,Z5821,Z1923,Z1923⟩,(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩,⟨⟨(R u7 Z341 7),Z4528,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1187,(R Z5202 u90 90),Z1187,Z1187⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u123 123),Z6905,(R (R u107 (R Z2241 u105 105) 107) u123 123),(R (R u107 (R Z2241 u105 105) 107) u123 123)⟩,Z3527⟩,⟨⟨Z635,Z4778,Z635,Z635⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5356 u90 90),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u57 Z2512 57),Z7337,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3776⟩,⟨⟨Z803,(R Z4910 u84 84),Z803,Z803⟩,⟨Z1658,Z5530,Z1658,Z1658⟩,⟨(R Z2767 u125 125),(R Z7586 u52 52),(R Z2767 u125 125),(R Z2767 u125 125)⟩,(R Z4060 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4308 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1077,(R (R Z5081 u84 84) u90 90),Z1077,Z1077⟩,⟨Z1977,Z6720,Z1977,Z1977⟩,Z3352⟩,⟨⟨(R u1 Z398 1),Z4651,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1235,Z5235,Z1235,Z1235⟩,⟨(R (R (R Z2346 u105 105) u110 110) u125 125),(R Z6972 u28 28),(R (R (R Z2346 u105 105) u110 110) u125 125),(R (R (R Z2346 u105 105) u110 110) u125 125)⟩,Z3591⟩,⟨⟨(R u74 Z690 74),Z4802,(R u74 Z690 74),(R u74 Z690 74)⟩,⟨(R u126 Z1530 126),(R Z5399 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58),(R Z7407 u108 108),(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58),(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58)⟩,Z3826⟩,⟨⟨(R u65 Z847 65),(R Z4940 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u106 (R u98 Z1752 98) 106),Z5591,(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,⟨(R u56 Z2832 56),(R Z7633 u28 28),(R u56 Z2832 56),(R u56 Z2832 56)⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4364,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1118,(R Z5109 u84 84),Z1118,Z1118⟩,⟨(R u71 Z2018 71),(R Z6796 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3390⟩,⟨⟨(R Z519 u43 43),Z4704,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),Z5286,(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2432 107),(R Z7192 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3645⟩,⟨⟨(R u71 Z739 71),Z4826,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u127 Z1583 127),Z5439,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2649,Z7490,Z2649,Z2649⟩,Z3868⟩,⟨⟨Z882,Z4967,Z882,Z882⟩,⟨Z1823,Z5656,Z1823,Z1823⟩,⟨(R u57 Z2940 57),(R Z7725 u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4171 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29847 ok29847)
