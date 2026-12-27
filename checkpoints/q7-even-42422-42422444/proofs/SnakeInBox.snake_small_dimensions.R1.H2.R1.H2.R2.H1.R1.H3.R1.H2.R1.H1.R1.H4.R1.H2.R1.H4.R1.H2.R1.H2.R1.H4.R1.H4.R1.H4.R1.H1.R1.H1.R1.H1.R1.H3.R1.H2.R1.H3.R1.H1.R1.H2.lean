import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s37680 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424599) (lf 7305766419586253045782) (lf 57349)) (node (lf 1035923583015338118) (lf 14227767348) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8707854107422429315212) (lf 9371972904725949218860) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 135805189808295) (lf 8486511200076538052698) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 106507) (lf 3383707) (lf 936849888703545382) (lf 106507)) (node (lf 35737416605737) (lf 136353804124246) (lf 35737416605737) (lf 35737416605737)) (node (lf 1531272257522401300) (lf 1035951066443415604) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 62129856716849) (lf 1103489671583268896) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10403094675) (lf 864785690750451723) (lf 127555697754216) (lf 10403094675)) (node (lf 140200686117051) (lf 1080966172666970152) (lf 140200686117051) (lf 140200686117051)) (node (lf 122610379350219) (lf 1144040757645852726) (lf 122610379350219) (lf 122610379350219)) (node (lf 2007261) (lf 1103496271471706186) (lf 2007261) (lf 2007261))) (node (node (lf 6375858207) (lf 981890277923356683) (lf 6375858207) (lf 6375858207)) (node (lf 15503843527) (lf 918828887084285996) (lf 15503843527) (lf 15503843527)) (node (lf 1585320401457250336) (lf 8855392024062220468288) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3162407) (lf 5534689831825006821388) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1204357) (lf 3318163) (lf 1044923081459892256) (lf 1204357)) (node (lf 10920940892388331913224) (lf 15301640246) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 13893198023) (lf 864793387331960884) (lf 13893198023) (lf 13893198023)) (node (lf 66527500738601) (lf 9372063005305799114848) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 11610988677) (lf 12482723847) (lf 8191327237512327004198) (lf 11610988677)) (node (lf 29140480991253) (lf 139653278580836) (lf 29140480991253) (lf 29140480991253)) (node (lf 47834326425623) (lf 963872580610506806) (lf 47834326425623) (lf 47834326425623)) (node (lf 1666396739890462770) (lf 134701181157412) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 116558232961156) (lf 1116987273641295883) (lf 972891876104011856) (lf 116558232961156)) (node (lf 12953567416) (lf 1117004865827602472) (lf 12953567416) (lf 12953567416)) (node (lf 15101305037) (lf 8265060181606887161914) (lf 15101305037) (lf 15101305037)) (node (lf 3227907) (lf 6051207670890045292552) (lf 3227907) (lf 3227907))) (node (node (lf 1297089473536073744) (lf 1026938369496236043) (lf 1297089473536073744) (lf 1297089473536073744)) (node (lf 15638143173) (lf 9371783753541599313964) (lf 15638143173) (lf 15638143173)) (node (lf 6913040483) (lf 9371972915721065496640) (lf 6913040483) (lf 6913040483)) (node (lf 3211569) (lf 666609718046916620) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630585349) (lf 3424615) (lf 7674593222366639472676) (lf 4630585349)) (node (lf 26941055131661) (lf 112163071557696) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101206733) (lf 1080969471201902644) (lf 15101206733) (lf 15101206733)) (node (lf 15906660555) (lf 1103490769484300296) (lf 15906660555) (lf 15906660555))) (node (node (lf 1302667) (lf 14630469643) (lf 999913472794427440) (lf 1302667)) (node (lf 1531963) (lf 1026915279751708712) (lf 1531963) (lf 1531963)) (node (lf 9076798002144061571270) (lf 1144019866924613686) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8523817079) (lf 1103509463463952426) (lf 8523817079) (lf 8523817079))) (node (node (lf 10404369013426501148682) (lf 102263641554998) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 14161633475) (lf 1026940568519524392) (lf 14161633475) (lf 14161633475)) (node (lf 105784551419033653416149022) (lf 9150548933142830039098) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195149) (lf 7969732104954111623176) (lf 3195149) (lf 3195149))) (node (node (lf 15235063971) (lf 11543085096) (lf 15235063971) (lf 15235063971)) (node (lf 12175256455500754599946) (lf 8486421102795223040044) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 57731139018789) (lf 8855473095452583051340) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178821) (lf 1044936278015803404) (lf 3178821) (lf 3178821)))) (node (node (node (lf 73735) (lf 3359091) (lf 101166076510244) (lf 73735)) (node (lf 3288719399) (lf 131955086458956) (lf 3288719399) (lf 3288719399)) (node (lf 14430150867) (lf 1035944469373550644) (lf 14430150867) (lf 14430150867)) (node (lf 15906676909) (lf 134702523645972) (lf 15906676909) (lf 15906676909))) (node (node (lf 5435957257) (lf 17046757502) (lf 936857586492899398) (lf 5435957257)) (node (lf 532525) (lf 139646432870440) (lf 532525) (lf 532525)) (node (lf 14564384981) (lf 1080981565829988406) (lf 14564384981) (lf 14564384981)) (node (lf 1144050661371723990) (lf 134705074077790) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 14832279693) (lf 954865381221548043) (lf 14832279693) (lf 14832279693)) (node (lf 13758931077) (lf 1144050653250650152) (lf 13758931077) (lf 13758931077)) (node (lf 140202699612319) (lf 8855473085556978401338) (lf 140202699612319) (lf 140202699612319)) (node (lf 3211543) (lf 972878683709308936) (lf 3211543) (lf 3211543))) (node (node (lf 94569074278532) (lf 102266124582956) (lf 94569074278532) (lf 94569074278532)) (node (lf 1495237412451287052) (lf 8855401020266358947884) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 61029942616163) (lf 8412697199984778100822) (lf 61029942616163) (lf 61029942616163)) (node (lf 3391821) (lf 8191048005539336503318) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 548869) (lf 3277145) (lf 8560226081394077073430) (lf 548869)) (node (lf 26940786663461) (lf 15301640244) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436465223) (lf 9372026947921477763116) (lf 5436465223) (lf 5436465223)) (node (lf 9076843046387410583718) (lf 8855464095949909688410) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1155211) (lf 3506559) (lf 101166210727974) (lf 1155211)) (node (lf 62125695639569) (lf 126458467762266) (lf 62125695639569) (lf 62125695639569)) (node (lf 121510599237781) (lf 1035953265466703924) (lf 121510599237781) (lf 121510599237781)) (node (lf 1657386792259289136) (lf 1103509462792863776) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 12013723795) (lf 954857684640038923) (lf 7969930296323065118788) (lf 12013723795)) (node (lf 140200551866527) (lf 954868679756480552) (lf 140200551866527) (lf 140200551866527)) (node (lf 122610245066907) (lf 7527136375461634375738) (lf 122610245066907) (lf 122610245066907)) (node (lf 69826438225983) (lf 134704133947472) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14966595743) (lf 1026932871938015243) (lf 14966595743) (lf 14966595743)) (node (lf 14564253893) (lf 1026915279751790636) (lf 14564253893) (lf 14564253893)) (node (lf 123710025212113) (lf 8855401031261475225664) (lf 123710025212113) (lf 123710025212113)) (node (lf 3309863) (lf 6124985642184786214924) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335431) (lf 3440993) (lf 999900283084193824) (lf 1335431)) (node (lf 10994520702001000833034) (lf 17046683702) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 62128917192783) (lf 1008908577555300404) (lf 62128917192783) (lf 62128917192783)) (node (lf 13282196226605860044840) (lf 9372026978707803340900) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 253969) (lf 12885426183) (lf 1044926380397887526) (lf 253969)) (node (lf 34638307581975) (lf 136355548954736) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441748167) (lf 1035930175722176566) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007219) (lf 1103486373450989606) (lf 2007219) (lf 2007219))) (node (node (lf 10256777031044682629126) (lf 102263909990452) (lf 8560289168072744091736) (lf 10256777031044682629126)) (node (lf 1597507) (lf 1026937269984591912) (lf 1597507) (lf 1597507)) (node (lf 1810637) (lf 9150503897146556252218) (lf 1810637) (lf 1810637)) (node (lf 3350935) (lf 7969669054559328321544) (lf 3350935) (lf 3350935))) (node (node (lf 15100813457) (lf 1026940568519524363) (lf 15100813457) (lf 15100813457)) (node (lf 14564335753) (lf 8043645201829859950636) (lf 14564335753) (lf 14564335753)) (node (lf 6913024035) (lf 9372026958916594040896) (lf 6913024035) (lf 6913024035)) (node (lf 3391797) (lf 828753600296828940) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630683653) (lf 3162479) (lf 7010528450110397169700) (lf 4630683653)) (node (lf 3288702989) (lf 123158187999296) (lf 3288702989) (lf 3288702989)) (node (lf 123709085556881) (lf 963882476215304244) (lf 123709085556881) (lf 123709085556881)) (node (lf 15839543466) (lf 1103509461182251016) (lf 15839543466) (lf 15839543466))) (node (node (lf 1695879) (lf 15301640199) (lf 118754638495792) (lf 1695879)) (node (lf 105015911276699) (lf 3624304680) (lf 105015911276699) (lf 105015911276699)) (node (lf 9076798002144061472918) (lf 1008918473160097846) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8523800679) (lf 134703328297008) (lf 8523800679) (lf 8523800679))) (node (node (lf 12550627475) (lf 116557292929078) (lf 12550627475) (lf 12550627475)) (node (lf 55531042086981) (lf 1035951066443415592) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025195727) (lf 8486484160886587736122) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162383) (lf 7305658325498614562824) (lf 3162383) (lf 3162383))) (node (node (lf 12013887651) (lf 13690830888) (lf 12013887651) (lf 12013887651)) (node (lf 14698520779) (lf 7896161321232462676012) (lf 14698520779) (lf 14698520779)) (node (lf 1603336999258325028) (lf 8855401042256591503444) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3342661) (lf 8560027921910960783380) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1122439) (lf 3252619) (lf 8191327236412815376420) (lf 1122439)) (node (lf 4228243499) (lf 119860995244116) (lf 4228243499) (lf 4228243499)) (node (lf 14698602707) (lf 981902372551442484) (lf 14698602707) (lf 14698602707)) (node (lf 62129856897071) (lf 1103509461987557396) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 9731940489) (lf 112155286634507) (lf 108864000081990) (lf 9731940489)) (node (lf 69823350956091) (lf 119852807667752) (lf 69823350956091) (lf 69823350956091)) (node (lf 16711885015) (lf 1026940568519524406) (lf 16711885015) (lf 16711885015)) (node (lf 206716307161176) (lf 1103490773108179006) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 120956615032972) (lf 1008908577555300363) (lf 120956615032972) (lf 120956615032972)) (node (lf 125908377247941) (lf 918828887084269612) (lf 125908377247941) (lf 125908377247941)) (node (lf 8265145767599913156766) (lf 9372062984415078187066) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3326231) (lf 8191237149027105013768) (lf 3326231) (lf 3326231))) (node (node (lf 1026915284114751620) (lf 117659287601196) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 130306155323595) (lf 8412697176895033917484) (lf 130306155323595) (lf 130306155323595)) (node (lf 61029808365639) (lf 8412724221582542372950) (lf 61029808365639) (lf 61029808365639)) (node (lf 3211601) (lf 828753600967917590) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 286731) (lf 3440987) (lf 828753601236353050) (lf 286731)) (node (lf 57727649128487) (lf 17046683700) (lf 57727649128487) (lf 57727649128487)) (node (lf 6375989323) (lf 116553870131252) (lf 6375989323) (lf 6375989323)) (node (lf 62129454243941) (lf 9372026973210245202010) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1155085) (lf 11543830572) (lf 7969885243834116915238) (lf 1155085)) (node (lf 91882494649641645491159056) (lf 125359358771296) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 9003002017000365523092) (lf 1080990361923141684) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16175136976) (lf 134702523777060) (lf 16175136976) (lf 16175136976))) (node (node (lf 7748434236364146507923) (lf 1026915282100977708) (lf 8560226107782356140102) (lf 7748434236364146507923)) (node (lf 9371810785588751483038) (lf 1026926274868150312) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 999920078253801626) (lf 8265006138411358617658) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 140204310257855) (lf 1103509466953613406) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 12819095703) (lf 1008922871206674443) (lf 12819095703) (lf 12819095703)) (node (lf 15638077639) (lf 7084387488397454164012) (lf 15638077639) (lf 15638077639)) (node (lf 123709890961617) (lf 8486484164185122619456) (lf 123709890961617) (lf 123709890961617)) (node (lf 3522857) (lf 7010429357724455305228) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1335443) (lf 3375461) (lf 8560226086891635212320) (lf 1335443)) (node (lf 11611234467) (lf 117660227125306) (lf 11611234467) (lf 11611234467)) (node (lf 12396644407632502292496) (lf 1144016568389681204) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 136905372803303) (lf 1103466580228128776) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 647199) (lf 14227767303) (lf 118759604551728) (lf 647199)) (node (lf 11437512780695877238806) (lf 94561624227880) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 135804250415303) (lf 918839882200645686) (lf 135804250415303) (lf 135804250415303)) (node (lf 1859795) (lf 1103500667102363686) (lf 1859795) (lf 1859795))) (node (node (lf 86871553228934) (lf 116557292929076) (lf 86871553228934) (lf 86871553228934)) (node (lf 5570617411) (lf 1144030862041055272) (lf 5570617411) (lf 5570617411)) (node (lf 69825498701911) (lf 8265096210403906191418) (lf 69825498701911) (lf 69825498701911)) (node (lf 3383707) (lf 720650710391455752) (lf 3383707) (lf 3383707))) (node (node (lf 2617548835) (lf 1117015860944044043) (lf 2617548835) (lf 2617548835)) (node (lf 972891882010476680) (lf 8855301941074556616748) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 15369789603) (lf 9150539935839179931724) (lf 15369789603) (lf 15369789603)) (node (lf 3408183) (lf 999876089398820876) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11074084997) (lf 3309935) (lf 972867685371478052) (lf 11074084997)) (node (lf 130303739076749) (lf 136352327729216) (lf 130303739076749) (lf 130303739076749)) (node (lf 16174948497) (lf 1035940071326974004) (lf 16174948497) (lf 16174948497)) (node (lf 1974509) (lf 1103473177566429196) (lf 1974509) (lf 1974509))) (node (node (lf 7600842271574581133446) (lf 15436144742) (lf 972881985465417790) (lf 7600842271574581133446)) (node (lf 104466155454618) (lf 116553870114856) (lf 104466155454618) (lf 104466155454618)) (node (lf 66526426882133) (lf 963886874261880886) (lf 66526426882133) (lf 66526426882133)) (node (lf 7986798647) (lf 134705073340464) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805797013) (lf 126452897726518) (lf 10805797013) (lf 10805797013)) (node (lf 11953940565910645915652) (lf 1080989262411497512) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 140202833862871) (lf 8486511182484352008250) (lf 140202833862871) (lf 140202833862871)) (node (lf 3293455) (lf 101164196954120) (lf 3293455) (lf 3293455))) (node (node (lf 29140078370853) (lf 15033172008) (lf 29140078370853) (lf 29140078370853)) (node (lf 8043708269824413548682) (lf 8486457131592242069548) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 128108474179749) (lf 8412724220483030745172) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260743) (lf 7674593213570546450452) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1122313) (lf 3449251) (lf 891803990382477350) (lf 1122313)) (node (lf 7449600047) (lf 131955623329876) (lf 7449600047) (lf 7449600047)) (node (lf 8043744303020015894674) (lf 1144031961552699444) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13503584177088541540398) (lf 134702523662358) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 14026940553) (lf 125351036780555) (lf 999913478834339920) (lf 14026940553)) (node (lf 69823216705591) (lf 139646432886824) (lf 69823216705591) (lf 69823216705591)) (node (lf 16711950553) (lf 1026943867054456886) (lf 16711950553) (lf 16711950553)) (node (lf 136905775325369) (lf 1103503967650562116) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 2214846487) (lf 1080966172666970119) (lf 2214846487) (lf 2214846487)) (node (lf 1630279) (lf 1008900880973856812) (lf 1630279) (lf 1630279)) (node (lf 9371950412022486253726) (lf 8265060184905422045248) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3277083) (lf 8560181037701221892104) (lf 3277083) (lf 3277083))) (node (node (lf 56628540153895) (lf 126455380754476) (lf 56628540153895) (lf 56628540153895)) (node (lf 121509793849485) (lf 9371927868729675431980) (lf 121509793849485) (lf 121509793849485)) (node (lf 108203214782563847118798886) (lf 8855464093750886432854) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3342673) (lf 101165136478230) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 548899) (lf 3211615) (lf 828753601639006240) (lf 548899)) (node (lf 57727112224777) (lf 14227767350) (lf 57727112224777) (lf 57727112224777)) (node (lf 7449862223) (lf 126450682740788) (lf 7449862223) (lf 7449862223)) (node (lf 62129454243881) (lf 9150612004428334268512) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 9887797121270329483274) (lf 425995) (lf 7969930279830390702118) (lf 9887797121270329483274)) (node (lf 12550824099) (lf 139653010145376) (lf 12550824099) (lf 12550824099)) (node (lf 52232775721031) (lf 1144046255204073524) (lf 52232775721031) (lf 52232775721031)) (node (lf 974899) (lf 1103496268921569316) (lf 974899) (lf 974899))) (node (node (lf 1243022085866012676) (lf 1035922481355735084) (lf 8560289158177139441734) (lf 1243022085866012676)) (node (lf 35738356162593) (lf 954875276826345512) (lf 35738356162593) (lf 35738356162593)) (node (lf 14832853205) (lf 9150449853951027707962) (lf 14832853205) (lf 14832853205)) (node (lf 17114579134) (lf 630578717843881992) (lf 17114579134) (lf 17114579134))) (node (node (lf 1297071879269629968) (lf 981902375571374166) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 15637995657) (lf 8264979109117012951084) (lf 15637995657) (lf 15637995657)) (node (lf 1013431976714698912) (lf 8486511185782886891584) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3309867) (lf 7674512144379207122956) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1089541) (lf 3506533) (lf 1044923081863004192) (lf 1089541)) (node (lf 12550758563) (lf 126456320278586) (lf 12550758563) (lf 12550758563)) (node (lf 14027448525) (lf 981890277923356724) (lf 14027448525) (lf 14027448525)) (node (lf 16175145189) (lf 134699301601288) (lf 16175145189) (lf 16175145189))) (node (node (lf 1187975) (lf 14362001415) (lf 972881979022753840) (lf 1187975)) (node (lf 16644571321) (lf 954857684640038952) (lf 16644571321) (lf 16644571321)) (node (lf 135804653068487) (lf 1026926274868150326) (lf 135804653068487) (lf 135804653068487)) (node (lf 2040053) (lf 134701583302698) (lf 2040053) (lf 2040053))) (node (node (lf 963857191810515078) (lf 131948911951883) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 14161584323) (lf 1080981565829988392) (lf 14161584323) (lf 14161584323)) (node (lf 69825364451415) (lf 9371900854828492554298) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260681) (lf 738665108900970504) (lf 3260681) (lf 3260681))) (node (node (lf 6644097059) (lf 1117018061242564708) (lf 6644097059) (lf 6644097059)) (node (lf 1044953874766004360) (lf 7896125292435443646508) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 1859779) (lf 8486529206778466173004) (lf 1859779) (lf 1859779)) (node (lf 3244351) (lf 891813890684928012) (lf 3244351) (lf 3244351)))) (node (node (node (lf 13221601413) (lf 3441009) (lf 936849888569327652) (lf 13221601413)) (node (lf 1062944631225090188) (lf 119860458373196) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5839167571) (lf 963886874261880884) (lf 5839167571) (lf 5839167571)) (node (lf 16175177957) (lf 1103509461450686476) (lf 16175177957) (lf 16175177957))) (node (node (lf 3288473613) (lf 16107044875) (lf 909834889216999492) (lf 3288473613)) (node (lf 532539) (lf 125351036878888) (lf 532539) (lf 532539)) (node (lf 1549304248486510676) (lf 1117009263874179126) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 16712130775) (lf 134703329247300) (lf 16712130775) (lf 16712130775))) (node (node (lf 14832328845) (lf 864793387331960843) (lf 14832328845) (lf 14832328845)) (node (lf 117111747289283) (lf 1117019159478976552) (lf 117111747289283) (lf 117111747289283)) (node (lf 122610245099727) (lf 8486529196882861523002) (lf 122610245099727) (lf 122610245099727)) (node (lf 3227925) (lf 855785093397463048) (lf 3227925) (lf 3227925))) (node (node (lf 55528894275589) (lf 16643981352) (lf 55528894275589) (lf 55528894275589)) (node (lf 42336231399437) (lf 8043744281021662281772) (lf 42336231399437) (lf 42336231399437)) (node (lf 9003056068993060733092) (lf 9150611997831264501844) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3195211) (lf 8191246162823429537812) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1188972292462395396) (lf 3187075) (lf 855785095410728998) (lf 1188972292462395396)) (node (lf 26941189365801) (lf 123159664394326) (lf 26941189365801) (lf 26941189365801)) (node (lf 48933972254741) (lf 1080983764853276724) (lf 48933972254741) (lf 48933972254741)) (node (lf 13503584176538181550126) (lf 1103509462390210586) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1543675923) (lf 94561490010123) (lf 1044953873154637912) (lf 1543675923)) (node (lf 96111964126363120197550110) (lf 981886979388424232) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1558297154224275530) (lf 1035953265466703926) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 1121531563521802424) (lf 1103500669249847366) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 4228112411) (lf 1116994970222805003) (lf 4228112411) (lf 4228112411)) (node (lf 12027736550504384708614) (lf 1116987273641361452) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 53332689952801) (lf 7896161332227578953792) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244321) (lf 8560226073697495678984) (lf 3244321) (lf 3244321))) (node (node (lf 88859811084653856798556166) (lf 442420) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 130306155323533) (lf 9371954890327439704108) (lf 130306155323533) (lf 130306155323533)) (node (lf 135805324288199) (lf 9150666042126304673878) (lf 135805324288199) (lf 135805324288199)) (node (lf 3473749) (lf 972878684648833046) (lf 3473749) (lf 3473749)))))) (node (node (node (node (node (lf 90117) (lf 3490135) (lf 7969849206241004863510) (lf 90117)) (node (lf 126455045701766) (lf 14362001460) (lf 126455045701766) (lf 126455045701766)) (node (lf 8707854109071898083468) (lf 8855473077860397006892) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1108013067185963206) (lf 8855446081551400173658) (lf 1108013067185963206) (lf 1108013067185963206))) (node (node (lf 221195) (lf 3408255) (lf 972878685722574886) (lf 221195)) (node (lf 62125695672361) (lf 139652339056726) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311307530437) (lf 1080987063388209204) (lf 119311307530437) (lf 119311307530437)) (node (lf 62129454063665) (lf 1103490771094913056) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12013707411) (lf 918828887084204039) (lf 7969885257028256448574) (lf 12013707411)) (node (lf 140200686117039) (lf 1116994970222805032) (lf 140200686117039) (lf 140200686117039)) (node (lf 122610379350171) (lf 1117024657037197366) (lf 122610379350171) (lf 122610379350171)) (node (lf 1941725) (lf 1103509465611436106) (lf 1941725) (lf 1941725))) (node (node (lf 10805829787) (lf 1026926274868150283) (lf 10805829787) (lf 10805829787)) (node (lf 15503909063) (lf 954857684640120876) (lf 15503909063) (lf 15503909063)) (node (lf 12986944728738332016672) (lf 9371900858127027437632) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3211559) (lf 5682263784414951669772) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335429) (lf 3342687) (lf 87968312590368) (lf 1335429)) (node (lf 1400875) (lf 15435874358) (lf 1400875) (lf 1400875)) (node (lf 14966972619) (lf 918836583665713204) (lf 14966972619) (lf 14966972619)) (node (lf 66528037642281) (lf 8855473108646722584676) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13758472325) (lf 12483354682) (lf 8560262118987189125158) (lf 13758472325)) (node (lf 3557072917) (lf 131956831289446) (lf 3557072917) (lf 3557072917)) (node (lf 52232641372183) (lf 981886979388424246) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023669) (lf 1103475378334548006) (lf 2023669) (lf 2023669))) (node (node (lf 1237015) (lf 1144008871808172039) (lf 8560289163674697580624) (lf 1237015)) (node (lf 106115624272032) (lf 1144026463994478632) (lf 106115624272032) (lf 106115624272032)) (node (lf 1843421) (lf 8412634134196832010298) (lf 1843421) (lf 1843421)) (node (lf 3252619) (lf 6124994647185017716744) (lf 3252619) (lf 3252619))) (node (node (lf 12953329823) (lf 1035945571099918422) (lf 12953329823) (lf 12953329823)) (node (lf 14564237449) (lf 7527136367765052981292) (lf 14564237449) (lf 14564237449)) (node (lf 6778806339) (lf 8855473088855513284672) (lf 6778806339) (lf 6778806339)) (node (lf 3244337) (lf 6272586616372495335436) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1409392645) (lf 3457383) (lf 7969741127546529169444) (lf 1409392645)) (node (lf 3020251173) (lf 116561118134336) (lf 3020251173) (lf 3020251173)) (node (lf 16174948557) (lf 1116998268757737524) (lf 16174948557) (lf 16174948557)) (node (lf 15906463915) (lf 1103496267042521096) (lf 15906463915) (lf 15906463915))) (node (node (lf 1433739) (lf 15033171975) (lf 1044949469739221040) (lf 1433739)) (node (lf 4228341787) (lf 1035922479140667432) (lf 4228341787) (lf 4228341787)) (node (lf 8191327264458147414166) (lf 954875276826345526) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147495) (lf 134701583810602) (lf 8121147495) (lf 8121147495))) (node (node (lf 85232590957989897410068490) (lf 102258474139659) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15235375299) (lf 1035947767908483112) (lf 15235375299) (lf 15235375299)) (node (lf 105785658228184424395685918) (lf 9371909862027747311674) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3244301) (lf 8560027915313891016712) (lf 3244301) (lf 3244301))) (node (node (lf 11476983971) (lf 426024) (lf 11476983971) (lf 11476983971)) (node (lf 120410416455883) (lf 8855355984270085161004) (lf 120410416455883) (lf 120410416455883)) (node (lf 1603338648727339076) (lf 9150621000632472748108) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3195205) (lf 7969930265536739541004) (lf 3195205) (lf 3195205)))) (node (node (node (lf 188423) (lf 3391859) (lf 8560172045895129923620) (lf 188423)) (node (lf 4228259887) (lf 136353133035596) (lf 4228259887) (lf 4228259887)) (node (lf 14698586323) (lf 1080980466318344244) (lf 14698586323) (lf 14698586323)) (node (lf 15906480301) (lf 1103486372243030036) (lf 15906480301) (lf 15906480301))) (node (node (lf 3288604689) (lf 3489988619) (lf 972886383511928902) (lf 3288604689)) (node (lf 434221) (lf 102258474139688) (lf 434221) (lf 434221)) (node (lf 136903762043093) (lf 1117010363385823286) (lf 136903762043093) (lf 136903762043093)) (node (lf 2039929) (lf 134705745166440) (lf 2039929) (lf 2039929))) (node (node (lf 87971266199692) (lf 981886979388424199) (lf 87971266199692) (lf 87971266199692)) (node (lf 15369674949) (lf 94561624293420) (lf 15369674949) (lf 15369674949)) (node (lf 140202699579599) (lf 9371981919621785370682) (lf 140202699579599) (lf 140202699579599)) (node (lf 3227927) (lf 999900281473581064) (lf 3227927) (lf 3227927))) (node (node (lf 125355869642914) (lf 105564659515436) (lf 125355869642914) (lf 125355869642914)) (node (lf 1495239061920055308) (lf 9150548925446248644652) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 61029942616135) (lf 8486484176279750525014) (lf 61029942616135) (lf 61029942616135)) (node (lf 3457357) (lf 6125057705276382412822) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 155655) (lf 3342681) (lf 8191327228716233981974) (lf 155655)) (node (lf 22542605918217) (lf 15435874356) (lf 22542605918217) (lf 22542605918217)) (node (lf 6376005711) (lf 9372062976718496792620) (lf 6376005711) (lf 6376005711)) (node (lf 1108013067185733798) (lf 9150612001129799385178) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 1269899) (lf 327687) (lf 7674728331454972461094) (lf 1269899)) (node (lf 91880723694654925561987088) (lf 131956025983066) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 119311307415701) (lf 1080989262411497524) (lf 119311307415701) (lf 119311307415701)) (node (lf 132506990739664) (lf 1103473179177041956) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 14161207443) (lf 981879285827190828) (lf 8191327254005001420868) (lf 14161207443)) (node (lf 864796144299262110) (lf 963875879145439272) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 122610245001371) (lf 7822284280641524072506) (lf 122610245001371) (lf 122610245001371)) (node (lf 1720444884563640414) (lf 1103503968992739416) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10671579287) (lf 963886877550231636) (lf 10671579287) (lf 10671579287)) (node (lf 15637995717) (lf 1035922479140749356) (lf 15637995717) (lf 15637995717)) (node (lf 123710025179345) (lf 9371909865326282195008) (lf 123710025179345) (lf 123710025179345)) (node (lf 3326247) (lf 6272559594774731063308) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597575) (lf 3473761) (lf 1044936279357980704) (lf 1597575)) (node (lf 10994520702000933650442) (lf 105565599039546) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 62128917192781) (lf 1026922976333217844) (lf 62128917192781) (lf 62128917192781)) (node (lf 132506789404901) (lf 9150666050922397696102) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 647185) (lf 12886007872) (lf 104465953177648) (lf 647185)) (node (lf 11437260579116744491030) (lf 139654083887216) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 122610110881991) (lf 1080966172666970166) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023651) (lf 1103489671985922086) (lf 2023651) (lf 2023651))) (node (node (lf 10256777044238822162438) (lf 105557411659787) (lf 1044953868188581976) (lf 10256777044238822162438)) (node (lf 4765294659) (lf 1035944469373550632) (lf 4765294659) (lf 4765294659)) (node (lf 1826911) (lf 9371864826031473524794) (lf 1826911) (lf 1826911)) (node (lf 3482023) (lf 8191029983444245594120) (lf 3482023) (lf 3482023))) (node (node (lf 15101075617) (lf 1026940571136852058) (lf 15101075617) (lf 15101075617)) (node (lf 15638077577) (lf 8265006130714777223212) (lf 15638077577) (lf 15638077577)) (node (lf 15504023779) (lf 9372062987713613070400) (lf 15504023779) (lf 15504023779)) (node (lf 3473717) (lf 8191102043237306908684) (lf 3473717) (lf 3473717)))) (node (node (node (lf 4630814725) (lf 3244399) (lf 101166076002340) (lf 4630814725)) (node (lf 11068262641749675245580) (lf 125357211287616) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 132505178579089) (lf 981896874993221684) (lf 132505178579089) (lf 132505178579089)) (node (lf 15839346858) (lf 134699302109192) (lf 15839346858) (lf 15839346858))) (node (node (lf 1433759) (lf 15301927012) (lf 882809992917844030) (lf 1433759)) (node (lf 105015911211163) (lf 102258474123304) (lf 105015911211163) (lf 105015911211163)) (node (lf 9076798001593970114710) (lf 1026932871938015286) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523800663) (lf 134703462531120) (lf 8523800663) (lf 8523800663))) (node (node (lf 14698111123) (lf 117653515976715) (lf 14698111123) (lf 14698111123)) (node (lf 11953940565911115702338) (lf 1117015860944044072) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 140202833862875) (lf 8855419042361449857082) (lf 140202833862875) (lf 140202833862875)) (node (lf 3211535) (lf 7674593206973476683784) (lf 3211535) (lf 3211535))) (node (node (lf 15235113123) (lf 14227767336) (lf 15235113123) (lf 15235113123)) (node (lf 13893198019) (lf 8043735273822407524396) (lf 13893198019) (lf 13893198019)) (node (lf 1603338648727093284) (lf 9150548947436481200212) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3162439) (lf 828753600833699860) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1237127) (lf 3375481) (lf 8560262117887677497380) (lf 1237127)) (node (lf 7449468971) (lf 123159530176596) (lf 7449468971) (lf 7449468971)) (node (lf 14430134419) (lf 1008923970718318644) (lf 14430134419) (lf 14430134419)) (node (lf 69826572574767) (lf 134700107415572) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10805715085) (lf 116553870016523) (lf 936859785516154954) (lf 10805715085)) (node (lf 69823350956087) (lf 125351036895272) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101272277) (lf 1035947767908483126) (lf 15101272277) (lf 15101272277)) (node (lf 206716307046488) (lf 1103500668712976446) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 120957017686156) (lf 1026922978682372154) (lf 120957017686156) (lf 120957017686156)) (node (lf 125907840311429) (lf 954857684640104492) (lf 125907840311429) (lf 125907840311429)) (node (lf 9371954918371161194654) (lf 7822338327135587500096) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3162395) (lf 7674737322161552801800) (lf 3162395) (lf 3162395))) (node (node (lf 125355869642884) (lf 119858310889516) (lf 125355869642884) (lf 125355869642884)) (node (lf 114912724082829) (lf 8486484153190006341676) (lf 114912724082829) (lf 114912724082829)) (node (lf 65428391780423) (lf 8486511197877514797142) (lf 65428391780423) (lf 65428391780423)) (node (lf 3244369) (lf 7969741119849947774998) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548875) (lf 3473755) (lf 972878684917268506) (lf 548875)) (node (lf 57727112241161) (lf 12482723894) (lf 57727112241161) (lf 57727112241161)) (node (lf 7449731147) (lf 117653515976756) (lf 7449731147) (lf 7449731147)) (node (lf 66527500755045) (lf 9372063002007264231514) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 9887652990688889487364) (lf 11543085067) (lf 8191246172719034187814) (lf 9887652990688889487364)) (node (lf 3691421747) (lf 126458870415456) (lf 3691421747) (lf 3691421747)) (node (lf 9003002018649834291348) (lf 1117019159478976564) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 132506990739664) (lf 1103486373316771876) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 1220629) (lf 1026915279751708683) (lf 936857581526843462) (lf 1220629)) (node (lf 1144019871287591070) (lf 1035933474257109032) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 990912328639266970) (lf 8412580091001303466042) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 17114775774) (lf 134705744560232) (lf 17114775774) (lf 17114775774))) (node (node (lf 14966579351) (lf 1008922874092453972) (lf 14966579351) (lf 14966579351)) (node (lf 14027382921) (lf 7527109346167288709164) (lf 14027382921) (lf 14027382921)) (node (lf 123709622460577) (lf 8855419045659984740416) (lf 123709622460577) (lf 123709622460577)) (node (lf 3162411) (lf 7231790286609372577804) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597587) (lf 3391845) (lf 936836690805915680) (lf 1597587)) (node (lf 12550774955) (lf 119859250413626) (lf 12550774955) (lf 12550774955)) (node (lf 12396716465226540220432) (lf 918839882200645684) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16175145191) (lf 1103469878763061256) (lf 16175145191) (lf 16175145191))) (node (node (lf 647215) (lf 14228185172) (lf 122058139484208) (lf 647215)) (node (lf 11437512784544503480342) (lf 837764092583575592) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 119311441649815) (lf 963875879145439286) (lf 119311441649815) (lf 119311441649815)) (node (lf 1859763) (lf 1103503965637296166) (lf 1859763) (lf 1859763))) (node (node (lf 963857191810515078) (lf 116553870114827) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 6644359235) (lf 981902372551442472) (lf 6644359235) (lf 6644359235)) (node (lf 53332690001951) (lf 8486457139288823463994) (lf 53332690001951) (lf 53332690001951)) (node (lf 3178761) (lf 7969714090555602108424) (lf 3178761) (lf 3178761))) (node (node (lf 2885984291) (lf 1117015862219309152) (lf 2885984291) (lf 2885984291)) (node (lf 1044949476048404616) (lf 9150449846254446313516) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 1892579) (lf 8265105227498765598796) (lf 1892579) (lf 1892579)) (node (lf 3424567) (lf 1044912086343614476) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221568645) (lf 3342703) (lf 1044925280483147812) (lf 13221568645)) (node (lf 95119165653132) (lf 139650862661696) (lf 95119165653132) (lf 95119165653132)) (node (lf 132506252353681) (lf 1080976068271767604) (lf 132506252353681) (lf 132506252353681)) (node (lf 1941733) (lf 134699570036748) (lf 1941733) (lf 1941733))) (node (node (lf 1187857) (lf 15435874315) (lf 999903583229689918) (lf 1187857)) (node (lf 104466155389082) (lf 117653515960360) (lf 104466155389082) (lf 104466155389082)) (node (lf 66526963769431) (lf 1008922871206674486) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986667575) (lf 134705744511024) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805797005) (lf 136348502523958) (lf 10805797005) (lf 10805797005)) (node (lf 13758931139) (lf 1117018059967332392) (lf 13758931139) (lf 13758931139)) (node (lf 123710025162911) (lf 8855446063959214129210) (lf 123710025162911) (lf 123710025162911)) (node (lf 3326223) (lf 891787497708060680) (lf 3326223) (lf 3326223))) (node (node (lf 55528357437477) (lf 15301640232) (lf 55528357437477) (lf 55528357437477)) (node (lf 1679437) (lf 8855392013067104190508) (lf 1679437) (lf 1679437)) (node (lf 130307497435301) (lf 9371954912317672259668) (lf 130307497435301) (lf 130307497435301)) (node (lf 3293511) (lf 101165002260500) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9740061023700435124228) (lf 3473785) (lf 936839987327270950) (lf 9740061023700435124228)) (node (lf 11745452199) (lf 136353669906516) (lf 11745452199) (lf 11745452199)) (node (lf 1744981) (lf 1008926169741606964) (lf 1744981) (lf 1744981)) (node (lf 13503521126143398363182) (lf 1103500666028621846) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 14027071633) (lf 131948911853575) (lf 1044949475108126800) (lf 14027071633)) (node (lf 69823216705567) (lf 864793387331960872) (lf 69823216705567) (lf 69823216705567)) (node (lf 1117015867454570708) (lf 1035951066443415606) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 136904835801273) (lf 1103509465208782916) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 4228128799) (lf 1080966174210916410) (lf 4228128799) (lf 4228128799)) (node (lf 56630687883331) (lf 1026915279751774252) (lf 56630687883331) (lf 56630687883331)) (node (lf 1843297) (lf 8412634137495366893632) (lf 1843297) (lf 1843297)) (node (lf 3326235) (lf 7969903241739952013320) (lf 3326235) (lf 3326235))) (node (node (lf 56628540137507) (lf 131952938975276) (lf 56628540137507) (lf 56628540137507)) (node (lf 130305886871693) (lf 8412724198492798189612) (lf 130305886871693) (lf 130305886871693)) (node (lf 108203214755541699262988326) (lf 9150611998930776129622) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3375445) (lf 855785094336987158) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244383) (lf 7674593220167616217120) (lf 77978150488493595035746308)) (node (lf 57727649128457) (lf 14362001462) (lf 57727649128457) (lf 57727649128457)) (node (lf 14027448523) (lf 131948911968308) (lf 14027448523) (lf 14027448523)) (node (lf 66527500754985) (lf 9371972933313251541088) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 112709673787525) (lf 1138740) (lf 8191291208715307974694) (lf 112709673787525)) (node (lf 12550824083) (lf 126459138850916) (lf 12550824083) (lf 12550824083)) (node (lf 52232775720983) (lf 864793387331960886) (lf 52232775720983) (lf 52232775720983)) (node (lf 811091) (lf 1103500666968145956) (lf 811091) (lf 811091))) (node (node (lf 1243039678052057092) (lf 1080958476085461003) (lf 999907976310145094) (lf 1243039678052057092)) (node (lf 4362477601) (lf 963882476215304232) (lf 4362477601) (lf 4362477601)) (node (lf 14832853197) (lf 9371810782835944980538) (lf 14832853197) (lf 14832853197)) (node (lf 140204243140798) (lf 8190984947447971807240) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 1297089471455674384) (lf 1008923973335646294) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 14564335813) (lf 8412553061706957799468) (lf 14564335813) (lf 14564335813)) (node (lf 1013431976446263456) (lf 8855446067257749012544) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3391789) (lf 7969660049559096819724) (lf 3391789) (lf 3391789)))) (node (node (node (lf 872488965) (lf 3539301) (lf 747687701318516772) (lf 872488965)) (node (lf 6862972516324592599178) (lf 131953878499386) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 123709085573325) (lf 1008911876090232884) (lf 123709085573325) (lf 123709085573325)) (node (lf 16712016101) (lf 134702523547656) (lf 16712016101) (lf 16712016101))) (node (node (lf 1302673) (lf 14362402902) (lf 999906875724562480) (lf 1302673)) (node (lf 2031801) (lf 963864884028997672) (lf 2031801) (lf 2031801)) (node (lf 122609976533143) (lf 1035933474257109046) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007269) (lf 1103489672254357546) (lf 2007269) (lf 2007269))) (node (node (lf 1269787) (lf 136348502523956) (lf 1269787) (lf 1269787)) (node (lf 15235326147) (lf 1117010363385823272) (lf 15235326147) (lf 15235326147)) (node (lf 69825364451359) (lf 8265105217603160948794) (lf 69825364451359) (lf 69825364451359)) (node (lf 3293449) (lf 828752500516749320) (lf 3293449) (lf 3293449))) (node (node (lf 11208532131) (lf 1144039658134208523) (lf 11208532131) (lf 11208532131)) (node (lf 1663051) (lf 8043699245025388494892) (lf 1663051) (lf 1663051)) (node (lf 1859747) (lf 8855464088253328293964) (lf 1859747) (lf 1859747)) (node (lf 3309887) (lf 909828289194442764) (lf 3309887) (lf 3309887)))) (node (node (node (lf 11074183301) (lf 3457393) (lf 972878685588357156) (lf 11074183301)) (node (lf 129753983254668) (lf 123158993305676) (lf 129753983254668) (lf 129753983254668)) (node (lf 6107603027) (lf 981901273039798324) (lf 6107603027) (lf 6107603027)) (node (lf 16175177933) (lf 134699570544652) (lf 16175177933) (lf 16175177933))) (node (node (lf 5435957261) (lf 16107266160) (lf 936856486981271620) (lf 5435957261)) (node (lf 483381) (lf 126450682724392) (lf 483381) (lf 483381)) (node (lf 1549304248956297302) (lf 1144030862041055286) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 17114783975) (lf 134703463465030) (lf 17114783975) (lf 17114783975))) (node (node (lf 10805747853) (lf 918836587625283642) (lf 10805747853) (lf 10805747853)) (node (lf 125908377182403) (lf 1144040757645852712) (lf 125908377182403) (lf 125908377182403)) (node (lf 140202699612375) (lf 8855464078357723643962) (lf 140202699612375) (lf 140202699612375)) (node (lf 3277077) (lf 891813890416492552) (lf 3277077) (lf 3277077))) (node (node (lf 88255274378863047984037892) (lf 17046683688) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535388872717) (lf 8265105209906579554348) (lf 44535388872717) (lf 44535388872717)) (node (lf 9003074083391570215076) (lf 8855473099850629562452) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244363) (lf 7674755343157132083220) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1188972292932182022) (lf 3219847) (lf 882806693175001126) (lf 1188972292932182022)) (node (lf 35737416622125) (lf 125358687682646) (lf 35737416622125) (lf 35737416622125)) (node (lf 1531272257522516036) (lf 1117012562409111604) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1974385) (lf 1103472079396962336) (lf 1974385) (lf 1974385))) (node (node (lf 1812111379) (lf 94567328546860) (lf 118759604731992) (lf 1812111379)) (node (lf 96114251522628260181950494) (lf 1008908577555300392) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1558297154224275482) (lf 1080989262411497526) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 9187586568371679461560) (lf 1103503967784779846) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 6375596059) (lf 954868679756480523) (lf 6375596059) (lf 6375596059)) (node (lf 12027736550504854511622) (lf 1144008871808237612) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 53332287299617) (lf 8043735284817523802176) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277089) (lf 8191327221019652587528) (lf 3277089) (lf 3277089))) (node (node (lf 88859811120685952419553286) (lf 12482723892) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 130305886822541) (lf 8486529189186280128556) (lf 130305886822541) (lf 130305886822541)) (node (lf 135805324288167) (lf 9372026971011221946454) (lf 135805324288167) (lf 135805324288167)) (node (lf 3490133) (lf 999900282413105174) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 155653) (lf 3178841) (lf 8191210135125922136086) (lf 155653)) (node (lf 126455515504774) (lf 14630469684) (lf 126455515504774) (lf 126455515504774)) (node (lf 1695823) (lf 9371981911925203976236) (lf 1695823) (lf 1695823)) (node (lf 1108013067185963174) (lf 9150593986731289870426) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 352267) (lf 3441023) (lf 999900283486847014) (lf 352267)) (node (lf 62126769446957) (lf 123159932829786) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311307530389) (lf 1117015860944044084) (lf 119311307530389) (lf 119311307530389)) (node (lf 1657386792662138960) (lf 1103500666699710496) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 14161191059) (lf 918828887084204043) (lf 8191246185913173721150) (lf 14161191059)) (node (lf 140200686117023) (lf 1144016568389681192) (lf 140200686117023) (lf 140200686117023)) (node (lf 121510733373595) (lf 1144046255204073526) (lf 121510733373595) (lf 121510733373595)) (node (lf 16376496348) (lf 1103500669920936016) (lf 16376496348) (lf 16376496348))) (node (node (lf 10805829783) (lf 1080969471201902603) (lf 10805829783) (lf 10805829783)) (node (lf 8486466157489704943750) (lf 981879282806997036) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1585320401054597152) (lf 8265105220901695832128) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3227943) (lf 5903624713299868942348) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597573) (lf 3375457) (lf 855785095008075808) (lf 1597573)) (node (lf 90067113590792198824411146) (lf 16107044918) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966972615) (lf 954865381221548084) (lf 14966972615) (lf 14966972615)) (node (lf 13282160193960349040680) (lf 9150621013826612281444) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 13758734477) (lf 12482723851) (lf 8560289140584953397286) (lf 13758734477)) (node (lf 1387137825643986964) (lf 136354877866086) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 103367511432038939215151174) (lf 1008908577555300406) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007267) (lf 134701314867238) (lf 2007267) (lf 2007267))) (node (node (lf 47832447049751) (lf 3624304651) (lf 999913473868283984) (lf 47832447049751)) (node (lf 12953567392) (lf 963886874261880872) (lf 12953567392) (lf 12953567392)) (node (lf 14832804045) (lf 8486421110491804434490) (lf 14832804045) (lf 14832804045)) (node (lf 3260675) (lf 675614714117668872) (lf 3260675) (lf 3260675))) (node (node (lf 15100813471) (lf 1117010364661170262) (lf 15100813471) (lf 15100813471)) (node (lf 15637979273) (lf 7822284272944942678060) (lf 15637979273) (lf 15637979273)) (node (lf 6778806307) (lf 9371981922920320254016) (lf 6778806307) (lf 6778806307)) (node (lf 3309873) (lf 7453178237092054122508) (lf 3309873) (lf 3309873)))) (node (node (node (lf 2483134469) (lf 3309929) (lf 8560036937906308562980) (lf 2483134469)) (node (lf 3288703013) (lf 117660629778496) (lf 3288703013) (lf 3288703013)) (node (lf 14027432081) (lf 1144019866924613684) (lf 14027432081) (lf 14027432081)) (node (lf 15235375275) (lf 1103500665089097736) (lf 15235375275) (lf 15235375275))) (node (node (lf 1695883) (lf 15033491552) (lf 999917870841004080) (lf 1695883)) (node (lf 34638576050203) (lf 1080958476085461032) (lf 34638576050203) (lf 34638576050203)) (node (lf 9076798002144061571222) (lf 963882476215304246) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147479) (lf 16443179056) (lf 8121147479) (lf 8121147479))) (node (node (lf 12550660251) (lf 105557411676167) (lf 12550660251) (lf 12550660251)) (node (lf 1613893) (lf 1117012562409111592) (lf 1613893) (lf 1613893)) (node (lf 105785658223678075989245982) (lf 8265123232001670463546) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3260685) (lf 747672308155727880) (lf 3260685) (lf 3260685))) (node (node (lf 12013854883) (lf 12482723880) (lf 12013854883) (lf 12013854883)) (node (lf 13893214411) (lf 9150503889449974857772) (lf 13893214411) (lf 13893214411)) (node (lf 1603338648727339044) (lf 9150666036628746534988) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3227973) (lf 8191327223218675843084) (lf 3227973) (lf 3227973)))) (node (node (node (lf 319495) (lf 3424627) (lf 8191246171619522560036) (lf 319495)) (node (lf 7449485359) (lf 139651667968076) (lf 7449485359) (lf 7449485359)) (node (lf 14295916739) (lf 1117009263874179124) (lf 14295916739) (lf 14295916739)) (node (lf 69826572574823) (lf 1103490770289606676) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 5436088337) (lf 3624206347) (lf 999907981276201030) (lf 5436088337)) (node (lf 1564735) (lf 105557411676200) (lf 1564735) (lf 1564735)) (node (lf 15101272279) (lf 1144031961552699446) (lf 15101272279) (lf 15101272279)) (node (lf 1693419988264484952) (lf 16443179118) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 120957017735316) (lf 981886982408585274) (lf 120957017735316) (lf 120957017735316)) (node (lf 14295801989) (lf 837764092583641132) (lf 14295801989) (lf 14295801989)) (node (lf 140202699579551) (lf 9150666026733141884986) (lf 140202699579551) (lf 140202699579551)) (node (lf 3277079) (lf 1044936277747367944) (lf 3277079) (lf 3277079))) (node (node (lf 1026915284114751620) (lf 112161729380396) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912724082885) (lf 9371909854331165917228) (lf 114912724082885) (lf 114912724082885)) (node (lf 61029942616103) (lf 8855419057754612645974) (lf 61029942616103) (lf 61029942616103)) (node (lf 3490125) (lf 738672805482364950) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 548871) (lf 3359067) (lf 8560262110191096102934) (lf 548871)) (node (lf 57727112241189) (lf 16107044916) (lf 57727112241189) (lf 57727112241189)) (node (lf 7449747535) (lf 102258474139700) (lf 7449747535) (lf 7449747535)) (node (lf 1108012517094375590) (lf 9371972930014716657754) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1400971) (lf 1105960) (lf 8191237165519779430438) (lf 1400971)) (node (lf 91882494582086001678942224) (lf 136354072559706) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9003002018649834406084) (lf 1117018059967332404) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16175169768) (lf 1103475378200330276) (lf 16175169768) (lf 16175169768))) (node (node (lf 12013756563) (lf 981879282806915083) (lf 8560262135479863541828) (lf 12013756563)) (node (lf 1144019871287689390) (lf 981890277923356712) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 999920078253867210) (lf 7896071256936496496698) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 1720444884563640382) (lf 1103509466550960216) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 12819095707) (lf 963886877818667092) (lf 12819095707) (lf 12819095707)) (node (lf 13356277897) (lf 1080958476085542956) (lf 13356277897) (lf 13356277897)) (node (lf 123710025179297) (lf 8265123235300205346880) (lf 123710025179297) (lf 123710025179297)) (node (lf 3408169) (lf 666609713886167052) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1204363) (lf 3490145) (lf 7969903254934091546656) (lf 1204363)) (node (lf 102816082665643) (lf 112162668904506) (lf 102816082665643) (lf 102816082665643)) (node (lf 62127843418129) (lf 1080966172666970164) (lf 62127843418129) (lf 62127843418129)) (node (lf 136904835916005) (lf 1103458883646619656) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 385035) (lf 13691314252) (lf 108863999754288) (lf 385035)) (node (lf 11437512784544503578662) (lf 139654620758136) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 135804653084887) (lf 1116994970222805046) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023635) (lf 1103490771497566246) (lf 2023635) (lf 2023635))) (node (node (lf 10256777044239291965446) (lf 112155286732811) (lf 1044957166723465310) (lf 10256777044239291965446)) (node (lf 5033730115) (lf 1080980466318344232) (lf 5033730115) (lf 5033730115)) (node (lf 53332690034775) (lf 7896161328929044070458) (lf 53332690034775) (lf 53332690034775)) (node (lf 3514795) (lf 8559964864919107715080) (lf 3514795) (lf 3514795))) (node (node (lf 1008911880453079184) (lf 1144034161180262490) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15638143113) (lf 8412580083304722071596) (lf 15638143113) (lf 15638143113)) (node (lf 1876195) (lf 7896161338824648720460) (lf 1876195) (lf 1876195)) (node (lf 3506485) (lf 8560036924712169029644) (lf 3506485) (lf 3506485)))) (node (node (node (lf 9463472261) (lf 3260783) (lf 855774093315014692) (lf 9463472261)) (node (lf 95119232770189) (lf 126456722931776) (lf 95119232770189) (lf 95119232770189)) (node (lf 16175079633) (lf 1008918473160097844) (lf 16175079633) (lf 16175079633)) (node (lf 129757540335786) (lf 1103463281961631756) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 1695903) (lf 15301640203) (lf 891817192172601406) (lf 1695903)) (node (lf 102816351084699) (lf 105557411659816) (lf 102816351084699) (lf 102816351084699)) (node (lf 1777753) (lf 1117004865827602486) (lf 1777753) (lf 1777753)) (node (lf 8523800631) (lf 134704133701680) (lf 8523800631) (lf 8523800631))) (node (node (lf 14698373275) (lf 119855827861558) (lf 14698373275) (lf 14698373275)) (node (lf 11953868503918561476612) (lf 1144037459110920232) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 123710025195679) (lf 9150566947541339553850) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244303) (lf 7969741112153366380552) (lf 3244303) (lf 3244303))) (node (node (lf 8338730055520019054755) (lf 14362001448) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14698537163) (lf 8265096202707324796972) (lf 14698537163) (lf 14698537163)) (node (lf 128108474425509) (lf 9371909876321398472788) (lf 128108474425509) (lf 128108474425509)) (node (lf 3211591) (lf 7231871355800711905300) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1368199) (lf 3408249) (lf 828755801064947750) (lf 1368199)) (node (lf 4228243495) (lf 125358553464916) (lf 4228243495) (lf 4228243495)) (node (lf 14698569923) (lf 1026938369496236084) (lf 14698569923) (lf 14698569923)) (node (lf 69826438291535) (lf 1103472078725873686) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 14026940557) (lf 117656804573224) (lf 972888582535184458) (lf 14026940557)) (node (lf 69823350956063) (lf 131948911968296) (lf 69823350956063) (lf 69823350956063)) (node (lf 136904298930389) (lf 1080983764853276726) (lf 136904298930389) (lf 136904298930389)) (node (lf 136905775456473) (lf 1103509464806129726) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1302559) (lf 1026922976333217803) (lf 1302559) (lf 1302559)) (node (lf 125908377182341) (lf 963864884029063212) (lf 125908377182341) (lf 125908377182341)) (node (lf 9371954918371161129118) (lf 7896125303430559924288) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3195163) (lf 7969885227341442498568) (lf 3195163) (lf 3195163))) (node (node (lf 1368103) (lf 123156845821996) (lf 1368103) (lf 1368103)) (node (lf 121509793849541) (lf 8855419034664868462636) (lf 121509793849541) (lf 121509793849541)) (node (lf 61029808136231) (lf 8855446079352376918102) (lf 61029808136231) (lf 61029808136231)) (node (lf 3260753) (lf 8191102048734865047574) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 286739) (lf 3490139) (lf 8191210137324945391642) (lf 286739)) (node (lf 26940786647049) (lf 12885426230) (lf 26940786647049) (lf 26940786647049)) (node (lf 6375989319) (lf 123151745204276) (lf 6375989319) (lf 6375989319)) (node (lf 57731273498665) (lf 8486529217773582450784) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 9887797105876965343236) (lf 425991) (lf 8560181054193896308774) (lf 9887797105876965343236)) (node (lf 3959857203) (lf 131956428636256) (lf 3959857203) (lf 3959857203)) (node (lf 1761367) (lf 1144040757645852724) (lf 1761367) (lf 1761367)) (node (lf 974947) (lf 1103489671851704356) (lf 974947) (lf 974947))) (node (node (lf 46732801122323) (lf 1026915282369413164) (lf 8191327255104513048646) (lf 46732801122323)) (node (lf 1144019321196232862) (lf 1080969471201902632) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 999919527894007962) (lf 8486367067296275890234) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 17114775742) (lf 5460866824533992112136) (lf 17114775742) (lf 17114775742))) (node (node (lf 14966841503) (lf 1026937269984591883) (lf 14966841503) (lf 14966841503)) (node (lf 15638143175) (lf 7822257251347178405932) (lf 15638143175) (lf 15638143175)) (node (lf 1013431976714764496) (lf 9150566950839874437184) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3195179) (lf 7305577262904345001996) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597603) (lf 3424613) (lf 8560262115688654241824) (lf 1597603)) (node (lf 11745452195) (lf 123157785346106) (lf 11745452195) (lf 11745452195)) (node (lf 12396716473473078771728) (lf 954868679756480564) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16712016103) (lf 1103472077786349576) (lf 16712016103) (lf 16712016103))) (node (node (lf 81605370723245044590002182) (lf 14227767307) (lf 127555697705008) (lf 81605370723245044590002182)) (node (lf 1573049) (lf 864785690750451752) (lf 1573049) (lf 1573049)) (node (lf 122609976631495) (lf 981890277923356726) (lf 122609976631495) (lf 122609976631495)) (node (lf 1728691) (lf 1103509463195516966) (lf 1728691) (lf 1728691))) (node (node (lf 117657878806662) (lf 119852807651339) (lf 117657878806662) (lf 117657878806662)) (node (lf 13356277955) (lf 1008923970718318632) (lf 13356277955) (lf 13356277955)) (node (lf 69825498701903) (lf 8855392020763685584954) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211529) (lf 8560009900915381501960) (lf 3211529) (lf 3211529))) (node (node (lf 2886000675) (lf 1144037459715145824) (lf 2886000675) (lf 2886000675)) (node (lf 1044953874094915720) (lf 9371810775139363586092) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 15504007363) (lf 9150548943038434689100) (lf 15504007363) (lf 15504007363)) (node (lf 3522871) (lf 855785093665898508) (lf 3522871) (lf 3522871)))) (node (node (node (lf 10000375941) (lf 3375473) (lf 855785095276511268) (lf 10000375941)) (node (lf 129753983303844) (lf 116561923440716) (lf 129753983303844) (lf 129753983303844)) (node (lf 8855446076609906966672) (lf 1117004865827602484) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1941709) (lf 1103496267310956556) (lf 1941709) (lf 1941709))) (node (node (lf 1140957193) (lf 16107044871) (lf 1044939579503476798) (lf 1140957193)) (node (lf 102816283967642) (lf 119852807651368) (lf 102816283967642) (lf 102816283967642)) (node (lf 66526963769429) (lf 1026937269984591926) (lf 66526963769429) (lf 66526963769429)) (node (lf 17114800375) (lf 16442572848) (lf 17114800375) (lf 17114800375))) (node (node (lf 14832378011) (lf 139647037456438) (lf 14832378011) (lf 14832378011)) (node (lf 14295802051) (lf 1144039658134208552) (lf 14295802051) (lf 14295802051)) (node (lf 140202833862863) (lf 9150593969139103825978) (lf 140202833862863) (lf 140202833862863)) (node (lf 3178773) (lf 972852292208689160) (lf 3178773) (lf 3178773))) (node (node (lf 55528894308389) (lf 15435874344) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535388921925) (lf 9150539918246993887276) (lf 44535388921925) (lf 44535388921925)) (node (lf 9003074085041039229124) (lf 8486529211176512684116) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3342663) (lf 855785094202769428) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1188959098322862084) (lf 3506553) (lf 972868784883105830) (lf 1188959098322862084)) (node (lf 12819226795) (lf 139652204838996) (lf 12819226795) (lf 12819226795)) (node (lf 48933972369429) (lf 1026940568519524404) (lf 48933972369429) (lf 48933972369429)) (node (lf 13503584177088541343790) (lf 1103509462121775126) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 936836693155217544) (lf 131948911853579) (lf 114361558220880) (lf 936836693155217544)) (node (lf 69823216672815) (lf 918836583665713192) (lf 69823216672815) (lf 69823216672815)) (node (lf 1794139) (lf 1080987063388209206) (lf 1794139) (lf 1794139)) (node (lf 1121531563521933528) (lf 134703328641092) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 6375612447) (lf 1080966172666970123) (lf 6375612447) (lf 6375612447)) (node (lf 12027664488512300269574) (lf 1035922479140732972) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 53332690018385) (lf 8486421113790339317824) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178785) (lf 7969930263337716285448) (lf 3178785) (lf 3178785))) (node (node (lf 56628540203047) (lf 136350985551916) (lf 56628540203047) (lf 56628540203047)) (node (lf 130306155323589) (lf 8486511174787770613804) (lf 130306155323589) (lf 130306155323589)) (node (lf 128108608643271) (lf 9371972927815693402198) (lf 128108608643271) (lf 128108608643271)) (node (lf 3391829) (lf 891813891356016662) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1106053) (lf 3277151) (lf 8560036935707285307424) (lf 1106053)) (node (lf 10920940892388331929636) (lf 14630469686) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 14027448519) (lf 136347495350324) (lf 14027448519) (lf 14027448519)) (node (lf 66528037642341) (lf 9371981940512506298464) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11611021453) (lf 1105974) (lf 8560226090190170095654) (lf 11611021453)) (node (lf 102266595197074) (lf 131956697071716) (lf 102266595197074) (lf 102266595197074)) (node (lf 65426915254343) (lf 918836583665713206) (lf 65426915254343) (lf 65426915254343)) (node (lf 811059) (lf 1103503965503078436) (lf 811059) (lf 811059))) (node (node (lf 14295408787) (lf 1080958477897957420) (lf 8191327257303536304202) (lf 14295408787)) (node (lf 106115691389089) (lf 981896874993221672) (lf 106115691389089) (lf 106115691389089)) (node (lf 1810651) (lf 7822338323837052616762) (lf 1810651) (lf 1810651)) (node (lf 3162371) (lf 8559919828922833928200) (lf 3162371) (lf 3162371))) (node (node (lf 10625756967207516225552) (lf 1008923973604081750) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15638077637) (lf 8855274919476792344620) (lf 15638077637) (lf 15638077637)) (node (lf 1013430876934635680) (lf 9371954901322555981888) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3440941) (lf 8191020978444014092300) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1409359877) (lf 3359079) (lf 828753601907441700) (lf 1409359877)) (node (lf 1417261) (lf 136351925076026) (lf 1417261) (lf 1417261)) (node (lf 15101206735) (lf 1026926274868150324) (lf 15101206735) (lf 15101206735)) (node (lf 16712081641) (lf 1103486371437723656) (lf 16712081641) (lf 16712081641))) (node (node (lf 1433745) (lf 14362001419) (lf 999910174259494960) (lf 1433745)) (node (lf 16644571321) (lf 981879282806915112) (lf 16644571321) (lf 16644571321)) (node (lf 135804653068439) (lf 1080969471201902646) (lf 135804653068439) (lf 135804653068439)) (node (lf 2007253) (lf 1103490771766001706) (lf 2007253) (lf 2007253))) (node (node (lf 10404224882845061103626) (lf 136347495333899) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 13624729795) (lf 1144031961552699432) (lf 13624729795) (lf 13624729795)) (node (lf 69825364418591) (lf 8412679170193105797178) (lf 69825364418591) (lf 69825364418591)) (node (lf 3326217) (lf 7305649318299359805448) (lf 3326217) (lf 3326217))) (node (node (lf 11476967587) (lf 1117019160754192486) (lf 11476967587) (lf 11476967587)) (node (lf 99739700883462732043010058) (lf 8265060173910305767468) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1876069) (lf 9150611993433217990732) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 936849886958714892) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221666949) (lf 3482023) (lf 999900283352629284) (lf 13221666949)) (node (lf 1433647) (lf 125358016593996) (lf 1433647) (lf 1433647)) (node (lf 6107619411) (lf 1008922871206674484) (lf 6107619411) (lf 6107619411)) (node (lf 16175177901) (lf 1103472078591655956) (lf 16175177901) (lf 16175177901))) (node (node (lf 2214731785) (lf 16644104312) (lf 972885284000301124) (lf 2214731785)) (node (lf 483373) (lf 131948911951912) (lf 483373) (lf 483373)) (node (lf 1549304248956297300) (lf 1008923970718318646) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 17114783959) (lf 134704134553680) (lf 17114783959) (lf 17114783959))) (node (node (lf 14832378005) (lf 918836583665713163) (lf 14832378005) (lf 14832378005)) (node (lf 14295867589) (lf 1117024657037197352) (lf 14295867589) (lf 14295867589)) (node (lf 122610245099679) (lf 9150611983537613340730) (lf 122610245099679) (lf 122610245099679)) (node (lf 3326229) (lf 909828288926007304) (lf 3326229) (lf 3326229))) (node (node (lf 125905692565667) (lf 11543150636) (lf 125905692565667) (lf 125905692565667)) (node (lf 1495239061920104516) (lf 8412679162496524402732) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 9003074085041038983332) (lf 9150621005030519259220) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3293515) (lf 8191327227616722354196) (lf 3293515) (lf 3293515)))) (node (node (node (lf 79174032212100) (lf 3416479) (lf 891813892429758502) (lf 79174032212100)) (node (lf 62125695688745) (lf 126458199326806) (lf 62125695688745) (lf 62125695688745)) (node (lf 1531272257522515988) (lf 1144034160575987764) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 62129856913489) (lf 134700912214048) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1812127763) (lf 837764092583575563) (lf 1044957171689521246) (lf 1812127763)) (node (lf 106115691405487) (lf 1026922976333217832) (lf 106115691405487) (lf 106115691405487)) (node (lf 1558297154224209946) (lf 1117018059967332406) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 1121530463204868280) (lf 1103509465343000646) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 4228112407) (lf 963875879145439239) (lf 4228112407) (lf 4228112407)) (node (lf 98531217821735768159698950) (lf 837764092583657516) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1585320401457315920) (lf 8265096213702441074752) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3326241) (lf 8560262102494514708488) (lf 3326241) (lf 3326241))) (node (node (lf 88859811120685952352403462) (lf 12885426228) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8707854109071898132676) (lf 8855464070661142249516) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 128108608413863) (lf 9372062999808240975958) (lf 128108608413863) (lf 128108608413863)) (node (lf 3359063) (lf 1044936278686892054) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 286725) (lf 3227993) (lf 7969930271034297679894) (lf 286725)) (node (lf 1035923583015338118) (lf 15033172020) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436465227) (lf 9150666019036560490540) (lf 5436465227) (lf 5436465227)) (node (lf 1044962122311188646) (lf 8486529214475047567450) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 614411) (lf 3473791) (lf 1044936279760633894) (lf 614411)) (node (lf 62126769446953) (lf 125358956118106) (lf 62126769446953) (lf 62126769446953)) (node (lf 117112149942421) (lf 1144037459110920244) (lf 117112149942421) (lf 117112149942421)) (node (lf 1657386792662138928) (lf 1103503965234642976) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 10403111059) (lf 954857684640038919) (lf 8191327250706466537534) (lf 10403111059)) (node (lf 140200551866543) (lf 918839882200645672) (lf 140200551866543) (lf 140200551866543)) (node (lf 122610245066955) (lf 1144050653250650166) (lf 122610245066955) (lf 122610245066955)) (node (lf 2089087) (lf 1103509466014089296) (lf 2089087) (lf 2089087))) (node (node (lf 12819112095) (lf 1116998268757737483) (lf 12819112095) (lf 12819112095)) (node (lf 14027382981) (lf 1008900880973873196) (lf 14027382981) (lf 14027382981)) (node (lf 123710025212121) (lf 8412679173491640680512) (lf 123710025212121) (lf 123710025212121)) (node (lf 3260711) (lf 6051198665889813790732) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1204359) (lf 3408225) (lf 972878685319921696) (lf 1204359)) (node (lf 10994466657705893576714) (lf 16643981366) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1712209) (lf 981886979388424244) (lf 1712209) (lf 1712209)) (node (lf 13282196222757368004648) (lf 9150666049822886068324) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 7527046280383705464964) (lf 12483387450) (lf 999890384124100646) (lf 7527046280383705464964)) (node (lf 30239992635415) (lf 139653412798566) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038939215151126) (lf 1026922976333217846) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007251) (lf 134702523793446) (lf 2007251) (lf 2007251))) (node (node (lf 10256632915856606773254) (lf 102258474123275) (lf 1044949470142070864) (lf 10256632915856606773254)) (node (lf 12953518240) (lf 1008922871206674472) (lf 12953518240) (lf 12953518240)) (node (lf 1810645) (lf 8855355991966666555450) (lf 1810645) (lf 1810645)) (node (lf 3318163) (lf 828744803935240200) (lf 3318163) (lf 3318163))) (node (node (lf 12953329809) (lf 1144031962157006934) (lf 12953329809) (lf 12953329809)) (node (lf 15638143185) (lf 7896071249239915102252) (lf 15638143185) (lf 15638143185)) (node (lf 6913024067) (lf 9150666030031676768320) (lf 6913024067) (lf 6913024067)) (node (lf 3375413) (lf 747674507178983436) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4630618117) (lf 3342697) (lf 765702099828031524) (lf 4630618117)) (node (lf 26941055082509) (lf 119859653066816) (lf 26941055082509) (lf 26941055082509)) (node (lf 132506252353741) (lf 954875276826345524) (lf 132506252353741) (lf 132506252353741)) (node (lf 15839543498) (lf 1103503963624030216) (lf 15839543498) (lf 15839543498))) (node (node (lf 1302663) (lf 15033171979) (lf 1044953867785797680) (lf 1302663)) (node (lf 11584834533905444192282) (lf 1144008871808172072) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 9076770979996205891734) (lf 981896874993221686) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121147447) (lf 134702925594672) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698143899) (lf 105557411676171) (lf 14698143899) (lf 14698143899)) (node (lf 46734412128323) (lf 1026943867054456872) (lf 46734412128323) (lf 46734412128323)) (node (lf 123710025195735) (lf 8412697184591615311930) (lf 123710025195735) (lf 123710025195735)) (node (lf 3326221) (lf 828753600028393480) (lf 3326221) (lf 3326221))) (node (node (lf 15235080355) (lf 12885426216) (lf 15235080355) (lf 15235080355)) (node (lf 13758980291) (lf 9371864818334892130348) (lf 13758980291) (lf 13758980291)) (node (lf 13134550210374361710628) (lf 8412679184486756958292) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3260741) (lf 8191029990041315360788) (lf 3260741) (lf 3260741)))) (node (node (node (lf 581639) (lf 3506547) (lf 8560226089090658467876) (lf 581639)) (node (lf 3154468903) (lf 117661971955796) (lf 3154468903) (lf 3154468903)) (node (lf 14295916691) (lf 1144030862041055284) (lf 14295916691) (lf 14295916691)) (node (lf 62129856897103) (lf 1103496267847827476) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 5436219409) (lf 102258474024971) (lf 1044943977549987910) (lf 5436219409)) (node (lf 35738356244535) (lf 117653515976744) (lf 35738356244535) (lf 35738356244535)) (node (lf 136904298930391) (lf 1008926169741606966) (lf 136904298930391) (lf 136904298930391)) (node (lf 206716307161192) (lf 1103489673596534846) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 120957017735308) (lf 981886979388424203) (lf 120957017735308) (lf 120957017735308)) (node (lf 15369543813) (lf 864785690750517292) (lf 15369543813) (lf 15369543813)) (node (lf 9371954918371161194702) (lf 9372026955618059157562) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3293463) (lf 101164197462024) (lf 3293463) (lf 3293463))) (node (node (lf 125355399856260) (lf 116559775957036) (lf 125355399856260) (lf 125355399856260)) (node (lf 121510062301387) (lf 8265123224305089069100) (lf 121510062301387) (lf 121510062301387)) (node (lf 57731273252903) (lf 9150566962934502342742) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178833) (lf 747680004737122326) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 155659) (lf 3391835) (lf 1044917584304865302) (lf 155659)) (node (lf 26940786663433) (lf 16643981364) (lf 26940786663433) (lf 26940786663433)) (node (lf 5302214727) (lf 105557411676212) (lf 5302214727) (lf 5302214727)) (node (lf 1908841) (lf 9371981937213971415130) (lf 1908841) (lf 1908841))) (node (node (lf 1663115) (lf 327691) (lf 7674737338654227218470) (lf 1663115)) (node (lf 91882494649641645491191824) (lf 139652607492186) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 9003002018649834406036) (lf 1144039658134208564) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16175169744) (lf 134701180649508) (lf 16175169744) (lf 16175169744))) (node (node (lf 14161240211) (lf 1008900880973791243) (lf 7969930297422576746566) (lf 14161240211)) (node (lf 1144019871287689374) (lf 1008911876090232872) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 999920078253867162) (lf 8043645209526441345082) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 1720444884563509310) (lf 134704670818392) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14966579355) (lf 1008922873824018516) (lf 14966579355) (lf 14966579355)) (node (lf 14564335815) (lf 1144008871808253996) (lf 14564335815) (lf 14564335815)) (node (lf 123710025113761) (lf 8412697187890150195264) (lf 123710025113761) (lf 123710025113761)) (node (lf 3457321) (lf 828743704692031500) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1335435) (lf 3514795) (lf 8191264183819008819232) (lf 1335435)) (node (lf 11745468587) (lf 116560715481146) (lf 11745468587) (lf 11745468587)) (node (lf 62128917192721) (lf 1116994970222805044) (lf 62128917192721) (lf 62128917192721)) (node (lf 15638257893) (lf 1103463281693196296) (lf 15638257893) (lf 15638257893))) (node (node (lf 385055) (lf 13690830859) (lf 114361557975088) (lf 385055)) (node (lf 11437512784544503578646) (lf 94561490010152) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610110881943) (lf 1144016568389681206) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023603) (lf 1103496269055787046) (lf 2023603) (lf 2023603))) (node (node (lf 84023517546408279781031942) (lf 112159514787892) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 5033746499) (lf 1117009263874179112) (lf 5033746499) (lf 5033746499)) (node (lf 69825498701915) (lf 8043735281518988918842) (lf 69825498701915) (lf 69825498701915)) (node (lf 3547567) (lf 6125039683181291503624) (lf 3547567) (lf 3547567))) (node (node (lf 1335331) (lf 1026943867054456843) (lf 1335331) (lf 1335331)) (node (lf 1044953874766020804) (lf 8486367059599694495788) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 15369789635) (lf 8265096220299510841420) (lf 15369789635) (lf 15369789635)) (node (lf 3359031) (lf 101164465389580) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10000343173) (lf 3285391) (lf 891802890870849572) (lf 10000343173)) (node (lf 130303739125901) (lf 131954281152576) (lf 130303739125901) (lf 130303739125901)) (node (lf 15101206673) (lf 1026932871938015284) (lf 15101206673) (lf 15101206673)) (node (lf 15168258218) (lf 1103466580496564236) (lf 15168258218) (lf 15168258218))) (node (node (lf 1695919) (lf 15301959780) (lf 936853188446388286) (lf 1695919)) (node (lf 104466155454634) (lf 112155286732840) (lf 104466155454634) (lf 104466155454634)) (node (lf 53332287348821) (lf 1144026463994478646) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986798679) (lf 134704670638128) (lf 7986798679) (lf 7986798679))) (node (node (lf 8043618172539877081226) (lf 125351036895243) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 11953940561512599404548) (lf 1035953265466703912) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 123710025162959) (lf 8412724206189379584058) (lf 123710025162959) (lf 123710025162959)) (node (lf 3260687) (lf 8560036922513145774088) (lf 3260687) (lf 3260687))) (node (node (lf 1351717) (lf 14630469672) (lf 1351717) (lf 1351717)) (node (lf 14698504387) (lf 8412670155297269645356) (lf 14698504387) (lf 14698504387)) (node (lf 130307766132901) (lf 9150566961834990714964) (lf 130307766132901) (lf 130307766132901)) (node (lf 3227975) (lf 7305658332095684329492) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1630343) (lf 3424633) (lf 101166210220070) (lf 1630343)) (node (lf 7449468967) (lf 126458065109076) (lf 7449468967) (lf 7449468967)) (node (lf 14698569875) (lf 1117010363385823284) (lf 14698569875) (lf 14698569875)) (node (lf 13503584177088541540430) (lf 134700241125398) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 10805715081) (lf 123151745089547) (lf 972891881070067792) (lf 10805715081)) (node (lf 34638576148527) (lf 136347495350312) (lf 34638576148527) (lf 34638576148527)) (node (lf 16711885013) (lf 1117012562409111606) (lf 16711885013) (lf 16711885013)) (node (lf 136905775456441) (lf 1103500669115629636) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 2214846491) (lf 1035930177937129530) (lf 2214846491) (lf 2214846491)) (node (lf 8412670172895966150788) (lf 981879282806980652) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9371954918370892693662) (lf 8043699256020504772672) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3244315) (lf 8191246156226359771144) (lf 3244315) (lf 3244315))) (node (node (lf 56628003282983) (lf 125355869110316) (lf 56628003282983) (lf 56628003282983)) (node (lf 112713566560397) (lf 9150566939844758159404) (lf 112713566560397) (lf 112713566560397)) (node (lf 108203214782563847118798918) (lf 9150593984532266614870) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3293521) (lf 8560036930209727168534) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 548883) (lf 3162463) (lf 747685502295261216) (lf 548883)) (node (lf 57727649128485) (lf 13690830902) (lf 57727649128485) (lf 57727649128485)) (node (lf 7449731143) (lf 125351036895284) (lf 7449731143) (lf 7449731143)) (node (lf 66528037642343) (lf 8855464099248444571744) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 81000834017446539126980612) (lf 1105972) (lf 8191264187117543702566) (lf 81000834017446539126980612)) (node (lf 3959873587) (lf 136354475212896) (lf 3959873587) (lf 3959873587)) (node (lf 48934106587207) (lf 1117024657037197364) (lf 48934106587207) (lf 48934106587207)) (node (lf 974931) (lf 1103490771363348516) (lf 974931) (lf 974931))) (node (node (lf 46732801122309) (lf 1035922479140667399) (lf 8560262136579375169606) (lf 46732801122309)) (node (lf 1581121) (lf 1144019866924613672) (lf 1581121) (lf 1581121)) (node (lf 15101305051) (lf 8855301948771138011194) (lf 15101305051) (lf 15101305051)) (node (lf 140204243140798) (lf 6124949611188743929864) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 1318945) (lf 1117009265149542484) (lf 1318945) (lf 1318945)) (node (lf 14564253833) (lf 8043618180232095678508) (lf 14564253833) (lf 14564253833)) (node (lf 1013431976714764448) (lf 8412724209487914467392) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3244331) (lf 7453151215494289850380) (lf 3244331) (lf 3244331)))) (node (node (node (lf 7158066364012550996100) (lf 3457381) (lf 8560289137286418513952) (lf 7158066364012550996100)) (node (lf 12550791339) (lf 125356808634426) (lf 12550791339) (lf 12550791339)) (node (lf 12396716473473078755344) (lf 963875879145439284) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 136905372803301) (lf 1103473177297993736) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1187979) (lf 14228217940) (lf 12348932144) (lf 1187979)) (node (lf 16644571321) (lf 918828887084204072) (lf 16644571321) (lf 16644571321)) (node (lf 122609976631447) (lf 1008911876090232886) (lf 122609976631447) (lf 122609976631447)) (node (lf 1108019663920054450) (lf 134701315375142) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 117658348609670) (lf 125351036878859) (lf 117658348609670) (lf 117658348609670)) (node (lf 13624713411) (lf 1026938369496236072) (lf 13624713411) (lf 13624713411)) (node (lf 69825498701855) (lf 9150539925943575281722) (lf 69825498701855) (lf 69825498701855)) (node (lf 3227913) (lf 6125057697579801018376) (lf 3227913) (lf 3227913))) (node (node (lf 3422871587) (lf 1080989262411497483) (lf 3422871587) (lf 3422871587)) (node (lf 1044953874766020744) (lf 7822338316140471222316) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 15504007331) (lf 9150593979034708475980) (lf 15504007331) (lf 15504007331)) (node (lf 3391803) (lf 882806691430170636) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074117765) (lf 3408241) (lf 891813892295540772) (lf 11074117765)) (node (lf 129753983303820) (lf 117661435084876) (lf 129753983303820) (lf 129753983303820)) (node (lf 1728595) (lf 1144026463994478644) (lf 1728595) (lf 1728595)) (node (lf 1941677) (lf 1103500665357533196) (lf 1941677) (lf 1941677))) (node (node (lf 2214731789) (lf 16107233392) (lf 104465953570878) (lf 2214731789)) (node (lf 855786745484361882) (lf 123151745187880) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1549291054346977364) (lf 1080980466318344246) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 16712130791) (lf 134702926594110) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403094669) (lf 139646432886795) (lf 10403094669) (lf 10403094669)) (node (lf 15369543875) (lf 1080990361923141672) (lf 15369543875) (lf 15369543875)) (node (lf 140202833862815) (lf 9371954898024021098554) (lf 140202833862815) (lf 140202833862815)) (node (lf 3195157) (lf 1044909887320358920) (lf 3195157) (lf 3195157))) (node (node (lf 55528894341157) (lf 16107044904) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388921869) (lf 9371900847131911159852) (lf 44535388921869) (lf 44535388921869)) (node (lf 9003074085041039229092) (lf 8855464092651374805076) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3162443) (lf 936849887495585812) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9740061023700435124228) (lf 3539321) (lf 1044926379994775590) (lf 9740061023700435124228)) (node (lf 12819226791) (lf 119861129461846) (lf 12819226791) (lf 12819226791)) (node (lf 46734814781461) (lf 1035947767908483124) (lf 46734814781461) (lf 46734814781461)) (node (lf 110621361578709332299202606) (lf 1103492969715548186) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1204243) (lf 136348770959400) (lf 999917876880851032) (lf 1204243)) (node (lf 69823216672799) (lf 963872580610506792) (lf 69823216672799) (lf 69823216672799)) (node (lf 52232909840411) (lf 1144037459110920246) (lf 52232909840411) (lf 52232909840411)) (node (lf 1121531563521933496) (lf 1103496271203270726) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 2080595991) (lf 1116994971229945914) (lf 2080595991) (lf 2080595991)) (node (lf 12027736546106338197510) (lf 1080958476085526572) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 53332690018337) (lf 9371864829330008408128) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211553) (lf 8191291192222633558024) (lf 3211553) (lf 3211553))) (node (node (lf 88858040197222780681601030) (lf 139649520484396) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114912724033677) (lf 9150593961442522431532) (lf 114912724033677) (lf 114912724033677)) (node (lf 128108608643239) (lf 9371981935014948159574) (lf 128108608643239) (lf 128108608643239)) (node (lf 3424597) (lf 936849887629803542) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1138821) (lf 3293535) (lf 936836688792387616) (lf 1138821)) (node (lf 10920940888539839889416) (lf 15033172022) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 14966989007) (lf 139646432886836) (lf 14966989007) (lf 14966989007)) (node (lf 62129454227497) (lf 9372026976508780085344) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 13758505101) (lf 442379) (lf 936839989340799014) (lf 13758505101)) (node (lf 3557187605) (lf 136354743648356) (lf 3557187605) (lf 3557187605)) (node (lf 48934106488855) (lf 954865381221548086) (lf 48934106488855) (lf 48934106488855)) (node (lf 679987) (lf 1103509463061299236) (lf 679987) (lf 679987))) (node (node (lf 14295408773) (lf 1116987274648551468) (lf 8560262142076933308496) (lf 14295408773)) (node (lf 106115624272032) (lf 1008918473160097832) (lf 106115624272032) (lf 106115624272032)) (node (lf 15101305045) (lf 8043699252721969889338) (lf 15101305045) (lf 15101305045)) (node (lf 3187075) (lf 828743704423596040) (lf 3187075) (lf 3187075))) (node (node (lf 10625756967207516225552) (lf 1026938371845161046) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14027366537) (lf 9150422824656682041388) (lf 14027366537) (lf 14027366537)) (node (lf 1859683) (lf 8855464081656258527296) (lf 1859683) (lf 1859683)) (node (lf 3178801) (lf 8559955859918876213260) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2483101701) (lf 3408231) (lf 7305658340891777351716) (lf 2483101701)) (node (lf 26941055131685) (lf 139650460008506) (lf 26941055131685) (lf 26941055131685)) (node (lf 16174948559) (lf 1035933474257109044) (lf 16174948559) (lf 16174948559)) (node (lf 1117024664621465828) (lf 1103489669972656136) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1695889) (lf 14630838362) (lf 972891874627551280) (lf 1695889)) (node (lf 16644571321) (lf 1008900880973791272) (lf 16644571321) (lf 16644571321)) (node (lf 135804116066455) (lf 1116998268757737526) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023543) (lf 1103500667370799146) (lf 2023543) (lf 2023543))) (node (node (lf 10404368998033136959498) (lf 139646432870411) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 15235342531) (lf 1008926169741606952) (lf 15235342531) (lf 15235342531)) (node (lf 105785658228184424664186958) (lf 8486466146488078221370) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3178765) (lf 7674584199774221926408) (lf 3178765) (lf 3178765))) (node (node (lf 12013838499) (lf 1117024658312331376) (lf 12013838499) (lf 12013838499)) (node (lf 12175202411205714526218) (lf 8412634126500250615852) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 55531981545509) (lf 9371972922318135263308) (lf 55531981545509) (lf 55531981545509)) (node (lf 3547567) (lf 972878683977744396) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221798021) (lf 3506545) (lf 1044936279626416164) (lf 13221798021)) (node (lf 3288719403) (lf 126457528238156) (lf 3288719403) (lf 3288719403)) (node (lf 5839151123) (lf 1026937269984591924) (lf 5839151123) (lf 5839151123)) (node (lf 15906676941) (lf 134700106907668) (lf 15906676941) (lf 15906676941))) (node (node (lf 3288473609) (lf 16643981323) (lf 107764488454212) (lf 3288473609)) (node (lf 532533) (lf 136347495333928) (lf 532533) (lf 532533)) (node (lf 123709622509781) (lf 1026938369496236086) (lf 123709622509781) (lf 123709622509781)) (node (lf 16577781975) (lf 134704671424600) (lf 16577781975) (lf 16577781975))) (node (node (lf 14832377997) (lf 954865384644313146) (lf 14832377997) (lf 14832377997)) (node (lf 15369609413) (lf 1144046255204073512) (lf 15369609413) (lf 15369609413)) (node (lf 140202699612367) (lf 9371972912422530613306) (lf 140202699612367) (lf 140202699612367)) (node (lf 3162391) (lf 936849886690279432) (lf 3162391) (lf 3162391))) (node (node (lf 125905692565637) (lf 11543167020) (lf 125905692565637) (lf 125905692565637)) (node (lf 1495239061920104460) (lf 8486466138791496826924) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1892455) (lf 9371981933915436531796) (lf 1892455) (lf 1892455)) (node (lf 3342667) (lf 7010456384819777716246) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1138699) (lf 3359103) (lf 909828290939273254) (lf 1138699)) (node (lf 62126769446959) (lf 131955757547606) (lf 62126769446959) (lf 62126769446959)) (node (lf 1531270608053633044) (lf 1026943867054456884) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 62129856913457) (lf 134702523744288) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10134659219) (lf 837764098019508268) (lf 122058139615326) (lf 10134659219)) (node (lf 106115691405471) (lf 1035930175722176552) (lf 106115691405471) (lf 106115691405471)) (node (lf 1558295504352788506) (lf 1144039658134208566) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 2007277) (lf 134703462858822) (lf 2007277) (lf 2007277))) (node (node (lf 6375596055) (lf 981890277923356679) (lf 6375596055) (lf 6375596055)) (node (lf 14430101703) (lf 864785690750533676) (lf 14430101703) (lf 14430101703)) (node (lf 1585320401457315872) (lf 8486457142587358347328) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3227941) (lf 999873891449683976) (lf 3227941) (lf 3227941))) (node (node (lf 95668720124038) (lf 13690830900) (lf 95668720124038) (lf 95668720124038)) (node (lf 8707854109071898132620) (lf 9150611975841031946284) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 127008828350631) (lf 8412724223781565628506) (lf 127008828350631) (lf 127008828350631)) (node (lf 3408215) (lf 101165136986134) (lf 3408215) (lf 3408215)))))))
set_option maxRecDepth 524288 in
private def p37680 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d3e1c184c6816b1d3c05a5295809a4572949c04d00d24762948c05122b94a3e272859ca51b107c068407d8052008c03e528b889a1672943d28702614a260358133250f00848de475b909e1d6a942c68108654a0e18c8198a5031f2c399527fa456067a93ec32f0781472613391c88fb31f343a4c87b0fb101de03080b50e9221e43998077000e07aa93dc7090a8947de05a91f7025101ee03d9279a41e067a93ac179010649d293bc41f0ae11d9e1548766a4eb03f4154920ca4e7111406852718b7a0792937c03b012d49b62038061065e0dda935c06106ed49a605a874910f21f9c219407580c2002403a47538ea602d2933c70905f549960308128a2a715e48a952638e6e1faa391c0610e454986393837aa4bf1d2405a41eb83d607e2431c87d10c61a8292ec2e915c5496e06e925980c201ea92bc061041600fc03952558e6e1e8a929d1e900f5494606e820f04c21d9a927c06100e94806030804100e9475e18c82908f1315e421a476780c21d9c410878903ee005400391d68ecf018439d87672401476e05a91db033d49363b1876e8f3320843cc524b80d6064c25781328f8b21a43e25249837a095a3eac7bd0fa9491e02b824d248b06f40f0474b8e9602d28a9c0b5086a454c3a45243807a018406e80750eae0462920d20f033148fe37182baa47b03fc90b523b80c20354049807524731cdc3a1523781fa049a91ac45d0a5a13ea919c52d1c3548c622d847a844b0214112522fa44648b610e878f10e51ede43e87b6a4571d8c3bc522980d2013c8de52278fe21ef43a3478f90ba1e3a8e1c0b5238601d2396c72d0ff548968bd857ea4471b04373480f90fa203a910c57f22f61ba2437c87110dd1d463a880b49007200c41788888feb21f43fa521f83560c9290ec6cb0a621c3a90dc18d06294866309914490ff220443f91b28eaf1d5c43d8734a42f01ac0c881308f2721e43c9521585b62dea909c19501a1484618b82908f0b21a43c2520f8ef21cde4348736a41b018c05a91f7025d1e8606683148f2b1e543d0828c8e8321ec3a0520ba26e20c2902c5c5239b1a848e68830a3e321ec3ca47cf83560c9a3c0c06524091ca6026804f02d11c9e3ea80b50e521d4a38fc7810f121c7c39387330fa647c23a6c74d01691c8e05a87490e9a1c7c39187330f9e47c68f88076a41302d41bb874d240f21a43e75205836a07e2901c0fd23e948060398005024d47ce8f980b4a3ff024c14587410f4321ec3d051fd809e01f28fdc08f23f3106c06851f5a3ea02d23b1c8690ec547de3b188690e9947d63a7916b024d47ce3a8828f0f4b1c9c3d251f180120dda8f7c05703c11d7e43c875ea3db018c01f80dd23d701cc8f4c0b52387470c39951e784ee07fe03681fe8ee3213c3b851d3a3a61e028f2c177024d478e43c87808edb21ec3b647cb90f21f2a8f0c0b50eda21ec3a551df8eea066a8eec0e3033202d48edd1c30ee94766074807c8f0f03fc09847658eca213c3c351d7824e01cc8eac75f23a721e439951d18eee473e43d8756a39b220443051cb8e4e1e220f5c789016a1c9c3a841e383c6008c0f5414f8116053a8e4c1b503ed053e083814ea38f0a2c8e2c0b50f3e470e43c8748a38302ec05e831490b701b413b81bb03fd1cae395885aa27344e437251bf804a00d40f051bd81de01f289dc08b029d0c3e360913a861b0c3c065830c8f6b1af41ae852509191cbe39787b4a37707140e386b6a31b14a48c651b98d7213bc31a86f4a36f1fec374872d8e5a21d2398d1a70e6221fa8dac09f080546ce360870ea36321b43d4c87d0f511cc6398886b0dd146be067856ea3271ae48c951ad8d821ba28d5d167006d46a60de805703c9469e366870e8f5f22043d751a58afa468e3fa887d104d468616f8b72a33f116c23e519d852607c415647f790e21fda8cdc6d50e2946660798326a32f1fcc406c88110194656406888110d5464e31886f4a3231ae431e86f4a31f06ac2ce48658d42204443888648ffb22043fe518d834e027c0b3518b8d4a45228c4c2750475461e292865f06d20ff28c2c34d00361f0443c871ca307195428d83c907f94606385868510fe220442a517f8dca45f62be917b90de21c441451798d761754381848c9b8b1b3417582ac9b87116423d4dc1837e06f416a4dbd86020b426ddc4bb096a0442264c33d099136e66dc8dbb0c2218746e14dbb9b8a184c6e04db99b7a36ec30b8db8a2ef358430d8b00a2eb0a348b9c78110f21e7a8b8c425032612ec2b4516f801200140008409093e0dd4094916d8fa245ae4278764a2d317d42fc86b68273064c25e8138a2cf06fc0e086b6a2cb1b5436c8566a2c701bc37a86d70db20e127eec10508e13f6620f91609f8f3f747e3849f1fb145860c48568a2bf1b5c37d515d81de456e034807c902f21e440b51598a42100a37ec4f10df9455e35c86fca2ab1ae436a86f8a2a721e43f344c9811e10841e844c389921ab426145898b121c128a7c387098515ae0478337229d159e2b580cd0acd45460c4858f083e15b28a7c3e508360f428a6c66322971a9c8a4c5290e09451e0e1823aa28b1b9c2e2914390da20ce43e8832a283198c89fc5210e0944f621e844f01a144ee373870d227321ac89bc88110fd44d636386e8a26711942338036840f070c1398206a26314b4897c45d09f1) (ReplayFast.packedGroup 6 0x16529c4c2330c914e1e11982cea70b1f8c409538389de46429c0c08701020f7e21583dea6ff1c44168537da46a4dee408937990de1ba2163c29705e20b1a9bbc45b09fd486e13a82cb24354dd603287d3240e472c3a6801103f14dce04480eb01a14c0601081e0a02b146c2894fe183324c040494fdf9fbe05dc9b94fdf9fc23f7c0bf90149fc305f40bc81811fc14dce0bd817920094dc63a087cca6df0ddc9b6d28100e54dae2128183096a14240d48568a6d30624079928c85f3098c18c82f8a6cf1aec0f353658082037c10d8072a6c716cc32353618a4605aa9afc04106ee4d76940924ea6b7041c94e53598ab211a428653578cc610029aac67d0bc619ca9a9c6dd0e294d46049930103354d3e0c58130a56b0c640b992b4a69b05f41548126a69717441b783a10a32123a9a4c0db008e0f6c04b52f98ca64be23cac23f03661e528e4c267036a0b1415491c88b2316443825347807e01ca958c5bb25614d1629293438d7a1c129a0c08902d14cfe2938704a3a7474c0fc5237855248dc3b281f6a3934724115533d88b613e299dc52d03354ce61718118a66f10941c25335881620ba999c06b03220342998c58f03594cbe01d83db265b493c995d23901294ca60c98130a64f19543265325a42e4c8e010915aa64316b42ea531f8ca2192a94dc06b25354c76135874ca63706541855317858a09a43b58793262e005411553198cb61c1298bc2c502f204f298ac76d0eee0662989c2ff01a14c462d9864ca61f138423087b4a61b15ec218530b86560dd2984c65704b14c1e33993058f7a1e2a981c0ff02654c063a08776a5ff00641bb52fd84c2179497dc67f0ce54be62d6864ca5ef1d643a152f58af64964979d20f03354bc63b5813ea5df1cdc92752eb8eb21d0497552ed87b60252975c11905c6024a974c57b03354b9e3b281fca5cb04a4971d16b00354b862e98704a5bf1ae4382522b8aee126c0cd922b025145d613085e50cfe45d40fc478383f21e0c3c587c30faa211c1a8837909a2189a8efc82f23bd076e2e081daa5bb11e408d52db9b820782926c129249a04fa96cc8210ce94b5e2bd8a94a5ab0cd41c252d3892a177c1c252d184a21c12967c73700e549be06f926ea59b01448ad51c9a3921e5a965c5e725930cac1bb52c7883a0e12962c31d05694b0e36e8712a583195c12a52bf8b42451295ec44d0d254aee22186928f2b097c3ca8226a573195438252a986be197c8c585d4a5430b0418b830aa50b03b41fb80a6a4fb057c382433b86760ce435b527b80ae09441fd80a6a4eb05ec417526f8d021034219526b8dba15443895265809e456a92fc82d0af94946090852702cd47fe06c8045048e47fa8e4c7852391490e11e92a6a4770b6c08c407b80c201ea8ffc08123fd07ae03281eaa3fb039c942471f80ce1c7a8f6c17123d9475e07084308f13102c3c4516384c6475a440c08724f921f620c927a90f709b493a487981f6490a438c081247521a635c916290cf05c4950486182e2499242ec17124a1214e204926a90a30204937413980d604e237ec6b90df901ce030807280f3018403c413d810604f20fbc06503ed025e0408096844f0214113413f810604fa0a1c08302850de6033837886ef019c1bb40938102024a1dfc087077d0dd6033837486fb019c1be437b80ce0dea0a0c083028107f603281fc83f301940fc41fb80ca07ea097c063025d04a603181288257018c095412d80c604b2093c063024d0ef604383bc812b020404a4099810202621eec42b07b908ae042822a8783021c1e04229810a08a2427c6b92551212603591fc908321c4420480190e220023d9c8710f6520d643888348fc321f43f0479b90fa1e6a390c8690e41201e43488068eff21a43bf475990d21d62417c87924bd1c7643c871c8faf21e442447bf90f21f5a3c8c7bf0f2120b6417882c902b20bc40a47fb905e1fea3f2c82f0fc9210e42e88428fc721743f1483790ba20da392c8810e4920f6440883c8f7b1ef442948478f7a211a411c7bd1045202e3de880a8fe31ef43f847c98f7a1f22410c82110a121164108844903b213c40e4809909e20223bdc84f0ef51f0e43d87c28d43219c350472590c21a8200dc72500351c86390801a8e3b1c7400d52b581ba018495a51c980ca47228f2c0fd00c64792959c16f256546e636b91b8a31302348c4515f8d72457a1e8c08f07a1029e04480a68baf1aec2eb420380da080a100c06d0401081603682048477023411d5147811a451a37ac6b90de9123e35e848e826301ac098413780d604da09ac06b026904ce03581328bab1aec2ea45dd8d7617722ecc6bb0bb1176e35d85da89271af4249448d8d7a1232248c6bd09211bde35c86f68df71ae437d46f98d721be28c9c6d72325081e0368206a56f1de40cc51bd80d601348de52b5a48201ca3c3c18500d61e1a959c08301f604f203dc57b00f54ac62dc8036a55f194434952ad8cbe1c1294ec06b25394aa627492a8a55711e450c52a98db21bd2953c26301c60c64145528780d6061494351d9809a01ac8ec523782f2019415492369fb3163c7ec438580de0e12952c65704ad1eee41087ba97b314c45ec47df8f7a1f7a3b5c8790ed54a8e04080d9048e011404952a181f2049a94fc1d522894a760c28130a53706140685299806a0dba94bc1bb03cd)) (q (ReplayFast.packedGroup 6 0x238426688ab05d6539e92f91a6a9cb497c38754e19e62238437884cd29c1497e92f8888a9c32314037806d112e227436682e30afa224441291370e16182c468866511ae536e32e868c9eaf08247ab50418a3a05340b24f3f83e22342798d4e50de613bc79f4f2f9e5e084479850178426086c80b4f3f9e7e213c36a86b90192031c013801d02420ad482083010e2e15a406480b9003a14740a6870507f205a2861c301064941ce16d88a292bf0b6c4af504191463de616d88969ed714743824f4b85be225a79fc88d00da01a479f8f4b1ef2427410790c29e971b54a70806f00da01a48208f6b1e96179c468504180da086c10990729e7f536c036806929ce53a482082131e7d53a60368069041a08647a554e780da01a47bc909d0416419aa72c6d500da01a437b83a721023d7c446820f215d538e107820b20955386037806d29bf16ac30454dd841e42b2a6dc01d0052079aa6cc02303fd01d639c87d100ea0dd217cc17305f1535e13081ea8e3f1c7c0fc54d58362534e13781f8a9a30484a67c527091953361bb80b303f1532e21892cfa59e1faaa64c5b30c9d531e2fe9440a03b4084107901ca98b033405f81aca9870fbca60c33707a152fe07d813ea97b099406c874c8a13142489d47dd877e19cc41087dca97713dc0a15267830209c493354b9863a0b3aa5bc3430d6d52d628584c8a967099c0fe5465a8ca19caa58c2df185952be0b39361295b040489d54ab90da20cc2e154a98db61c4aa53c6c30dc94b1e1da92c7077146c634e82a48f57148c2cc46998c3a1a6441b85c50d2a1a7437391b105491a663d58873054a1a6437354a5830e5032a51c1d5054a1eac3d688370ff6171434d847ca9431b0437245c98d3611dc2e4549f8e0652760b3816500aa029aa4dc3c9080152362d5948ca9331f9441c54978b5a08bc32454958a5e13e2a49c663014a095aa2dc35706ce00da988c08f011a4c428e9c83510b124a6494808f003e023401792f903cd24a6a2d88fa91ff474c03948fb91f624a447f54918ffa129aa47c08f011a1aac327548d8c5e1752a45c6db0e2952262749446a90f023c045851d0a21521636b86f691f70b7447d52e3a5c6219aa41c4410b39520689b870ca8e7023c044865528e551fe3288876a8fb0d24350947b8ff611eaa3cc089005a007c045812102d151de32c870487ff14a41ff547587b60f547dd547388820ffa47dc2db11f551c6044801f011a00bc0f38258a8df0224046825704a61984a27546d89d61232a35c8370f555146044808d28a151a63818256a8bf0224045945e92530b8c494474f8dbe1d3aa33c67728cb20843a8546385e20c3aa30c6230dcd517e29181ab02cd517630f85c4a4a30224016801f011649440b1545b8112023412954598e06059aa2bc01f005e0782a2ac089003e0234017870528a74d9c12c54518cba095aa27c01f005e079aa26c72f0dcd21de047808d0c951cbe3978876a89714bc27d54498076493c91c8850a88f1b6437c544580b2029a0e5c1c903961adaa21c08504be1d42a20c1bb040150fe2b780bb08a91f66207832f06fa1f641e0543d8b1a15baa1dc413065e17b41be54398bda0deaa1bc0fd23ed50d60438411105d50ce10d9086a23b09b40c0874ca05f15d42a1502da05e44742bc902ca05f15d42bd902ea8631b24386542f83120342938c23d24e150b60de823a90ff21fc435542b88b613eaa14c61d0b96450e8a186e6a83701aca0d539788d24e5aa13c3d707aa3e4aa0fd41f0579509634394238e5621caa0fc6d9030e507a9aed35d06e95086327865507a1507e0d684e7283b0ad437c541b80de130aa0cc0f301d63e62159c40926da0dea155c2ab0d320acaa0bc03b07ae0252a0ac05b0241504e0bb80fd027950469318432a81f48e404952dd80924b72a06c08d04ea0342a05c4c928131954324475788f21d5c9275407821a0b2489d855b0619501607c80fd1f051d5e3ab811a87f30fe4053865d08a9500e1fc93bca803043489d51f780c647da9ffc05f27fb17440f353fb84be06cc11f8226a7f3105c2f18376a7ef1a0414853f589664fce0c5810702654fc60c682cb04ea0c2a9f7c2cb23114fb60af92d08e630bc439853eb8a5202940b553e9a7d24fac56f861f19194fae311861d15b14fa664b8add0c42322a9f3c4cf21412e8661882e317414f5e9eb84cf0a624f8c17287f50646209c0cb857ea7cb16842e253e388b2133c23e53e18be24f7e41e8830a7af11649eb52058b4248129eec531243a4f6e2bf93d9905a22229ebc4cf243a11f43fbc7f711094f5628f8704a7a7147c24653d188d2143a9e7c52325bd4f3635885d4a797118c3da53c984ea0c4a9e3c46309194f163288704a78703b422a53c18cb21a4a9dfc6570e094ef607680a6a7771bd435585d6a77314bc2bf53b78a32118c24753b58fea20cc2e1869b08f54ece22c87f508f54ebe32993aea763118c24853af8d761c129d6c6390ba94eae28d80a5029a05a29d4c36309254e9e230848ea74b0da42ed53a384660b529d0c5ad0c8d4e7e3548704a73b06ac191538d8a364e329cdc51d272d4e66413857ca72f0534287517986c645e29cac86d0dd14ab628d86bb25594e4e41388290fea21bc23e86970dd116be2d885af006d4e46231850ca71f06a40d280d0a71b0f24286538b89d6) (q (ReplayFast.packedGroup 6 0x133c6374e859d0a15e47855581856e3b7aabfc4d5141d544e06e9512a9970384a6547dd88261f72a57c523295d1cc63668730a697017c9a5535181ae4d42915c17524554bd607092f480f7038403d550b81c255024cdc6111335263e309898ea8a71bfca29501d8d92542a03ac0e100e9405e80b901ca97b0204a5e53f781ce4fda88ec065223955f606e819aa87f107ca1f502f881640ba159c0e10565501e0ca9406a6ab105c9aa523784da48da8bac21122e955ee20691fca957195ca55551981f6546204bc045012d52ee0bd94baa937146ca4d43f981da0fe2a1cc41728714bb606d92eca87b0624a1e52bb8cb64aea997c0db265d1e260728788a2c7038c8b1557988260f02440c40f110121f60c0887caaef00ec438546d8a3e51b2ab1c5192ac555d60e28202aa77101ca9d5537831e54daa8ec0432a3950de2949436a92f195ca4b54738a4251caab9c185026555c630893e4aadf0bac8d353978a3a4e5a9a7c107269d219e031886690a3035442853a18ca64e82284c18f0a11451e1399146aadb17b438f556b885615f2449c79d0cae0b8c449556985b62562480c2df05c62402ab3c6b50c860b52ab2c6570ca6244a3d5c1ab0f55558e0a6953caac318b437a86050c0609dc1c485d928bb06ec0ff491b85c6246a496c1d528b91e7632889390f3a195c47c828311c520d6270848c8f3b1e7432889388f3b238cab1893d0cae194c32a956111f224dc496879d03a6187c41a93e50b96234c1a491b91265558e47189250d8e5184436879b2ac3020404286570ca623e449b81d30495557e30a81d327c91e3610f93e510661e32aaec0310042079aaadc1bb040555662d686530bad5086a108648aaaf1a24a1186eaaaab037c38f55538e66493aaa8d1d5249d507e18e941eaa9f0cac1bc50a7847e4a9a38fd0a70e3d52ce0da94b2aa9b1b74234855b0981552e16d954985b227f2aa3c61d0c2e3562aa2c51f091d550e54e8a61069229c2a8fc03b2a3d14260878508aa8315ec21a553f837a0792a9ec4630a1d357616d8d5ca2731b0489c870aaa770cb41ea83bcaa730b5418a551f81aa503c0395071a0e2083ca8f55378846142c2b65217820e485aa9ac6550b720f1c32355018a465402a99c6030dbe04caa55c23304a94f86332870d110a1ecc42082ad0d3a17c24cdc5a127ca19949f0498f8d861684a5586e69317266c4c784d31315266e26a84d1133553ee2d0861329f61b9aa98c8c500de01ac26784d511762374261852b08ad534e2f694d2aa5f14a40b5552d8d4e1a8c26554ff836253faa95c4f50ad154a60b880e323ed3f8606b8fe08e5b1bac22d872caa4f115c46e552582fe548e2518128aa430b84146551f8416413aa8ec0d70129546e29393a6aa33010c08d551787b202527a5c04301ae3d2aa8ac06f00da1b7c304485d85522172a89d2f300e5544636f84ca812f091c04b550f8b561752a86c8730dd5542e33285eeaa1319941759430aa0f1ad435784caaa0b1b14374472d8e5a11ea3c0c1b503d5099e1338780aa0721fc91155018cba1c12a7fc20929ad53f636a86f4837306e40db8724a9f71c9443554f98fa2481c8b5874d001e04a27abc5ab0bad3d3e7ab8f4e8c1709b43b346078c161aac3034fb9812a3ee2a75c6c10e1553861e48646a86f198c0528402a7834894375536f865e0ef297bc177286d460e28c87049e97025497b811a91573d2c45550a78032001c9b748918daa1bda2c1c5292631115e22b84cd0b06109c03780690056007485386f3118a13a427783b3117622cc1a2845908f61fd44138891115a0dbc21593c111ad2246013801d0242225c171857f1122065c9f550a7a3061bdc36b90a711a2538403694eb210953de2d085c2a307115c2c184270192031c03688c509d218f431a83a111ae10ac4568f3f210a460c2b454f5a6e20252a75c5e721f9495e0f386610e09115e2c1842700de01a41db84570c7618d479f94eea233495c39981f5105d115e2c1842700de01a422b86d90dae0edc79f94ea88af1bd488c8456a9e70b7c45554ed852653b2a78c49f1fc54d7e195935ea0e340fc10a9070a9cf0a4c0ea92049eab08241058f549fdb495414645839fda429c2c186f529ce115c31d94ef912e2234036801d0052079c46581d52085115e307806f00d653ac26384570c6a18ec446889d112e232c468829303aa53b62d093e50da24732a75c06f00da01ac00e80290c76079c45d888d112e232c0ea8fe3093e40fa88dc06f00d6118426350a78192031c36c90a6a23318d479f4fed8b0601b400e802922363cac7f690a1111a084c1059129223241a2849c7c306993fb6036806b21263fb4a73c5831e7e44b636b91258c6a1bd279fc88d1e7e2272849d11b00de01b424f9093118a223444e84cf03e222cc8dc88d09e5701bc03580691ef63cac24f8f6ea237160c035806f098622ea88cc63b03cd429e36a856e8ecb07f43b2812e9e633cc485290930bc6429a798cf312232179488d4f318bce17b489645839e620324063858329ce18f427483a711ae15bc4708665224953a687285ed21fd539e2c1863511a1538603790e48b073cc426680c9018e231447094e1113a53a437b86af0db222ec2b7858305ca539a2c1c8c521a60bc445182d1064604ec0cb8583029a209c45f880f246953a644e88c51e62) (ReplayFast.packedGroup 6 0x4c56959816f01ca4c52a51c61f29455c3631a884eac97592c63a566998020b8c64753dba7b61c3ab18d63105c659a2b18d63116f55c2e2679606ad0f5a1c63c56af97b20b8cb57570985c6300ab83c6d909d24642b41c5272d055aae16f96aa97632ec462057058a5e14c46f24bd98a5e2f62b81c52f0a6229dab80c2df1b455bfe0e989c297630b8c5d856fd83e217c2408c811094d5bee2118568a4e710e49395625806a11c28d0d1a12c4a30f2b23d6472c81468617091a0adf30d2491895d10b955bde5f482e11b1d5bd60b281672de7015409056f18baa5bbe02f81e0addb02fc2b756eb8c7653f29bec6c526f955862d59560add314acb1056e5819e5b92b73c63b109d5b969a985690e315b8e0858134adc3217c2be56df819a1152b0fc8272c3d5b761418686adb710ac31182832aad5a163119684adb3473c3e6561f8a62587ab6bc5312b81217e416885eadab5ae402c8168a7930b549e482d0ada75a04a1194a6ada321cc42185f0ad9f16acb0253ad8cb24eb2304c6df0c115b361c183b6ad971c743e0834ead9316ac2ec560587065812b09c6592c2518261c18608ad8303ecb6056c78a565b1636e9690ad871f8c3fc56c1827a1dc400d517da2fa1ba2b5cc16502d203ac053544b88b6512ab22c55b272d590eb219644ac2f585cb5c55978a52197c051959697ab2f5463256bf85065a12b5ec52f23014f8636693e0ad770a4c36382acad732dac1708c348787107c1e183fcad6f108c2b75035a23e40d42bc9128ad6b5a6c16756b38d821b1c3618d00abdf48d429695eead63108cb10562f85c22d8a63ed62f16d130de5b682e1186d31c6b578c7d0a5a31c2b57c5310a5e31a2b56cacd05c22abab54d6a9140d5aae5bb82e118815aa62698a02ad2b5a5416896a7830e0592b52c6230c363242b51c2d105a60234b4d56a181160234169569f816e03040d69250ad3b02fc2b4569b85320a6c01b534181164d02b4cc6e90d8e1b14659569786020c8ab4ac16502d203ac0d65693823647440cd569186021c5aa3bc6bb28ed5a3e1718c06906b11842938834ad1b14b4af79130a407018c901568b88c220d2b44c1a706495a1e1718bec89071ab424186f4ad0b5094911568388c2138c24656818cca185c34255cd8cbe573289cc53109a644e2b3fd16703c159f617182df175559ee0488168acf31aec32f914890232004408567782261a626f0c52f1bc159d6175921cace7075c0ea8abeac8b59146214def8a7214bc6f7567183aa2b0ab37d081041e3d7ab36c2e3175d37a629c8de8acd71acc167566983a62b82b33c1d1168d599628c846300be016c24855c5ab8a46cab31c2e317a12f561718bd4ac6b075cb1a566185c62e0ab2fc65d0d1d52868be94a0a8f751ec41c565d88b2379ab2dc1d703aa2ad28dac529236959661a495b8abf757ec372565785be2e8ab2ac8210fa5594e16f8ba8aca30b8c5fd5649987e0b845ba561fac3e15f2b21c2df2c9130eeb218c3aac9f0b8c5f753958526218c9ca564d86924ed2b25c2e317d159261718bb2ac8f0b7c1718ba8ac8b0b845bc564385c22dc2b20cc3905c22dbab1fd63f05be0b8c5da563f96f60b84622563d85be2922b1dc63d22ad58e6012915aac6f1a8c3528602ac6b074459456338262132ab18c1d5158d58be1708c32ac5b14c438552198b421b0c90c562b85261b443924c198d863062b14c4d51901589e2cf81cf0bad58961718bacac47110c319868aac431b54389561f884e1a2ab0ec4f12321582e361960aac37109c34754b7868252dab0cc4d109aa37a2b0bc2df05c62e92b0ac6390bad584e2d5862b0bad584620d868eac1f516c2ea560d83aa4f922e4c5c908f5582e30986e6ac1338642678df2ac0f0d246e156058dbe180ab01c6b505a158061d78053076d57fe28e814d2b4a143a27ec13b09f957f636e86b6abf721b44079130abf31b7c30655f7a2622a1a8cac0cd062513fe8ca84fe9bc314c46f053798d824de2afac2db1a2d57ce0d594aeabe3063418855ef901e4e62af6c2db1a6d344616f82db1a2157ae16d8d189a370b6c68d55e985be579e16d8d0eabcb309c16c8c38abc70b7c6c755e185be364aaefc13b02cd577614982a49b2b0b7c6ca55db857e3a42aecc033004a0482aebc3a10b29575629092deaba711fcae8c7fb107156ee36d860ca6f71b0426a937b2b75573e30b95c12b37566c44254a78c2e529aae6c35f2919572e34f847ca32f44c48cb93e2ab930c0438c55c790da1b9aae2c2e502760b42ae1c62d0b5656f2a87c62d2a1d570636486650e1556feab88687041217c2adec6d70c0556ee22d9494ab73116c9bb919708f537ae29c8deaab6f0b441729502ab6b4ed443655b380be079aad8c0e724d14a7e310929eab5f00940f3554d87065532240d1b7090156b626a8480ab5756ac16d82df1a1556ae61282d9186956a606581aca2f716148bd86eaab4f0b64618487f90fe1ba2ad2c6a70e09568e31e92baab4311042788594ab3f017c201436b86d656760ef85daab3721bc91154318cca50c2accc18301a1565e1b58402ab2b179c89c55938d824512ac8c86d0dc9563e1d3838f0c0d563615d8322ab170b6c6a055898722183431f55878daa1c5a533c4d314cd56162228e8786c2100a742ce850aea15ec74355838d821b1c60f4c6f89aa)))) (q (q (ReplayFast.packedGroup 6 0x32406384e1283615b4171891f05b6242c4bb4911895a1b7436f86af0192031c44b891109c2506c2b682e312320b6c485896e922312b444b86dd0192031c270941b0ada4f1c1a28363131e1abc16d82e312d62444485c14d274512b625688c51216506c29586dd0db21afc45988e109aa5cb24adc4d52441242e36c88dc895b1b6446e88970d7e133446286e90db21b7436f88d1121612b445f91b311c112b625686a3272e147416d93c512e5242e46286dd05b60b8c47086bf099a1ba44359137095a1aac35695c12da614bc215890b272e5e0c1e4895a921703240158965121608cca1057f38dba01bc03584692fe5446e270911aafe7156c2655423a8461b9abf8cf470bda3d6abf7c4e928355fb68d693b310d956fe2d08883110a221c41988410e5656fab35d389046659aab5fc6232d7d5fae2d995baa38701048e157e986c65232ad0c5212b41266e364899a80eb102403a53f784ca4fdabefc6d92fbd5f9e3288648a6af02949ab57458a425d12ba7c51d2e9d0dae331836aa74b197c9d2409781b2025aa4dc65529355dd628e9774ab531984ad453c78a324f1abf2c0ff2ae544660329118a3eb018c8fa54f980c653e2ab0c6d72ac15f8e0b897a2a6bb01d48b58861002e00149ae52f781064bdabf0c05123555f5e28b97d6afbf139c37a57dd9066172abedc3212fb30c1418180d0afaf152c2cc57d58a5e469abe9c09d04b55f46044808f08015f3e35686af02215f3607480a6a6b314749ac57cb8eda1cd2be4c1ab26c15f1e1748a12a6b35e0c2899359031e034279dd69b0a4e3cec01b55a98b6207742eb4e05817a56a26f7c1832275379e0b58167020250526d5cdef1bce3812683cd071b555f160c38162af8700dc0a496a29f7f3d8482d8fbf0416420abe0cc5d246231cabdfc52f2b895ef616c8b64af770b6c69557b98e124152188c187062206b2bdbc08b011a0b52b0ac6592c295eb604797acaf6b065416857b3883e15babbac14b2ee958be16f962ea05316b42eb90292f63017c2ea462b8cb218ac34652ed808e4bb2b78c6b3037e5bc2bd7c18d22754c060189300af5b0cdc01b57ab85ba2dba5ccc2e31731485616e9214af5331ecbd3c2db1a995e96094800f105d5e8e07c8128af43135451755a785760c9a1a0c34107a1311662282df2b4d5e7e2d68648af273d84858820f21055d0e05d9742ae7f09dc1004d69ad6e144a683cd6905ce341ab2ec2c51389538e86890f70e1243ea6e7d73f2cba373a92ec1470a1d3cee08e81492d2932febc68cbe960b00f49274af395e22c141738b1695cb2bcc92e8ae4935b26b479d94e320794a1616d8d30a167042c35b4311817a02ec18850298b5a193492285d69ec748c45f34bf180b24a125ccc2db17312f965fc8bf10a5a2f924d6c9ad2f252bce17582f115e5346634b847a997f34641788cbe9bcf14c46f349b5a106416c1058f6090bb3fec84290b31ec6434c42e9028935b08541048f46934f26d44d6852d134d3d967b290b5041e421abcec527226600dc08e848eaee75dcc16c82df15955dcebb98acc9a37346c69c43ff814a0ffa7dfcf612a3e3efa650c2e905d63282bcdca050a72280abccd0d121620c64813579785ce28fab81d703150a14e453c5795951e14b45414b338a6214bc5995793a0de538c7a8579180ba0482bc7c6571ed557aeaf582df05b230baaf5d5eb18855e3617582e91959346e16d8c66988b346c622578b8f662212bc4c103020a1adabc3c65725bd5e160c4856eaee35dc483782131ea14d5e2949356af071474286578185b625ba6e2c1f11b895dfe08484c6aefb1bcc86d577b8d765d8abbcc09d02cd5dde9c780d1013a52babbac46f0a1d359616d8d6496070b6c581577385b62bcabb8c21104363d1abb7c5ad2713195c9c4576d832a0c4abb5c6bb277d566e35d9764a9d7566ca7557698cae4522bb3c6bb1ed54c4e17e9312aecb195cbb1c5230e095d8604e8256aebf18844eb575d884a0edabadc61d05d60c3abacc62115895d5e4f384d113d10fa61f48704aeab131c99484c0aea71b043628dfaaea3184c30e8c90ae9f0534289574d848e547aba5c6ad09195aae05e80bb0625379622d84591bc92ec6b558bb0ae93188458a548389ca520a947c1ab0a464a3a401c2e318ad1c2e36588030e15449636b9124ae8f0b8c562512589e24492ba2c4f129055d0e05f8570ae8313c437a4309a39a55c20a2c309028a0b42a3ec45928f95cfe22d845d1b950c1e18387148893112421d80d0ae7b149c247573b89a629eab9cc4d31b8d5cde29c95c49007200c253573585be278ab99c4d313d146ce29791b2956b0b7c1718ab4ae630b7c5d3572f88b65716436886b101e44dcae284faae5b1ba48d9c86b10ea44dc41691b30afe0b940cb958c90ff1b0443f550daa1a1712b90c45927294de690e937911095246a48886a97df5c845f74d959b2a31ea9bec4d326f94e9e27093a6ae572b841718ac6ae532f5cb93c2e318cd588e32d9622ae4b0e0c1d75723a44e10c2b90c2e318f5543641b950cae3f1874538571d8c2618845a453958d8e4e525f1c2e317c55c6e2688a78ae33135451357178dae18c437b46a18da60a4c3505715ad120342408c45d102213eab89c2e318fd5206a408854ae2302d440e8540acfb0b8c6434c3bacfa30eab87c2b51121) (q (ReplayFast.packedGroup 6 0x2d940ea8ab2b08b0174246583d8d8e5182c1bc5b32fcd177632f85dcb06b0fac02a93bcb04b149c248575f8c22199436491809a2b1c040b24cbb9b4a34541788cbaaadb105cab65423893e5f8a715c0d500e5389e713905f216a08248434e279c4e085c106906e9c4f412c108903c9c4b5f6438b4e238a4a124a5acc4ed0de92d5e5a78e2516a62d743088b5896a3508c3444b4f9c462d5c5a88617169d305e7138c1703a22e22713c1d503a62d8a5abc6130c3a2d5a711c61b0c42188c7114e259c56389c30c8e249c57185430f8e2a9f5b083c7d64f7d807e60da7b9c21b24b13dc601f924e9e5b00ec04948c981fa04a20d0d84b062e15cc06b81a10ef21cdcc2281970a3e60f4245859d304a02440408363073a0e1cc1884730ae60c5c0d08779100e3cb40cb851f2516481c3ba85970b3a517c0b3818f1192235c46a8a9d227a09747b9975f09b92326a2f84730ae63cb40cb851f0b3a3dc446588c9227a09747b984dd0c46274a7b9cf291eda3dcc0b8840f105d3dc630e861109ba3db4c198f729e5b3cb47be98351ee1612e28f8197307a122c2cb859d0ad602442858166a687147c9a1584981fa04fac23c2350c91611628f983d0916065c2cb80ff2651072e0e5823ab087108c28594c0b08313d4c1fc423298160f604897c8b07705c448f41e98ba207a292ad255051560e62fb86b6b06f08540395835893e135ac19c32f081e0ddac18c03b249d60be16d8b9cb05b064c09b4fa3810a020c7d151c584ca47149fb51c99f223e047c18f8923923e2a93fc17124fe049ac15c08504be08fc8e35825832e147cc125829873e1672c13c25f052160961cf83a30b39608e3e48746b04301440f381e1303f19842ea581d8cae4f3ac0dca07140614c450852e981ca4ba2c0cc1c304e607fac0bd45d00a202f48ad5815840a032c09b5813830a0592c08c04f0241385670a8dd509aa3892c07c421067a0e12423c5e529aa1e2c4238624b01b4dd41bb81eb802600640f55655acaa19cac05c419081a15f2c04c6532f3d601e20c8678b00b018c03282b0b007197412a501587924052c00c5170a96143abffc0ff02695ff60c88136a57f1b0c95f57fb81be3fb403957f9880e10ca0f4c05f03d14de62699378afef108c1e857f593da13544f354638cca185ca3157ed8caa4b7abe5d6c32a795e0634291d30b85353e6a782f119e15cb618796c385ca0c82b08d1330919484eb0886468897112c90956039086221aacac3cf0a1955560c082f529e554f6a18920b2ae1549e3d58b70a9e7039c20591c6a787110c32d9493286e02941b0825b037a00da9bfc3eb27854cb626783dd2d86370a973c4d12fd94a362f685e521cd4906130955488ff20cc3fa85cb054611fa91fc655229147e60c1808b01e647e2910c06123d5483e01e80fb01ba04fcbe5924ea3670e1401a8202a22b05fc24d97a2a1cb105498550738812127c985500b81e201a40ca928c9ff70cf4a0585b307093f1e046827301a13dfe207832f06e93de607d816f027d3dbe1ec932c9e5715dc0ba957c8eaf00f43ab49a382ee04a24cfc32b131711e41a649778a3254f2488c89729e6244444b82af05b6228c4b5c3010e29259606f807292331ce49274911855e24444b288bb123248fc4b24919899a2314a82886b226e0324063856f12d62464470496b899a231406480c70ade2554037806d0a624394842896b12a216cc306491980da14c448c921c928316cc9c4491192220324063856f118a01bc036806b11c225943608977235a21ac89b88bb0a62487488a90a120163f1c4a0826d094225ac07c817d024e06e497349779316259647088bb118a14c4a9349119222238249dc14d2c052446013801d0242244445d491992764212488c97712220324063856f2a4e1b2c46284d300da4284035900b00de445425089651e56267c06e8171117e134c365887f04da24624cfc8c509a61b2c91049778192031c2b7889708c625da4ccc6af0d5a05349bf939a92331ba443a882d10d61ff4436880f08ba4df4898857d094e020c203920291db03e422f84a6855f0abc45544ada1ae17b486642af855e23844cf88ed095a2664462891911761abc4d188be934f0eec32349a3913a21fc9be82e505e204ec16888a2933f12b448c898b934e2312476c8c5123212b44d382af11da23824a0c06d00d64284154900a91db24644cc887f11da250417888a292833de44a048ed819212b406382af0ade1ab49cd42af855e1c4446286bf1232225c25688ed0dd221d44168999133d0abe48c88c5112e12b447689992b921afc36d86e910ea20b4435831713460b942be857f01ca262c3d78293055a0abcbc081f11ede05c492092589edf01bc0348f6f0bda3dfa4d1c6bf1ff523b636d88c509a623b44d14ffb8dd221d4416899f8afe065c1924999912e2314256899893170b6c4a048ed8d7e1aac35680c9017201bc03484cd13161ed47fd83b1076a115430793ad11da267c0ea92be9ff70d141b1898f133d269e26988ba933314ac4cc88bb0a5a22fa4ccc6ad12ef4e6c8394973852e0ab24b7c459094925ae2f6959492cb21fc15494912a0924ee03582a91ff5246648c88dc923f03740cc920f249d246625688c508ae1b544854911918a269c298852f1331242e4708531117512b636c84ad122224ec36c86dd0d5e) (ReplayFast.packedGroup 6 0x47dca7c8f19802e0dd278bcf1d1e6e3c641088f169e6f084c10d8fa69e3b3ecc7d68f1c9e6b5dc47b24f2faf8e28526c5d0171e5e3cd24dcc1cf295508367a1820d13723cdc7a1820d13723ce26a1cd4319ca0b9c6c54f45959a596c588420d9e86085c10c820d1e893cde1088f3687db0fb4280983eab8f0174a38c0ff024126761c385d493271974a38498d931a134426a899c931b26342698992ab8b10ac2c2559d88b2134423e548f89d64a2a9d4c363279a51b24dec3632d15247628f84eb27510306a37947f25f20304171889a922b26f4bdb40c18182247430e8914a623195c988503b811e0234a6448f78d5e1acc30140c1818223da4dfc4ef0de903064df80c1056926fe307948f0ded030649480c10186023404596a1060254e44dec6b3293126e6109821b043240ea47bc8f7011a4be44dc86150c3e26f4c1b89beaaff3e1c2e08f92a97315bc28b8512a933023c046864ea907183c37b5453806a00cc14e53c38cbe17529d5c5ab30cd4be6046808f25f14e3e330836d2b394e162ad92c2a6830f143234e15aea2322430b8c8a9bbb03e40bf8128805f1aa4017808d003e0224bdb945311f5375628591609a2b038406f8ecc953f0b8cabb4a8d9bb2075459749cd95ae31fc0e98b708b8f59ccb338bf28a9f0f8ca4c85ca89fb153c35d86bd09fa2ae22a7c6bb0d7a58d22a3c7cb100913f60ea8bce88eb1aec35e8dd1164e075462e437f8d720aec71d42a19baa1ae41508a810d72283c35e8a7308ea11e435d8a9f13b207549a084cd02261c042a38a970a9e2aa42e588390fca0b8c4fa837f27d605ac531809108560f8a1bfc6b9141e1aec54f8a9713b207542e582db147a20e44168831101a237438086a30dfe1a9c0cb987b06fe13042958581084e10ac53180a507fe4eac0b483bb09fa2a322a7c6b9022613349a086bd14e611e423a8a0f0a8e2a5c35d8a9f13b2075470a8aa50b42171c9c7883086ff1aa435c837f31020afca5c81a7046e03422a3c6b9141e1aec54f89d903aa23742a785471551153e35c86bb153e283c35e8a730b9611fc16f82e31072215c52889f50fca62540d597c927d6153c04883e314c5151e35c82bb0d761af476c8e9103c6557402f81e7006a4f0c1b742a19baa133435c86bd05422804abf8a03140e11e423a926b14225c642a38a050a561aa4911950310da571440789fb058613ea150c6bd05420b8c4f382db145e1a949c442a1af1a375423c847509aa345453c89cd14fe37741508a7c939b5e3468a89cd03aa11e4a1486c7143537763198ddc9a2b135423a84792f1a375468a9385153261741508a92a70b11d423c95c69c2b18cc70a4d15899a375423c97190a8e14ac9358475022662645478d1503560b7c5294d158e02520c2ce816b1a2a4e1453258999baa11e423a95c72f194e16213809102760f8c9c284fab12f59541bd578d9baa133408987010d761aa435e8a7b14da11e423a84d5152249ac550922310da203cb8c852b0a8e540c54395c509f628dc09d82e902ca06ac52557198e021a8c35384c1310a1652ae3c6c108fe571a9c7c6b90d762a7c2d0962b2e312ab69408f7e8a9f1bfc35286b911ba49ac55686490e02109c34085950b3a154c2a781a903564e3ca068a51046e5e3476358958d721c0434284270b3a06ac16f8a50b1270a8c95f54fb8356165a150c5a10d861b9ca7d886d054220cc2e351cda39a170ac48c26f04c23b52c47c1b1311b09840fc588ba50201e2c44c7cb0f81621e1f7836eb10b0e1c1c88ef2a9eb036c7bf83d729e9620e0be97a2b1033b8c1c58ed8b0ff31ac16f8d84b0fb038490045638ac61c4ac3dc6a30d4e06240c284c4b0f3283c0eb8a9eb0ef1ae415c8ed8af2b1354549534182261c049a0560189aa2a526eec6ff257937566ea89cd0d761ae4540862114f5375630786bb1baa37744e986131c2a27526eecdd50d7227626eac60f1baa18543108ddd1c2b1a8c35298769bbb1ae45524dd58d761ae454f8dd509aa186c6ee861b0d760e0c54d4ddd8d46133430786a51bba180c35d86b90d7a38542268b569bbb1c0435d83b72c0245742ce8a909bab183c35d86a50d461ae435e98791bba376430d8dd52f2a180a6eec60f0d4a1a8c35c86bd0c2a1884c3b8ddcb0f3183c35d86a50d461ae435e8b29165e184c59598778706180ac3ac4510d255e5635d86bd070637524cfc049133d5c0eb8197951531471607391c4abf30e0cafc58738cae61b2b7ec6d12df961c6328868cb0df421c7fe82a921a961b62d98648b0d706542b4586987764d8a99fc6bd267d619ec0c860cb0bb281c2d9985d0c920b8c4f6823330ad619616d8a06aefb0c041905109aefa4422c31d3b52b2161868dd91e6b0bb1b6c32b871513da617416e8a34b0bb0c04c2e585f806a07fac2ec2e11491616e33085d6aac355848cd585985c6281ac2bc2db14695ed6292836909191cbe17886c70c3625cc3979222a0ef063cbda50538db61812822c469068125ce0f889729e9f1aec93e83fb0cc251127a1d0451e9e3d0a822d045041e082c8295045a08a085483b585589d60dbac29c0df04361a0cc1358518af20672c27c06101be097c05a51ff8632098c8ff52559efa085492a51838d7a460a8bfc6c50a5a45fab49c0f902e25a4ab08c5272c215f3602697ccb09b015c9de584b9736))) (q (ReplayFast.packedGroup 6 0x32c38387091f3a15bc2b9858f1f0a0c640cf546584e63e2c0428f8d1f42018c12e80e7081a1a04a32476582fa018c15487650e9a48343c2801503f91d9600780110ec945ce34080e704ba09dc13a8f891f166284c538f8704ce45cc8fe58cf892a177c1c18f9500ce4982ad8c6812b6163367d0841707063e52950c573033d42ce0998109216549560988f80844b097c11f9255254208929adc17f02f605d47c08f8326b63e12a5cc4bb1f39454e2059152a27b44f4a5c9529881a3e62a5cc2650ae644f47cc8681269610d28a4d4b90ae11426c668f8904c20b2c2848195084a09d472683150e22072c7d086570e0a140c89d814f02aa4d848a480f71f023e142b484c9092a3e5c04384132a5163361658e4d228e195c10393630e0a14a4a5a528b9f1a0e649458f9f0422085c7c498cb90b63e1a945c0ef1f0a03c47cc8f8d07320e5c7cf8f9b0d0615ec4eb89d10d261c0c94557a58fd61f9c3b197a4b19305cc131882e84d30214134874cb18f10347d058c5832604cac61c2651f4163067c6821501ce09943408207051a08fc7c545338a6610d2c5fc03f316d62f60998f80b17706ecc5d8f86a9ab3e2c7c38f8d04a608fca6a58bb838e070c7c581cf1f1a094c11f8399071a3e7c2ec957f29ab085c56051f19f423e34077915b01de0e947c998bb082e01a40288f8729aa3e241d68f9b07564c2c7cc87cd240e1a0407391f10fd610cc21a8fdb0aea3e740c484231f8e4fec7c554d584125e5c2f687d323965352c5dc49531763e040c29288b177127cc5cc3ad1f3562de0708072b16b3e84c59c79f1f1962c63078371084e13341d7805322b962be0738683086949b61d68f9ea3fb08fc104828c8f3362847c481bb01ce1f5c3f3884b240e105c21a85330bbe080a299c41710a649b41bd87991f2e14cc8fe8f9cb15b51747c34781810a1e02c55cf8b27e23e0ac54c3ab1f3e19fc13784170bda629c983884b0ce5629e1088209041e3e7c7c38f15314262961d58f98b14309bc2f6841701ce1a043cf8f9f25fa3c541d692911f363e14aa0934bb1421fba983c5ed082e481c3c283770032534a97ec0e704de083cab6521181c605d49825175a2ea3e2c9838266a2eb10940ca8069281a03bc7c281712695402e05485e50422099c3c587bd062719fc2f282110182098497e8671081a10643838f991f3a06548ba8007036a3e2c13a900b1e2a01cc39d87a524220c4a8bac67f0bca0844130917503f21e143d182e105214c1633f85e504220984c5180112609628e130806528c962864108672a44f179447f9226a42f02c47cc879f1f2a6284c5192171f21628e0c081791f3a142c7c158a18cfe13241e9843325fa20843f752179f321e7c7ca816d242e3e0c0bb817b1f023e7425d8136a42f142c7ce817f242e3e0247fc003002223fab4ac087080e01da962d2c51f1d4d2e7c084bb27e51d9e3b38f80a3fb1024b4a884b0fae481c3f3837723fa0cac1e9934b1f255a561328681081219ca9fbc7070add4d2ec1f850b1f0605dc9a58f80a60b19cc98281f8a69709942049269a83e3e3a3ccc32f1f2e0cac7c9800900260ca43cf8f9f04ca1a04073840900ce1d4c3a892690fe21ef43cc83d30ce619d42ef85ed1f124fdc7ce983f0a0e4d2c7c393fb040e3e2a9fbc0e70d0210d413285750e123e6c7c883a304ee3c54a20922126ab08547c3479f84ca039c20480670f3e5a549fb821b0422085c78a8f891f0e4a4442d8f851f2205ccc5093f900261d4c3de9354b14309943e9882126a95a56b4a821b0422085c78a8f891f0e4a4442d8f8506323e42b4ac79f04ca1a0407395208f3f09943cf87d726a9507e0b698a11f0a4a740198109020e04dc7c18f8d092a05ec0bc8f9d1f2236ec18e941f1f2a02f405f94192d563e8418586810e0e15442ad96950a520f447cb8f7f25b21f4ac50c16f269e3e0ac4fc0f7253962768ad80210261626e33f8f8caf2f17b4195841706f9527e32d949e8f2b085c3ca4d6397220b741708c20997732ec6b182e71a01368667f8da105ce357a65cd79719720bc4689579785d60ba465344b199760bac1748ca8895312c425486b6896b12d425c91ba9e5f341cbcb8a529a0f3cbc5144cbf997e341ac4cd13519fd302e6058bf909aa2f5ac4ac0dd0331621ebfa89f4a4bb147492e4b9185be0b8c16d8b90a59f14a41fe504daa96412651582df13f53f6e8248fdb07b23e62824c3db07aa3e5a823d04d208e098c824504d84be09a48264e6d81c24b3c99d4e5d9d3639b474b978d1cb9620619593f8a52f1aec94b412d82e2127c096554188125502c3dc5550e25619e2068e18aff3037492757c79e263bf42f68eb4af1b127c150577180be0dbaa24c0d52891576e02c86bb0d7a576ab8cc3d5267659ce3f496678e920efab1ac7330f26089aaedc337310d560635c95daa6770f54bfc52998d761af40119298a44f09bc1098076a02f05dc8b587710ef604a499d813e9f4f1ae4ac04e618d720afc7304e1981c210d4931924e951b0a8423ac6b90d7a2a3423a84cf09a6319223aca8d0d723e9c23a4a8d8d761ae4546847509a238640ea8b4a951b1aec35c86bd099e134c5464fb389a22cda7d6cfad0bca179c77f4fad9d6e178c7564fa789a232127b2d22708653d0e20c91ec9e731ae415f8e3a9e6f1ae415b8ee29e3b) (q (ReplayFast.packedGroup 6 0x1dec8fa8f8103263e742bc819f24c30c647c651f580fa3e2403282d71f3207d4056816d04da1d343c282a903fa00548fa40ad85ae3e640fa812d1f2a01f47c48083015a3e0c0c5818d031e3e047c88f9d0eca126cc6b501785ae3e640fa807d1f12405c0418003001e3e0c0c5818d1f023e44aa8934ca02f060c7c282d71f3207d40f7807d1f1205b49308f9f042663e403b8f9d04da3e440c8818d1f023e0ca029259202e1ce2930cfa105ae3e640fa812d1f2a01f47c4806502da09bc3a68737134748043c1c38b1f25060e16b8f9903ea01f47c4816d030a060c0c392cb1f0107d607080e531cd07be0968f9500fa3e240f78f15073263547cf41ef8f0601f47c4826d03ea07bc7c898ef31c91e0e0968f9500fa3e243c18f9b24c23e4c1c58f9f0426268c00198f4a4c301f47c4806502da010490098f50e6607c43af882f0106003c7c1812703163e023c1c12d1f2a01f47c4816d072a64047cf412d9f420b5c7cc87831e2a01f47c48065025a3e040c28f8501ca10240c58f83010605b40c88f9104da1d3439b92070bda493c00483768f070b5c7cc8409025a3e040c58f83010605b403e8f8900ca06147c280e503223e44136874d240e064c7ce92611f361264a1c8fa0825b0b5c7cc840900fa3e240b687831f0a039409684a31f3a06540c792cb9f223e0ca02826d0552020c8fa5261875a0e8c7cf92cb1f2504b616b8f990f063e14072840900fa3e24032816d2a463e440c68f83010604b4930807d31e33e2443dc26f1f4104b616b8f990f063e1420480e526ba3c540968f9b00fa21ec7c4552385ae3e643c18f85081203949ae8f15025a3e6c03e8f8904da1d9443dc5e724d91e0e16b8f99081201f47c48783030606240c38f151f063e747c880e1094621ea096c2d71f32102403e8f89093e04b47c287830306061c78a8f831f22038443d412d85ae3e640b6812d0c171d8c3bc92e885af0b5c7c6412d80fa3e24096952331e10b5e3058f9f05ae3c5440f8f8500fa3e240b6821104c2038c1d48393073e3e6c7ca8f930bce0cacc0698f3082a1e2c7ce87d503260de424f8f808c170b5c1d58f1485af0b5c7cf860b1f22061c0c8818d032a3e147c094051f3a03741ce83911f263e5402095512a49182e7c6860b1f0206147c280dd03263e7416b8f9f00fa3e240b6820f063263dc0cf8577074e3e6ac7bc60b1f0206147c280dd03163e0c041807d1f1209b4032816d0eea63dc417460b80fa3e243059237841e3e32305c07d1f1205b4305911d81be3e3216bc07d1f12084cc7e80dd1f0a06140c181871f023e0c7c882a905ae48dc8b580070e7201e24d1c07d1f12084cc7c8f9d24b21ccc39b875f223a3e440c8818d1f023e0c24d9405134563f603e8f8931fa05b4c80d8ff1f4163d603e8f8900ca05b48f580831f06062c0c698f4b1ff084c1379226b1fb01f47c4821331ef63dc7d058fb8e664962c7cc07d1f1205b40c981951f02182c7c858f7815602cc03e8f8902da10647ce8193032a63d63b38f90b1e702cc03e8f890bce10540fd8f9d032606547c098f185523e42c75c0e301be639e7c2881f1e29548e0b68191031a06547c094052a463e72c6fc26531bd0b5e0c2818305ad63960c8818d05af63947c0407d85ae01f478a42d7b1e20b5c0c28f8501ba06447c898e7019601cc39d87a503fe60640dd8f8b31d63e1ac78c0cb007e62b27a1c5fd04010b5e7c08f4305ad63be8b5873924b163b6205922085af032c0ff8f85030e3e440c18f8331ce07140e182d71f153d0e7a18fa0b1d7429c7c64f43b1ce3d0a03ec0cb03fe02ec03e58e7819607fc01180bb22b6639ac74c4171f41639e78a80cb03fe06ecb2ecf87042a3e3216bc2d72cb9638e0ff8f888a8712648728543103a1f428f6c417081a3e541c78f989e8702ec06581ff303206ec7c58f87010a09ac8f68f4300fa3c528f6d8191f1609ac04280cb03fe06ec7c38023040a02ec8ad8f1531c647b47cf84170bfa3e52984c207261163968f28f82b1c73e8478a80dd1f22032c7c6867f0436458c3d1945d0e6e3df47c358e1b03202147c558df8cfe0a42805c06f01820344a0682771f163e247c68085036a635406f900b29ad5a561378213080a109420e84210cee3e747cc8f9701c25a5429b8434b117178cc45837a9e87061c0ca8f851e863e72c6ec191026563667c6825f30323e2ac58c40729b30cb41df528787323e7a8f8c32f06ed207e8ae802323e23e7c40f8f9531b23e6cc588f99073e4a44abf87833032080cb6494d4903f47c47cf881f25223e1c10b8f8c903f4a1c8f88f9f0f0601a4077881f1f3a06242128fa11f1a19fc7e38f8b25223e1c1298393047e1a44562481f9f021e0ca6c8f911f421c240be98d91f36126cc6f881f31b9637e41087831f421064a6c8f910e1209c48f88f9f1f1a19fc33a58dda05e636a3c1cf891f421e0c7c658db87263e623c1c7831f2a47c47cf867f04224a441c688479f0e55fc4234783a3e23e7c10898d91f3662c47cc839f1f260cac2f3826101de456c94880391f0e55fc0d88782b1b347c47cf83a91f320e5cc5a8f94a3e30e648f88f94a9b309dca6c915cb1af0e5c7cd58d58bca3e82c68c5df28ca3e641398f8b010a3e347d0806304ba510c134882f1042481c3ba98d10cee19fc7cf85fd31a70dec7ca58d1819e) (ReplayFast.packedGroup 6 0xcc3a887a5239614547c886011e2a207c7c291630cfe1a04c528f9e8c03151403281071f06020ca0f874d097e033c0198601260e3e52300c4bb070a177c03b4515819e02f403e82751f1606d4c4e94d31e2a14547ca4545897e033c05e81071f06042c084941f006602a4058817b02de05e47ce8f851f22207c13b8fa11e2a3e347c4820f0a2a55b47ca451580fa393480584bb1f3e45a41c244bf820e3e0c08581090066009c016807d1c9a50147c4851501a2034c7d085451f2e18047ca84bf1f0a03cc7c6867902f63e7425d8385242e45a47cf4679805a009c03e851501a212fc7c294191f423e34340840d01a650147c481071f06020c38f98a2897f18047ca8fa1005a009c03e851501a2034ca0281071f0605bc38f84bf08321034a918f9d1f323e342d984bb072244f4829927308a250fa25fc1071f0605bc38f8fa1005a009c03e851501a2034ca028f8900ca020ca0f8751104212fc33c471f8c023e542a28f971f4250147c481071f06020c084941f0bbe1794c078f9f1b760e2c1c883991f3a3e4c7cc90171e2912fe0838f8302de020ca0f802d004e01f428a80d101a650147c480650ea61fc43008f950a8a3e5c7d08109097e177c2f28665301e3e7c6dd83911f3a1e247cc44bfa80a3e2403281071f06020ca0f802d004e01f428a80d101a61d4441086011f2a15147cb8fa110fa042c08480331c9a1e047c586450ce61adcc4d84bf1f3e17e41c246019f4221f4016802700fa145406880d3280a3e240838f83283e17b420b86008a8b3e8443e802d004e01f428a80d101a650147c481071f06507c20985451f2a17b4300c6011f0a05bcc06460181a6207cab68f148a8b1c7c28a810b021200cc7268545070a1b6c30045458e3e1c1c7d08413005a009c03e851501a2034ca028f8900ca041c7c180830212507c24a8dbb1f3a05ec27b80b5103a151238fcfa1082600b4013807d0a2a0344069884d1f2250147c48065020e3e0c0418109283e03dc38f8f95134636ec18a8f9d058205ec8f094ba93473e8420983bb005a009c03e851501a2034c4268f91280a3e240838f830216507c07b89a322923e7238fcfa1280a3e242f6887d005a009c03e851501a2034ca028f89020e3e0ca0f840f301a05bc7c2881f0e3e3c524d1c065010605ec05a8771062a0b04a5d487da80a3e2443e8f9f13463e541cc8b43a46e3c524d1d4051f12268c7d04515a05e50147c48107021607d47cc8fa1083a107c20d8f950a2a268c5a1911d1e292d0e7c181f51f32106c7cb841f1f3a13dc20e8fa116860eac3034b439f1207d47cc841d1f2a17b45a1502f880a507c9348405280a3e2403281071f06020ca0f87510e9a472c9038fa1205e10847ca85ed23e200644d194d2a3e310141bb502f820e3e0ca028f891f2e3e842028083283e01943a987df0e9a1cdc903902f09ee3e742128f950bda47c2817c40507820cbc1968f951f260e341c58f151f3e084c92c487d84223e32426c1071f0605e4a028f89283e03dc013802d00fa3e8443e80d303ea03447cc841d083e3e547ce85ed0e1240bc4269806a05f07d47cc841f1f3a106c7cb84f70ee204fa43ecfa1020e3e0c0bc94051f120194041941f29f2548c05a874d103a481ca9d849510fa50e47ca487d892a041c7c18179004e00b403e84bb09663e747cd870910fa40bc27a84f71f323e5c93984c8aa77041c7c18083283e05e4a028f8900ca548c3a987df0ea22084c168f9d2aa217b42f28f951f3e603c1c88f9707163e6427b953b1f255546384941f300d548e08481070832105c2098f9d1f2a3e5c6dd980ea9f301f4a7c86df026d53e608581091c9a18062d986b68bff17fc30086b6a84f3e8420b85df010649a4391541f84ba00c40ff98f0a80b00c40ff5263815e507a8e1c575081607d43f8882308620f4c26484f526b615028ddcf8d1e2a15d420581f523763e4c1c58f9f1ee6498cc5751bb9e2a01042ba840b24c238628a9c07d0265405e030840b03ea470a254d1531c9a12d47ce81c5038e12a47cd85751f42070c7c5826b010a10340fa838b07323e4c78a8061202e502c23491bb097e3e040bf91c2a02f10342138f971fb6405c1969672a2a700d41c2980f1f2e3e848a98f890386071c3275153810e10947ce840503ea06bc032826f280a3e7c33e94271e2a207c7c2817522a5509e2f2826f042607e43c587f10f7a5a52a02c39507320e2c7cd8f151f26509c2ba832d2ce6475a9a6c40d04e21d32965c20f12c949fe257982ca0e71f547c991f51f2a1024839930b1f02125424c982d1f3949863408fa0a3eb3e4c2bd91f507323c547d080410d02619a8fac57b1f3e631cc57501783ea109c7cb8fdb080e10c24d1d8a71f190b5e020832b082e177c1bb87d50e7a3e3406f924e844f125409b418384d6089a096d4f906e902b61328f8c80fb0b5c7cc81f5025a3e5403e8f89015a102c7ce8193032a063c7c08f911f060aa40c18f1531f24794109916b1f3e1ce44d141efa4023e4a0c1c12d1f2a635c03e8f8905ae3e64056840b1f3a06547c881931f020aa40c48f85031e50140fa857b24c249fa056c2d71f3207d40c18f85015a3e440c8818d032a3e04a028f9d03de48ac7cd41efa02e3c5409683971f2902b616b8f9903ea07bc80b8f15015a060c7c2807d1f1201940b6826d016a))))) (q (q (q (ReplayFast.packedGroup 6 0x9dc7c8817d0ea61f7c0fe882f0eea033c03e83190446633cc68422382fa1254950856883fb001c7c180771f2a13d428588811f2d07be2118dd483d7009c016807d01a607d4068841f1f31043e01881eb1f12479c7c881eb1f123e34c75810b1f0205fc03b8f95094614ac0038f83021e00c410181ff2a2263420f5cf8d1f4263ac0858f8102fe01dc7ca84a3283e17b4c538143a6ea07ac1be412fa4da3c52003cfa1000e0446c758f8c800f01dc7ca841702223e240858f8102ee020c031941f0ea2472c7c698a70e3e534c78a800723d5049e3a8875323961f5497f81fc8223151401891e71f2204447cf85f700ee3e547d0841702163e040bb808300c6507c07b803300623e34c7581ff30321d2c0678f8b0eda0b140a184f52841044608580770276183cbe788f70c061ac4088407785f23c540f785df024e042c7c0941f025e3e241548f911f1e01dc054817102ee3e147c1831d27e23e2c7c681b5041e07e48f198fa80ef04bc7c48f8d05f23c5411181ef0bbe507cc75820f11fe01da097c2f91e2a088c0f7812702163e0403180310bfa60640ff8fa11f3e3e347c582770cfe63ac10d8f9102fa04bca2182e70f4a609a17cc1ef0bbe049c0858f810062207c7c2817105f60be47c842fb82163e0440f8f8502e2088c0f78027005a01f41c0839307324a2c7cc8f9f01a207d413b8fa11f1a4c147c442f985523e240ff946531b5088e1118f151f42089e1c995288447088c0f782271f3e086c7c642278bfa48dc7c44223844602ac92c42238446631c7cc4223880a03dc058810b1f021ccc3af8129092a07bc03e838f07223e6c7cf849b1f3a3e3410d8223089e15a42b793b729fa617426784d314e5088e39d87a50e66478c0558405024e009c016807d01a2088c7c482771f8e3e847c88f8b31be0b9c097422383de177c093810b1f02009c03e82a904ce3e44a068f8a83df042c7c080f70066088c1c2849505f23e641c98f15044e02c4055812923aa07ba113cf8d04460be47cc83931e2a0e447cf810b1f0201f4c75821b044e05c40be8f851f2250648058fa085f3042c7c0941f084e07d417c8f9d05f63c5428a80b102fa05dc7c88f831f1a14247c585fb07163e4c900873d0fe2498421983d3296a3f6a2ffc04103ea39b42198f9707a652d22fdcf1503ea3e7c7b9868304361cec3d2952130a5145617d8f1503ea631c11342fb8066088c1c282f91f3a12ac7cd849502163e0407b881f071a3e140b881290ed21fc48fa8f8c85f307d4213803304460e14235849502163e04031941f01ee14ac0bf840b044e3c5440f8399072e3e147cf8f9b098a166c8fb97a50f1215dc36c88d30c2e26c2113c03304460e1424a810b1f02507c07b8129044e47da111c10b1f02507c07b8405084a108420e8f9d1f2e3e640bf808703ea47dc20e8f9903ea042c7c08063080a10947ce817f283e10847cb8087105e1ccc24d8f9b07120e5c7c992011e29049e0858f8100c6507c07b8127080a1094210841d1f3a3e5c7cc8fa102fe021c0fa8753241a1fc424d8f9b07120e547c98f9f0cfa4cea093c12722d61ce41118f151f1a63ac9008f730c0107be1c381ee8447049c3b487f1103e0e4c1c683971f0a3e647cd90731f1904ae10792cb000e07da093c10b1f0201f417c8f91024e02a4058817f02e23e747c28f8d103e3c541118f89041e04ac17d8f9928323e8425fc39120163e7a095c10b1f0203dc24a812a85f73e34a0f803300fa0e142ef81fb1f421e2c34087f10f7a10d433b857327ed088e13b8222824f042c7c080f7024d0be60858f8101ee05f40934227a2d6000c48c4223805a009c03e80d102163e040188e4d02fe05c40bb8f9d1f0a3e0c9b5810d0bfe0802097cf8d02163e040be808500c6507c07b803304463e0c1138f97097e3e241548515025e1ee43a682fb05f2101c20887071f0a3e647ce814b22a11456202842528863e747d087bb24cd12fe72682231f06043408785ff0a89089e1118f83021e04340188e4d044e14547c442278842042c7c0817d283e03dc01981b5055204bc3cb822a825f1d8c3c2812f25a652ca111c10b1f0205f4172822301ee04ec113814309ea12fc7c491c9041e08449438f14897f507c0858f8102fa018c111813b097e510c4108fa10a8a177c2fe92fb1f3d15160188202897f10147d0841908263e747cb8ffb28161acc6dd422782163e040be808500c6507c3b787710e6e02d47d0840d1f320e1c1c983911f263c549b28f9e82173e847c6810b021200c472682271f1212fc7ca85158bfe080a25fc2271f1263ac25f8f15006204240858515020e3e0ca0f8031284e080a28ace4d04363e7c10185fb307112fe25f80bd2645089e113820f314e084478a92871f29089ec758545097e041c7c18083283e14547ce8419044e3c5438f8f950f06179494347838e3e3e5440f8f8500ca63ac3a887a50f023e2c13a8f9122c619fc943471fb1d617b4a7f8f87314262a47cc42278a8a01940838f830106507c3a692070ea2472c03e871f1f2a17b4a698019044e0df238fc545020e3e0c041941f0cf34884c7f80410c031e0c7cf4515b1d6507c01080310a2a103420b95231f323e542ef838707260e447c98f151f3e19fc9b288470e761e94422828d24e2189228ac06531d6151425f81071f06020c0858109283e) (ReplayFast.packedGroup 6 0x6433f8f9f07220e747ca8f93082e0cac020807324421ccc0c0817902e61f2c0878f9d1f063e141ba8f970b1e12540f7401984ba3e841398f8b04ee3e4406798eb015a3c542da98fb010a63ac0568f1500c201f43c987bf0fae20bcc648675030205e47c2870705e63e747c1858f0ada08aca9b84f5003255e47cb45b59f4209cc7c582771f2202b478a8417082610648f68f951f2e3e741c883871f3e3e4c9b287330e761e948b18f850b1e4c5c7c194b52a6e07bcc04844329fa63345ab4515807e085403987330f264fea162c0ad1e2a08547c381bb27fd04be0368f8d015a3c5403e82c51f3247ec7cb85151f2a04bc10a98ac8a2b0b147cc806d00fa107406880c107223e7a097c2c51f3201b47c680ad1e2a01f428a8f9d083e03447d0812f1f0e40eca204515881e021c7c698eb015a3c547d0826526b61c8c91085df007e51047c342e78a2a3e3a162c06d00fa0b147cf80c101a20b9c7cf98b507023e52162cf8d015a3c541628f95081216d42ef8fa104ca1a0429981e5042a3e1c3cc867283cb63ac0568f15316e00e40048041007e214c7c98f870fa617440dd87a503ca08f414645338d0210240568f1531d61ccc39e87cb0fe214ca2dacf8d015a3c54a208f87007e0854c5b873b0f4a63047d0426984be09a2162c5fd058915167c882a924a91456931817f1f0114260208e6c89530e2c7c980ad1e2a4d6c80b433f815a496478a431380a6456a113d4b91f0107d601b8335067a089c7c940ad9f420c4c7cf80c100d2001c05685e50bc63e247ca83931f3207d4206867d067e3e1c02881bb006e0ca419a833d1f265c647cb433f86263e7c05685df0bc63e541c98f990cfa10340fa85e51f12081c7c5826b103e3e141cb8f9b0af610d43f787a51f1a085c134c23f051902b619f8f99015a3e541348f8931523e32134c269040e3e2c1898f9f2ab63e341298f87042e08fc5614269815a3e5420b83131f3e0cfc7cc839f1f260cac1bb920700ce030440f8f8500d2001c03e8607095201440dd80370b6a54cc7c0981910b605c47c68f8b1f2263ac13444a9862602b4303833f1f320e7cb649819095112d6132874c89530c4c7cf833f1f320e7cabf94d4867f02b47ca831331663e7a113d33b1f2d02b61898f9f018201a400380ad1f1a084410b8f891f0e01440dd8037066a0cfcc1040ad9f1a02b47c498bb103e3e148f38f9102e60c641c98f99081a0c4c7cf867f1f321a4447a88f3238902b60568f9d08320c4c7cf881f1f0a48447c640ad86263e7c056881f1f0a089c058817302de3e447c1989b22e9089e1898f9f1f1a63ac113930486270c4c7c698c307563e640fa881f1f0a049c7c098b905f710240b8849f05f6004c78e437d800e454a189c3991f290bee0b8849f02590be620492c885cf3e3434198eb040206ec0e18f870f2a3e2a162c4a91e8507f62128e4d1f1a07f41c284b50405088e0fa827704e63e447c58fa102fa02149a641fd83ea0ca419a833d1f263e5c2038fa10d025c620fdc20f31d61cdc92c41eb9f26010421384cd041e01c49308e6d1f2e0ee439e87f1041e0984c75980f0716125483991c31f0a3e7425d81b5258a3e420dacf8102fa1d9a0a5c26531d6556c7c498a72ad9050e2d685da825f00fc13298eb2ada01cc7c4873300da1e4c03e826527f655b47c58fc71f11049e003807d0261044632b825a821f104c3e58f7f092a019c0438f8d000e01f4c75882f02fa62f2085c175286901de1c38f9300820e447cf80c1083a01bc213807d01a2034ca0c8f8d00e63e1433f87330e761f5c3d2831322c63e42016c7790e6e5fe2003c0771f2a63a47d08f8d00ee3e540fe8f890bda043c7ce800703d6049c0858f81283e009c01698a7028605c47c2881f26d23c5497e8f98800f049c0fe8f8900ee3e540858f81283e001c0888fa10bda1d947c882751f1a3e2cc53917304ce3e643c587d528765e5c7cb856b1f25001e7d080071f06043c7ce850b1f2e13d409381fd1f1201dc7ca85ed0fb1049e08880771f2a042c7c0849f1f3612540fe8f89021e3e740038f83004e00b409381711f0a207c78a8fa1025e4da47cc92fd1f1904be2c680cf02964582093c1fd1f1201dc7ca81fb1f22049c13a8f8d1f163e8404281b50bda629ca6b4127892a049c1118fa0824f042c7c081fd1f12049c0fd8f9100ee3e5424f8f9b00c6507c3a68737058a0b9c7c6820f042204ba173c1fd1f12001c7c1810b1f02018ca0f80310f023e2c9f793f1047a0c5c8e38f8c858b07c42f39259025d049e24a812683f7042c7c0849503fa3e2415481279f4207ec0fe8f8900ee3e540858f8100c6507c2f68127044701dc7ca81fd1f1217b40878f9d000e3e0c013802d00fa021404388d31f163e5c211850b01a25d0c32295ba83f707f47c4810f1f3a001c7c180771f2a01f406781fb010a021c7c58f970a163e842b886450bda56ec46941fb9f1a07f47c4810b1f02018ca0f874d0f0a3e8403b8f95283e17b4c5381fa83fb043c7ce80771f2a042c7c08063283e01f4a0280cf04e609dc7c58f911f1a02140be98eb0ea61f7c0fe82231f0a0b1424a849f0ad216347cd42c58a8a177c0858f8100c650147c698eb283e09cc7c5808504ee3e440be874d240e01dcc694223a80a15140878f9d04e63e2c042941f1f1a63ac0858f8100c6)) (q (ReplayFast.packedGroup 6 0x537a299c66304b514166038bf708562f1225fd79514dd12e60478423285d12d62209158895314b46fd43ff9bc614c4700437d9c065c1470842f385e62a5c53984cf15010cfe0c796fa85e70bccb8d8a6a85e7135453342ed85b628b2173c6110b425e0216bc35d1c450b16c2c89ed12820a32154c45d2e6d0a36c328a3484571d6408d422787764e82112c0fd2499088e31994da83fb1344b0341fb994a0b6c60a41f78d461c120fac34525cd07be16e8c28836b4e6cba790772d6d052e0d18155026e5f3a095c1950add049e32b82330c99043e1e4932681eb198c1ff40c381c612d205ccd071e5e0bac1788a2a815b0634be2407d81ca4cd203bc0592f59006632a936280230fbca22400780223e24c6c8006802321ec003c019000e004403b98c7283100467c680ad1e2a083c0088f8880ef001c056801901ea3e14c748f95017a3c5403e8f8900ee3e8203ec019017a62b40568f151f1a006406980bd00fa3df4399873b0f261e9405c8f8b214e030c7c840b98e761e9439987d71f1a001cc748f950032034c10385df0bfa3e847cf867f31be458c18b8f912d561c1c33840119f1a001c0568f1526aa006405e80ad1e2a3e3410d8f9f298e63a47ca4007802202e47c48007015a3c5442d965c800f049c7c08007036a006400381f50e661e4c0938f8102ee3e0c00880b91f123e3406980bd015a3c5403e810f1f16030cc65410f834e4fc2061c1b30449001e00880b91f12001c00c80d3015a3c5403081ef23d5001e003807d1c9a021404380831f163e5c7c181c305964fbc89d86570a0a1c1205cc011024e3e040568f15021e1ce43bd8f8f01720c5c18e81fa817302b478a807d01723e1c0d8801901a602f4008814b021e1ccc8f181f70f263e341128f8b03f2049c7c0812b27e244640bb8f82817300440938f81015a3c5405c8317021e1ce4061877b03f73e140b89894821f052c0fa40c3863a3e3a05ccf8d029600440938f81003202b478a812b018605c47c2941903ea1ccc39e91e30fe202e40878f94817300640938f8102e23e14a0c817f1f3a05dc7c1814b017e02e405b80ad1e2a001c726936b03f63e4c93085fe83f7017c19a8037035e459c0fc84b90bbe4b520fac01901a60cfa061c14b0032034c05680c31e29052e0568b428257021404198aa80233e3400c80d3015a3c5403081271f023e440be80110e9a1e14417873302963e24154812a829702b478a814b03df00fc7c381bb003202f40ff414b824e3e047c8817d015a3c54030801901a600444178733017a51740a58f8680233e440938f81003202f4042800300223e2c0f78f87037a07ec0fa873323c607f4a2e8f8883fb0aa40fb41fb803202f40568f15041e638a0fac01901a602b40398f1483df049c7c08f91015a3c5410a98e11f120aa447241eb8b1a07ba0a5c0ad1e2a085400c80d300e504ce39c9200825f134c26a8d78803304bc7ca814b03ea006421282e71f3900660978f95015a3c547c680191f12083c0fa81fd1f0205f47c8807d00de3e840998f990d0250347c581eb04c263ac0fd87330e76478c3d28267051a47f42ef823d1f0e46fc1c241fd83d60df20fdc0ad1e2a3e3400c8f89041e63ac92c41eb825e3e541c181fb1f2207d40998f99029604bc7ca80ad1e2a3e3400c8f89041e63ac03e81fd1f0205fc7ce84ab1f363e8480592591f3e0e2c0f541fd82663e640978f95015a12cc25d8f9b23763e720fdc1f5025e3e540be8181044d07d60998f99029604bc7ca806f1f1a00647c48261015a3c5410798eb000e01f40fd8f8b03ea3e4c02081e524421ccc043801123c63e5c0fb8421281a15120fac14b1f1a00647c48261015a3c5410798eb00c207d43a68fa103fa177c47f41fd825e3e5400c8f890716234c2f28f9e83f7052c7c680191f1209840568f1531d60184042874d03eb02b478a8f8d003207ec7c441e5808262da0dac1711f0904ce0998f97010e3e840978f95083a052c7c680191f1209840568f15041e63ac03e839103f619e47cf87a3109619fc2f2900b31be19dc1768f9082673e840a5812f1f2a3e3400c8f8904c202b478a820f31d607947c88133301e0e447cf81b5244e12ec0c08f9c8267006403e812f1f2a3e347d081e51f223e2413080ad1e2a083cc758007070604cc0da41e5825e3e5420e814b015a3c547c680191f12083c03e84be829704bc7ca806f1f1a00647c48261015a3c5410798eb00fa101409381b51f2250347c598c71f323e841c38f93008201cc1c887331f3e478c2f28266825f3e840568f151f1a00647c48261041e63acab6410fa5fa3e82061c06124a500660978fa11f1a00647cc8681081a09cc7c5808504ee3e4412e80c300da63ac0568f15000e01f428a8f870376043c0a58f9503ca3e740fe85df070604cc7c0817d28c907960568f1500c2001c0c098ed105e00e43f381f48297052c2ef955a82971e7c7cf86810a660792087c0ad1e2a3e34097825d04e63e2c00c8f99010a086c7cf814b1f2a0b14087414b8bfa12a40fe8f9c821f3e4c0568f151f1a63ac09782731f1614547c380191f320cacaad80ad1e2a0184003807d0bbe214c098920704463e0200cc12f04e63e2c7d08f8d31d602b478a85151f0e006410d8f9f07220e747ca8f9305ae052a00cc2731f16021413b8f911f420974c7580ad1e2a) (q (ReplayFast.packedGroup 6 0x197c7c45257803a00a49b39256a75f148c9d753b18d7a147c9df539f857622ac0d5832711553f9e28c93b096b3082c7f344ed96b213b43569544a73713a4b755391a3c61ccc965538b88120dd29bfc4f5027d440e330933e9fd7128c7f55005a20640129bac4d30f7914ce0528532a6e319849e7536f8152493a8ead1d511914db60ba819aa6d7122cbc8535d8dae1be29adc4e909e224429acc5a12da115462a8941a9e2b169c78a5355842a3d32801d10320054d362d086110b854cd628f948ea663069cbbc532784720b52990c657273e4e8a0e5c6b7059a072a98bc3bb22614c1e93f97fd2b0d4c161af93c2937f18ec4df45d98c761bd435585d8a5ff149c24951798d561ab42779178a5fb2fe43978b86a5f716c40dd85d6a5ab5f649a952d389aa2daa4e6c4b90c8d21461eb88508b8f171c4e650c98cfa1a0c864521381165662638cc71242631ca964d2c91f7a039c7d752c981b2036c85752c581de0c9a95fc2db172940de81b857b22453c763898314825b0f6c023832b05f262241a740139e3a004c0964fa58102021c7d252038106480a283c50708460d0295bcc09050236a2950c41706f519de20682650d0219da904c7610f860d3a883c51f092512468998490a20b0cac9045103a20a128c24d9102a20b441424f9106a413019c20b9208a51711e42a3435188f201241a84ff589323fd2237c46f08da00da943d0fb0d0242c293ac663096949c638a8570a15b0c648f94ff189a2135459a4da7a15a127c7f84d9f9b3e5d246d3526d881a1a0421a52698c764aa27eec4871fb9499e02b81e69373184c4dc92be88a7114c34752638cae16ec930c2310c914976c778128a4ab01cc715803d000d494e11992a4a49b13445385237a0e64dc49a45227810649d2912c49b1191485e31f839522a93fb606f821b1fda4d92909cc870a7231aa6f4cde91c35484631e9870a41f0c04167520da41a40c42ba9034a41b15dc81a51fd83a607545bd51f580a60dba3efc46909891e0e880928d210d190609d878323fa1f7c35286411ed5448620695b08fbf04ec3c1851d0fbe47d432450bfa24219fc85f5201861a5a6c9e451fd8a3a144c358864e8f0714743c183cd0a261ac4338864723eb195c39492292d7147c618690cea3db058c0b5851d2f5d47ae8b688c8a3c3021412f874ca003126424d9000a3a30f2400c470f8d9214bc38751cb88561a228e4c6330d19471e26a919ea38b1b0c30d86e69eaf18bc7ab51c3a0b642c41049082a3770d7c0a151b1ab52583a4cec391133946ae2648341098d40ce23093d2a04719942fd501fa046407c33f9032a0471a0c33e90229a43347426a8d209b43094c103820c997332e46d051a98d1a463e1d5868ea3070424c6e517b85e248728bac2f1234d45ce63682db1a7934a616d8d289c2736ac7094f9182de3e425e2c5b31789299e3088a66a2d305bc9075159808200b217dc0e505f5454e0729540a2931b2cb165147810a613a7b9c0df1ee544f60c49330a23b19449094f9b81963e6a88cc20f28654396207936ea14f0f54c58478380d21e0a839c4092615414e12691a89ac708f46b1502f8b66414a2dbc5b7308d405e06a98309c5700ec715500b88364dfa7fdc49921c93f6e32e825a9f8f14649c84fa38ca64c822b1c6dd0ac53e8632893629f3f02047d1414f8316053a7cec0692fc13e6e18196e49f331334a984f978ca21a3a1e1c51b0785026e04d95849f2b078c0f381bd28d10cfe285833e9f27016c8d54f9181ae066a464c17711913cb61208f2c9f1f0634a064f8d83021c24a334f8b8a3e13b42ca4f8986be0ff27c3c3ab074a50da7c2c27704093e0e1a484d530c53e062be84f9084e0eec967431b863645ea7bed5b50dd53d0e2d0970b0c2257442b64f2f8a62539278ac5a10b525b2a736c1a7064d25ce36889728ffb196431c98748f7b4894a8244a78cba1ef412d411988b21b1426a86e912b621b443588750fea1ff4416959d1b86129c476857d009205c408c80e50eb24ada726c3b925aa0eda711c6352909388633295bf2b813846a4886e49c0750943734dfb8a46463a187c665061d378e29194fa9bab147c9c54dbb8b425bf26bcc3492c0e57442e145619aca03442b08e249acb157c3894d07a6b20f340688c078aba49725e2d3630c9e195c8a3429d82120a725cfc44d09e52d0e2d6835f2759299e2d095c12c0640724d8d4810d090b9e33282e6934714942464919898e03fcbaa48ff8cca50c4b0185f091ef606447ac20504ee0b3a479c2390399239627693c69103148c2ce487d868a5a0a43dc2df13b9050e329814290a70b6c5cf484d881210ca423c047069a608c04a481f8b3e19223efc10f0d624052300c0670c011f6626995048f7b078c0f3865d24911eee16d8b008f73359464b479f88124d723ccc17103351e5e36d987a8bbb0d7c2ee479584ee4c6a3c5c1712a251e1631c95588f0703bca5240ab89ae201440387cb0ef20dd405880ab0335151e20a857709320dd42a384d68f0313241d8876788360f42016c02d1e551d9697491d125b91c9e07d87568e47016c02b81688e3f4db47bf46938cba460a33ccca1196519d66d58e208a9b153492e46718caa5382300d881082e1c9a2ffc65d293d17ee21586848bef20cc3d491b10b8916d632e86928adb0d242e145458706) (ReplayFast.packedGroup 6 0xb6c1718b9a95b32b041718ad8a8b703fcc625443820251626edc55501a12c4e5898b1496572cac30d8ddaa883015c02d816a962b5a9458a4b1385be2c4c311861b1b4550eeb008a70a87348a42ce844f24c950d632997e8a8671ba443687f50f52572c1524b2b9656185c5964b1595b6185c56e4b1396262c52a17c60f283d45fe330917e9627185c58947bb8f762b72648d7011921509e05e80cf08a93fc626493a0964b3fc459254258c1e3e8a8ccd19908a936ce26a84d11b6550861038648980b30141718c94a83f0d8c7d14d858c1e5562696cd2d09a634c2097c12f1b0a13446be541b8d66506a9e6c369279a5ed2a0dd6f10bad506630794da87870f0c2b752d5a5aa29eaa06c2d905be30aaa05c2df2c91501654884d514d94fee1aa8feea7ef145c38253d38a6245f26ffc021014d37a66f48dfe9913188430d96511911051e0d1851d028e5272603c469180d12fe25f861b0c26274a559d3d305b60b8c55953d395960b7455753c381765bb2027c3650772013c24953b3887e1144068539fa766220a9cac3451b854e4e28687010d6d3746b9c8dd0964b2c942698b26a17309c413290b8a6e70b7c5694ae195c20b7c58b5371831e144a933c25524ce095a9b4c021014247b29add845091d4c86360852f22f94c7e50084d114054a1e0ca80d09b3f18746cf41198a6204626cfd2871b3d4c4e54a84d314fd4b562688a6ca563323c6afc2db1abd4a1e16f93e88a9315241e6850c9c2f385c3118b46a0674a1c87744df89be40ca875c3cf0c8d436e28e93d08f1700fc3c544e78ca24d4c38a87190d5e1aac27382d0a1b31af429393c48f7b134c3de4fbb830a04da7dbd0db1f760f5c1ea8fb69f7743641ed8fbaa1b73ef487583d921b549ce47d90e2805300a40b452578aaa155c909c3031fc548060a69320831b0634b53514b8ac6452a4e6c54b2b91007600e89cc8923007424851fb803a484a8fcc01d2fb53e4e00e8f92a3630074900517f803a46c2683c01d1a0d3e3e00e8f8e8ac300742b044b9803a12e28a5c01d25a944d600e91fa80ef007403b5133803a5c522d7c01d0b5d389600e8e24a23b0074b08511b803a5ad2871c01d2fb1428e00e91f8a12b0074be14f3b803a3cea81fc01d26253fbe00e979c889300742244fe3803a5dda7ccc01d24e53d3600e969a9e7f0074b514e37803a516a6f7c01d2949257e00e940c92b700749b94955803a4da2068c01d01a100de00e803692a700748994949846625224a8d38904661acc355931f05aa0cfc389494d87aa45f24a4c4570e2524ee29193c49263217c9c447bd8a5a1ef2488c55b2c41225e2a58551112e1c6435697e727e26002184c5a10d9e0c22485c69b0ad9238633192de91bb0d249da88272dd255aa34bc3491f061a5434b947b0b85235eb26959091a3075430a94ec88970074bb4945129261a94351865b0e2a4474117868f08961c4a465c5292fd9231633180a504b1115e98f84572fcd22fe26886e49177007473697da916700c4b1248ad8d5a141c389489d92765d3a237c01d08de565401b48978d561542446c6b710bf007495845518a961c4a273c33f0c8d115e2dc97f686b3146c95c406f89a645f2036c85f0bf501ae32a914b271901a62a58596805337bc0b5402786b2268a00ec01d004e00a4273941b0a565f7c3078551113a223447091252e0e5b9c36688d111ae3884465401d80520074013806d00d601a444b88bb111a449479f806f08ae127c7f18f2303aa0864465863b1fdd115e0138029224a3cfc4468457003a01b40348f4d29de410c10c863b214501be00e802700de01b4034903f1e92075410c88cb0c76425222bd35b004d00a601384570a565fbc488401d804e007401481e7115a5b9c48848ad804e00a400e81e726e20782455c32b0699009e013888c90530aec3e742afa1c6420c2f690fa819355ac295871280570f5427c402785764e7c15780270e021c0c46288ab019200ac414911b112e22cc46e84d50a52147445683d1117e116c485832305ca227489a939510da21ac2cf87f50f5e48c4b5d83491e7e232c3179514921722fc462819724fa227426a913510da21d43fa882d246251d42c244cb89a645fa013c027273e0abc88d89108767082471b4027a73e23144558f99032e009c265882907660c04b62894912a614ac4ad86c3291625421d9c197118a242c295894912a60ecc4aa490b832e23149cb894912a625544a686c10a5e256a414d39f1221132e9cf89110996009c4558f99032e4e7c46288dd1166238436396c712b5132e0138f99032e4e7c46286cd0e0e2374459895b0a56242c2979397117d009e7cc8197273e231401388dd116623841d9852b121614bc44e88bf08d2132a1d9c6c112b5031e0f8861927c1009e46e88ab1f32065c9cf895f063a24c448888c509aa0324063806f00da01a4013801d00521b74bf98717227614ac4ad857f0d2e209c41493930fea21bc089847b0dd605a41a2860f041a0ecc9b383f90e09257e036806912be26b27ccc8ab273e23140638027003a2444b7a812105762374459889d1f324f0c47097f32d2e44ea4afc01d0052495c0f0493192be24c2451c6570c91132e037806b09964e5c36f88a30e5e23429e1d13510da203c037806b02ca04eca2588bf208211a4451872f0e62234429595109f13)))) (q (q (ReplayFast.packedGroup 6 0x58ce91483b696972d2c4fa562f8cb218e495e54c9a952141ca64562d874a100ab14d29304ad589605d969cac33014c8ae98289ea7107c38c4f49a0e23d241048f52ac234ecc347560f8c1e40bc5a7531b878a03426aacab7158a17ec55f424b8506092a4a4c233263625226a0c3bb265934de6aa8d37099e3502b04c6db29521c548c2986aac0f25cc1729352a91f1b6ca5496050e2a180c0ca948e96232c445838b0f0d2e2c226a9c30329152f162d98bc52bf1349e6a98d271ab61a5c69a560383e23522280c6db0cae14049b156018db6195c9b194a90e2a108c1828568abeb065c19345018a021c12ae9d5d3146946162d9838108462f14add4dd5affa04dc0c2832488bf117c8c24db7a6aa37526dacdb51b6d579eb048dd8aba7134c518559da766597aaa3c3630285537e1e893a096975ccc4f641c7840660640e397e6964b2c945a58b3b099e2cba593cb47163e2c9cb8e88d69b6b133c6da4e038506380a036c06d2b893e6e7cd942ca92311043b346df8dbe0e0ca485189b0e652a4a45822f23114d56bae8e4ca3db47b438a531b8d565f9a8c4c55706151c6e11d91890196033c938871aa4675ebc89d818f0e310d961b28fe68c97192432585b907a10f2e1e58646a3db4c6c38950eb9eaa023442f90eb006d140628087129b8f16842f843fdab3a0ff269dc4f9225e116c6e347958db652a43ca87149a5b34b426884d51a754656aa394dea27f195489f4e1d8b665812707d231177538361a495d30ad915362a680d099a7334c5544dfda69e05926a1c525257134361ce859c88db11b417882eb1a1111b664e82e919610d4e1a98655078e110496743cf829a147423683cf0a25328650d8a19144a288c50b8a211e86287a4d9c0cf232919e66a1867905e2328468649a59c1e37f23eec6810fb9265e9198e0c931b26344cb89b3099e2692709d427076135a66b4850e9c1f0ffc707852d1bed37f61ff8e1c9b575acc37446759b5619d4709852d1bf9476eb5986e6a1d3530432350c5a3da0c9283ac21b21894146c0c9808a087410c2f285e721d1410e83e85e321113d56324864b011e217a7a0d0431eaa3d041079050a08741d49aa9042a18f035c8ed4f17807a00ec0034d8b883e165a0d0cd8b03423c5a85fc65f2689387e85f912b218e1a0488f44a9894643a21bec4a91bda387c29c837c89535c14254837c8f43033c3d04315832a04ac06783148d135b8434455d181e611526bec5312a6132966b883491af9242e64f8ca5194e1a5c64e40698a2e01a223fc90b08fd477621585fb2b8a55ac344980b04ca05d48ee55cb89a2235a248c1df09210966046808904b1572661995bf85b63422adad5e7187146c633097669b5f42548d880369b5b36bc2698dacab63038492754d3a9a631642698c5cab3b603c1d84c1385be304aaccc34502264bfaacaca4309aa2922ac8ca0109aa281a5bfd62f16fe303a43dc2e110f55616549957f8856297a5f0c28117c12e9e1418ba6aaf318fc87c45af823e04742d7556d83e230fa8d8c149031a46c2aa8c20f2155551617189eeaa83317446b8c4c96cf596c7a281d316cd54ee0729692aa6704dc9f997ff3025532e02094ca9edf03547b75273860249ca34bc4d50d2d49b6073926caa631b247104f2d81aa3cb2986c0e52619544e07295128f3f03743cf51798c5e5b3a2a2c62f0a893f7631d917886730ce47ee513d81e644f27d2c0831f4954a62039718829705740a55523882e622a890c26522414bbe30f95be9edf011c7b74d07807a4bba234c4691a0d388630f8e20aa43010438f551581c6632203ec17500f9150e20a85429e9f03ac7a7530d88124c32a89c17530a149061079240a053194c81455118cae5e7a88dd6a1223553fe16c89fa96ff0b8c5bf54fb945e134451854f980ba0dbaa77c6df070611842709754a9db13342ce82f2a9c3318c16d8d34a8f72acc311947a985b0b741718c2ca1934a441934ab5956a5ab285fd0c9217d4afe95f8b6b05ba309295fc2e3257d502ea05966d2c91537e6b086131ab52c0658086211ab5535e52794b185be2832a06d19f27724acca254c41a81a57d4620540d85b252c26cbcd9705be31fa689d40d1a260b6c61e54d5ae762a420a3c0bb028d493609b97fd030a0c8a6ebc9d70c422a72596cdd70c422cb2669d24d14fd334656b84d515a132ee6688cbb19a5334626a84d319a133d667a84d519ad4f3632f93cc982b305426a8c10a9a713542688c6a95db33ec3108aeca98f107c78e4de59bca11eaa5dc6c50d8e337a961c35d080537a6303958f0c0a0e1cba5449386ca016c2494de19bc237a22b2c565258552e663f84d518bd33e636386c319f152ce16d82df1a2532ee2688cdc896312c465d54a58c2629ea6f5ce6d22953746b0c8dd098331b1c60c43ff87fe14bc6f5549f85c60b746154ddf9bbe135470e5215ac523182606c527274d2e8690a8ba096fb2df416e82db16c52df65be82e318194e9e36f838309c2118448c93a6a923301c23497752c652e6e67b84d519b52dce5cd8c2b05ba2dca6b1c0bd0176069c18a832497232e446b197bd16cd3e3620c8f8ca91f0e042b4469186064ecc34845458dbe15129cec2bb273951eea3d82e3305d520660d82db195551ee5bb82dd185951d65c682dd1955519e9188c78a8cb1a2c1c386069737) (q (ReplayFast.packedGroup 6 0x7ec1228ced09f6168c91182a910ea20b437190d9057630345a581472d5e159cab5905d100707545bb41478a4e118c0a3814d1ad10aa6911886d0f5220cc2e38b71170e172caee8b99068a044c97f8fe7304a13845f386b505522f6a2d1cad92cd2168c48a8bbe8b47488c439872b13de5c4c2d282e321b2322a27dcced03f613ecb95922315b221b455782e3159e2b5c34b8ad089f733b40fd84fb2cd2168cb9388030d2e59f22d1cbf9178e1a5c5eb44fb83f633b412283170d822ae427d82e303a645142cf8903189a311ca3185a318a60a0c91781ed2bf20464624490385c61b04911886d05ba21cc3958833164e317461285a318c6169614191ca8b4718cc3288d512cb513ee0fd922310da21d441688330d821b8c27d81970576621c4f28b27179a2dacae281d517a618cc82f44fba44621b443a882d101e1fd441986c109f62c9c5b48bbd120a240c16d81d5253e13545c985f70b4616940898117022a410400d8bbb0ee2503227dd22310d644dc436880f10661b045e68b6b1706242448382db03aa4a7c5ca85f70b961a6c2d185a5022601248208bcb0a5e5f5427d82f72d812c9e7c183490b8e172a55cd40513de2454a4f82e318fe317cb6d8c8b1f4219441dd8d5126f6592a557c833156e2abc55c847f869211fa56dc6e705c6560a48ac2e3189d210e37195a6848b07ec3718915048a43645ab4245922a07ec67688430d7a5cac9118ad910e6149c3958b2705c62b6c5678ad7243209148e593c515b92c9e86c8cf4908707ec5938915244621cc42186bd03f61b8c15d8bcf0a4e306c5b181d31809306e37181d5180b417c9e2863e96c72dd45b18dbb0cca4f145bb4bcfaa8a2822593d66923fa4864602491583f624546448ad90c26306a48acced2d6607ec48a9143179e34342e38b2709aa33441718ab89a1b172c9f292151bbe488c43682e30bee11e45e84b278b8e074c0ea92d2922b07ec67696b30dca21cc3958d0d164e2accb95891519ea0b8c56e8adb20462b3a67acac5158619946aa49158dc624543288cf51b0b0aec1904d51829a57fc7b5852b0d5256da6a2cf850649343637182bb06423e148e18e27075a26b267ac2ff05fa5842676c6e31051335e102827706413326a2994b699873b8c3824cbb8116023c2884c7385e2540a5f9c2e3263d2f3ea5c82e3179e2fca60dcac305c62b6a5dbd66318c12e366c5859c963b0b6461945af8d6216bcc124afb8bb60e942eb47858a4e008408f80288e5b37fcaf9442d85b60db617189e086cf06ac291949c86b70e8468641fb83f60bd6329933e83f70bd46c286bb0ca6556497c81430b5a0d149d7896906ce5dbc930878503f60d6c1b684cd085a32ea1b6c6eb2d722bea1adccd719ea1cb467641fba9020d6c911886d0fea0db41ee81fa86db330c6638cc909aa48c21b3c2f516fa0d9c37182b720a25a5455a436782860db4c04823925f20c041b3835721292bd62d68ff12b750db617a8143068a4ebc3c2836d1b0a0d6c6c2922310d644dc17a8143275e25a43c2836d0b5a4be43298b1d1eae0d9c1ab909505ca50c4a818cf30a5e33aa1b6cc1b05c62e321adcb9b19ee333c1ee86ea85eb050c1a2835b2ede4ebc17a86c71b0a1b9c3c2836d0f760b6c57a4b1984723cea1adc2f506b62aca57dc86d0fea5f04b5283dd28cd0d6e4b48d850d8e1e149d786e702860d142d692f905ea2c741ad8afb2fea0b8c1b6cadd159e0f7456b435b8a4e0db41ad8fef006e122c0a496d495f721b43fa8b1915f65d1c17183dd157d2bee43687f52f820f7456e4af595f60f7457a49698d76194c7b5453b873a575a17ad5472d6a2edc3c28c732b365adc33085ad02864984bb792f92ab250ec17a82db099a1aec696842d9c6e0e2cafe42f585b61b1ca30886b0f5e44dc439872b02860d142d692f9052636146908d2d07ba3d5c71b84951a8a25a46ab90e91aa203dc20281f12b824f84b4082b10a760bd421691f6ad6f361436386e52d6a1e145db959b02860d14bb78c732d6e5ae616d886d0fea5ae41ee8d1f24623472b5ccd45246234c2b5bc6c70dca21b43fa834505b6352c9188d34ad6b46c45db5527afa611a411782549ec70b6c5cb4e0f8db603225dbc785275e050c1a2865318e6361435d8e0f1ed62eda707c2e32fe92ede36386e505c621b43fa8f632a4e0f747078bb6aa4f2f4c9188bec9ec73d8c5e65467a8ce318aa31cb6905ba308a639cc730dc60adc828969498e7050c1a286530d8e1aecbb18c730f0a4cfc6318c4718ba0f74a304c738ca61aecbb181430b5a4be4aac8d850f0a31cc26684d509a2320c6358f57073a0e2c6409463190e57f471b9261163a07be0f78b70a8c7194c35d97630d8e573ca3186650a5630a4701976f2a4d31ce23987850ca61aecbb18143068a1b1c6c286e510da1fd49188f6b18f25a9463983dd90da1f841ee56ad8ab65b12b53c2bb2e591e5e3cb86db26c61544a6056a5988e48c462544e78602139ab51d05b1ec2085485856a1a78e15c2b4ecc63233e31e2afec46b0dba5dfcafe569b831e034258ec2992d352c6658c923116390f7611383dcad37414447956978e5e300ab4ad55902860e944d656738a2e143ab36c34917b959763978b80acb760dc7d098190992181ab28c0bb2dbd38463628e109f333e642014bcf89aa2f3ab24c5b32bf1) (ReplayFast.packedGroup 6 0x51c0e78ced0b7a320c12293e50cae6064118824d16ee079c28094a92c924d8c02d8701067e05a2122c5cb27ca195cc3682448b47051c0e785a3099a17145cd8c050d2a1b9c43685f72b325f72602d1450d82312a5cdc5c5028e073c2d18c0505b616f46418b9b0b3e4e246454b9bab262e6a602c5bd028e320c29181ab28822e3e93181e68b8b168c2668147039e16f464195830dce21b441985cb068a171429393b1091a1184b5445c5828e073cac186e710da20cc2e591450b3e48642d184cd0b7a320c12295910cae24bc29181ab1bf65d94a2086a703ce06f42db97610c9a1524a4845a38b7a051caae81cf19061bac43688330b4617dc089950d0b96167c1a285c50a4e3f9c32b938900520934324492f806a56ba2e2c147039e1b8c4c98ced0b460b6c2de8c8305761714a868657180a28b22e2c147039e1bac4368875105a1fd42de8c83055254342cf85c5125e57d4ae2492fa71253822e2c6eb10da1fd41548dd30b8a24ba2d1c147132633b42de8c830b46073c375886d1066172c1a285bd2aba27fc29386eb10ea20b4b458a07141a55ac64c8c708b4733b4ac18b8f2a82051c0e789930b4616f464186eb10da195ca86859f0d36203c6268875105a557450289ff1933147432b95c5032e510493190ea99175e8451a40698356517c6f1921f00d2430c92b4c898b7a0b6c69345c5a44621b44198657295608cc0e7881f0b89317643a882d10e61cac43687e12702477256bcc5d21291cb69688de686cf0d9c396913a93271b8c2de8993028e320ca27865d15ad264e2de8c870dc6051c6c28c892aba264c32e965f24c610fc0f39267207e028402d8def2189322632e8d6304665d82643c5bd1907078c0a34c818caa4d0263fc7a11bde5022635cbbf2bf1318ec369819205d0f0e9e584eb0785317611c911a98af16cca474c538b6661b41c198192b75313e172948a888f111c32d868e989b269ca4a43c387921954231930f06ba3f1c80a818f07850d661ac86a50ce1312e8a286c714513126298956a97374514a8686c717351eee32892bc8a03354ca54850112821eecb004c1b8c66596a602c233103d23ce14c88f297e7337c9bc8cf095fb188c57e4be58d8a572a5edc4f509912f364a09188977f6064c394b998e56472a5cac60f30e12e3e6438c670d2e315a5c3c4d116612e0eae0849920392deeaaf89dc96ef31841228f7c96e32fccbab435b89d6147c18e81950b3a0d6c21e968b2d4107be5cc81ee96cb18546dd48f38b7623ca1e5c5b907952d8e3198e1c964f1af46a1402788ca009a4dfcfdd137d2b663099892956709c47c648fb865a54a2237ccbb08dd22ee0bb920290531b2c79747118a56483228ac0df0a29143615d88ba828f051c2868adb0dc651bc32b97d304b6438c41484230c8e1a9438848298cae1b8c38986a30e2349f4ad345618d5a5e0a286c50d15b2051c3718d8506060c044148711057615843dd96088ac307ec37185608f7716cc5e295f930be5fda388c6e303f6051c56c8d85060252a415d856195663e1431f8e268a1b051c3718adb06060c0447d82bb0a1a1c4473685608a1b2b6c0a393852ffa1b8c15d81fb0f762b6428e94a90e2618fc7c286ad210e44047fe90fd0a1a603c873928d094629f256dc6e31b092b660a386e328fe194456bcd85060a0c0cb0847bb8dc6183cc388b572c1e1b6c2d998190e2a532432486ff30c1168e2d18c528a9b0c04b3542ed889a3e5a161c2bb2ef9051e0a382c30a9a187431094ab28321eea161c2ed15ae0b0c676814729562adcbdd82db1aae1a5c69c4ad785da0b0c0a381fb2956357a176c147156e0bb227dc4d32ad50bb616184fb0a9a2b5c176454d89f60b0c0fd82db146d1526a2f85230a92153256bd22310da11fc16d8a2e95730aec76f492fa44621b423f9284920f391476782151d3513eea55814688ff20cc23f42c3858628421f0d0770add0b0e0a381fb0dc60b0c30794db27d10b0e676814707c22adc626892f0cae488c436880f062e52ac6238c2302323124a938c4b289614bc161950287c3051c32b8ced120e13ec99f83e0956f1af4557c527277d0f86911886d106621cc39585a3156e195c3fa87e104aa096c04883e107762abc9b1820687c30f7c1f0834918b92ade2d096810ada10ac62e4aaf8b462abc34b83df30d23182557cc5d190207f42d995f918d52456b0d9320920f051cc0194ab0cba5f4c3718d850f4237bcad34903a956308a2d1cc830d2e318a27dc1fb14110aa61a48d1911ad0916628834918c1051e0fd8147048a183cc3886e305c64fa2122c60f30e2091430e9758848b2b043118bfc828f13ec676824505525cac2d182e3159e2b5c55990d9181a2b7456981470856132c56a45a3957e2adc5598c0d21b2051c55d8ac5157a134c2159320855307ec67684fb0b461af415491fd120659f456d82e310e6315c39585a50a4e4f1464c490397f22e3c5e38b7b0d8e1b9c436887521b217dcbee882d1812044c1a292ff1fce13342708be52ad50aa667684fb05520b8c4ff922305c621cc3958a070b4a436450642a983f633b427d85a3244621b436082a916d22ef416d81d50bee5f7494f8b9302260d1434d8fe7304a2eec35a97be855307ec1228ced09f6168c911886b226e0aa44818b7d181a241c16d89e0920f2db48bd8b649207))) (q (ReplayFast.packedGroup 6 0x127c7914c899e7a127c7904c87a0e2085410794f0990b061c0c4958699030a1c14089f297c32a6450f82eb1491293e1418281149d2d66640849f1fca2d647924ba789463dea585d00120092bce2bb8a7895cb2b945794abb974e2aec585828516712e9e5f08ba71b1132067a4904e97c30a1c5f04c7f9f0a466a638c4eb1b6d31bec3c89f48673121419c83b0989741f420a90849863407c81890390d024082614c9d713820a144e34c15899e272a5c1c1dd170651b2602c62f178b603c9d045db86c616bc2ea45b1ae7e466a0eec6610b6207742ed4b838d624e3c4a948e18a3623825bcc52b230123fe36488fe96ef1ae4bb44b75879240a25b8d80f1f8d2d9e1a28fa295bb118c35e96652cfd272e29889c98afa4f64ae0485face22dd2401c85f10062b1242fc1d303ae2b72429c63d0ded20fe4e483491395140628089c103aa2772136c61127ca1994a9e899b106220cc136913710ae570434286870a6e53ca1e2c3c5259d0d9608f83648f17325c3088c928f0b1e145bc82dd185d1e1617188528b6f4e7c8a445a3a4164d322a9cc8518de3192280c1d72dfd12d6c0d8a072ad627fa1e3cdb31b590d862de8b6686a762244554231846211ba191c08d0112095a16bc0a10f090ae641f8883170503d69fd911c805300a42218f97005316f407a80290a6651bc32a9343014a14a46f381a506c100a659380f5088200a2051c5290146567a0d4c0a50a524fac5d08166805303d40148b71099a14a4935865505720d4c0d48594857314a40518e86835303d40148b710aa6026ca3983c70b4500a604d81a900523e9cbb44029835214cc05280f50a5216f415c858d164e4534aae9415271a00a215cc0a50a5213ac6f341a981ea19540d484eb06460d7416b815b096906a6371809b057a03d42de82b9088214040d485b716ae55e22dbd0ef21620f4c2ef85b30032502487d9033078a37bc85c840d269655ea280c2b906471b8c04d82bd01ea15cc32a85290b7a0c8c87c84410a024a4cb16450183c6416c8138f612d463d143c597990a023fe215cc0f501361b8c2de85b70572078c19182bd0a52217c77192b890bf163415e85730caa0f4c31f83a1075a16cc25a940924fa60644d6885e8b6f110407a42b986461b8c04d82bd01ea19542948cc307420ae405184b485730ae42de81e301ea026c1a994730dc60af432a852907420eb425a8bc5259e0f145bb85a329522b5c6028daf031a16dc0684c058b7a078c371809b057a5bcc01891e7135a2ad25bbc57324fe4ae4ac08f391cfe39c476282150f150f1e7a683c702924f2242fcedd1dc23b8c20583a1075a61dca658e3a857303d4272844101360d4c37182b90ae6195429483d30b321c1493f93371dba39fc76d8e7101ca10240b884310fda1dec0cd469582920b521e3c85f16ed03d604d86e30b7a367c07a4145878e00da07ac09b0dc616f40a28533039e03d434a959505be564234ac4cd261e0b5cb549677262503d605282b9180a0f24a4d869501e93016299955d014a1954294933f282a00a692980288d2b0e6c1ce90f8828b2c9c04d81450d322e420a2c09b0dc61a543758875105a21b440782b90caa168c61d9617276a0d14602964108b63e0429781452c7d301617197348d33195429495a50d31168e04d8b90828b195491f86a90d4a3b8c76f97b7028a0e845e285a28b930d242e495ac88df1474bba846e978b11148da42458c1a0e54302409b8136183c12294db178909161228c86978b026c2de861d1bad091604d86210c3a183c95d89d683df195499f81ef2efa0912191c6210c3a1b8c2de974727d109160d382450caa462c63f8320848b19545e241ef8caa0c8c8c581ee8137026c5938244932712e4389409b8136091429486e31086069ca3c82bb13262f168c58c8123f12e860809790932719541224501a47a37f20f7c301060a07bc04f8c8124e507be29485012a5d026e12281ef013616f44c94b9b8c7e3b8a4c9c52928f2068c1b0c663014a14a4a498533046208bc0f383611f3107be122809b014a494c122809b0dc633b40f78c8b05b656420f7d3eb014a14a40b381010cc608f418b8de72f220484c0882bb118a5f4c9ab943700726064117913502da07bc1d38fbe83df40ac7f08fc081370914294865503de026ca3c8993034e068c2d1409b848a195429489932932026a5bbd535281208e401b409b83de1b8c12286550a520aec5bb85a3013e463404d952f029204825bbc2ff063d07be12286550a52210c0f789938d4a1c1234cc3c92e9d1a56371988705c656422d1c6552812191c11b931a83df065c3718ced048a19c42d186eb10ea20b434a8ba103de4ee47b18b6e8d2b1bac43a882d05c60b746148c312772309a2d1cc8b05ba621a280c16702025e44a4d913a85531b8cac642458b7a320c55b85bd1906051c0e7892f0b4633b412282a90dc60b0c16d8d21132616f46418147039e24bc2d18ced048a0aa437182c3028e073c16d92190b7a349c4858d2d0d321b1c24a82a1285214041a48d328553133460a94d324321b1c90a91452a9a158c2cf83d1024e2f12122c5bd028e073c64186eb10da20cc12282db27ca0aa451685c59282297a154c5a313261bac4368147039e091441993e505b621d441687f519da1b8c15482c3191234cc7078d30848b168c375886d1066) (q (ReplayFast.packedGroup 6 0x420483e80d30082493c399873d0e6e1fc478c8fe58d02422278cc44521021f2c839849501d64064837840900ce034c99d843520fe15cc19f9011010605bc43fc0c3211118a626687ef0a5611148408389095641ec1ca90871fca3ea407480eb1e8e3cd4837901926ca1a0c39d85090f4a211483f9163301e177c31286290b8221fc81e902f16be027478c4fe59fca41ba6dbc40d1b6d3f961c4907b088a42041ed8395072e3d1c4288f49881a42223f7c445210202fc05d80bd210a102c7a485790aea406484180ef12b63d1c7d4906f0a6e41f43f7839510a3111484080d3210e3e0434194108fdf3d2429b907d017602f405f8445210242142bc901912b63ea42ba908307b60e2483d4537817602f405f8445210242142bc901912b63ea40778f47007641bc2ba908310a241fc29b83d308560f6c83d9089298209943f797fb074244623f7d08107b641ec8378247048240f4836805f037a11ba29bc0bb017a02fc22290810af240644ad8fa9010203bc7a3806120de102c84482650d024484abd853725b21fba7b1c3a120f5214622290810af2406483780bb017a02fc4ad8fa901de3d1c205832f07ae3d8c42887430e7e481c3df8f7f0a5a0ef27b1c44521020f5c06983bf0fb61efc39b87e71c560a0c2194f49a10a3d8c83e8f491f4e3ea27eed06f0d063f061d290869f4f42247d3906e9f7f1cdc80b46458e6619127d3c08100ce1114840840b01a602ec132926d0fce20bc913817f20223fa408381309e933d24842474999121fa43a490a69f433d1c4d698bf20793d0639e87f11e813d26837844521023d04075901901d23d1c222908101a63e347a44f639ec63e367c6906e9f274bcc80b4f8d84ca42227c1c38d1e8d3e0688c8e2a9e773cec8374f63a10a166c7d480e901d641bc7a28f472032111484080d31e9301843f587e70e6e01f4001924e9e8b11148408f41a4da42222cdc4452102421420580d30102166c7f4806302fe20bc3a987e7104610c41e983db07ae41ec83f84c909ea150424d8f2f8712420a2cdc4452102421420580d30b3640640778f4720de018479792271e7b4d3c8084f3bb15e3ce61c590869e5f00ec222908101a61ccc3f38073086244641ed88c3871641ea2cdc081088a4204842840b0b361254461807d00c20fa47a348c3888a420406987330fce10c41ed907b071a60c47a3459ba10a05d404084452102102c069859b105e5c443f384f508620f4c1eb8f2e8b37065c22280611e8e0e5c2cd88c29e5f132483f499daa7e41b2222c4452111190e9818fe8888b03c47a380ed1f5200ec069924f0c8641f420b899d210a41bc13280f11e8e01840768fa9010203cc80c80d30e661114417816f2021190e321838f2105267632190831e5e41ec83780f11e8e01840768fa901e6406420c8175297a1cdc9b283a7210d191680b8f468c8741bc13280f11e8e01840768fa900760204079901901a65fe43998643210a10640ba882e8c87034c07880ed1f5203cc80c8f2f20f63d1c01d97f91e721cd43a0873700c241bc222901102de3dbc79680930e4e52f483f906d047a3f2c20b805b20fa1914321899d2a7d111639a87410e663cbc83d906f04ca03c47a3806101da3ea401d808101e6406406984452a2a20bc83c81711fd202541ec907f0a16053c79682cb20d9111620b841320fa41fc22294b49e731cd43a0906f254640f2797d06f04ca03c47a3806101da3ea401d808101e64064069838720fa105cbfc8733105e05d40b78171210a3c968088fe91cd3041c9944cbb895e3fa264bcc9712bd067e3f3877501be15ec0cf82872a15198e7348704835306ac05286630a4232ec0d492748463195c12d92c1014208c2791c95f24e13c7e1078f1e9e4318e49d985b49e33330cc1b4f1781ba477a254d0ff09523ffa396c72d03c53a1e26084c308d64a72104c2091e812c2e58590029cdb14c492f91489c3b287c50b842b1449383e5328aab08562a626ffc50b2fed37f620f92869bc3282450882e71419377e5048a0b0c2228326ebc4cf140d1e2e3c58c8c9ba71b0c9ac960a9b77021498e4db78cfa10ca6dac7770eda1de43b180fd119204fc24a8db389ea159a6d8d30b06f6437c2f6907a9b5f330cb0a4dada8820782281c5030acd367ec0493a109924eaa6c5c6cd055a5e2c8d34d63aa1e355e1c495c283831944119980324ce07049c44d558c46380a34ec69d1259354e24c84a32019354678b924e9a873d6483c821321a934e64e282db138534c66da8db0853b06fc14e4d2d8cb21a32693c1bd0c91348632c86390d1934662d693ac9a1b019c043840f0e992eb607f833b1f2504060b58167020260421b0c3611e8a30f40e88bac99eb13a41f44ced83224c0a668c5ed2481265e4cb8de11be9330e0f181bd0c725bbc7d1486789a657ea2d1c5a32b81049e9d186b3024d129622c86c90a62133c8a485b70e16220c44288890fea200441693e3094a15fc024886706e64822656ccad05b6307265dc4412585326630a85a10be50946c2682510b11325e05e80bb0615324e436880f1899322e36c86fa9913101c1ea91d6990f0b24a004c818ebe1f2c25184151e3254925acc041249e61f406e901a916722cc8b349979bc2265a1f4c135026e008405d915a87cf0f9c1f44a4f949e32044f1420996b2321c64482091e92) (ReplayFast.packedGroup 6 0x1ee97687470fe255ec844404580f63d1c25e807b1e8e03a47d480090006092480c8103088a4204974877d0fe208ec0228335066e41f483f83d7261908ee222908104924064004800302064ba43bb87410af601ec7a380e91f5241bc0699351012a08ec0a0c3d7066e41fa081c17302e241e48c18fe8808b03a47d480090d5e1ad405b8ea7008a010c81e8fcb02063e7203dc249203211148408071096e3fa40b88141210615ec0e4907d071601ea0e4c49f0f3d06fe8b490108283092480c84b71fd205c403880610012111484080d3071241f4204814100b241bc0df873723c241b40e48311010e020c83f9011021a01da188c071049240641c4907d028241bc03084b71fd205c42229081081201640df873710fd06fe0388009088a42047d082c9037e4ff2124c24920f602fc05e906f0176256c7d480ef1e8e1114840843707ae41fc19b95770477002405e80b7047a091c120903d20da06fc02f8f4d0475092605f80bd0176256c7d480ef1e8e111499790808167002435986af0d6a02f4753823d04820c7a001c44521021254001907b01663d1cc3e87330e721f2c3af877b20e641f425584bb21063fa412488c920f24044c41817d1f960c44305c15120310c462bd957c8167000c83d8445210203a407780b320de3ea480c907d01020f6c25d8fe900c605c489090888167000c83d80e91f52011c222908107b6125483987cd0e8219da001c495088a420400180b30162102483e838b071212ec8418fe9071a421c00486b30d5e1ad4222908101a602fc05d80bd1d4e3d1c188901912b63ea48378f3500761a0c92e97fb01fa08f41209011063f072c83643119e8e1114840857b00f701ec164cf471e6a496a001c4950012111484080bb00060c7c84184ab095e41f47f483a31e8e0bec03a901922d6163446490110592321c0d3855b06210c7e18f84cd00121abc35a860b071a131a305c0090d5e1ad408484bb2ea90c7e00180091e8e182c18f8fe88c1711148408643203205c430582498c8640640b884950012111484080d310c223240029011280e0c5c1244643892a002405f80bb017a256c7d490170e661d7c25b8fe9119240441648c87034e156caf844b780120c7e0849328800741e40018fa9063e4064077906f04c60d3c0bc817d20224d3c7f4434f9e8e00ec83780810012034c9109119135a06fc9ff431fa0f2065c1a78f47063e12dc25ec3a3210512de837831904c605cc0018fa9088a42042bd80811152431a1a7c17300063ea4222908100760bec841857b033f5fe403dc7390ef655f2001c4452102034c07480eb1e8e41bc80c831902e60bec841807b0492000c0cf42fb89563ff483e42498af649e4bfc4009888a42047a482491f520d3c84180091e8e03ac80c8445210215ec83782fb1fca386217dc2fb092a190c83d82491f5203ac80c80091e8e1fbc2229081016e3a9c002803d007e3f2c81e877320fa1e7c7f484bd096e2eb23b9c2fb092a190c83d82491f5203ac80c80091e8e1fbc06984bb07163fa479a817124b90bee1a7908304923ea40759019088a420483780bb0ee641f4844826505f604dc7f4419f80c205cca8a819e8ee7190c83d834f210600247a382491f5203ac80c8445210215ec837838b210e3d047b94643869e420c0048f4704923ea40759019088a42042bd906f1e822d62314c4bb260510de2229081202e1cf43f8926f2111092683780091e8e0924abb419d9d4e1c12004c0e91f521114840819d20f60f6c004907d069e420c07790190af641bc06992ed0e8e1fc421b86830732421a0cec00900a70e3483e400981d23ea404080ef203241bc1a790830fde111484080d3016e3a9c314907b00a600241e983d720fe0cdc283983f1bfe13d4808816f033a04fc07b80fd111a04e47f4419d8812019c2bd87730ee21dac3f880b50eea454c13f819c80131114840840901de40640748fa9069e420c05d930d0fd61fa490387412a3a3f2c33b800906ea125424f86428cef03a47f38fa88c5303bc80c80e91f52111484080d307b6011c98687e90e8202521a7c4452102034c314907d0cee3ea41a7906f10a241ec1ed83ad210e1a0c426c84d0fd6481c82182f890a30e8c1a7c6771f521114840862920fa10247a3906f167221445ae8f63039e41bc222908108122144307803b01a60cac7a287430e8e481c3e287f120e60be41a7957b08661b3c6e393df2ae13d1601d8fe696bb41bc81e8fa12472025a59cc67720de3d1c7d4844521020f6c83d8b390e6e0e847c04b3987a61fbc33b8fa9088a42041eb907f07b641ec19b8dff202202fc314907d02824064837840900ce14ac3f58f4508563fc4a1e8f9707423cd44488b3926ea2d727f8c4af1fd205dca5e908882833ea47a3803b088a420420480d31f7e3ff43a1876f0ef21fac997907b028210c47c883d307ae0666808984320fd0506222908101a615ccb1284f51fce0f5c83f850b202205bc0cc82d902813f9e06980948cef18a43f780e91e8e41bc78c907b0cee3dcc7f34677888a42043f7862920fa03a47a380eb20323ff478c907b20de102406980bf0e661cec39e87d70f4a1fc47f884350ae60e848438f3522c641e409587072112410c33b4ffd892a12bc3cf8fe89fe31fbc3148f1920f641bc22290810d063f9e1d090869e3341bc0748f47088a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15d480c90850312054480888c902623fa21a9c8c91fd10d06839804707b60d4a13dc38b1069013e84380c10622420c01390810002013c1a0836304f60ebc1c68469090e0e04245857b0aea40648428189035a47e4bc2448b95222a5c30e90d92625121e84390831c9a4d5425b80cd210a4c0c24d8fe888d345548af853726aa2dc21d7d0870622420c83e859b22ae181c25b427b8622322c013804f06820d8c02e90870182420c840811d01ea09ec1db96cd075e11a483f83d71f52056c80c857b15222a4c3098a9688d3322c84380c100021324234823516ae19447aa427b8622009c027827b06810ebe52e8a630c26297a1a0d083210241ec9e383af099241fc1ea8a5b0af615d480c90850312109441a8568809f421c06083112106009c8408ea70a4a1ed4987835d279a013c356895320f61beca1b8b4b068240f40de906f20da1a0c1208fa902b6406498c92d686831704a6a8c6e8623009c84084730002122c83d831107a60d041fad2651e8d0d06070804130fa1cd439e87c30fe222ac83e839507ea421a188c311091641ec013908109c2295c1ed8fa902b60c9c52282df14050c46245907b004e4204239831120fa0cac24384891e8e01041a0987c891300049324487891641ec00083db1f52056c02a901902ae4044243915b1e8d121e0b780e5092a0104c3e891f0e661ce43b5877b033615e4842945b1fd20b64a094311891641ec1cb83951e8e421c070987d0e661cf43b587f107ea0f6c1ea8fa920fe056c264901902ae047427a901112ee4ca40b7831087eb36dc844434bb0fa0f541968341a1261cd2013c487068241fc24483f5278e009c239834a891341ec1968473092a5a2c0b08fa9008e0f641a687c10f921f2c39e8f7f202e41f4242c3931e8d0d2e841907f0a6e455424283ab07223d1c83e834b081e421420f8fd90ad2516c80c816d1fd20374837849f2112099400944858002421c7d19871205e115425b841f083a421424c907c87eb121c1a08485091213841d384ef07ea3e8c8439871205e2d5a1fac53707ea3f1a1a0c02700023a9c20d84550682420c24493c48a6f159cb8190848683009c000841b08aa121c26693c707a20d042648033091a41f429b8495093e12647f498c5210914de0b08fa920fa41ecc3883ab1e8e422480b84170e661f2c9854487804e00042458487070e420c83e839f073a0d8c1aa90870a6e15ac20d845522ae1fbc40c80cb0aba42144bb91fb031640648a78af28abb05b47a38dff202206240c9855d20323fa406e80fd14f62a04310925c903319ec060907d0002034412e90892086105cc4b47ef892a166e24f84991fd2516c8424537873a0e7c7a3802700020e1c83e848b210611cc83f834b210a107cc38845487eb4dc4bd9434b865e12642a386432032056c7d440278a6e0d2c83e83f5083a009c29289a30d6211841c283911bd10d2e29b908307a611cc2cd901906ba41ec4d193c7065611842a39085087215a40b6818f032640447f480fd093e04a43b087690f86202c1a5802909b11dce46490108b3714dc2cd83f587ea4d1233bc49f0c872ab480b459ba10641ec4d193c708c23f640a897e5210a40447f4849b23d63fea29bc3d308e60ea42458f4720f601041c7907d11561f2439e924f097b037c83744b794fa5294540444585b6504a21bd79120f50fee120824720da330c81e434fa452406218fc3171e8e03847538705000249ec1fd903d288a093c83789ad305641b218cd07d0593410c1bd427b80020c4a13cc0ff26d50926a1d9157155108eea1d8aa881d7036c7b28094816b55cc7f440b38002456a03dc3db108d00260009323074641ec925908507520e5c8408c4b01ca15e40e58003a5263ea2000c00100f63ea2000c003210a092480c8445210215e420580d30102002421887e90fce1fb43a0877b2a260254000807d20de09ec04c4009888a42041ed907b0012111484080bf07a60f5ca60907e815f48e49a4400989ea11148408003210a102c00480d300f63ea4075901901de3d1c83780af0aea14dc841907d04760b247f480b5309202cc80840b580760184040876f0ee21cdc3a280b51c5609e404940b3a0de03bc7a380b32aed0b2608484b32ae508ee001853720fa421422290810aea420c0bd817f20224fd47f440af80f63ea40019085047602bc2cd8fa720f908ee06984452102000c842840b00f63ea4075901901de3d1c83782c9039641ec0048541092a08ec7f4918320f2098c1a742c98076206c40c881d0e6e1d043f68e2b01260a0c21a40eb80f63ea4222908100064214205800901a602ec2bc817501d63fa40e5907b04761504411877d033508ee00190850946126c797907c83970f6cb9192ec80f7002405d807b01d70424098407b888a4204001908501d640642bc80e91e8e034c7f487990ef21dd439b8c8116b20b24461907c808b0f6c03d906e8007011483d8445210208ec0014103872e41f2001c1cb2022011483d80090006092480c8103088a034c7a38b5900821ccc39c891f0ed61dec0cd906f0ae60c64b12907909ea460c188c13f01fa3fa20e5c04520f6002400182492032040c35986af0d6a111484080d3017a3a9c1888f4700c22d6499787371f523c6404e809f20de072ca5a906d20fe101c8f04311808a41ec2229081047703a48378fa907b6) (ReplayFast.packedGroup 6 0x346479a81c886230014027841b0002115413d8fa90622420c1d483419e8e55dc11e83fb20dd0c46016907b000a013c20d800104f60c4483e832b210e13341da915710923fa424f8341208a130c26386dd2a6e404446487690faa4fe48444341804e0bca188c197071e0e4c26490831e8e14748ac9085296a059a13fd4d30aa509ee002804f083609fa0e4c83f13a5013e016907b0002013c4248f47008241fc0e48fa9202e03541ec932a8393013c0e4908301fe492c842907f000a0e9c000884902c2055c808851109ee3cd44e741c983920004002804f109200b426683b5083a09ec7d4827f80aa0fe40b0819c84f700040278849005a3d1c83d8f6f20fd0726000804f10923d1c016907b20fe0cb4002839120fa103c0e48fa9202e0f643218733092a12643df9085077a107c0c9952a839341fc002839120fa103c016907b0002013c4248f4700820184043808902b6055c80c901101ba5fe48ac816f0e664214417841f032604c612e80d0809f41fc0028fe902620e9c1c883ab210641f47a3849f009d04c683f81c90262420a13cc0dd20864d7a0e4c005071e41f4016907b07523d1c020908701fa1ccc3e58199a08660ca098c131092a1334013915705e504c67f4907f005a41ec0028131072641f47bf87cd0fa21d048b588c9202205440ab90191f52011c06b951682633fa483f804f1e8d03f67a38f3500f1013e016907b00823dbc7d4815b02ae406480891d52ff100b6002802700ba0e6c1cf8387073a420c7a3907d005a3fa424f804f20fe190c7bf8fa90fa245ac0ab8772809f3d1c83e90831fd2127c13d8001066e106c1b78d2d08a900b601395c6800b009c07e907b00ba51c47f4908104f2420c07e907b005a41f424f8005074a04c47a340059fd209e4841802d210200142bd9633203100b6840800504f2420c2bd90191e9200b48428027084a072424a978522aa0bca002c0fd20f6420401395c71fd23d240169085000a03f483d82792106013c24a849f20fa0cd4212933730ba5e12027c005039241f40cc8177009d07260169085031203f483d908100020e2c1c68425210e3d1c06080e101a2097497b804e833309e4841908122de04a439981992b623d1a0ccd229000b03f483d8279210642040009019000a0e341d2884920fa421c7f4849f081205c409487e7027362bc83741298f961d7c1ba8017025100167a3908120320394016908501fa41ec13c908300ea3ea40ab901102de4ba43bd87790e721d8c7b8903d000a3fa40e488c91b6a41f424a985d066a4cda03ac0e50076405c39a87390e821dec04a94171f220f4c0cc400581fe3d1c016908501fa41ec13c90832102009c0008ea702ae49ec808816f25d21de43bb877b0e6e1db4bfc8005027e13d409c917120fa0edc03a85d1092a414c0f188b324cd00b6013802d1fd203fc07e8436824715d40ba8f2b25ea1de43be877b100e1fc403a84db0f1241f43118f38805b420413c908301fa41ec0bf849b02463d1c13f875f068204a480c80050059048e13c90830936048c84085750a5603f483d838d098629e213fc49b04fe0c4479c907c86831d7c912804e8623038420585750e661f9c4029259086a188c26d427f81c205fc8b78c812aa503f613c908321020004188908504fe406407e8fe9109245647a340fd81ca102c2ba8341202203f4915434182ae072c7d4427f809e0c448428279210642041a08fe9093615d41a28027244a09fc3b4916b20fa202c39c84db30fa3d1c1cc8a79210e5c947d184be86830004424834086230c4480c922906224064840834186823d1a188c34504f200041888fe90326212431483b086230c442448f468623420413c90830af60394c3e87390ef61e6217dcf470e6e0eba13cd08100020e0413c83f484ff47ac839427984f241ecc3e873d0fe21ce43bd87330ed61d7c038901901ca009c0898001265e3ea40ab81612022020c0b7819b0af2421417d945b09e63fa418888c9309209fc538933b232d09e680c846904f23fa2234c38920fa0e8c7a383a101ca009c3cf8495094613cc842889108d2159c27a8171004e1dc4c248ba1202111a639c83af9e6a49621c0d081070241ec1d1838921023d1c070907d02b605447d490110076405c39987350ed61d0404a941707a641fc9b5827901ee3fa40bb8c81027e61048424381868248a47a3434182b64cbc7d4427f81ca3d1c030804130fa247c39987390ef6066c214882f04fe41ba188c5ff25bd09ee1fb83e51f52190c83f413180ea07248b590191192013e0a89010804f0c448418027210211cc027813104f641ec9e383af20fa166c1a083811f510ebe1cc8f4730fa1cf43f883af191241fc26483d3211210348eb4381862209ec9e3907b0262013c8418027210211cc1c0907d07323d1cc3e87391012135c1d7c57b0aea4064842842522c10e0613d907b0622420c013908108e641cc3e8880909ae15ec0ad901884f704c402783112106009c840847306ba0d541d2838b1e8e41f413d8fa902b640642bd859b14f109ee80b87390e7a1dec3f8827b0932127c8428fe92fca40642bd8f91261a40441eb8dff20fd09ee80b873910121ccc3af864309ae41fc2bd857520324214bf28dff0ee63fa2098c04f0622420c013908108e6125413d907d023a20d41d28f4700ea45ac40484d70af6)) (q (ReplayFast.packedGroup 6 0x41bc4d6974c8247048c1c4831882470014a8d8ea700020ef4840908307de0cdca228059092a0dbc33083f502be0fb480c9085024616b4c048f47248e2bea1fac00107de511402c833706de19840ce43bd87de5114bc7856a863341f424a80051f960e8c1cd83a11e8e4204843803d01c2102492787330f960c621dcc49507120e8c1cd83a120fa3d1c8409087202e102439987cb059109ee0028fcb01f61ccc39a876b0e8209ec09f43b1800a3f2c8088f4701aa000483d932f0e4e4204841841b0b2611541d7c3a730e109ee000817b02f2421483c84231bde09ea1c0c3db20f6036c0028fcb202203ec021800106263d1cabb924f06a71cd48e7933886830d041d48f46868341f41a087330f960e6c83d83a7210e6204844434181ba00145828fca809f00147e580fb21060d0496e804f1e8d0d3e83780051f9603ec0b7876f027e13d484480e303360d3c8418353071e41f21a9c16f0106019c20b80c2869f15cc2b5907b000a3f2c07d841b05de4b742bb8755210a1f2c2b49171092a41f420b930a868300147e5816f25d2420406e872720f615ac27a916885df05bc0028fcb01f60bbc7a380dd1a0e1c9c3b7907b027e0c4627a856a85df00147f48fcb01f60e7c83d92dd0eaa1d7ca11824f872641f20edc0e3250507267fd8157adb24b7209cd76b30a900ee01d838d007642047a380e1000a3f2c01e85730716493c843873d0fe23d2409c4047832606247f48799203100ee2b9908120f600ec023816d072e3d1cc3e80e10e721dec1ca8157081642142c6819b2031055e84390811e8e61f439e87f10ae604e2023c03b20f615cc84080470b1a42142058157072e3d1a0abd87d01c21cf43f88435072a02cc8434047807641ec2b99081203203941cb8f4730fa1ce43bd81370f323fa201dc0051f9600ec7f480f920f6420484180471e8e03843ab40b38cfa4222023d07b210600147e584790732421c8ab8a731f464abcb8f8a6c807722040c29289030a41ec84085731d4e3d1cc3e873d07721fc4644907f301e17e42fa90b2804f0104bfc4005800a15cc0138fa900aa056c0ab9019202205bc01d907b008e4204072819b0ef21cdcc3e80b31e8d011e01d907b004e3ea40ad901902ae40440b780050ae6011c7a38041033d011e1c9800520fa110401d907b0752420c0138fa902b640640ab901102de01540028001014e08f42b98ea720de038c0cd8779240e1dfc7fd908504a2162481e824f00960eac83690871c4e06cc0ed403b804e3ea40ad901902ae40440b7800500760e1c02381a5873e3d1a023c57301ba066c3bc877b0e6e011c7b8903c808f2fc41fb8ea7049a0944837906d1896451a01dc0271f52056c80c8157202205bc04180050ae64204072819b0ef21df439b87f1007641f4033840923be011c7a3925b086a09f48374047a10200ec83e8409004e3ea40ad9019000a15cc072800107460724841403b9f06009c7d4815b2032055c808816f000a15cc84080e503361de439b80011d4e3dc481e927b2ec5009e0028573004e41ec0238f47007640640d2908100eb035480b80750e7242143bd936c834b0694808803b2032011c7a3802720f60014177830b8736420a177c0d50ae6000480b87350e721d043bd819b1e5605cc8429079083e3e3c13dd06d044b3cb483741a58076024400285232bbd00ee023802720f600140a881a50356404401d87871fd100ee0bb803b0b1e164c8429083244a1d843b6984909ea13dc2b5907e80773d1c06a8061010215cc840803b210e19140ae8409071641f20aec1770ebe1dac41791e52826097417782c1061641e201dc17700760354016901707a60f5c399873d20fe1dac3f8984909ea530420290890cfa10d2023c34f02ba4204002802720f6011c00083a3210615cc1c6907d081207260e488491fd107260b88799093e04a43ba415d804e013e1cf907a808f036c1cf9080804f009c06a80d7069e3d1a013c0050ae6009c841804f1fd2011c1d48397210241f420481ca808f15cc7a3932f2102164c80c80470f31013e0139083000a15cc00080ff249642144248f47265e42042c9901902ea3e4a023cfbf0ef1009e00080271fd2011c0279011000a15cc80b87390ef63e443c39018808f009c7f48345000a15cc000818b02a24064023907d10923d1c80b87330e721f2c3bd819b016236c424a9302809f21247a3404782a240640138fe9008e00142b9804f07a602543a2877b033605d40b9908520f212ec676404f82a2406402380050ae6013c04a873f0e8a1efc3bd819b016205d484294b529b241fa027c3db07b242040ae907e804f011c0028573004e127c24d907d210a013c0a890190f321ddc3a0809507a60f64a5a907e809f404400287cf008e013c04a873f0ed6552ca09404f808e0f6c84083930b1e3d1c80c957705c260ea013c047009e1f443a2802725da025483e908107a60f6483f84c909ea0574808817704490576a5a8151210a40648ac8484809f00142b9916b0ef623243cc860b2021009e1958375082e4222002cea7000a013c1f38026805b405c06a932a804f0014027841b0002115413d8fa9004e0eac1a04027800a013c20d800108aa09ec7d4802d20f6009c188901902a205740e4922922ae420c8088f47076a3cd480b84c9164a1ccc24a93d109761d7c1a941c98752) (q (ReplayFast.packedGroup 6 0x4efa03acf4d05a9003e03a90812106013c7d4800f210a108c28594c320f600147e58479009201f47f48153203215eca9d407d801e39a4842404d8f8a1fac986400f80ea42040278fa921060eec0028fcb0aea035c0a9901902ea02ac072819b0ef21d8c88a8fe90316041c007907b07de023c026400f81ca15d40ba819b0efa1fc43bc88070eb21dd404783bb000a3f2c00092dd0f12002c0078095026201f206bcf4701c200ea03ac0d70002013c7d48075210a0fac841808f0776054cbba9019015601347a380dd0075013602697cd24c600da055c577000a3f2c1948337067a41ec83e8479093202aa06bc001009e3ea403a908507d6106c84180051f96530c26483d102a641ec83e83292516406203ac3eb0a16063c6ff8033004a16e489d8053a712029a027d083000a3f2c00080910086014c80c80d700ea005c842841b009e4044285818f0ad644d483d847901d63fa407c96931e9615cc1e99537067e1b748d540eb8a1654bc0a7823726c2115ca13404f80a6406403a9085000a3f2c00b908301f605bc177819301261d6496e804f20f61ddc2b5876d26fd024e3bc834e80a7420c0028fcb01263d1c06a901700a64044393827b002e0c4483d405381263d1c84180eb20fa405c39c88090e6a1f0c39987cb0776014c84280051f96142c00b856b1fb241ec24a847906564c2caa784d906a2105c3098dd281d70eec0498053210a3d1c19e83f88127024c1c98016812741f484180051f96005c1cf83ab20f6421c23c80931fd203ac8428ffb0f9a473ca8c8f3c81d744f48ab92ff14e6026c7d18a6c812741f40028fcb01f2127c0ab90432a9d01d61dd80532106035c0ba8577002e066c1cf877920f6481c7fd824e80a73d1c06a803ba10641fc04780051f963d1c01e80610002014c84085750816493c70c87330e721cf43e5875f0fae20243f8911508623fa41e98095012641ec23c8ffb09ae41f424a84c9301e13d49db85df00ea4224068825d300e14f401d8991105d025640b87cb081615d483f842120fa422424c867d254217ac332938b09b619a4373853f0662489c27f4093a106014c84085751e8e102c0028fcb007a493c39e87f108620f4ca6084f51e8e420c84080051f9600f492787330e7a1fc440b87cb0aea102c70c8f3b20fa0edc24c860f27160dec2a0853f0666060447f4075800a3f2c0c2818b037e4062029c52b210600147e58f47007a014c03a924f0e661ce43e5875f0fae202488a8fe901260e1c1ce907d1896421c24c82c88127106c0008455210600147e5907b1a3211e47fd907d09920e449db8093203215dc5354093a10e19ec04780012536097484484190ce6177cc078495097e136203acea707cd014e0028fcb1e8e00f402983d307d600b47d440538ae614ac84180051f963d1c01e805300e61ccc39c87cb0ebe202488a8fe900ea41ec23c8ffb09ae41f424a84c927e65b8cb394075a1063d1c0028fcb007a0e74843838720fa1264a91908880a73d1c029839d1e69014e2b99083000a3f2c01e907b220e11e492787330e721f2c4048ffb09ba41f41c8844d210e3e8c3118b2c808b0e1c83e4017808a005c02f80531e8e41bc0498f352a3e08f403a4093a0de014c7a38045002e017c2e89577047a09044ce4053808a42041d2908701664204022801700be00147e5838d20fa10241d1908322ba406402183b9028203aa00bd03d002e091c8374017a102036c0028fcb0086024c3a19207012a421c022831900a6005c1c6907d081208ae8218376812b0c641d2804480a701140298f472aee08f418c805f20de01d6120924520d9014e022838d21020114115908300a600147e5804320fa02541e9807502361d543ae876b1016092484284990aea135a124c337000a3f2c6ff983f202213d47bc94bf203205e4320907880eb420403a822b008a02541d28249210e02cc840907d0812036c0028fcb008610d43f592eb0fd1092623990830ae610ac1244095a10241f42048045000a3f2c0218fdd01d5014e115908101b600147e5804320fe0f5c04a87430eb2046c02280051f96010c840908320fe0f5c0168f4701b602543a387f1080e10c426794f500a508ae1158f472102036c0028fcb008602446a883532aed08ae1d18045a102011483d4075a102036c0028fcb00860e04841807520f611e4976807b0e86005c11540758cf642040028fcb008601d483f83d7080e03aa03ac3f50702420c33d9081000a3f2c0218075210a15d42058e191f0501d61fa8381210642041fd90190af601d47c143fb87ea0cd47c183f9800a3f2c0219017005a0f4c2648dff09ea09ec80843f58702420c33d908101b600147e58043012241f420480eb07a60f5c83f8337077240641fa83ed1bfe141cc1f9011091e13d41fc8f4704f635421fcc3371a4247d21fad08120fa1024841867b000242142ba8e1906263d1a1dcc409000a3f2c02180eb07ae41fc1e980db0af6454c3f6877b03363e440ba90111bfe42121c0c381020619ec84080051f96010c20483b920f60f6c07543b987460e0633d908101b600147e580431e8e4cbc83d9017005a1ccc39e83d307ae1dac3f8907f07720e2483e8409086a15cc1c09085067e60fc80884f51ef209ec80c43818f12320480c8fe92ae6041c1c043bd800a3f2c24a84b31bba3fa218ccf47207a) (ReplayFast.packedGroup 6 0x112016c00b000641fc0028fcb09ee45a40d24015807a067a005c00320fe002c20990888017005483c8173000641fc04380051f96002c7a3803d01ba02ac03b400b802a41e4026800b0156011a005c02d2106000c83f80051f96002c033907d012642041c6907b08f20f54029409380ce093a023c01520f205cc001907f010e20bc3ba804680ef01848f497f880a7000c83f832d000a3f2c024834d0f8e1d6c08d404d81c641ba023c1db20dd009e03080dd23d2009a00ad08500020654023841f12be41b400a907b009a3d1c03080dd004e1cdc8448dbb02de05c4792404d809a4222027c0fb2021013600a9085032a0004023841f12be0eac837906d04d641ec843867f049e62042f19654802b011c0d280051f9600f484281950002011c20f895f20da5fe439a8741002a08947d440158e6a473c3998793000a3f2c01e81950002107c4af906d01122fc46fe823d211209740c18229002a48ea023c02d210600147e590810af642240238f47007a3864340906e808f00b4841908101ca000c83f80051f96011c83e804f20f60f540268052809f00b4841908121120394023907d000641fc197804f1f81014e1ea899e809f19f49fc92070fd6454a023d089000641fc837868111f6013a016c02d0077000c83f803b20fa0cbc20780051f960e6c1d183a121023d1c84380e5007a493c39987cb045500b6001907f007641f4207907b005a0ea41d38f4704f2421a016d07b000641fc01d907d065e103c84083d5008e0eb40164047a0f6000c83f908107aa039483e90870166213201dc00320fe0e2483d832d071e420420383d5072e00b67a3987d001f1ccc3df83be8007003c0168fa9002e0e3c0168fa90006406400b8341001d00b60498003203200b484080e50076108c03b403b805a42040019019007641ec00780051f96029c0238495095612bc83e8fe908124c2c8b697e2808f029c0019019001e00147e5804720fa1324a5a84f5072e40448b48f46808f029c0078ea7008e3d1cbe680530b0e4efa029c0471e8e5f3411e802d2102102403380a7000640640728005067e40440b2808302de14742b4819520f2422483782710d0242b2023c02d2102102401d907b0656019c053852b0006406407280051f9601241dd987d26be1ccc3e5876b20e61b3c0238573067e404404180fb02de21e409f92b30e3a44bc22e82950b522192023c02d210200ec83d987d0e721dec2048067014e000c80c80e5011e000402380d104ba02a4808850b1bfe15c401980250686014c91940a9810605bc78b40a780064064016908101ca01de84281750af2066c01d907b001e1de439b987d1e8e040c3ba803b20f61de439b987d1e8e42140019019001e3204004c0091fd100b60019019001e0e3c1a04003807641ec0078003071e41f41d483a700ce3d1c843802d04ba4224ac790433102105c469935f01523d1c90384bd0e9900b6007800308360e3c83e803b20f6023c0028fcb000212e4851929b210a312c8088fe9094603ec03b9524800700ec83d808f000242040018f4700c20384c3e8733005a41f421080a701a212e48fd8187210a404483c840b244e02ae1389088814f003c8408003005a41f41ca9087007641ec7a3987d0e761e94070825d20de3cd4341829105c23fb2016c02d014e3eec7f440a78812003c01680a7007641ec0018f4730fa1ccc3af873701c201840009525210a163419f84b92022097404181770e99029e0028fcb01ee03e405a402d807641ec016873330fa000c7a3402d892a00ec83d800f0f961d7c839907d09560ef484240038006003c016807d8752005a016c02d012200ec83d800f1e8e035403e84ab210a0ef48b5813280fb3d1c24a803b20f6003c0028fcb20fa354439987cb0ebe4c2c0588c4b2f4632ea016c005001e00ec7e5807d002e0ea47a3907b009200b41e983b080fb00ec83d800f000a3f2c03e8fe901f207ac84280a7015641f4625809481570e3c00740a7801e01f47f481eb210a05fc0028fcb01f2018c040803b20f60124000908101b6029c205907d084247ec1cb839504ba47a407e40a788120256a9284a300ef1da43ea930a807700ec7d48077002d01f6083957280ef0e6c007403b866e003c0028fcb02460fbc02c803b1e8e00f41cd908101c2493c39a91cf00ee0dbc239811b01f203ec7f493f3202101de00783a100020fbca2295a900ee01f4a61851d012901f603e800f07420e6c840803b02460e2483e8f4701c20bec4258409210e108c84297752112410c303867d07fe19ba04ac00107de0254a22407d801e016400083ef288a0cdc291813880770e8c007c03b0156003c027c38d20f5003e055833d084200ec007901100fa42140bd80051f9603ec0278fa921064b743aa875f0ed6445409f8fe909ea0f441f590810eca029a055c07d210a420c83e8499007600147e5800f202203ec0278fa9039241ec09183a5210e410c3038a7c807701f484283bb1e8e12f401d40a7a37a406203ec07d009e3ea4049c3f307e2067203ec423000a3f2c007901101f6013c7d49083000201f483d8093014e5f340128f4725ba1c9c1e88755015213d4978409380fa41ec0278fa9012640640af8094812700147e59083001e404407d92dd0eb205bc3b290810126064c17740959d4e4efa03ec04f1f520004753944507da)))) (q (q (ReplayFast.packedGroup 6 0xa5c36881f127ca481441887af107a581c1588c990942280a12eca09049f026c5074249a372282a120cb6527be53da11bc5a107a615b4418823712d627ea11bc5a113f208a436882970e4a116422d8a0312222812116c5a113f608b43d88973138508b6419856d04574cfc500422993f2177c507809b141207ecaad81391385089630b9179141507d604a81fb0d76147c97084de812b226c50186c506c650940f58b831386277404a8e0283d7280c36289ff112a281cb5486e518ba21cc03e8b9883b727fc44c889510ea20b404a8a07239601f48ee96a902ae564204ac1fb0a460724508976b012a247402d80b3a48a602204ac5232ed649ac50181fb0d76280498f80950b9e5d8a04ac0ab1416522c04a80b283931994505862f0b5645e432993a90baa280c0fa8a00837f59e44ff41a583aa5be20cfd7b10bad0676bdc905c833755447ac4199a0861e0a0c9cc1715922ac40eb8aea831758c45aa8c0103a2323a007c501001d060e81f82ce82eb1c1435482ce82bb0f2432d851b02ba1c120b2ce2f1c6a2a34722415d8d4e5d3a0abc52713790506667842b1a0904fe78e83670d5a152209cc2bb01f904ce8dd81fa826308b417e82d28253116c64941239282009a08dc6c506d250942658867084e0eec8c3410b8ca61e5c7d14107941a040ead18a0f0052348450440fd83e20002072d3171409038e4ff80e501c6282c36480eb0e1a03e697789c281d70bac4fc40e5941e5d6c4fc40e3a3721b5c31a91252e1a280437a8a0714060d2426685b681c316ac6ab85d481af558450496210a56280435c970d224a280c5038dd710f648fc11189ff141a5c2c8d1956a816b08f48cd82dd13f6025618080948167277416e89fa816334b405881e312824132058c6e3057e270c4fe96131412188482f8501128253fa055d4a710da02a63fa80a796ce370a04ac87b13f9024e172809307922272049c9fb05e227e203ec287138501de1b985a70bdd016670a878a80a7028412b404f9ece083c85b404dafe23d9a023c6570c8d011628e9200805b4d3cc1696e30a1d009e00b81e3156a0afc527904a802f14048d0401595a6074c5b6400f93de28240e889d280171c4481b903480130b6c6544005a13a449c2f691108007427c2f391128003002480c801507a6003c83d8001070e4204001907f07ae3ea419a805900163d1c0028fcb007a03849278735239e054c80880fb023611cc7a7836e802b002c7a380051f9600f4000800f20f60e1c84080e1249e1cf43f8800320fe101c1c59087016610ca007c00f210600147e5800b1e8e00f4000800320fe11e41a590810722005439a80fc802b00147e5800f210611e40058f47000641fc196803d001240643e191cf069a0f647d48153009e4b72007c00b1e8e0004001907f071e0e24840802720f5002e000838d001e420c0059081000641fc0028fcb20f6012419683d508f20d3400a87c080170e4c000c0092032000c83f80051f9641f420780010016005c016839f20f60ea4841930b0f9a473cc4f92dc805b3d1c0028fcb0016000c83f907d1efe1f5439e84bd1609005e0049019002e3ea48408001008a03840164045800641fc005907d1efe1f5439e80092032005c7d48001000a3f2c582802da37a3d1a005c495001240647dd8001a0fa3fa40058001093e420c007d29300fa3ea2000c001000641fc83e8f7f000641fc197840f2cce1f32005cfe920fa000c83f80051f963d1c01e800b005a3dfa005cf4700023fa483e84950946127c8429083000a3f2c01e800320fe41f4197840f00164204070800f249d009ec3e8733002b1efc853400b8012406483e800320fe3f641d384f5210e43943ed9207033100060028fcb1fd203e4001907f20fa103c004901900020f4c0059081002a41ec1ec8fa9004e3d1c04a9085083e163c22a803b093e0ebc841403b80924c2c016c7d10faa45ac39e936f2f45009e0028fcb01f2000c83f840f001240640a983a92022420c0bb849f25ba04a43aa40159fd2002c840907d002a3ea40d2800320fe0e6c33b9082802b3fa40059081000641fc83e840f001240640028fcb02a640440bb906f073e3d1c01e80df0616127c92781290e65002e001907f001240641eb83d51f5241ec0a9815f2022002c073906e801705dc83e800320fe002c3b18f8d1a19002e0bb80051f9603e4001907f20fa103c03380092032021cbd19525093e4214841818907463d1c01e924f063e057439940098016009c840857901ca000c83f8411000a3f2c004907d002a41ec024832d07aa1d242188f470fd60e5c3e2898b21050056004907d004e002c840857902ea00147e5838d002a3d1a004c027001642040ba800320fe0cbc004907b0076420c24c938b0fa21dec9744009800641fc197800b004e42042bc80e508220f543a484311e8e1fac00492072715009e0058175000641fc0028fcb005a41ec0248f8d004e0ea41c78f4720fa037492787371a19009e841800320fe021c016907b001610440ba8f8d004e3d1c0028fcb08f20cb41c9854720f90026005849909460024841402d805a4044045804503160694001907f001610440ba80051f960004030803d01ba493c39987390f961efc085877b04ba066c068841d20fa0cbc7bf852d0781011600580051f963fa41cf8f47007a037492787331902) (q (ReplayFast.packedGroup 6 0x6fc0e48a070452282408e8427045907260df809301622834508823713fe10ac08e81c8846f024c98781bf9386024c0588a0d142208a450481bf303654c412441bf816228344e18229141206fc2138a11012608b67c5852b2a6208b2114c9bf012506fe04981bf039326fc50441bf9386024c0588a0d142206fc505953105ce5e6cc0d834511c906fe8dc809281f303ac5048157012502a60ab8094812703e450480eb141e280404989ff069202c45068a111386187c05491251416199413c40a981f228240758a0f1402024c4ff8349016228345088a07015210ac173970d141503e64e180b1141a06fc4fe828701f228441148a0f2b220724b4242298c765b9c13d80a8837f284411481bf2dce02a20dfc229037e284407c84cd13f21b340588a0d224a282c33281da8453270c07c80b1141a284450795910392188cb5341db9bf6378c2138b7881f3076c07c80b1141a284431d96e7015244942788a0b0cca44aa0edc0f9037f02c45068a1113865b9c30c822d015103e60588a0d141e03e431189c281f3284450786c10dca024c439872b141e27fc0588a0d03b617ec9d78a068127048c5088093015214845088a030d964494ba284412b4213c4505852b01f2282432f863b0bba0d7c94883fc81f302c45068a112b82199407c4093837e282409189c30caa575450380b1141a187c508970d13f2282c0f895310b4223fc2978093140906feb73812387a6038e50780eb037e2822058ca110452038c05880eb2b46283a071c229142208dc12781230152038c278844d1bf5093eb178637109e02a211bc2291422283c07580b1941258bc05880a8845328440818229141e03ac5048639283d08a605889ff137e18f427791b9141208a4226933518e248a4276422981620ae412740e593f207c44e140b191365c1c50780eb141218e432c962f0162176cac840b1ae0e283c0758a090c7202c4a0f8a0081635c1c50780eb141218e48d6886d10d61fd43d780e513fa02c47d18a0b068a11ec34f89f91b8a270a072d707141e03ac5048b4316c608a450540a99402281c5018dd708b20394155863d01522824164823708f50b261a495a313fd02a650186590152587a155ca03141e03ac504863916ce4b9a072c0e51412283415583d3037d03965068707303603ac50780e5138618d4a988a0a81cb28341558a011406375c36587073036281c16480eb141e270ca988a0b01ca1ffc4b783710b6656f2072d5311416203c8e880e500310b269548a08855728045018dd70e0e606c50389ff096a10ac41389c90fea282cb858dc314120d1412ec62f1f45093e50186cb0e0e606c50383d301d6283c2de921d110620cc3fa970b1402093c506825d0c7a282c4fc82ab084e16d45bd89c28557281c90e888510821ecca7289c30b4218540f885f3093e0aaa15cc0eb141e46444fc86af0e0e5c1cc0d8a0b0c7a1ae417282f113f60b3c16889c3278a081c30a81f10a064292127c0eb141e281c383842b023a606c127425d941203ac50786d704ba4e0c500425d941203ac50786d713fe58745048a0701d6283c8c984cd0c625c1c12e4123941203acb838a0e81c727f409180e284f70ad437e426b86921684308934d1af220cc15c40e39412282c1358a1104f6283433280e284f718f495e865d10f5048e504826b142227fc091954913f509ae05a827a823b1c1c33d85bd023a281c26f8345224a3784505411d84d6281423084e30a5e5d7c505973d023a53ba135c5bd09c61c1c33d8519278e0d146f093a71415093ebaf8248845703ac50780b5045609ec07588cb141d08ae0758a0f0daa50740758a0f09de133450380eb141e1ae450088dd247e27fa075c24f01d608ac50640eb84d603ac508809b112e4e144a8904c84d708ac50680eb1422026c0818949209903ae371809b01d508ae371809b005227fc1158a1104d603ae075904c852b134c26592350a5a1174214842f11763842115ca0f0c3a27f41e98295141608ac3618a07085601f45a8429593fa41344a0887a84f708ac116d125141508ae4fe887b13fe08b45078657131e0d24115422d8daa13c4a0e40b58b7a270c13d8a0b0c2a08b405a89fe84f7270c2de889b0c6a02d44ff822d0c3e2834a4583050d2102d605a8b7713b909ae507824f90f6026c4fe40eb941e27f4075802913fe25045058613131e540c1a4852b1402558c5078613131e540c1a283492f3620d45004123938628240918a0d049e183c3108a0f0dae464c9c191252e0e13345008a0704bb280cb8582378fea1944b0f41239386282430f823713fa0a1c33d825d2396281c892812284bb215c42c8855106621bc89b9223141e4494503887b0cae08cc075881f243a15b42e18a0310fa2802127ca090c6609749578427049d097631989fd0162283c36b919327064494b8684cd1402281c501887b2c9a1974b0f424f8e0e093c36b919327064494b8684cd1402281cc0d964d273108de504822d049e46e4892970d1402281c501981b0856375c8d2970a845b2824127822d0602466a116ca0904ba09ac00789f9046e28048dc8a0b0daa1c541728657045908de36a82371416088c892970d141a281c5018dd711b909e612089f884d7097436a8a0904d628041a482370b96282c41c91252e1a1fec503970b140509ae12e89fb138628248dc89f91416) (ReplayFast.packedGroup 6 0xa404d8a2d145602e41868be52cea55bc5178a350a72147c519802d057a14ac7f9849b0156538a18cc2fb10d644dc43687f5035228ec16a8a31054a28fc18c8a392dae0c6e9d78a348633194c16a8a31147a50d4a468a2f29f64e520d4cd210616412451b831906360bec43687f505aa28c451e93b1145e07f40d48a2c8637197451b831905aa28c41528a3f147a28d4ae9891514660d643498a2d17ca28ba18cd419061703244f042d585aa183c1648a3d05aa0bbe311825c85ab0b5451b82ef1a4228ea177c2fb10e61cac1778a2d05aa28dc1528a3f061628d42fd866522f228e2185c2d5275e28da17dc2a5147e488c51e42ef85aa28dc2d682ef05eb183c98242ef85aa28dc2d6930f145e197c1528a3f147a488c1778a35025219c451942ef85aa28dc32f977a85ab413404d8a3c859361c451d42a5854a229c82682bb1bd50ae614391ca854b024c1528a3705720b8cacd89e0857328f4ae98a35054a28dc51886c50fb221b43fa82b9145e116423d8345284a21b43fa93e308b221ac04988a105c60b7c14f89e12cf21c943308a2d0b3e31742ea863914750ae61528a3701260b8c88189e0854b28f415282ab81260b8c55b89e0854b28c43628a2f29f61ba443687f503fa00a45164295937e28ba142c83d193109ee30a825c84f33604584861f244621b4419880f0cae30d4ad5892d008a167c34d8c4d1af509b64d6825d84ba274404982db138a0b8c4e082df138e093c4e9888f111652ac11981c1039e275c9c486b30b66483c4ea826d13b5097604982e313820b7c4e3824f13a6607404d89d8849f03244e0809305b65dbc4e2402b88ba14e4baf95c1110620cc407802b269901de367807683075edc0c14249aab64c22116c0cd045909060468b18846f5f447cc422d819e531a115c5a106924732098cc07272e15640a68131226508a616f8d98844b18e4a6d4139848204e2070c6f30ca603820fac0cf07a107a62d68daf3011043e2d6810f037a2dd40f49247293507ae95b8b5e83bb0a0c1428b168393293c61441bf8c3e07542e5946b054904fe15887af106104e69a6883310ae20c489b866528620b9cae095092aaa1a1a091c63130e104760f88cd70001046e06a940f24a9042e08588970a961c6408d810b0aa21ab4355980127e2228c2a5810b2c42009a08dc54b02161c642a886ad30024fc4c04410b8356042c22797d68217046c08592730649046e085854b139a033c05f80cd03565f5c21d813f1ea5042e28b93bf0d461542083d3170c8d02ae27780ab01262adc07cc2e313e902ae05590d9144a02ac86c84cd09c229fc36280f9153a50bc372886d0f520d8c46d80930526149c2d78103039e0b8c15289f3022607742484103a74a07ea07cc0ab21b2026ca6b40eb85be292a072c2e313c903261718092815702ac27582f5152202d6049809b2c7902ae27084ef099a02ac05a82f50191038e16f8a4481af0b8cbb789f08193032443688330126035c04982e3156e27ba06bd57105be026c52640c98dd6541425b40b5839e04cc04980b505c60b6c4f794ab146d02d60e7809303aa34e404982e301360b7ca5589e2815716cc0558093016a0b8c4fb82db271228fa05ad435019202d42d984cd0db6038c06b824481c7313c064809305c61b6c2d9824503da133405a86c50dca21ac3d796bb0136277c50a894105b2284a06bc1ed01261b14372886b0f5e522c17296bb14410326311861d285e274a05ac0ab09c2133454186db016a295c064861d285e29ea064c6eb10ea20b406440b5ab9a00a453d40b185be024a055c0b506c6133436080b10dca21ac89b80ab1f4618bc06b85ad2dae297c338811b1511035e38384eb09c2295c53e83c32e06573a05ac0ab09c202d406b802914ad035e05a84cd0d8202c4372886b226e02ac06b87070786026c50b96751481035e26686c101621b944359137016a21b440780ab005244e43358a59052a59d404d8a40816b133436080b10dca21ac89b886d101e1c1c05584e114ba29ecb6b8a9b00320f0c1dd95f681631c1c05586c109c2133430b861d285e297454d8655078616cc54386e91926117453d40ab8d821384266842b015602c430e93d314f502c621586c10dca528443988750a621cac41688bd1172472c18d91dc8157133421596d309c20d8ca1294a10a62097453e40a9952229ec52e8a9d18922a8204ac42d0127024c04a8a08812702a404980eb016a283a054c07d07a6038c049807d020e040c05489bf237228246ef822a815327f4049807d020e040c04a8a090456035c6ef4095acf201f6049807d141203ac50780b513fa0254506822b1bbe46e406b4095b0e201f4504809301d6283c307822b0c7a283203ec07d141a18e403e9871141901f6055807d141e024c04a94fd13fe02c450580a91386281c30c842b01ca42741cd8fa281cb16c432992fa816301f45079561012502ae03e8a0f012655840728a0a8153024c36a9740812b01f431d8a0e80fb1b8c0fd807d0b9a173c3178a0b2842270c09c89f880fb01f40fa80930216282c9358a0114064c7c055407d80fa280c0548a0108b2564450387d910da1fd423d8345284a07aa03ec0a92b2227fc503842b112a0894375955700fa3172049c0b1141a024c08e8a0f01d6282409180f90129048e091811d9386024c0588a0d1422))) (q (ReplayFast.packedGroup 6 0xac42f88c99043a05f413886670512004a0b0c6570dea4f3c35c8f6b25be4cfcbb486ab109e53f40ec85df1baa0c8c0b08da1054e45fc0a5832505ca29fc50d80c715050a9e4979771258d0586355815902c25f3c8bf8a7f14f62a0cb81953083b318f4a6d81d8852b4a4c966825a83e7114495741d9ae0e0bba0dfc2e313d106a636c968308c25cf41c582a68057024cb1d802b03524d744eb811d14490506aae9414805706a40158345028206fc8ab863b03b206a49ae811d13a507660a081a90cca00ac8ab860f0df21aaca23863b03e6076457582952b82221c39582db2dba329c9c48b88852b14ac298853919e233a428b853a83b306a40a0802b068a06fe9a68831226e06fa0a0c1a926ba0c7c8ab863b22aa33fc0d485a100560d148ab860f0b86511c8aa8ce506164d741d2839d15e2335c0a087cf19ed0506419885710721fec33d93e319b60d7466781412cde472a015c1a906161be43569155288e00ac0ec8ce5066233fc2d08af1125a20e43fd87cf19ee4f8ca678cda83b3455c31d81a90056511c0f9829506161be435681d8852b00ac0d486f90d560a54be5819305b64e2457141f395ce0a5466f41d98f9e533c67893d719a906feb6194308057455c9ae86f9061606a431d811d0d5a00ac35f86af22aa511c66b800100ca07cca6781bf16aa2cdc9eb8b28837f1ae491f8293037e2cf45918f43166106fe16d85a12f9607640df8a670b465d7cae0832b0856220c58d88e910c64f5c22f41bf8ae614c459981b515ed00ae0d491570df21abc356935d22aa511c35c863b023a1f3c5a68b35168e0b8c16d8abf146a5da40da8b1f00562cfa0d4d1570c76024c171809305b606a437c935d15861aac9c48afe8353024c37c86ab26ba06a45c582db271232a20d4c7cf01261be4355935d03522fd49c4985683534d748aa8aa701260cd40ea91570c1e0c2c2fb88832bba1eb43fd833d27c606fc3e7935d0df214c490e914922f60b940d481e317a20ccc0ce41a9a2ae1be435f86af270e06a219ec7cf0df21abc9ae9155288e37dc5ef9787067a469c28e89a4867b0b9417893871a7d0cd69ae8a9a86674f1c8b241bfa2ae18f419980930616455c9ae863b2e120d141718bfb17162b0c14981be86671f3c18c830b26ba4554a238a6f154e2a4c9eb8a7c866318ec8ab43198a4e5e1a185c8cb06320c2c9ae87cf0662455c8aa94470c7a29bc5538aa315265614267853121de50fc87b4331a88e4d7453e830b86164d7418fc11d04b90c564688a9c86170c6450c87cf2c760c7c4fc8315288e286c1858a1e863f4d74511431982261be4356973c862b4554514430b944a14c426795c10cca2724441842b10661294151957085f715cc497944f2aba078c12e84cf061618d417d955b1542288454d853103e24282185c92f03c611cc24a86b90dea1b5c18592c72ed25dc2185c6b925264a440288f950e590bee04984cf08e6125435c863d0c6a1bbc17d88e1061611c47ce430b847a1ae41e988e12e0622cc7bd80372892015c7e242fb88b2133c239849519425dc44688aa714be14c41a4910a85df03244f442e985d232aa16ac1d117b90aae525828715390a9e2308918852b0754be541b78dae367a062c0bf018a452a0b7d15b238253f415d40e1854a010c51f816f052a00b403b86d70dda1b643788a39142628d4518853101260a4c12e81f101c2362c7c2832101710386852831524fe61ba03bc25d00ee28dc016809303aa0c2c14a84cd054a1ae432b88cb1ed64cfc5168a332df228ba03bc077005a18b414a80e10ded01de51c8077147648440164077852a05bc51a8043147e00b403b853109d228c203bc043147e19943648295099a05bc51a82a5005a229445095c11106221444388890fea2004420872b105a17ec05584e9145e28c49f1857f08b2370c03b88ed00921c2c78a88630be206dc15392e2852b00b41558a37052a00b416a8a3b02de28d40218a3f054a0bbc37a86d70db228e45188665099e44aa177c2ab146e18ec01642ab805a05bc51a8043147e0aac29585310a5e28c451986d90fbe4d3c86d42ab855600b416a8a3b008628fc2d1912d14710aae1558a2f005a0d2417741a9805a18ec0d48a3685ab0b5417d8d2d146d0bee016825d05aa1bd450986d91462464c51c809311a2116422e8a2f14661a4c1b642d58c7a00b20d4c043147e00b431a863d1472388451d416f805a1ae404982e30a464efc4f04043808628d401684f1008628d4049904d05c601a44f04043805a484418581a914760b5451c802d054a1ae411e86572ed23dac99f8a2d146628bc215845b273628dc12e85a10ada0d247068831107220cc40687e5105a215cb1083e3057214ac021942b0b0205bc7f041a9946228ec01681a905df232c51641a985aa28e401682a50d7206a45178527137e28dc12e93bf13c2557c8e985a4835300b47a18a370b5a194c31d85d5068a06a216ac573005a0a94ab085b3146e048c51d82d5145e5c34b048a310ce2133c46e8a2c85ab46e401642c9815603d2152c02d054a0b244df8a36859300b415291b904f628e2152c60f054a28dc12e861f05910a9630782c904ba183c7d18345145e00b430c8a392dce49a48928a31145a28d40d4c227265900b651e81a914760bbc51e8319146e0bec435913705aa28c41528a3f1426) (q (ReplayFast.packedGroup 6 0x2a7c2a74151812629ac5498a91023f1b3c22c849503aa328414992048057031403d860f00ee0034465825d000e1254015809314d611646508a9115261b4ca73402b800e125401588cb00ee01ec006811f039e0544ae8832505ca024c0b780c7218650fc17d416f94e229b4537953d05b629d486180e082a301ec006825d000e107cb108151099e29c45368a6f1afa29d20a8c41f2c42047c015800d000e01ec21382fb14e229bc4e58a74823f001c24a88cb00ee01ecb288137284e081406283910491031603d800d00ee232c12e8007092a031408f82a70419031603d80771196001c24a80c5023f09441029427076d03160038495018a097410691bf28ae4c049638e370ba606f4bcf40c58dea1aaca7e807b001a01dc465825d000e1254330985b0baa556c062811f070e50fc0a8816f143e2a5454c8a9303e219940d0416f899e29bc53a85311e6105460a8818302de354c8944183974e3ca20b7c2131fd641d20a8d1172122084c7b6411f800e12545e283b6818b001c24a8dd480f701ec31b86f50d5619640cf93bb0d5e1ff4345843f01260314112807a81b718dc69640c5a48a060c048407b801a232c12e8007092a18f4153807b006a031203dc8cb001a01ec00384950c7a0a9c12e836f00460316101820c80f7001c24a88cb001a097431e82a701b60ed2006c0c5299e1ab48c8912d02de01dc03d80c5278e4bfc08f802b22ba001c24a831d2336159ca67846502a23cfc465815b0d5a1bd4293953304ba1e047d2818b04120e441c284052e06003411e809483170944709820482df44b406292ff023e494488e807b0a4e3514bc388f301290316062912d0262031a062c0c5074a01ec00384950a4e54cc12e838b0411031603d852700561bd424186af0d561b5c0fb973d26b60314949831324520d5405b968928b235147f7816f05960732062c007092a097403b807b0dea1b5c4df84832e7a044c29386bf29fa54cc0e58387041a03140f6981902623e140a881a302b6094c6b497b31616024c0c58b7d092a0a4caee87a70f5e0ac4b819069093e41920c5c1d1182e062c178984a839701ec12e8007092a0edc06dc251041901ee293807b01b60ab424640db80f61ab437a85cf267d01ee2938270801b4bfc0158007092a149ca99847304ba0b54185800d1eee426c10790c0801b072c06d9349063a054403d873f1fbe0034196882f217a098484b430b9f563c6c1078fb085ab3da4846820f2175072e06d81cb00f60cb481642ad8ba64b7a128c21d0dae17f437a40778a4601da0edd03f05a1068630c90a880ef1ae40d5807703b61cb40d58597000e12542ce8b8d00ee00ac0ed944f089e0c94871819524ee4494aad86b911960944156825d278e0d6c0d04249841209720edc2ad049206ac003849503b6449412e8d4504110ab694994392f9101de0d5859d089e01dcb0c8289a59a176203bc007092a18ec14491250d724b1c97088cb035616742278007092a5dac31d8289224a4b1ca2286f50d5626fc03b97c8851309240d5859d089e00948ad82890c760d5c1da428983561674227802522b6449401a82030492001c24a81db04ba24bc1044249835616740038495224a0974124821d07220e4c144892f04190a260d5859d070e0924bb591bf0bb109c6bc381e2849344940038495036a0e1421e8594843b081406791b283b73eecc16859683b3606412a41bfa4c6080a0dac425266e18d44344101a52648a40804007800e09720d4c6150f19058616d80928263081caba88f4818f024c048c2db01c1001e0489193000e29f4b838091818e5c3404841058b6613243234091800e024406340d385c627c2048d6e70126232c5518a9b0db21bd40d48a6f03aa1b6437a860f14be0d2416d80e105c627c4c0e95850a9e024492940c7800e031c31a8a7c818f001c37a86d714f90056063801518d9031e0ea82d4800f0764049800705c627cc04980c70c76001c171860f13be004c4f740c7800e024c42781be818b35141064077abb24b1ca7c97912886175a003c02b00ee4a4c00380c529fa031c06996890cae0a52069c31d02d6058c90d9468818f1bd435786ad29fa0fa42ef9293049207649329229017e034cb4491c101e237ec9e181b50cae4cfc54195d930220e1407b8f3106fa18646188e1f0cca48ac80740c5843a001e2ef80772526092411e81d901261b6442796e70352183c1d583991f0e37ec06280c7000e168449680131066287c42b81050bf6285a082c6650615001e1d2929314da001c0f88a20800f001c52e8a910856422c23c9098800f3f440038fcf246e3f32063d811020a2462062c0c5153901de0ec80930d720584307863b04e206a403b8a9d2ed2031606282e5144a0754368829303e20ab4aa197dd0f61031616d966b147501de015816104e206a431d86ef0c1e024c144801300ee031c015831d2f0e2a8432b9251018a0c04871809d2fa63e54aae941526d1031e03b93532cd6357a03bc6d10cca031c17282f116ee01dc4678a5d03b604c45488a8708565af2144ca2105120c2e16d80770a9a28a2144c5a1125a20cc42b8831107a075436486652a62076c4cd901d0d0a1a1c2958a1f06e215d42bc820f1d0e3cca138c161043b183c31d81d914fe024c50d8a7b002707c414986d10b420754496883110761ebc41e8791055a) (ReplayFast.packedGroup 6 0x72c48995650b5a043c0fd810311f2242416d937711fa1a64486410f8d7621b44078083010e043c4869377121207f485f890483fb021c041886d101e4ddc48487e127024f54487410f8d7621b43f0810f120a4e049fb890e83970b8c08f809b10da24dc47185ad0f3a203c3cd811f0106021c0e581cf0c8e07ec08183c903e724cc9bb893483b70b7447c41cd8d7659e4bb1895d270228d20e5c081010a092a0c1c92b1202060c4c1976f2ad1060e08f89470d8e072c4c28083010e1874373886d101e060c022898126ee2adc4bd41cb85da047c0e580751305072e49582db12b25dbc480412992ea5dbc4db411f8252047c49e418b8896252208fc11f02520b7c4c34129823e04a40c582e1120223e20c5c129120224aa094c18b24a604a40c541b592da0b6c49b41a9a6ee2652094c129014201fc0d0d3a3053624c20c5c18305b222920c1c95905b624aa094c1592f0d047e08f8129025f13c40034129823e04bc49e97650d4a4e240944151aeca1aa49c3411f823e231c46f88c11126054499f88b482a3024c043808326ee204c3f18007099a56e41a2881508b61ae4040923f113e22bcb2c83df119a236427493ad117a167c350411f823e24f403f8151079e05341718921046652ac9d18f9f00ae3d320b7c14d0a3a01fc041808701021c14aff86a91cee393c21181db01da1a3a0a8c129127904be49e82e3124104a616d8978823f224c35c8f6a816b1ac4233846308ca498c9c482d7006d01d604d811f016201d4097815100520324b4c886d016a05bc5d18129174905be4078029013605bcae48127808a049c6b7416f901e026c094816f1a1601140938d7a82df0b6c61a407582a202c404d807509a6292203ac09b0162047cb4c8a490162026c064816f13c6026c03a886d101e05440588a47024f4df4093913082df026c55b8b9082a3047c058809b148901d6b4f807482531b140fe84d1236d049e09d83bb024d047e058809b0192047c55b8835181a0d144c78bae823f04a408f809b02a236746c186970c2618746d28b631b51054604d80c902a229ac5d28279013605443608b631afe1684309809b005216f461a929f16210546360812901360d244c7815102de13548d6886d090220cc3fa85c9054628345b18c3e82df36645b18d9a82a31874911886d08fe024a094c09b023e00a406485bd016235dc6b88ba319622adc6b584d5235a21ac89b81291a1211b48ba97d50a5635bc36f8d750c261cbc58841298cae01146b7852f02521accb9741458a3a08c4a20846e823f00a404d85bd0dc6047c0a28ab702a2024c0b782df194905be4c7822882a3026c0148151028a05bc55b86e30b7a047c0c1818b05b6026c014816f034206a434b86130c3a368a0d4c09b1a1626e46bf41a1813600a40b782df0317026cba8869718c230d490c81cf05b252ac6124183813600a40a286e30b7a047c0c18c3318a248640e782d91205060e04d802903060b7c658418382a2051455b86e30b7a026c08f802902de36e436386e710da1fd416d82df1ad634246ba96451ade2b648e3416f8ac64e149a985650c96252464b4145813600a406481450dc616f404d811f02de00a40648bbd17ea263c1a28349106a29aa0a8c09b0192195c61d80290dc616f404d811f0cae05440b7d40b0136184c4c78697068a20d4b0b415181360516b2b8b68823f314c5b18657004d01d61b283cf029a090403a40d79cce397c3408e6a818b492412d40b783ce096203dc08f028901de05d80bd016e01c69d98f968057068c192400b801600ac01192c522b500ae00591e7064100360af832680170aec003d12d00564a4c038800d04ba024c062800703e6499418992cd023e3f6c007954501a618540d4906b20c63f240f892aa800f0314a7e802b001a01dc465825d000e125406b8e1d1c1e002c092811f017a4f0c102807b0a6205445518a7103e24f9a0a8c6192b0901ee54a86191525002e06294fd119601dc06b8e0f1c3a109c049802b001a09740038495062e002c08f807b02a1002e05e80ef278608140058a95152607c433290a8823f0c4c14440d7818a53f40068093000e125401583e900ee097408f80d702de447c804849b093e448c88881b5278658e20b7c39f01e20a2206bc16f1526288c5378aa7099e20a417880d7054905be30c8a95144a29c45558459099e14c4736857d0bc220b4350411f84ba047c092c1250c2a186454e41259536187c551411f818a53f4049800d00ee232c12e8007062e054408f8a9b14de297c0ea8349099e41ac886892f2ee1047e08f8a9d14da305455040c5801a024c003849500560fa494980771196097418b860f074a18f41d583990c760544650829300f603142678a6d023e29ba062c6d30c1e401c7e19109221e049404095430942128c2be8689104e20ac13e80d910c61cac34285e9220901ee03d811f153a10ac52e407bab0a2a8a015c0c50c76024c0038077001a0c5c12e88cb00f60314307815102de00ac08fc1d50d9e1254650811f2c1a0a4c0f888b514aa22c45388831107220cc41e882d10ae481464c849723b900ae0b7800704ba232c03b800d00f603143078151005612546508a9d14ba29b40f8842b099e272c84c8c7f154105be54d800704ba232c03b800d00f603143078151154600ac0ea8a6f14be561426783491eea))))) (q (q (q (ReplayFast.packedGroup 6 0x4ebc00f806b0266011c7cd9808808f0c04094401f803e068c18282a8805f059ca56816a803f007c37180470a524ae401782bb03dd011e641801f80d6011c32b8adb0606007c35186ab03ee5da43238767226a009404e8f952fa5007e32b804715b60c0411686e324c6143400f80b6808f2b6c11e806901361b8c18b8843034e0c7432b946f267e438c8a58dd1080a011c7dd84f302be05548588ff9202640cc87d92c900c605dc13281dc808f4efc35186a50e26108c02341b5a4c60f2c01b409faaba051a034c06b0dc6517c0d5809f051201a43d585552186484c19240698dc6027c14480690356517c035858b218606d40e68717045a38920e6c09f00d21b8c144806b0356430ca5780a1014a148c35181cd028d0a26182939c813f517c0358c8305120a8c1818301089257cc3d5809f1bb50a8e371939c85130c140154145834e569a035c51d00d6157c0a282890cae51540fb90e30e290a261ac8969190505161ac8969028a195c641414580d625a41ac851d0ab6042c7b586a50c8e0cfc9988c8280d701ac4b482891906069c32b809d018a0512144c289290e438c38c4289879a15846b2428586022b6a001c0030bca178c847407d85b601f213ecd11012507ce1388acc821f30740f88ade8107039c20581f280270a4c30886d103e2004c0ea8083240a043c41884a1050909e6bb795aa84e355b4607425997b245f2129cc2315960ae46104251963a308a127c6e3004d077e0ef836b03f501fe03f92e4849701fc8ee424980fe2aca120c07f0c0108c603f9514818701fc061422980fe488200dc07f0035084e03f871c841b01fc3a9420980fe1d2a0fec07f0e9907ce03f875083d701fc39041dd80fe47ca0edc1eb03ba2ed41438ac6839b164496894028397080410381c52a71071e297853919b90326af18c7480ef001c15a404380862a2c5478043019234849088e0b21b248446ca92110ca251fc8e48aa518f601dc677914b1b9e23445a240c9838e0324690809b150d071e06481c718f20b8c2a68bec838f31e40d4c2db1a95032606495e92bc903260e3976f019206a40148e08838f03240e5968703531b8cb1181c700520adc0d441cb81922d0c5d840c98192591a0d4cce91c0e03f45a040c99292578463c4043951e032402181cb2ede024c0d495e883972a3c06480430352024caf195e92956073c90c82df128236420dac0bd017e3f8a0d4c0930a9a06a40da854d02c228d457c862312c60c5c88196791a5e347c26a8c5d0dd506d62a68093275e06a616d809b1a8d010e0648a8f0126010c0d4854d2f4d06a654780431b29032606481a92ca6024a0d4ca8f0126010c54782c305b60b8c5cb418383e205ba021c09305be060c523800709e209740d48c57000e13a412e8a1d14d229dc22c8a8905c627ac4688a872ede0b6c02141a9943a18d43798a8918fe03f20c1c4ef000e060c18c9640830713bc00386b905be0b8c5578ba882eb33241e8416f850648b4c1e415d854239920a8c327290a054466b8f3504b905460a8889101de456c9488321052a094c381921b0e5105660ac90b70d0643d20acc67d0cfe42ba0a8c6b902be4efa09fc6db0daa2a9435582b701fa6064451413985b634da094c6d51b09047e36a8086821f55c40f8813e8207107cb4d40f980fe04e2043c09301f2024c048825d016229444a08aa5144e0aec08e40838c2a5832040c5350cda53aa03fc09305be060c08f809b0106021c040807f023e043c4dd92230c1e040c46991c511e1043e08f8087129e1b1c041865100fe060c49b82db12da139c9a1926b132a26845ca88be8207588cb2d40878106093c040807f023e471446995cd1835020e46c811f030601fc041809b28c223c408f807f01065184373861711a6238c32982db0b66183c0cf955911ce19249c492448107047c3638925023e1b0436286c703060b6c4a5895712860c049a940818306047c04086c70d8a1b04492894b12ae5ab416d89428103047c0408183013601fca3086e90dce23c435d8653285e23ac26a93f711dd020608f81830136020450682db0252246a040c183023e02040ae851b28ee026c0da40818102060c08f809b010e23c2040c183023e020404186c70136021c08f8183028e01fc0f189bb0d262e5408589950dca13544d740878d7619647b5408380fe060c08f809b129e18ac8e288d28103047c0c1807f028e488c8e2860f11a6194411198370b66078cc0c9465275901fe0c1808100fe040c04180870136047a043c1b5112605ba041c86d101e047c041808721b2026c0d489a88207047c04d89b6810b0b6c506407f810a040c0f4811f0dc601fc6c282fd05fe3c82081c9392ede246a042c86d010a040c16d81da820723f41718926810b19844078083010e4cfc8d8808505b625849bb8966810b020c04381f2810321b440787e10306047c04180870136040c11e956501020214bb781cd267e46c416d81f2810b08f4ab2893705b625b4180925304660b4c0ac8174810321b4081811f013621ac89b87e10f6e021c040810f129e26ec042896d0466072c172925302a202944d783df1311072ea1881ca810b020c04282c6839761cc469410f8b5a047c04d8103047a21b4ab287b7021e020c0428925127e5dbc1638926821f21b43f082db27120732081c083023e026c436880f010e) (ReplayFast.packedGroup 6 0xbe06c8247051500a614c9326801303440048011003e1b8c01386bb247e007c068800900221b8c01392f903f646fc98080290a3a05346e08723006d00a600f80d1001200443718027056e41440008af516fe502c0f88ab48023494c04480a1034205244984009805201d400f8d13001246c40344009805e01a4b3c9263002207fc57a801f0dc60adc000802901a2002413c84d504f9002603280090d8e1ba4439872b04fa016458a8a0d04a60b640f940598d8e1ba443a882d10e61cac16f8b131882092c02c400980121ba4439948116260164bb9872b04fa0ae4607804785b6326a004c6c300123062017c02900ea007c6894011808e02f4067802f020e042c35d85ad30124e8411a871b02ea14a4acb807b2f1211ac35b810d02d2004492281428217007c017810701a2093a083c0cf0cae498c11794970c9650dcad988c4805f032c0688029003e509c2948069014a381401740d1803e011c38a871301a247b413a8f97020e110c22b4107803e00a403a8d210ca2011c346860f0e2a03448f68275306e33e43738875105a1c4c7cb84270a564e146e8857d0519034605b801f005201d469091a0816f01140c5405984a20b7cadf402980b200a405b8523277e007c5e6976b0dc60af45cd40b78a46007c5e6976b169d00a69358059275e041c05b80d10c3a007c0858be50052049c1719656821730dc171973081a3007c5d840b7a75e007c8d04069803e2e4202cc04730f6042c9358651088e1c4c325855708a63c8a023c6a3008e5d9402386a301a2016400f8047023e01a405b86db0dba043c093d1a118fa2f9461b410f8c1e1eec70a405980d2047c05b804702161b6c36e86d50d7e2a946e7810f000a049c094860f30e20162094cc55191a30741158297218630ba087c11f0daa310c16c8c2f021e590a08fc0470d4644fc08f801f016e011c08586db0dba1afc3838127025213440218a7d08b604fc8d0861305be32cc6b68293045504fe02386a32ec904a602386a32eca011c09486a3127504a6093811f003e02dc023810b0db61b7435f8129003e4684374886d0fea04fc30e85c11bc904fe0eb88d71efa2ee45c085bf2e4104a6a1991a115b2502a093c0470d4603463299762816f1b5406880b717a9041e00f961681a3011cacd804702161b5436d86dd016e2a946e78c6519b237644688b2e816f011c00f85230d464efcb0b4069808e1a8c89f4047808e007c0348a4305be02dc023801f00d21afc374886d101e290c53580750db61b7462c8c5f18c23484506861701a2311c0948c5b2262132c1dd84270a523e22068c8730e560ae456840698126011c00f8075020e365c05b804700ea0344083801f0d7e1ba4436880f0fea1b74034923105be0512034c04700ea041c03486bf016e1ba4068812705b619ec3838043029604fc4cc890a827f21ac3d78293300a04fa0a5c6db1332465209fc2df18b9049e00f82df1ae5041e04980d1008e1afc05b801f00d21ba443587af10da203c3fa86dd020e11ec23e8345284a04fc16f82db05c60a7c093814b300a317413e976f1755049e6b88d09024e2e8a0a5c2df128a317465b413fb0fe0b7c6b6897d18b9041e0fd81cf08b250cc23b987f05be0f746b6406981a2011c03a80b700d2041c00f8a0d1a4231d461e82d9133230aa083c0b7008e01d4068806905be007c0838d8f133252ca083c01f1a42364c16d89991a2d01a600f86dd0d7e116c0838d2103f628340e786e9286621b43fa82db08f60d14a1282df00d2366a083c45b003e1b7435f86e910da1fd4407847b027e051408386512961041e36e86ab05be041c63641459ae6361c296894d226104fe00f8d9680d301a46c441298d5619c2023c0470125043e3559388808f1b54023810f05c62fdc16d976f1469043e08786d5016e04a409f87850daa2664b2796430cf61b5436e8be30d5e36f409d82e30a0a57ba09fc0470252043c05b813f0cc246c436a8d290daa1b74383958b008610ac35589a72d1904febb78046825359e4023410f808e043c09486d51a06275c36d8aa520a203f415b854d2d1d04a636a87b8821f3484023c6d5021e04a45a98cfd05c62ffc023813e82531b546ae410f8252051436a8b2f0dba2cec14980b7021e1b5436d8aa50b421afca3e41458daa1b6c55286dd11a2373c4cc86d50db62a94468814508b257b20a2c6d50dba562a094c6d50db62a942d080b70dba1a8c5778cd919c618546bc923f1999043e59080d18d4648fa05bc6dd0daa0bca04ec3c71a610076b3790ae800b001436d8715063a069c36d8715060240eca54918523f10016002801d06420c047c2801f154a32b400081f11606043a00ec2bb000b1b544b580070d7200748cd9621125231fc181831d12aa22447cb9217075a0e8400296b104ba26b400081e3047a4fb47db809d2cde09841078f5d1ece3d6c026832f0fb902767a8806baaee3eba002d19b12520c0c64281a701a1000e0018004803b069c2d6865300d6466cb108303003901ae00f808680d31ef49be93150995007e37195a7003e2b6c1818069034e264c9d040698dc6007c03482850d56198449481df1b0a01ac0da814521c501ae36e801f00d25dac371814b2b4d01a600f967900d2007c35d806b03f60a1432985ad0c8e22b466484c922ce1adcc0497f7053a541c38d4069803e)) (q (ReplayFast.packedGroup 6 0x1e61c7801700bb183c02ac6bb0d4a1a8c35c860316ad009606c8017818a005c1c7839b074e012c7798e491da63a7c77e80970e661f2c012849503164c2a012c017074e3924062839b00963b4c74f80970e661f2c04786b90d7a00942c584f2804b0e3c1d38efd07363bcc1958f11082a0ddc1ba84a31cea06442ef86a30d5205d43898277269e081ca9c40178d4a1bfc0a280c50d761ae400b8f0d1d360e440e6863e802f030c04780c5004a017402a839d0096005c04680ed01ee1ccc03c8e8f25963a2a03cc0971d4a082c03c40f78f96478c07b811f042a623c28a8ea281ef3a3c7458e8d041e099a046c0f70e661f2c8f1808d0216047e7658ea51d920cac10581b482170854c47814b1d560cac1bb84171d6d005e062808f0186009402e8055073a012c00b81c323cd03debfc8e7d012e39ea076c0f31bdd005e13b839d0dfe095400b8733023e5fe438086bb0d721bfc04b8e7d030e256c637810b004d025e10a8964802f1bfc12a839d0f96023400b8ebb1d7a0cac1bb84171d85023674b8e9506560ddc20b8ea0802f1f2c03081b3002e3b2c764832b2a9e084c24a849f01ee637473740178d76085406f825f047e01cc39d87a505160c5c00b40559da63a7c10a80df007e015202ec0250186023c0628391070e3b4c74f804b042a037c02ac0730e661cd43af91e30e82623c75a81a104ee3a7c769805501da4a8c72c4055811a37f49998f8f1e2239d49128e78804b030c04780c50e021bfc2ef805d07220e1cc428ed31d3e012c10a80df00e61cd43e18055301e0e1478180250652025c3318479069a0f4c1ec8e5901da4ef40c6895f04a9025e35e95d880ab031402e83870096030c1c88e9f1da6085406f80730e761e9439a87410bbe023c38086ff092a0a84331809700aa050c0b540979d3e3b4c35d86b90dfe096c72c802718de320c1e9809682873b4c06f821502863ad41308f37062e0a2c017823d306a39620a1c6a72e7e00c4a68405d8186031438086ff02863b4c74f83b51dfa085406f803f02a61254150871f0cc63c0c02e814882a7050c1da80c51d3e177c047812708824a64b9f81748287177c0a141458836191a061ce490d761a9435186b92b12031471a86bb0d721bfc06184411c76606412a8145056d030e04786b90d76392431f80c51c6a3914353812702ca48f43a7408f8186023c1c783a72c6d052e765988f1d59030e06280c3023d03560c08415021a3fea061c153011e177c35186a7039a03547248e3d1c820e740338e3f06561c54725841706ee481c0618e470982060438481270ae6150a061ce39018a1a9c0a580c31c66163c09381650f0e1d3a0a5c41f018a1c0437f817302f238cc71880f322a2163c285845502ca056c20040d582a6023c2ef86bb007e03547658ee9042a037c13180730e661cec8f187a5311e3ab477f851502ee3af477d808d04e625541928e832486005a06ac08f02a603541ce963681ab00fc030808f02a607342ef80d51dce3b24131821501be01cc39987cb02963bc477a8417254208c423a858f1d01052e0c0819c81ab00fc2ef832b03ae3b5420b83770faa1cf4bfc8e7d029603540ad8e5f151a0a842c784991da1075e195803f0bbe109c35186b90d7a085406f89d700e61ccc3e58ffb06ee0de420b849d23021c545c38b60839b177c7868e451d9e3be41ce803f042a037c777807306561ccc3e58377082e3c3a0dac1b12999054e04780c50722392474f8f0d310a0e0c0938e9f007e3b4c06f821500e61cd43a08eed0e021bfc0da81cd0cc64ad495187271d1239640a98e78839b07342c797e51e22126c73a41cd807e3b4c10a81cd1dd906d674f803f1da6085477687010dfe0a8433181b502b6073695a8e88836b3a7c76986bb0d7a1bfc12d8e59048e025cb368bc883431454760419d882a08a2047c08f018a1aec35c863f1c923b4c74f8eed1e223c4c06f8215007e098c0bbc181083208a206ac0df01aa394a047c6a50dfe023c20f852b018a05dc02581431de639247698e9f1dda037c10a8263033a03cc2c7845507a601cc39987350e6e1f2c3df87410f86025c72c900b1e060cb41a681a1099a0e3c77e8d0d2a4260cc872817d02f21b3c40841a18e021bfc786847902b6198a0cec1431da639240628e9f042a037c776817700961aec35c8e89064a01cc39d87a5254e08f4013418b882e3c4a0a1c6bb0d7218fa025c1431c7e012c71a4177870e0e740628e491da63a7c7768efd01be085401f817712aa163ca13807307a60fdc39a8e590e82025a0bbce49007e3b4c10a82631d1205cc0bb840f1e06576c8ff8e5882ef392476980df045105d67d697c682d71a9437f864681b31aec06c41698d761bfc0b3c1bb3032057e93381e2818b1ae415d80c482931aec35e833707ca0dba062c1491db2017c35d86bd0dfe078c497936706de0fdc06241498d761ae471d81491dc618fc1c885df1db63b1406f8ee50297105c9af41499d8a086c4eb867f1dc905166418c6e8287010401f8e94827f3b041218e9e82533744af341278d761ae435e827f164a11d40ea8dd11be5047e35c811d85763a42087c6bb0d7219d403a8996821b1f54106410b846e051a083ccbf00ea32e206cc6b916ad034650682e313e5023e046808f0c99022635c82ba80f708bc95240698bbe047202cc19d20c1) (q (ReplayFast.packedGroup 6 0x1a9c04784c7029e063c0458017060e01c2047c6bd09ca05ac01f95370d720024043408d882e3342044c0731df248f40ae4061802e1a9437f91c9040e5f9a02fc017089a00fc20f86a90d721af41f0978502560c9402e805f173e3baa02fc6bd0d761ae4094827f00ea04e202ec6bb0d72041a025c0170dfe1a32020c2b71dad00fe01280170dfe017c01280170886113402e86bb0d461ae435e86ff0d4e01cc260803f0e2e0104094809d0d1a18cc1ce8b25024e02240258ec91d8e3b2c76a834909321c246e6404b80c2037c107804b1d5a3aac754826301a9012e103804b208e3a5474980d51d2d02267688e9d041e3acc103804a80833c2c0398ef9082a00fc77581811d9e098c02e80df00c2009400b867b0dfe1a34787860f0c66092404685ed00823ac411482070096241a01fc6a70d4601cc2608025002e10fc221844d08a200fc02e806101120d141da86330e26023c7858ecf1df23c3c20c80df04ca025c73984a302fe043498540978e021a9c9f9850f021d023e35e86bb0d7204a413f898d013a049c1a48a6b05b6023c2698d37207e0ada047c6b90d7a29f490c8dca81131a9c35180730982005c012805d0dfe0224046868d089a1ae435e839d164a049c764820f1d2a216c755408d9dde0e747864089802e1bfc307868c80e7009400b86ff012d00fe01280170dfe00fc7708073011239fc226808d1dbe15dc047809787221a32047cedf1dc21a8c3538edb09821264c3f408d8dfe017a044c017004a00fc039818501e611340d640738d461bfc353868d249a0e9c1c884c0807f1a8c353803f00e6131201fc025002e00fc00b80250d721af45cf8ede80bb009400b86a30d4e01740448e45098a00fa044c025002e1ae435e8b9f00ba01ce012838f2a59017601280170dfe0174722805f874e1a3202ece39002e1ae435e86ff007e12541508e2f01fe5bcca0a8e2d04b638d4123844d310d00fe35c86bd089a0bca017cea9041e3b1a012c0170dfe1a3a00bc025002e00bc2ef805f00ba00fc71c8eb91d4a345413391e30e661aec35e934700e63a3c01c803d2aba048472f403f80ba017c0178025002e00fc0448d150dfe1aec0f19267035e008c11e955d13ae177c35e808d062e023c039803d0242035a047c7330e76478c3d2988d0516097c751408d8d721bfc35d81e324ce06bc011955d0bbe023439991e3311a0afc000408d8d7a01cc01e81211cc1022602e89d7002e022202ec05f004a005c02e808f06fe1bfc35d81e324ce06bc12b892f041e3abc751825f047a0234755963530f9023635d86bd014a5dc202fc0170d7602340f181bd248e08f49b3805f012e3b3471c8e5301863b2204bc097011a06f49b3805f0d76078c11e9247004a005c057820f1d5e394475580c387b65122057c017011a491c0de936700be1aec0f1823d1c8638b471f934907b61d1c3f8957b1c95025e0469247002e06f49b3805f00b600e435d81e3047a275c04b8089015e046c72a40af8d023bd40f287350e824d2472d40979d9a38e47298ec9015e0792046c03f1d1e009475281b11c72005c68a805d005e177c9a3873323c662440fc403f804a01744eb8017007e022672186811c9500fe012805d13ae005c01f8eaf0d023ada01fc02f004a01744eb8089007e177c9c8988e8113005c74c86811d41017602e80891c6a083c7454089842a0eca02ece391d1e082c752402f804a005c35d86b90c7e2d5c7248ed31e0e3ad410789d70d023c4a012c0170d761ae437f81ed004a18fc5ab82071c923b4c783802f00963a7c12a821518de2b145618ac10d02374a025c6bb0dfe06ec0af402f8d7608f40f1813e804b023c00b86bb004a01740f1802f1c8638d47258681141a275c40181d117f900be012805d011e005c02586b90d76009c18b81e30bbe1a943518603074200bc04486811d423c3c10a803f18de023477f84d10565023635e84fd15a1022635c89d7042a0472017cf091dee3a641328215007e025c399873b0f961e94c19802f1e02576c72a404b8d721aec012805d004e0c5c0f1808f002e031402580171a2a177c0448eff1dea3a8417c9281012d02261328681141a275c10a8e971d2a0be43e987a505c60a3a012c08f004a005c2fe8e491e0e3c4c34089d7042a05a474f405d847a023c2ef80170d4a1bfc0448e431c961a0450680c300ba023412d40c39c861a041328e4101ce38fc17c87d30f4a0b7c1474089811e005c0448ef71dfe1a044eb821502d23a5a044c0170186031420480171a2a177c044935f1db1031635c82bb1db9030e37f805d03b1023e0448ec4811b576c323407982fa07f2012c0891d8a005c012867f0d063c2202ec05f252d0096012821b13ad009600b8e430d061aec37f89d7042e059c71a4017818a005c307807900ba0ed40128e391c8a38d40468217011d009603c80170c1e01741da80c5004a3b3c7478ec904321704047c6bb0d721af45ab8b5316520e0c7d94025811e031402e804b01be005c10d80730e76211403c860f076a1aec35e80250bbe0e0c4eb867f1d423bd42e092d50c4d023e062805d0096037c00b821b00e61cec42287a50e66478c03c8e9b1dde170404780ed018609a41038ebe81db177c31280c38cfe3c3a047c0c500f23a6c00b86bb0d723ac45ab85df311d017600b838700b9023671a85c11c7d) (ReplayFast.packedGroup 6 0x5c1c6c980411b1e01746c68d6f0856010c0258ab714860d24173970d1b21017601f804b802e004c27480072c8d010600b96e70027005c0098043009649a400384f1002e001c266801701b62a1453b8a8b14b210ac4e581b71511004e00b804109e2001c0588c39224a3644543805d2c762c3465a80131b250176020801709e201da020c093002e012c00384ef150e010c53b8a8514d20244005923f14b2010417282e32cd627aa025c0b1148d010690e87f72e1500fe0059764802f010c00b8041007e012c11e81e92ded012e020801700ba578c025805f007e005c328976f0b5a0adc3158ca315f25084b01800080bb012c02f804100ba31d2025c2d90082012c00b803f1b1e32d4586862b0e5e364202fc041007e07a45f440418016012c01f893b00e900fe020805f002e30e41718ba92ede00fa02fc2d900820b7c1708b6f00bb5dbc613404180820174005804b0cae5d8c03a405d802e009a020c017019100feada80178096026c0208017275e0174025801f151e017c911803f10e62e145748ce70e565afc2d28665198e5734675405f8082012c3118066807f00fc00b865300be01c463b97e918b501c602f8041007e005c0258133039e4ebc02e801f151e0c5c0338071023231a45b78c7702de07b42a24071858a3802033c03f15a9017e01f8ad5002e012c020801f151e199401f805d0d8235545b74041807e005c02e81e918f100fe1718017009604cc02e91bf00be4ebc329801f151e1b0455e8be7172e07a45f6946110e61cac01f968100ce2fac26a97e9179500fe9d78be70ca64be4213842b17760d7c05191b5008200fa033c04b0d825b4c12c917917d5017e02f801680c316b43298649285a07d49d0405f85b65eac02ec05d009659e4330801f151e5dbc9d7805f244621cc395809305b6347c51a85fb07ba19941a2948d1a91017ebb7805d0096188c56a82db15f101761128c792ede06a200bd64b00ba351c4d586570466250400b926680bb0b6c63a40178b7600d4011804b003e2a3c04d823915ae381c17280172fce3822025cc7b05b635345f7804b00ab195c119926324cd012e5f7976f2f51010621c83c4807f40fc56b402f80164502012cd63000d005e30b830e8017009426680170e021aec35c86bd0dfe1a9c0058101005e1a3c01f8041092a1d3c1508b570cc5010637f80170e021af4080802f0d1e009435d86b929da0bcc07782950356009a01fc6ff0e02005c35e8101005e1a3c949800b004a133435d86a50d461ae41cc863f0c1a605c72e825b001d00be0058025002e1c0435d86b90dfe0eac1c9868d2c6e2d5c77e8e752f1a198a005c0170d4a00bc1cc86a30d721aec37f83ab0d1e18fc3069817004a1334949825b0016009a017c025002e1c0435d86b90d7a1bfc3468101005e03c41c992cd052a58dc0138b570cc63a7c992921f151900be35e86ff0d1a009435d86b9005e2d5c7898ed31e0e3b8c34082bf04764a3c669402f802e1a94b0283e8804b1bfc012868d231e005a012c025002e1ae41d68ab8804b009401f80170d761a9437f83a30082608401781e28083005c1d183a900960104789404b802e0e5c02a4041802e3b4c783868123b23a7c7798f071da61c0437f840304b639641ed82471785009600b86ff235200947878ecf002e1aec35286a30d721bfc020839907563c143408a0d0c7e275c30698171d3660640e881d504aa2ff2020c025007f1ae478686bb16ae3c3c7678f0d0cfe005c35286a30c0a605c74d821713ad009601280170d761ae437f803f00821a34b1b83a9009615cc2c68b571e2639d47698f071dfa3a24031817104ca49b407384090fe20832025c041007e58dc00b80250dfe1a341d483a30d721af42798495009603bc0c481ad01b23c4c73a8ed31e0e3bf47798ee300c60994073840920e60c7490380791dd9012eb1b86ff0d1a1aec35c8b571e2639d47698f071dfa3bcc7448265081a018c073907302e20432020c3ad002d00fe1cb8016804b005c01283a9007e005c01286a30d4e39cc2628f0b07263c347878ef92c6e010201fc0170756009600b8025007e0eb437f868f002e1aec35c83971dfa58dc5ab403f804a1bfc34786a30e261c0435286a90d4e3c3c7678e73098a16547858f051df2099420c806302fe020c340882106fa4e4cc0785df0ce500961b8952d007e58dc0128f0f1ce63c2c78680418946178c53e402586e254b435c86bd09e6005c1d1803f0e0216640209229004901067728e711dc23b747718ed91d8a09940bf80e7048100fe00b83ad0c1e0dc4a9680670dfe1a3c3518713002e1c0435d86b90d7a3c3c7678e730b2a3c2c7828265083205fc251868101ce08245068df11bf25d4c6e48ded0e82235c1718e8501324a5472b402f837a58a2012c0170d724a4cbe482be802f1ae415d8e3b1d8a1a8c01280730d4e012c00b86ff0d1e0e9c263802f092a01840448ee5011a0002017c03f0d72010401f8ec700c23aa41308e3d01be00bc00b867b0d761af418b82910f461cdc9659347007a3a4c0a08e62807f00fc9a98024807f005c37f803f089a1a3a01fc6a900e20b4435c8d8500b90096351803f0e2a017c012403f807e005c0128451083e1a940ca895f2fcd01c6038803f02d6005c176833e80e300fc0b5801700e20bb4a9b4071807e05ac28586a300e6)))) (q (q (ReplayFast.packedGroup 6 0x186c00c801f0cae009c2d694210dc60adc008802d1882020c31c93ad051a1354064402d805a0974014861b0012006400f80272cf207ec37182b723b621cc3c79511049a073c11e828700d60882016c01f0cae009c2d6801928421b8c15b800104ba00a40f88011008e09c2014c01f0cae009c2d680192cf207eca1086e3056e00040049511049a0044186825d00ea12c40cd90ab1f6a084486a85d107560e6486590cf025a4332013c01f0cae00440148877004e01a40a3809f24c62e3c93380a100b608bc86281a32b39009e013801100ea0212014c0750022344a013c01f007e002400c825d0c46476c439872b0cf6004403a80272562024c16d8d59005a28d2013c079003f004403a8b73001200642d6801f05ea476c436880f02664ab4009852927420eec013937702761c8c0594027803e004459392be803f006437180090266004400f8157237e1b8456e8060803f007c00481e9275e006401391db10e61cac09981cf00922f4c5eb802917a10126008801904ba0b7464f8d35030634ca00fc009275e006401391db10e61cacb59801104ba007c16e8a35009216946aa8d250cca34aa024c01103d230b200fc00903d2004400c825d003e51d460496971739007e00f93af0dc6002400c802723b60c5c0248bc717f2248c6058c5c8093002400f93af0032009c8ed88730e560c5c0148bf51782245c021c4d518b900a600886650052010c5c940298012097403e85fb25f9009e0f4801128f5007e0088b908013007c0088b91156e0022008c01100520024293807b003e1b8c01392f90ca604cc05580ae805301549d780690092004c01484cd00aa04ccbb792f9301208e48df9301248a38dc02887812741012602a81332ede0312014c0190dc60154bb792f903d236ac43687f50052467c27a87a90266073c32985ad28420974024805d0136017c1b1968b015e176cc048c050dc20e9c1d682bb059a01c419c80011e3e3f4a02fc01904ba2edc30d805f2d3a30440c18b6a80bb00646d5886d0fea467c43591370f521b8c2938d85176e29ac172870f00be319a024c01900aa5dbc6d5886d0fea00a48cf8653267e585a014c029003201546d5886d0fea089c02440298226030c0cb805d00520154bb792f90266026c98085271c6e29aca1293c10a5e5ca202ec0c300aa194c0aa805c8187030c02a81332ede602411c93ef1b5a149c192961681870154099976f0052030a024c11309ea015409982c1003248c41a2942523b621b44079377267a04ec0bd80fb027a1dbc3b8804930120354923816281ab5dbc03491bf298a537a024c02900aa5dbc00c8345284a476c4358133009201440f0404980325acc3a28055068a3e8c024845b0ca604cc2d694212ede097437182bb00025e4c03281b901360e9c1ca81eb001a4b241a3832b1f71030e8f7816280ab030c02a806901ad030e02a80c300ee320a061c05500ea468205ac2db22ed023615d800080df006412e8c11184a1cbc63040438bf628d2020c04118060a1c5d7404185020a0c6d1402f8c3607c491691c4805b356c8118d22803301a400c802d04ba1b8c0178147004e0adcc1b86333032389a017c019005a078a00cc941016a00b403a80d900822c9c01786e30252010c037886d101e47440098d3b07760062037c02d00ea0364020802f23a2265a020c02d01b2088c32b8041011a02d403780752562195c04680c30a620a32061c07522e501be03a802d2976097403780d501ba030c3738875105a037c07382f1199613ec66f40e780ea348c27d8d3c81bf356c1788cfa818709743118aed05e2030a06ec07526f2540c3118df081ab00b403a8e171a9e540a037c0751c5236fc6fa8e1b085601ba05ac5b318d501062d98bbf2bf2004c01680d900ea088c32b825d297601047148df528c2117401f80d48083004c06e802d00ea088c06c825d007e265c0208df11a7a188c6394041807e004c06e8075005a52ec06c82230cae16cc22e8041018628d464986e680834c4432b82f1016a010206ec075005a52ec11186570b66097467d8cdf28c21174649803f19e1010603a80130dc603744cb81290082010c22e80d481bb01d45f98cfe81b3195c2d9801f00121b6c6318941164e1e54bf5824507164f1c08240d78dc6320c01340d590da203c03a8013132e61a427c402d8ca63d5c2d995cd0c5e00b4329819f2ede491432440c9a1f20e8c79a407dacba2f1a022c45b008900b6371807d005902160428d5a818b14740a6809b8e464b6a03ac09b007e01d204ecd2505b6314204dc09b013902260448012813b01d429185bd0dc60272061cb010c3a2bf205ac527015602d4931935b059102be293849301ea16ec69340a581ba08a2051c7a10641027603d8026813313a40034097a6e62912047c2f701be0772005c00b277d023600593f68113002c7b540838016540203dc00b278901e6005976880ef002c2c1407380160cea038c00b0d6d01a6005923e80cf0b8c4f3405fabba598202ec00b0e09012e28d8012808b01140094043a35a6262020cdf50e6234f200bc06914f9004e00b80132e0e02c427480071b2601046c7804312fe32d4366804b047a0174052805f1b22199430880f9068a50dc21389b105e2494c687405f809601740528017002618d42d985330c1201eca2e405d802e004c27480070162) (q (ReplayFast.packedGroup 6 0x2400180db0016097404980052a8a048c3288089010e185406940058006024c01480908007002412e8003012601545388a25000a2a7404c8a7f08b2234455185b305c60b6c4f9938901c1001604980110f4e1eb43fd8005001e0242002c009000a000c512805514e2001c37980932ed6198401780250102116c551834500be58aa008c009012600140018a2511aa2a5402a8a71000e1bcc17189f32ed619840178025154600443f98b6701010046368825d03e2116c3308093052620343d780272c56007c1588115022e169c2d4817d003600443b884452469003e0048007000a1bcc37892f90ca63e8c2d69559283601cc0cf9301006d002e0018a610012036c04982db05c603840e089e48007002c049805500060b6c07088b70055002e049800300aa019a001c003008e01a40058a1714420d24022400b8126003c048805b152201a452e842b0006002c0048007099a153455089410a5e272454d400f8012000c034809304ba016c00384cd03aa187c0078a5b2df2002a007c0090126005c12e81d505b6038430f8293000601a40898007099a003c04c8a5708b20c242e240458012024c12e81d505b6038430f8003000e13342e588390ff6011423d400f86925be4215803f005e59ec2a74003801201a4002809304ba016c00386f30006078c00782e313de27b44f2861f08560d24833839b20c5000e04982e30012001400386f313da27942158653205241447d18089004a2f6c188800313e100960128008802f002400b8093000e133412e805b00f20124031847d0d3e1164a51809914f5018e004800501260b6c070825d0cf6001c37884cd0ff21fd441b882700fe2a4452e956b0a560264b4880a88093005c023c09305b65dbc07040278012001c00286f301265774b13962a802f0024097800901260b8c00384cd013209744f489ed13be01a414989e5294602144f740139c460022002c327000a005c004801301322a0a00bc009002e009c0098e23064e06ac0348055032e01dc00384cd14ea383c5328aa70b0a3d0c4138aa10fea18ec053402780260c9c0d58a988027004c013801700120c9c0d5809914f2002419381ab00aa29ac7118093152609ac54882e30c7605444f64027864e06ac0348a5a8027002404c8e230092005c0638327035601a401381a7000e1334009852b008d012636486cb14f9004e0048049018e0c9c04c8e23002e06ac0348027034e001c2668013008e43c4364957e802700247118099002e031c19381ab00d2065c00384cd00ea14c40e38665198a00bc01f801300da1ab4a4140498012388c04c8017018e0c9c0d58069004e069c00384cd0d9a011c295852f011200bc01f80132ace0122023c1970afe4f6c41282e5226e5704023957f21e1011e0318db3005e00fc16886b5008d005e02a807714e200240638e23002e01dc09889d71e6a432471340178012388c03b80930c76275c00b8459144a0c545514017801201dc4eb8e230132005c670407d8c760022013c009064e06ac03b80692332106c00383a70dee009c355889101460c84165864e804f002419381ab00ee009c4659198804f002400383a70dee1abc01382d10115009e0048007074e22441c783a91c46026419381ab0346065c26682e5004e3cd40cc807c8117002400383a71122028a043c0090126001c26681a480ef0024b8b8093013218f403b94db010e0bbc046808f0116034a047c05500ce024a046c00901b62f3a045c009000e13342d0827b1af1021e0728092810b002431d8fa320520d146a04083801213341d083a7221102060048007099a48c4044405580aa002203fc69d294501f653e8b4927ba2d6a03dc001055e53a424d8ff480eb29f467985311a0101c6a9882e9197901be7938f5b009a01ae24f8a7c80cb3d6482a82152155018e25c8061819646ba021c0430caa011c358864680bf167cc0f4053801e416201bc03704723d52005c02f001500ae119802b0cae014c498405daeda0b4a024c03f005e012202dc12f0011015627780068027143c00940498a22004a023c5130025010e1e48012807f0534009402f8a3a004a016c517002500a611281c0804f09dc0e5401f8da2467200cc08b02050046031807e801b61c431e800d016e004418b801e802348440148019004e0b8c0084027816e009a014c02705da139a013d211001b00a4006802680570a6c34a400d80f600ac7ed82bb001900ae016822f007e0934017805b015a00aa01fd4512b3900be016824d044a129a016c225254a4b0402b8b8e801300240434029801257aa013c0090f09007e00496428033002462140119766002600880090052006400f806f18cd006600c801f956e007a00cc02700220b6c18d802d0012006401791db10e61cac0148011004e59e416d8d1d1a6600fc8118d34807f009c112801e805f00a4013801f003209743118225165500b6014801f0012004455b8d1a8053009c00f8011003200a418b93af044a00b450680b50022007c0138a0d00320024b59967903f6073c11e825d23b65134439878f05b635846b38971146a32ac04081f12d7600bc10f8263011d00b600f80270032195c2d694210dc6023400c80092d660974a3088730e56188c0138029275e0c5cb3c801100ca00b404e809305b6010c51a402d83e205846578a3520463272014c25d0052) (ReplayFast.packedGroup 5 0x16c01a807700d2020c0cc807b03e201f4295807100d900d602b8ff3095a433403590d0804b4a4c088805300a2456c1d280250d5a533c028807d01d203bc7ca8de6803f00fc0df401d807e016c00e805b000e007c004804f04ee033c02e805b215642c410181c5006a081c02b82cf070a60546d3807680bb080c02d92630115013e102805b000e007e00081f1183e0b7c00f404d8002013c02685ed29b9012e03e8052808712640464019803200fe02480248033002402d806321ee018400c90331b66034403a8233007e017200cc05b278601846d9943f0032012c021406380c629f402d809101260b7c02340918a62007664a82df0039018e2958091055e018c7c294e280c7016c01286af11ee018a048c52b21f6024487c805b043a025c03f841d2066538c4eb80fd1a09025e1c590dd301e43b402d838500fa0e441cc892f00163d844da85090cca001a048c60f00a5023e102800504d9000e0018c9080e3000c038405d80060172020c00300810026b1d8008811b000c55d408b8006076a044c0032e1e0022043ccf5001102160018be08107000c572408198fe002203fc003136501de001867880eb000c6204073a60e0022036c003197101a600184b080cf000c05c40638006311202fc00306c1016e8aa800880af511c004405589e20022029d1570011012636b8008808f000c6cc40458006291201dc003160d00e600181ac806f000c529402f80062932016c635001100ae0018a148053000c58740278dee0022012c6f9001100860018cb6803f000c660401d8006369200dc003012d005e2748008802300b42ca400b8012000c0059059002218ec049825d03aa03aa008d0f304ba002c82c8217215d002e004800b01b618f42da81e28017004c00b800b29120022005c00b27e60024001801b21e618ec4978ff70126004400e90ef0936038a00ec0090c765574277839501060eb4a0a90e11ebe3f5c20a84a30075004600490f30c760074008800b21e24cdc870801f093e43bc2788db3007d007e53f8a7d2ebe2a0a00dd55b000242bc108825c80170024049825d018e002c11e801b0c7a18ec00e81d520b237040f380510072015c7af88711f790076001825d055642ba005c0090016036c0f180528037006c009801d2746031a00ec00921e6030412e86af0d66214c005917f0249006e0048e23000600c410180c70536008400b825d05a25aac8ad801c802f0974857800922aa22441d68f5f0c6a59bc10a85b103764162008c003017247c2007c0031569002e00181c9215d001e0018ae0800b0ad4001c009025e0024465800300aa024c00282db05c6038401489e6800b))) (q (ReplayFast.packedGroup 4 0x10ac00e800f00f20b7c567401d801e01e401d401b816200ac00cc037005e020407e40158a62011453e801b182607c417580150001000e00483ad0006008c10180511c4e0972001c01900120ea4005801122b6005c1d68397017a02ec05f8089040a15bc0cc8a7d000612a40ac86812169006600483a9075a4aba00acf852ab60192008c0550013007c029807d03c600241d5803f001e025409889ac801300fc00f801d00120064029807d004a00540088034802b007c0f18057002a02348254025803e003a008c52b0a72004200cc00b0096006400f8009004a003c00f803581a2007c0f18bcf003e0074a9880412096074c42f4019803e015c10e8019070a46fc0078e27073226b200cc42500b601fc02580570032007c00e81e300b2064c02f85c705d615d48694025803e078c02b80190aea171c82b80432095007e0268057006a4fcc012801f000204d408482d10071013602b97fd006b009401f801f00b600d403f825d0002015cbc9804f070a01340378a7d041e369a01cc05b04ba019c0cd4035804a00fc00f8057006a00e41c2805300fa24bc136404f9e6a26b403e892e807300d4012801f003a02fc066841d084a002ca71804f0072000402d825d10ba066c2ba8084809f109420e85230b2900d600f803f2cd600240008057003a) (q (ReplayFast.packedGroup 2 0x1c013804904020e141688001033201a486b8f591faa43348128d43082e09bc01e80a4800f000c04380088007004c00180b1012600ac149825d005e006407e81f10e0e04c40338d8a80070044001809305be024c023802900420b6c07e81311469000e00480170006005400d8007001a02244eb83a70016) (ReplayFast.packedGroup 1 0xa002400b8003026a04dc00080cb000e01f4016955d011d00060018135021200cc018813702da03340658fbb2ffa5ffc004807327e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37680 : (runProg 6 (evenMask 217) (s37680,get4 s37680 0) p37680).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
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
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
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
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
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
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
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
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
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
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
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
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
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
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h64 h76 h78 h84 h88 h90 h91 h100 h117 h119 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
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
  have good : Claims4 f s37680 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3719,Z7258,(R u1 Z3 1)⟩,⟨(R Z966 u84 84),(R (R (R Z4789 u12 12) u76 76) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1975,Z5302,Z1975,Z1975⟩,⟨Z2659,Z5818,Z2659,Z2659⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3881,(R Z7592 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1193,(R (R Z4874 u12 12) u76 76),Z1193,Z1193⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5398 u90 90),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z2888,Z6318,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z418 65),Z4203,(R (R Z7768 u28 28) u119 119),(R u65 Z418 65)⟩,⟨Z1583,(R Z5112 u84 84),Z1583,Z1583⟩,⟨Z2323,(R Z5502 u91 91),Z2323,Z2323⟩,⟨(R u126 Z3205 126),Z6654,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z725 7),Z4439,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1797 100),(R Z5211 u91 91),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R (R Z2478 u46 46) u64 64),Z5614,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3498,Z6884,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3756,(R Z7442 u88 88),(R u65 Z21 65)⟩,⟨(R Z996 u28 28),(R (R (R Z4807 u12 12) u76 76) u91 91),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u71 Z2016 71),(R Z5327 u90 90),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2681,Z5852,Z2681,Z2681⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z3993 u12 12) u76 76),Z7627,(R u78 Z290 78)⟩,⟨Z1296,(R (R Z4893 u12 12) u76 76),Z1296,Z1296⟩,⟨Z2204,(R Z5422 u91 91),Z2204,Z2204⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6398 u119 119),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4247,(R Z7845 u119 119),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R (R Z1654 u88 88) u94 94) u128 128),(R Z5146 u84 84),(R (R (R Z1654 u88 88) u94 94) u128 128),(R (R (R Z1654 u88 88) u94 94) u128 128)⟩,⟨(R u126 Z2388 126),Z5535,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3321,Z6750,Z3321,Z3321⟩⟩,⟨⟨(R (R Z784 u12 12) u14 14),Z4599,(R (R Z784 u12 12) u14 14),(R (R Z784 u12 12) u14 14)⟩,⟨(R u100 Z1858 100),Z5234,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u57 Z2509 57),Z5642,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3546,(R Z6900 u119 119),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3787,Z7496,(R u1 Z39 1)⟩,⟨Z1079,(R (R Z4827 u12 12) u76 76),Z1079,Z1079⟩,⟨(R u100 Z2067 100),(R Z5349 u90 90),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u117 Z2751 117),Z6002,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4019 u12 12) u76 76),(R Z7724 u88 88),(R u71 Z324 71)⟩,⟨Z1447,(R Z5067 u84 84),Z1447,Z1447⟩,⟨Z2236,(R Z5442 u91 91),Z2236,Z2236⟩,⟨(R u57 Z3019 57),Z6486,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z623 u14 14),(R Z4314 u91 91),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u65 Z1703 65),(R Z5166 u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2423,Z5557,Z2423,Z2423⟩,⟨Z3373,Z6802,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4751 u12 12) u76 76) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1897 u53 53),Z5263,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2576,Z5744,Z2576,Z2576⟩,⟨Z3632,(R Z6999 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3833,(R (R Z7530 u28 28) u119 119),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z4856 u12 12) u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2112 121),(R Z5377 u90 90),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z2816 126),(R Z6130 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4046 u12 12) u76 76),(R Z7749 u28 28),(R u7 Z341 7)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5087 u84 84) u90 90),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u100 Z2270 100),(R Z5478 u91 91),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R Z3069 u91 91),(R Z6558 u28 28),(R Z3069 u91 91),(R Z3069 u91 91)⟩⟩,⟨⟨(R u78 Z696 78),Z4383,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u100 Z1751 100),(R Z5192 u84 84),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2443,Z5578,Z2443,Z2443⟩,⟨Z3424,(R Z6844 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z4770 u12 12) u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5282,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2614,Z5790,Z2614,Z2614⟩,⟨Z3672,Z7185,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3729,Z7285,(R u1 Z7 1)⟩,⟨Z971,(R (R (R Z4793 u12 12) u76 76) u90 90),Z971,Z971⟩,⟨(R u7 Z1984 7),Z5311,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2663,Z5825,Z2663,Z2663⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3885,(R (R Z7596 u28 28) u119 119),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1201,(R (R Z4878 u12 12) u76 76),Z1201,Z1201⟩,⟨Z2175,(R Z5403 u90 90),Z2175,Z2175⟩,⟨(R (R Z2904 u54 54) u64 64),Z6342,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4215,Z7808,(R u65 Z427 65)⟩,⟨Z1595,(R Z5117 u84 84),Z1595,Z1595⟩,⟨Z2334,Z5510,Z2334,Z2334⟩,⟨Z3231,(R Z6686 u119 119),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z740 71),Z4531,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u100 Z1846 100),(R Z5216 u91 91),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2482,Z5622,Z2482,Z2482⟩,⟨Z3505,Z6888,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3760,(R Z7450 u28 28),(R u65 Z26 65)⟩,⟨(R Z1047 u53 53),(R (R (R Z4812 u12 12) u76 76) u91 91),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z2038,(R Z5333 u90 90),Z2038,Z2038⟩,⟨(R Z2691 u36 36),Z5861,(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z3997 u12 12) u76 76),(R Z7632 u119 119),(R u7 Z304 7)⟩,⟨Z1358,(R (R Z4901 u12 12) u76 76),Z1358,Z1358⟩,⟨Z2217,(R Z5426 u91 91),Z2217,Z2217⟩,⟨(R u121 Z2953 121),Z6414,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4260 u90 90),Z7849,(R Z515 u12 12)⟩,⟨Z1659,(R Z5151 u84 84),Z1659,Z1659⟩,⟨(R u126 (R u78 Z2394 78) 126),Z5540,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3328,Z6760,Z3328,Z3328⟩⟩,⟨⟨(R u78 Z799 78),Z4627,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u100 Z1862 100),Z5239,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u57 Z2522 57),Z5651,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3564,(R Z6961 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3818,Z7503,(R u1 Z44 1)⟩,⟨(R u30 Z1090 30),(R (R Z4831 u12 12) u76 76),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2071,(R Z5364 u90 90),Z2071,Z2071⟩,⟨(R (R (R u117 Z2767 117) u119 119) u125 125),Z6022,(R (R (R u117 Z2767 117) u119 119) u125 125),(R (R (R u117 Z2767 117) u119 119) u125 125)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4025 u12 12) u76 76),(R (R Z7729 u88 88) u119 119),(R u71 Z329 71)⟩,⟨Z1485,(R (R (R Z5073 u84 84) u90 90) u91 91),Z1485,Z1485⟩,⟨Z2240,(R Z5457 u91 91),Z2240,Z2240⟩,⟨(R u57 Z3029 57),(R Z6502 u88 88),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4330 u91 91),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1729,(R Z5173 u84 84),Z1729,Z1729⟩,⟨Z2429,Z5561,Z2429,Z2429⟩,⟨Z3382,Z6811,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4757 u12 12) u76 76) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u117 Z1905 117),Z5268,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R Z2585 u54 54) u58 58),Z5758,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3641,Z7093,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3854,Z7561,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z4860 u12 12) u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2121 121),(R Z5382 u90 90),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2832,Z6162,Z2832,Z2832⟩⟩,⟨⟨(R u71 Z361 71),(R Z4147 u84 84),(R (R Z7753 u28 28) u119 119),(R u71 Z361 71)⟩,⟨Z1557,(R (R Z5094 u84 84) u91 91),Z1557,Z1557⟩,⟨(R u100 Z2276 100),(R Z5482 u91 91),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6574,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4395,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1755,(R Z5197 u90 90),Z1755,Z1755⟩,⟨Z2449,Z5586,Z2449,Z2449⟩,⟨Z3430,Z6860,Z3430,Z3430⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z4775 u12 12) u76 76),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1953,Z5286,Z1953,Z1953⟩,⟨Z2625,Z5796,Z2625,Z2625⟩,⟨Z3690,(R Z7217 u28 28),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3737,(R Z7322 u28 28),(R u1 Z13 1)⟩,⟨Z977,(R (R (R Z4798 u12 12) u76 76) u90 90),Z977,Z977⟩,⟨(R u7 Z1992 7),(R (R Z5317 u90 90) u91 91),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2667,Z5836,Z2667,Z2667⟩⟩,⟨⟨Z247,(R (R Z3982 u12 12) u76 76),Z7614,Z247⟩,⟨Z1207,(R (R Z4883 u12 12) u76 76),Z1207,Z1207⟩,⟨Z2187,(R Z5409 u90 90),Z2187,Z2187⟩,⟨(R (R (R Z2929 u88 88) u119 119) u128 128),(R Z6362 u28 28),(R (R (R Z2929 u88 88) u119 119) u128 128),(R (R (R Z2929 u88 88) u119 119) u128 128)⟩⟩,⟨⟨Z436,Z4230,Z7825,Z436⟩,⟨Z1603,(R Z5121 u84 84),Z1603,Z1603⟩,⟨(R Z2345 u125 125),Z5514,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3256,Z6702,Z3256,Z3256⟩⟩,⟨⟨(R u71 Z748 71),Z4563,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1850 100),Z5222,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2491,Z5627,Z2491,Z2491⟩,⟨Z3515,Z6892,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3775,Z7481,(R u65 Z31 65)⟩,⟨(R u117 Z1056 117),(R (R Z4817 u12 12) u76 76),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z2052 u36 36),(R Z5339 u90 90),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2697,Z5966,Z2697,Z2697⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4009 u12 12) u76 76),(R (R Z7693 u28 28) u88 88),(R u7 Z315 7)⟩,⟨(R Z1365 u28 28),(R (R Z5058 u84 84) u91 91),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2223,(R Z5432 u91 91),Z2223,Z2223⟩,⟨(R u121 Z2961 121),Z6434,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4274 u90 90),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R u1 Z1674 1),(R Z5156 u84 84),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2407,Z5544,Z2407,Z2407⟩,⟨Z3341,(R Z6782 u88 88),Z3341,Z3341⟩⟩,⟨⟨(R u1 Z814 1),Z4667,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1866 100),Z5244,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u121 Z2542 121),Z5715,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3574,(R Z6989 u88 88),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3824,(R Z7518 u88 88),(R u65 Z64 65)⟩,⟨Z1121,(R (R Z4836 u12 12) u76 76),Z1121,Z1121⟩,⟨(R u100 Z2075 100),(R Z5368 u90 90),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u126 (R u117 Z2800 117) 126),Z6050,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4030 u12 12) u76 76),(R Z7737 u28 28),(R u71 Z333 71)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5078 u84 84) u90 90),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2245,(R Z5464 u91 91),Z2245,Z2245⟩,⟨(R u57 Z3033 57),(R Z6522 u88 88),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4350 u91 91),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1736 u36 36),(R Z5180 u84 84),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2433,Z5567,Z2433,Z2433⟩,⟨Z3388,(R (R Z6829 u28 28) u88 88),Z3388,Z3388⟩⟩,⟨⟨Z875,(R (R (R Z4761 u12 12) u76 76) u84 84),Z875,Z875⟩,⟨Z1919,Z5272,Z1919,Z1919⟩,⟨Z2602,Z5768,Z2602,Z2602⟩,⟨Z3647,Z7102,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z141,Z3861,(R Z7581 u88 88),Z141⟩,⟨(R u7 Z1149 7),(R (R Z4865 u12 12) u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2131,(R Z5389 u90 90),Z2131,Z2131⟩,⟨(R Z2847 u53 53),(R Z6194 u28 28),(R Z2847 u53 53),(R Z2847 u53 53)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4167 u84 84),(R Z7760 u28 28),(R u71 Z367 71)⟩,⟨Z1566,(R (R Z5101 u84 84) u91 91),Z1566,Z1566⟩,⟨(R u100 Z2285 100),(R Z5488 u91 91),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3107,Z6618,Z3107,Z3107⟩⟩,⟨⟨(R u7 Z710 7),Z4409,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1765,(R Z5201 u90 90),Z1765,Z1765⟩,⟨Z2453,Z5601,Z2453,Z2453⟩,⟨Z3446,Z6867,Z3446,Z3446⟩⟩,⟨⟨Z926,(R (R Z4779 u12 12) u76 76),Z926,Z926⟩,⟨Z1959,Z5291,Z1959,Z1959⟩,⟨Z2635,Z5804,Z2635,Z2635⟩,⟨Z3696,(R (R Z7238 u28 28) u88 88),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3752,(R Z7413 u28 28),(R u1 Z17 1)⟩,⟨Z986,(R (R (R Z4803 u12 12) u76 76) u91 91),Z986,Z986⟩,⟨(R u7 Z1997 7),(R (R Z5322 u90 90) u91 91),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2673,Z5841,Z2673,Z2673⟩⟩,⟨⟨(R Z271 u14 14),(R (R (R Z3987 u12 12) u76 76) u90 90),Z7623,(R Z271 u14 14)⟩,⟨(R u121 Z1279 121),(R (R Z4888 u12 12) u76 76),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2194,(R Z5416 u90 90),Z2194,Z2194⟩,⟨(R u57 Z2941 57),Z6382,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z461 u12 12) u14 14),Z4234,Z7830,(R (R Z461 u12 12) u14 14)⟩,⟨Z1614,(R Z5138 u84 84),Z1614,Z1614⟩,⟨(R u126 Z2380 126),Z5519,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R (R (R Z3261 u119 119) u125 125) u128 128),(R Z6720 u88 88),(R (R (R Z3261 u119 119) u125 125) u128 128),(R (R (R Z3261 u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R (R Z779 u12 12) u14 14),Z4590,(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,⟨(R u100 Z1854 100),Z5228,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R Z2504 u128 128),Z5633,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3524,Z6896,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z35,Z3782,(R Z7488 u119 119),Z35⟩,⟨(R u117 Z1067 117),(R (R Z4821 u12 12) u76 76),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u100 Z2057 100),(R Z5344 u90 90),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u100 Z2704 100),(R Z5986 u88 88),(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4013 u12 12) u76 76),(R Z7701 u88 88),(R u71 Z319 71)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R Z5063 u84 84),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨Z2232,(R Z5437 u91 91),Z2232,Z2232⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6450 u88 88),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4303 u90 90),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u65 Z1694 65),(R Z5162 u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2413,Z5550,Z2413,Z2413⟩,⟨Z3355,(R Z6795 u88 88),Z3355,Z3355⟩⟩,⟨⟨(R u1 Z827 1),Z4688,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1870 100),Z5259,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5738,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3609,(R Z6994 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3828,(R Z7526 u28 28),(R u65 Z68 65)⟩,⟨(R Z1127 u94 94),(R (R Z4851 u12 12) u76 76),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2086 57),(R Z5373 u90 90),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z2809 126),Z6094,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4039 u12 12) u76 76),(R Z7742 u28 28),(R u7 Z337 7)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R Z5082 u84 84) u90 90),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R (R Z2266 u12 12) u36 36),(R Z5471 u91 91),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R u121 Z3047 121),(R Z6538 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u78 Z687 78),Z4371,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1743,(R Z5185 u84 84),Z1743,Z1743⟩,⟨Z2438,Z5572,Z2438,Z2438⟩,⟨Z3415,(R Z6839 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z884,(R (R (R Z4766 u12 12) u76 76) u84 84),Z884,Z884⟩,⟨Z1931,Z5277,Z1931,Z1931⟩,⟨Z2610,Z5777,Z2610,Z2610⟩,⟨Z3663,Z7155,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3866,(R Z7588 u28 28),(R (R Z165 u12 12) u36 36)⟩,⟨Z1183,(R (R Z4869 u12 12) u76 76),Z1183,Z1183⟩,⟨Z2151,(R Z5394 u90 90),Z2151,Z2151⟩,⟨(R Z2851 u53 53),Z6286,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4191 u90 90),(R Z7764 u28 28),(R u1 Z389 1)⟩,⟨Z1574,(R Z5107 u84 84),Z1574,Z1574⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5494 u91 91),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R Z3120 u128 128),Z6638,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z719 7),Z4415,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1789 u36 36),(R Z5206 u90 90),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2463,Z5608,Z2463,Z2463⟩,⟨Z3471,Z6876,Z3471,Z3471⟩⟩,⟨⟨Z940,(R (R (R (R Z4784 u12 12) u76 76) u90 90) u91 91),Z940,Z940⟩,⟨Z1966,Z5297,Z1966,Z1966⟩,⟨Z2647,Z5814,Z2647,Z2647⟩,⟨Z3712,(R Z7253 u28 28),Z3712,Z3712⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3722,Z7261,(R u1 Z4 1)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R (R Z4790 u12 12) u76 76) u90 90),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1976,Z5304,Z1976,Z1976⟩,⟨(R Z2660 u119 119),Z5820,(R Z2660 u119 119),(R Z2660 u119 119)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3882,(R Z7593 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1195,(R (R Z4875 u12 12) u76 76),Z1195,Z1195⟩,⟨Z2164,(R Z5400 u90 90),Z2164,Z2164⟩,⟨Z2897,Z6322,Z2897,Z2897⟩⟩,⟨⟨(R u65 Z421 65),Z4209,Z7778,(R u65 Z421 65)⟩,⟨Z1588,(R Z5113 u84 84),Z1588,Z1588⟩,⟨Z2325,(R Z5506 u91 91),Z2325,Z2325⟩,⟨(R u126 Z3207 126),Z6666,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z733 71),Z4447,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1799 100),(R Z5212 u91 91),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2479 u64 64),Z5616,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3500,Z6885,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3757,(R (R Z7443 u88 88) u119 119),(R u65 Z22 65)⟩,⟨Z1023,(R (R (R Z4808 u12 12) u76 76) u91 91),Z1023,Z1023⟩,⟨(R u71 Z2018 71),(R Z5329 u90 90),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2684,Z5854,Z2684,Z2684⟩⟩,⟨⟨(R u78 Z291 78),(R (R Z3994 u12 12) u76 76),Z7628,(R u78 Z291 78)⟩,⟨(R u30 Z1305 30),(R (R Z4895 u12 12) u76 76),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2207,(R Z5423 u91 91),Z2207,Z2207⟩,⟨(R u121 Z2949 121),Z6402,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z493,Z4249,Z7846,Z493⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5147 u84 84),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u126 (R u78 Z2390 78) 126),Z5536,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3322,Z6751,Z3322,Z3322⟩⟩,⟨⟨(R u78 Z787 78),Z4602,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R u100 Z1859 100),Z5236,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u57 Z2515 57),Z5644,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3547,Z6920,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3789,Z7497,(R u1 Z40 1)⟩,⟨(R u30 Z1081 30),(R (R Z4828 u12 12) u76 76),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u100 Z2068 100),(R Z5350 u90 90),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u117 Z2755 117),Z6010,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4021 u12 12) u76 76),(R Z7725 u88 88),(R u71 Z325 71)⟩,⟨(R u30 Z1450 30),(R Z5068 u84 84),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2237,(R Z5454 u91 91),Z2237,Z2237⟩,⟨(R u57 Z3020 57),(R Z6490 u119 119),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z625,(R Z4315 u91 91),Z625,Z625⟩,⟨(R u65 Z1704 65),(R Z5167 u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2426,Z5558,Z2426,Z2426⟩,⟨Z3375,Z6804,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1899,Z5265,Z1899,Z1899⟩,⟨(R (R Z2581 u54 54) u58 58),Z5745,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3633,Z7027,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3835,Z7544,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z4857 u12 12) u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2115 121),(R Z5379 u90 90),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z2818 126),Z6134,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4127 u84 84) u90 90),(R Z7750 u28 28),(R u7 Z342 7)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5088 u84 84) u91 91),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2271,(R Z5479 u91 91),Z2271,Z2271⟩,⟨Z3071,(R Z6562 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4389,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u100 Z1752 100),(R (R Z5193 u90 90) u91 91),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2444,Z5580,Z2444,Z2444⟩,⟨Z3425,(R Z6845 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z4771 u12 12) u76 76),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5283,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2619,Z5791,Z2619,Z2619⟩,⟨Z3675,Z7202,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3732,Z7287,(R u1 Z9 1)⟩,⟨Z973,(R (R (R Z4794 u12 12) u76 76) u90 90),Z973,Z973⟩,⟨(R u7 Z1986 7),Z5312,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2664 u119 119),Z5826,(R Z2664 u119 119),(R Z2664 u119 119)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z3977 u12 12) u76 76) u84 84),Z7607,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1203,(R (R Z4880 u12 12) u76 76),Z1203,Z1203⟩,⟨Z2177,(R Z5405 u90 90),Z2177,Z2177⟩,⟨(R (R Z2925 u119 119) u128 128),Z6350,(R (R Z2925 u119 119) u128 128),(R (R Z2925 u119 119) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),Z4222,Z7812,(R u65 Z428 65)⟩,⟨(R Z1600 u91 91),(R Z5118 u84 84),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2336,Z5511,Z2336,Z2336⟩,⟨(R (R Z3232 u61 61) u64 64),Z6690,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z742 71),Z4554,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1847 100),(R Z5217 u91 91),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2485,Z5624,Z2485,Z2485⟩,⟨Z3506,Z6889,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3761,(R Z7451 u28 28),(R u65 Z27 65)⟩,⟨(R Z1049 u53 53),(R (R Z4813 u12 12) u76 76),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z2044,(R Z5334 u90 90),Z2044,Z2044⟩,⟨Z2693,Z5866,Z2693,Z2693⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z3998 u12 12) u76 76),(R (R Z7688 u28 28) u88 88),(R u7 Z306 7)⟩,⟨(R Z1362 u28 28),(R (R Z4902 u12 12) u76 76),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2220,(R Z5428 u91 91),Z2220,Z2220⟩,⟨(R u121 Z2955 121),Z6418,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4263 u90 90),(R Z7851 u119 119),(R Z517 u12 12)⟩,⟨(R u1 Z1663 1),(R Z5152 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2401,Z5541,Z2401,Z2401⟩,⟨Z3335,Z6761,Z3335,Z3335⟩⟩,⟨⟨(R u78 Z800 78),Z4628,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R u100 Z1863 100),Z5240,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u121 Z2535 121),Z5652,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3568,Z6968,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3821,(R (R Z7512 u28 28) u88 88),(R u1 Z45 1)⟩,⟨(R Z1099 u54 54),(R (R Z4832 u12 12) u76 76),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z2072,(R Z5365 u90 90),Z2072,Z2072⟩,⟨(R (R (R u117 Z2769 117) u119 119) u125 125),(R Z6026 u119 119),(R (R (R u117 Z2769 117) u119 119) u125 125),(R (R (R u117 Z2769 117) u119 119) u125 125)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4026 u12 12) u76 76),(R Z7733 u28 28),(R u71 Z330 71)⟩,⟨Z1487,(R (R Z5074 u84 84) u90 90),Z1487,Z1487⟩,⟨Z2241,(R Z5458 u91 91),Z2241,Z2241⟩,⟨(R u57 Z3030 57),(R Z6506 u88 88),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4335 u91 91),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1733 u36 36),(R Z5176 u84 84),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2430,Z5563,Z2430,Z2430⟩,⟨Z3384,Z6813,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4758 u12 12) u76 76) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u117 Z1909 117),Z5269,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R Z2586 u54 54) u58 58),Z5759,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3642,(R Z7097 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3858,Z7562,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z4861 u12 12) u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2125 121),(R Z5383 u90 90),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2834,(R Z6166 u119 119),Z2834,Z2834⟩⟩,⟨⟨(R u71 Z362 71),(R Z4151 u84 84),(R Z7754 u28 28),(R u71 Z362 71)⟩,⟨Z1560,(R (R Z5096 u84 84) u91 91),Z1560,Z1560⟩,⟨(R u100 Z2279 100),(R Z5483 u91 91),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6586,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4398,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1757,(R Z5198 u90 90),Z1757,Z1757⟩,⟨Z2450,Z5598,Z2450,Z2450⟩,⟨Z3441,Z6864,Z3441,Z3441⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z4776 u12 12) u76 76),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1954,Z5287,Z1954,Z1954⟩,⟨Z2630,Z5797,Z2630,Z2630⟩,⟨Z3691,Z7223,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3738,(R Z7358 u28 28),(R u1 Z14 1)⟩,⟨Z980,(R (R (R Z4799 u12 12) u76 76) u91 91),Z980,Z980⟩,⟨(R u7 Z1993 7),(R (R Z5318 u90 90) u91 91),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2668,Z5837,Z2668,Z2668⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z3983 u12 12) u76 76),Z7615,(R Z268 u14 14)⟩,⟨(R u57 Z1239 57),(R (R Z4884 u12 12) u76 76),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2188,(R Z5410 u90 90),Z2188,Z2188⟩,⟨(R (R Z2930 u88 88) u128 128),Z6366,(R (R Z2930 u88 88) u128 128),(R (R Z2930 u88 88) u128 128)⟩⟩,⟨⟨Z440,Z4231,(R Z7826 u119 119),Z440⟩,⟨(R Z1604 u91 91),(R Z5122 u84 84),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R Z2346 u125 125),Z5515,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R (R (R Z3258 u119 119) u125 125) u128 128),(R Z6710 u119 119),(R (R (R Z3258 u119 119) u125 125) u128 128),(R (R (R Z3258 u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z749 71),Z4564,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1851 100),Z5224,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2498,Z5629,Z2498,Z2498⟩,⟨Z3517,Z6893,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3776,(R Z7482 u119 119),(R u65 Z32 65)⟩,⟨(R u117 Z1058 117),(R (R Z4818 u12 12) u76 76),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z2053 u36 36),(R Z5341 u90 90),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u100 Z2698 100),Z5970,(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4010 u12 12) u76 76),(R (R Z7694 u28 28) u88 88),(R u7 Z316 7)⟩,⟨(R Z1366 u28 28),(R Z5059 u84 84),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2224,(R Z5434 u91 91),Z2224,Z2224⟩,⟨(R u121 Z2962 121),Z6438,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4275 u90 90),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u1 Z1675 1),(R Z5157 u84 84),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2408,Z5546,Z2408,Z2408⟩,⟨Z3351,Z6789,Z3351,Z3351⟩⟩,⟨⟨(R u1 Z817 1),Z4668,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1867 100),Z5245,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5718,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3575,(R Z6990 u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3825,(R Z7520 u88 88),(R u65 Z65 65)⟩,⟨(R (R Z1123 u88 88) u94 94),(R (R Z4837 u12 12) u76 76),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2076,(R Z5370 u90 90),Z2076,Z2076⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z6058 u88 88),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨Z334,(R (R Z4031 u12 12) u76 76),(R Z7738 u28 28),Z334⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5079 u84 84) u90 90),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2248,(R Z5466 u91 91),Z2248,Z2248⟩,⟨(R u57 Z3034 57),(R Z6526 u88 88),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4362 u91 91),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u100 Z1739 100),(R Z5181 u84 84),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2434,Z5569,Z2434,Z2434⟩,⟨Z3390,(R Z6832 u88 88),Z3390,Z3390⟩⟩,⟨⟨Z877,(R (R (R Z4762 u12 12) u76 76) u84 84),Z877,Z877⟩,⟨Z1924,Z5274,Z1924,Z1924⟩,⟨Z2605,Z5773,Z2605,Z2605⟩,⟨Z3649,(R (R Z7118 u28 28) u88 88),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3862,(R Z7583 u88 88),(R Z162 u12 12)⟩,⟨(R u71 Z1167 71),(R (R Z4866 u12 12) u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2136,(R Z5390 u90 90),Z2136,Z2136⟩,⟨(R Z2848 u53 53),Z6218,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4177 u84 84),(R Z7761 u28 28),(R u71 Z369 71)⟩,⟨Z1569,(R Z5102 u84 84),Z1569,Z1569⟩,⟨(R Z2291 u76 76),(R Z5489 u91 91),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3117,Z6622,Z3117,Z3117⟩⟩,⟨⟨(R u7 Z713 7),Z4410,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1779,(R Z5202 u90 90),Z1779,Z1779⟩,⟨Z2454,Z5602,Z2454,Z2454⟩,⟨Z3449,Z6870,Z3449,Z3449⟩⟩,⟨⟨Z932,(R (R Z4781 u12 12) u76 76),Z932,Z932⟩,⟨Z1960,Z5292,Z1960,Z1960⟩,⟨Z2637,Z5805,Z2637,Z2637⟩,⟨Z3707,(R Z7248 u28 28),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3753,Z7418,(R u1 Z18 1)⟩,⟨Z989,(R (R (R Z4804 u12 12) u76 76) u91 91),Z989,Z989⟩,⟨(R u71 Z2007 71),(R (R Z5324 u90 90) u91 91),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2675,Z5842,Z2675,Z2675⟩⟩,⟨⟨Z286,(R (R (R Z3988 u12 12) u76 76) u90 90),Z7624,Z286⟩,⟨(R u121 Z1280 121),(R (R Z4889 u12 12) u76 76),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2196,(R Z5418 u91 91),Z2196,Z2196⟩,⟨(R u57 Z2945 57),Z6386,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z462 u12 12) u14 14),Z4243,(R Z7831 u119 119),(R (R Z462 u12 12) u14 14)⟩,⟨(R u30 Z1620 30),(R Z5139 u84 84),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u126 Z2382 126),Z5520,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R (R Z3263 u119 119) u125 125),Z6728,(R (R Z3263 u119 119) u125 125),(R (R Z3263 u119 119) u125 125)⟩⟩,⟨⟨(R (R Z780 u12 12) u14 14),Z4594,(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,⟨(R u100 Z1855 100),Z5229,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R Z2505 u128 128),Z5635,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3528,Z6897,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3783,(R Z7490 u88 88),(R u1 Z36 1)⟩,⟨Z1070,(R (R Z4823 u12 12) u76 76),Z1070,Z1070⟩,⟨Z2058,(R Z5345 u90 90),Z2058,Z2058⟩,⟨(R u100 Z2706 100),(R Z5990 u28 28),(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4014 u12 12) u76 76),(R Z7709 u88 88),(R u71 Z320 71)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R Z5064 u84 84),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2233,(R Z5438 u91 91),Z2233,Z2233⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6462,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z599,(R Z4306 u90 90),Z599,Z599⟩,⟨(R u65 Z1695 65),(R Z5163 u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2417,Z5552,Z2417,Z2417⟩,⟨Z3357,(R Z6796 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z840 65),Z4691,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1871,Z5260,Z1871,Z1871⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5740,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3611,(R Z6995 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3829,(R Z7527 u28 28),(R u65 Z69 65)⟩,⟨(R (R Z1128 u88 88) u94 94),(R (R Z4852 u12 12) u76 76),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R u57 Z2089 57),(R Z5374 u90 90),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z2812 126),(R Z6098 u119 119),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4040 u12 12) u76 76),(R Z7743 u28 28),(R u7 Z338 7)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z5083 u84 84) u90 90),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R (R Z2267 u12 12) u36 36),(R Z5472 u91 91),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R u121 Z3055 121),(R Z6542 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u78 Z689 78),Z4378,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1746,(R Z5186 u84 84),Z1746,Z1746⟩,⟨Z2439,Z5574,Z2439,Z2439⟩,⟨Z3417,(R Z6841 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z887,(R (R (R Z4767 u12 12) u76 76) u84 84),Z887,Z887⟩,⟨Z1937,Z5278,Z1937,Z1937⟩,⟨Z2611,Z5780,Z2611,Z2611⟩,⟨Z3665,Z7158,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3868,(R Z7589 u28 28),(R (R Z166 u12 12) u36 36)⟩,⟨Z1184,(R (R Z4870 u12 12) u76 76),Z1184,Z1184⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5395 u90 90),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z2878,Z6294,Z2878,Z2878⟩⟩,⟨⟨(R u1 Z392 1),(R Z4192 u90 90),(R (R Z7765 u28 28) u119 119),(R u1 Z392 1)⟩,⟨Z1579,(R Z5108 u84 84),Z1579,Z1579⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5496 u91 91),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3121,Z6642,Z3121,Z3121⟩⟩,⟨⟨(R u7 Z720 7),Z4431,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1790 u36 36),(R Z5207 u90 90),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2472,Z5609,Z2472,Z2472⟩,⟨Z3472,Z6878,Z3472,Z3472⟩⟩,⟨⟨Z942,(R (R (R Z4785 u12 12) u76 76) u90 90),Z942,Z942⟩,⟨Z1969,Z5298,Z1969,Z1969⟩,⟨Z2648,Z5815,Z2648,Z2648⟩,⟨Z3713,(R Z7254 u28 28),Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3725,Z7262,(R u1 Z5 1)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R (R Z4791 u12 12) u76 76) u90 90),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1977,Z5306,Z1977,Z1977⟩,⟨(R Z2661 u119 119),Z5821,(R Z2661 u119 119),(R Z2661 u119 119)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3883,(R Z7594 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1197,(R (R Z4876 u12 12) u76 76),Z1197,Z1197⟩,⟨Z2166,(R Z5401 u90 90),Z2166,Z2166⟩,⟨(R (R Z2899 u54 54) u64 64),Z6334,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4211,Z7779,(R u65 Z422 65)⟩,⟨Z1589,(R Z5114 u84 84),Z1589,Z1589⟩,⟨Z2330,(R Z5507 u91 91),Z2330,Z2330⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z6674,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z736 71),Z4459,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1817,(R Z5214 u91 91),Z1817,Z1817⟩,⟨(R (R Z2480 u46 46) u64 64),Z5618,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3501,Z6886,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3758,(R Z7444 u28 28),(R u65 Z23 65)⟩,⟨Z1044,(R (R (R Z4810 u12 12) u76 76) u91 91),Z1044,Z1044⟩,⟨(R u71 Z2021 71),(R Z5330 u90 90),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2689 u36 36),Z5855,(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨(R u78 Z293 78),(R (R Z3995 u12 12) u76 76),Z7630,(R u78 Z293 78)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z4896 u12 12) u76 76),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2210,(R Z5424 u91 91),Z2210,Z2210⟩,⟨(R u121 Z2951 121),(R Z6406 u88 88),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z512,(R (R Z4255 u90 90) u91 91),(R Z7847 u119 119),Z512⟩,⟨(R (R (R Z1656 u88 88) u94 94) u128 128),(R Z5148 u84 84),(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R (R Z1656 u88 88) u94 94) u128 128)⟩,⟨(R u126 Z2391 126),Z5537,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3323,(R Z6753 u88 88),Z3323,Z3323⟩⟩,⟨⟨(R u78 Z788 78),Z4616,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u100 Z1860 100),Z5237,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u57 Z2516 57),Z5646,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3550,Z6926,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3799,Z7499,(R u1 Z41 1)⟩,⟨(R u30 Z1087 30),(R (R Z4829 u12 12) u76 76),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u100 Z2069 100),(R Z5351 u90 90),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u117 Z2764 117),Z6014,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4022 u12 12) u76 76),(R Z7727 u88 88),(R u71 Z326 71)⟩,⟨Z1461,(R Z5070 u84 84),Z1461,Z1461⟩,⟨Z2238,(R Z5455 u91 91),Z2238,Z2238⟩,⟨(R u57 Z3021 57),(R (R Z6494 u28 28) u88 88),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u78 Z628 78),(R Z4317 u91 91),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1712,(R Z5170 u84 84),Z1712,Z1712⟩,⟨Z2427,Z5559,Z2427,Z2427⟩,⟨Z3376,(R Z6807 u88 88),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4754 u12 12) u76 76) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1900 117),Z5266,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R Z2582 u54 54) u58 58),Z5750,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3635,Z7031,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3837,Z7549,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z4858 u12 12) u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2117 121),(R Z5380 u90 90),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2830,Z6142,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4131 u84 84) u91 91),(R Z7751 u28 28),(R u7 Z343 7)⟩,⟨Z1553,(R (R Z5089 u84 84) u91 91),Z1553,Z1553⟩,⟨(R u100 Z2273 100),(R Z5480 u91 91),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R (R Z3092 u58 58) u64 64),(R (R Z6566 u28 28) u119 119),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4390,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u100 Z1753 100),(R Z5194 u90 90),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2446,Z5584,Z2446,Z2446⟩,⟨Z3427,(R Z6846 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z4773 u12 12) u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1951,Z5284,Z1951,Z1951⟩,⟨Z2620,Z5793,Z2620,Z2620⟩,⟨Z3677,(R Z7204 u88 88),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3733,Z7288,(R u1 Z11 1)⟩,⟨Z974,(R (R (R Z4796 u12 12) u76 76) u90 90),Z974,Z974⟩,⟨(R u7 Z1987 7),(R (R Z5313 u90 90) u91 91),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2665 u119 119),Z5827,(R Z2665 u119 119),(R Z2665 u119 119)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z3978 u12 12) u76 76) u84 84),Z7609,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1205,(R (R Z4881 u12 12) u76 76),Z1205,Z1205⟩,⟨Z2183,(R Z5406 u90 90),Z2183,Z2183⟩,⟨(R (R (R Z2926 u88 88) u119 119) u128 128),Z6354,(R (R (R Z2926 u88 88) u119 119) u128 128),(R (R (R Z2926 u88 88) u119 119) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),Z4223,Z7813,(R u65 Z430 65)⟩,⟨(R Z1601 u91 91),(R Z5119 u84 84),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R Z2342 u125 125),Z5512,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6694,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z745 71),Z4556,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1848 100),(R Z5219 u91 91),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2487,Z5625,Z2487,Z2487⟩,⟨Z3509,(R Z6890 u88 88),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3762,Z7475,(R u65 Z28 65)⟩,⟨Z1051,(R (R Z4815 u12 12) u76 76),Z1051,Z1051⟩,⟨Z2046,(R Z5337 u90 90),Z2046,Z2046⟩,⟨Z2694,Z5954,Z2694,Z2694⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4006 u12 12) u76 76),(R (R Z7690 u28 28) u88 88),(R u7 Z309 7)⟩,⟨(R Z1363 u28 28),(R (R Z4903 u12 12) u76 76),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2221,(R Z5429 u91 91),Z2221,Z2221⟩,⟨(R u121 Z2956 121),Z6422,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4271 u90 90),(R Z7852 u119 119),(R Z518 u12 12)⟩,⟨(R u1 Z1666 1),(R Z5154 u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2402,Z5542,Z2402,Z2402⟩,⟨Z3337,Z6762,Z3337,Z3337⟩⟩,⟨⟨(R Z809 u76 76),Z4646,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u100 Z1864 100),Z5241,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5708,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3569,Z6969,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3822,(R Z7513 u88 88),(R u65 Z62 65)⟩,⟨Z1108,(R (R Z4833 u12 12) u76 76),Z1108,Z1108⟩,⟨(R u100 Z2073 100),(R Z5366 u90 90),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R (R u117 Z2770 117) u125 125),Z6030,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4027 u12 12) u76 76),(R Z7734 u28 28),(R u71 Z331 71)⟩,⟨Z1490,(R (R Z5075 u84 84) u90 90),Z1490,Z1490⟩,⟨Z2242,(R Z5462 u91 91),Z2242,Z2242⟩,⟨(R u57 Z3031 57),(R Z6514 u88 88),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4338 u91 91),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1734 u36 36),(R Z5177 u84 84),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2431,Z5564,Z2431,Z2431⟩,⟨Z3385,Z6814,Z3385,Z3385⟩⟩,⟨⟨Z859,(R (R (R Z4759 u12 12) u76 76) u84 84),Z859,Z859⟩,⟨(R u117 Z1911 117),Z5270,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2590,Z5760,Z2590,Z2590⟩,⟨Z3644,Z7099,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3859,(R Z7568 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z4862 u12 12) u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2126 121),(R Z5384 u90 90),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2842,Z6178,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z364 71),(R Z4154 u84 84),(R Z7755 u28 28),(R u71 Z364 71)⟩,⟨Z1563,(R (R Z5099 u84 84) u91 91),Z1563,Z1563⟩,⟨Z2280,(R Z5485 u91 91),Z2280,Z2280⟩,⟨Z3105,Z6594,Z3105,Z3105⟩⟩,⟨⟨Z705,Z4399,Z705,Z705⟩,⟨Z1758,(R Z5199 u90 90),Z1758,Z1758⟩,⟨Z2451,Z5599,Z2451,Z2451⟩,⟨Z3443,Z6865,Z3443,Z3443⟩⟩,⟨⟨Z917,(R (R Z4777 u12 12) u76 76),Z917,Z917⟩,⟨Z1955,Z5289,Z1955,Z1955⟩,⟨Z2632,Z5799,Z2632,Z2632⟩,⟨Z3692,Z7224,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3739,Z7367,(R u1 Z15 1)⟩,⟨Z982,(R (R (R Z4800 u12 12) u76 76) u91 91),Z982,Z982⟩,⟨(R u7 Z1995 7),(R (R Z5320 u90 90) u91 91),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2670,Z5838,Z2670,Z2670⟩⟩,⟨⟨(R Z269 u14 14),(R (R (R Z3985 u12 12) u76 76) u90 90),Z7616,(R Z269 u14 14)⟩,⟨(R u57 Z1242 57),(R (R Z4886 u12 12) u76 76),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2189,(R Z5411 u90 90),Z2189,Z2189⟩,⟨(R u57 Z2939 57),Z6370,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z450,Z4232,Z7827,Z450⟩,⟨(R Z1605 u91 91),(R Z5124 u84 84),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R Z2347 u125 125),Z5516,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R (R (R Z3259 u119 119) u125 125) u128 128),Z6713,(R (R (R Z3259 u119 119) u125 125) u128 128),(R (R (R Z3259 u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z751 71),Z4567,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1852 100),Z5225,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R Z2501 u128 128),Z5630,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3519,Z6894,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3778,Z7484,(R u65 Z33 65)⟩,⟨(R u117 Z1062 117),(R (R Z4819 u12 12) u76 76),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z2055 u36 36),(R Z5342 u90 90),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u100 Z2700 100),Z5974,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4011 u12 12) u76 76),(R (R Z7695 u28 28) u88 88),(R u7 Z317 7)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R Z5060 u84 84),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2226,(R Z5435 u91 91),Z2226,Z2226⟩,⟨(R u121 Z2963 121),Z6442,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),(R Z4283 u90 90),(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨(R u65 Z1689 65),(R Z5158 u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2409,Z5548,Z2409,Z2409⟩,⟨Z3352,Z6791,Z3352,Z3352⟩⟩,⟨⟨(R u1 Z823 1),Z4670,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1868 100),Z5246,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u121 Z2547 121),Z5723,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3579,(R Z6992 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3826,(R Z7522 u28 28),(R u65 Z66 65)⟩,⟨(R (R Z1124 u88 88) u94 94),(R (R Z4849 u12 12) u76 76),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2080,(R Z5371 u90 90),Z2080,Z2080⟩,⟨(R u126 (R u117 Z2806 117) 126),Z6082,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4037 u12 12) u76 76),(R Z7739 u28 28),(R u7 Z335 7)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5080 u84 84) u90 90),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2254,(R Z5467 u91 91),Z2254,Z2254⟩,⟨(R u121 Z3045 121),(R (R Z6530 u88 88) u119 119),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4366 u91 91),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u100 Z1740 100),(R Z5182 u84 84),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2435,Z5570,Z2435,Z2435⟩,⟨Z3412,(R Z6835 u88 88),Z3412,Z3412⟩⟩,⟨⟨Z879,(R (R (R Z4763 u12 12) u76 76) u84 84),Z879,Z879⟩,⟨Z1925,Z5275,Z1925,Z1925⟩,⟨Z2607,Z5774,Z2607,Z2607⟩,⟨Z3651,(R Z7128 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3863,(R Z7584 u88 88),(R (R Z163 u12 12) u36 36)⟩,⟨(R u71 Z1169 71),(R (R Z4867 u12 12) u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2140,(R Z5391 u90 90),Z2140,Z2140⟩,⟨(R Z2849 u53 53),Z6226,(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨(R Z386 u88 88),(R Z4179 u84 84),(R (R Z7762 u28 28) u119 119),(R Z386 u88 88)⟩,⟨Z1571,(R Z5104 u84 84),Z1571,Z1571⟩,⟨Z2295,(R Z5491 u91 91),Z2295,Z2295⟩,⟨(R Z3118 u128 128),(R Z6626 u119 119),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u7 Z714 7),Z4411,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1787 u36 36),(R Z5203 u90 90),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2459,Z5603,Z2459,Z2459⟩,⟨Z3469,Z6874,Z3469,Z3469⟩⟩,⟨⟨Z935,(R (R Z4782 u12 12) u76 76),Z935,Z935⟩,⟨Z1962,Z5293,Z1962,Z1962⟩,⟨Z2642,Z5806,Z2642,Z2642⟩,⟨Z3708,(R Z7250 u28 28),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3754,Z7421,(R u65 Z19 65)⟩,⟨(R Z992 u28 28),(R (R (R Z4805 u12 12) u76 76) u91 91),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u71 Z2010 71),(R (R Z5325 u90 90) u91 91),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2677,Z5846,Z2677,Z2677⟩⟩,⟨⟨(R u78 Z287 78),(R (R (R Z3990 u12 12) u76 76) u91 91),Z7625,(R u78 Z287 78)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z4891 u12 12) u76 76),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2197,(R Z5420 u91 91),Z2197,Z2197⟩,⟨(R u57 Z2946 57),Z6390,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u78 Z473 78),Z4244,Z7837,(R u78 Z473 78)⟩,⟨Z1638,(R Z5140 u84 84),Z1638,Z1638⟩,⟨(R u126 (R u78 Z2384 78) 126),Z5532,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3317,Z6729,Z3317,Z3317⟩⟩,⟨⟨(R Z782 u14 14),Z4596,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u100 Z1856 100),Z5232,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R Z2506 u128 128),Z5637,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3530,Z6898,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3784,(R Z7491 u28 28),(R u1 Z37 1)⟩,⟨Z1076,(R (R Z4824 u12 12) u76 76),Z1076,Z1076⟩,⟨(R u100 Z2061 100),(R Z5346 u90 90),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u100 Z2709 100),Z5994,(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4015 u12 12) u76 76),(R Z7720 u88 88),(R u71 Z321 71)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R Z5065 u84 84),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z2234,(R Z5440 u91 91),Z2234,Z2234⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6466,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z620 u14 14),(R Z4307 u90 90),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u65 Z1698 65),(R Z5164 u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2420,Z5553,Z2420,Z2420⟩,⟨Z3359,Z6799,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z843 65),Z4704,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1893,Z5261,Z1893,Z1893⟩,⟨Z2560,Z5741,Z2560,Z2560⟩,⟨Z3613,(R Z6996 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3830,(R Z7528 u28 28),(R u65 Z70 65)⟩,⟨Z1129,(R (R Z4853 u12 12) u76 76),Z1129,Z1129⟩,⟨(R u57 Z2095 57),(R Z5375 u90 90),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z2813 126),Z6114,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4042 u12 12) u76 76),(R Z7744 u28 28),(R u7 Z339 7)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z5085 u84 84) u90 90),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R (R Z2268 u12 12) u36 36),(R Z5474 u91 91),(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨(R u121 Z3056 121),(R Z6550 u28 28),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u78 Z691 78),Z4379,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u100 Z1749 100),(R Z5190 u84 84),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2440,Z5575,Z2440,Z2440⟩,⟨Z3420,(R Z6842 u28 28),Z3420,Z3420⟩⟩,⟨⟨Z897,(R (R (R Z4768 u12 12) u76 76) u90 90),Z897,Z897⟩,⟨(R (R Z1945 u46 46) u54 54),Z5279,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2612,Z5781,Z2612,Z2612⟩,⟨Z3668,Z7167,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3875,(R Z7590 u28 28),(R (R Z188 u76 76) u84 84)⟩,⟨Z1189,(R (R Z4871 u12 12) u76 76),Z1189,Z1189⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5396 u90 90),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z2884,(R Z6306 u88 88),Z2884,Z2884⟩⟩,⟨⟨(R u1 Z398 1),Z4199,(R Z7766 u28 28),(R u1 Z398 1)⟩,⟨Z1581,(R Z5109 u84 84),Z1581,Z1581⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5497 u91 91),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R Z3123 u128 128),Z6646,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u7 Z722 7),Z4433,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1791,(R Z5208 u91 91),Z1791,Z1791⟩,⟨(R (R Z2475 u46 46) u64 64),Z5610,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3475,Z6879,Z3475,Z3475⟩⟩,⟨⟨Z943,(R (R (R Z4786 u12 12) u76 76) u90 90),Z943,Z943⟩,⟨Z1971,Z5300,Z1971,Z1971⟩,⟨Z2649,Z5816,Z2649,Z2649⟩,⟨Z3716,(R Z7255 u28 28),Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3727,Z7283,(R u1 Z6 1)⟩,⟨(R Z969 u91 91),(R (R (R Z4792 u12 12) u76 76) u90 90),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u7 Z1981 7),Z5310,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2662 u119 119),Z5823,(R Z2662 u119 119),(R Z2662 u119 119)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3884,(R Z7595 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1200,(R (R Z4877 u12 12) u76 76),Z1200,Z1200⟩,⟨Z2171,(R Z5402 u90 90),Z2171,Z2171⟩,⟨(R (R Z2900 u54 54) u64 64),Z6338,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4213,Z7791,(R u65 Z424 65)⟩,⟨Z1594,(R Z5116 u84 84),Z1594,Z1594⟩,⟨Z2332,(R Z5508 u91 91),Z2332,Z2332⟩,⟨Z3211,Z6682,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z739 71),Z4463,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1845 100),(R Z5215 u91 91),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2481,Z5619,Z2481,Z2481⟩,⟨Z3503,Z6887,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3759,(R Z7449 u28 28),(R u65 Z25 65)⟩,⟨(R Z1046 u53 53),(R (R (R Z4811 u12 12) u76 76) u91 91),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z2030,(R Z5332 u90 90),Z2030,Z2030⟩,⟨(R Z2690 u36 36),Z5860,(R Z2690 u36 36),(R Z2690 u36 36)⟩⟩,⟨⟨Z296,(R (R Z3996 u12 12) u76 76),(R Z7631 u119 119),Z296⟩,⟨Z1355,(R (R Z4897 u12 12) u76 76),Z1355,Z1355⟩,⟨Z2212,(R Z5425 u91 91),Z2212,Z2212⟩,⟨(R u121 Z2952 121),(R Z6410 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4259 u90 90),(R Z7848 u119 119),(R Z514 u12 12)⟩,⟨(R (R (R Z1658 u88 88) u94 94) u128 128),(R Z5150 u84 84),(R (R (R Z1658 u88 88) u94 94) u128 128),(R (R (R Z1658 u88 88) u94 94) u128 128)⟩,⟨(R u126 (R u78 Z2393 78) 126),Z5539,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3326,(R Z6754 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u78 Z798 78),Z4618,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u100 Z1861 100),Z5238,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u57 Z2521 57),Z5650,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3563,(R Z6960 u88 88),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3800,(R Z7501 u88 88),(R u1 Z42 1)⟩,⟨Z1088,(R (R Z4830 u12 12) u76 76),Z1088,Z1088⟩,⟨Z2070,(R Z5363 u90 90),Z2070,Z2070⟩,⟨(R (R (R u117 Z2766 117) u119 119) u125 125),Z6018,(R (R (R u117 Z2766 117) u119 119) u125 125),(R (R (R u117 Z2766 117) u119 119) u125 125)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4023 u12 12) u76 76),(R Z7728 u88 88),(R u71 Z327 71)⟩,⟨(R Z1473 u61 61),(R Z5072 u84 84),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2239,(R Z5456 u91 91),Z2239,Z2239⟩,⟨(R u57 Z3022 57),(R Z6498 u88 88),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u78 Z629 78),(R Z4319 u91 91),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1717,(R Z5172 u84 84),Z1717,Z1717⟩,⟨Z2428,Z5560,Z2428,Z2428⟩,⟨Z3380,(R Z6808 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4755 u12 12) u76 76) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u117 Z1903 117),Z5267,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2584 u58 58),Z5755,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3637,Z7050,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3840,Z7559,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z4859 u12 12) u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2119 121),(R Z5381 u90 90),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2831,Z6150,Z2831,Z2831⟩⟩,⟨⟨(R u7 Z344 7),(R Z4135 u84 84),(R Z7752 u28 28),(R u7 Z344 7)⟩,⟨Z1554,(R (R Z5093 u84 84) u91 91),Z1554,Z1554⟩,⟨Z2274,(R Z5481 u91 91),Z2274,Z2274⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6570,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4391,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u100 Z1754 100),(R Z5195 u90 90),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2448,Z5585,Z2448,Z2448⟩,⟨Z3428,(R (R Z6847 u28 28) u119 119),Z3428,Z3428⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z4774 u12 12) u76 76),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1952,Z5285,Z1952,Z1952⟩,⟨Z2623,Z5794,Z2623,Z2623⟩,⟨Z3689,(R Z7216 u88 88),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3735,(R Z7292 u119 119),(R u1 Z12 1)⟩,⟨Z976,(R (R (R Z4797 u12 12) u76 76) u90 90),Z976,Z976⟩,⟨(R u7 Z1990 7),(R (R Z5314 u90 90) u91 91),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2666,Z5831,Z2666,Z2666⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z3979 u12 12) u76 76) u84 84),Z7613,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1206,(R (R Z4882 u12 12) u76 76),Z1206,Z1206⟩,⟨Z2185,(R Z5407 u90 90),Z2185,Z2185⟩,⟨(R (R (R Z2928 u88 88) u119 119) u128 128),(R Z6358 u88 88),(R (R (R Z2928 u88 88) u119 119) u128 128),(R (R (R Z2928 u88 88) u119 119) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),Z4227,Z7823,(R u65 Z431 65)⟩,⟨(R Z1602 u91 91),(R Z5120 u84 84),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R Z2344 u125 125),Z5513,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6698 u119 119),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z746 71),Z4562,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1849 100),(R Z5221 u91 91),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2489,Z5626,Z2489,Z2489⟩,⟨Z3512,(R Z6891 u28 28),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3763,Z7476,(R u65 Z29 65)⟩,⟨(R u117 Z1053 117),(R (R Z4816 u12 12) u76 76),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2050,(R Z5338 u90 90),Z2050,Z2050⟩,⟨(R u100 Z2695 100),Z5958,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4007 u12 12) u76 76),(R (R Z7692 u28 28) u88 88),(R u7 Z314 7)⟩,⟨(R Z1364 u28 28),(R (R Z5057 u84 84) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2222,(R Z5430 u91 91),Z2222,Z2222⟩,⟨(R u121 Z2957 121),Z6430,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z519,(R Z4272 u90 90),Z519,Z519⟩,⟨(R u1 Z1672 1),(R Z5155 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2404,Z5543,Z2404,Z2404⟩,⟨Z3339,Z6780,Z3339,Z3339⟩⟩,⟨⟨Z811,Z4651,Z811,Z811⟩,⟨(R u100 Z1865 100),Z5242,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u121 Z2541 121),Z5710,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3572,(R (R Z6982 u28 28) u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3823,(R Z7515 u88 88),(R u65 Z63 65)⟩,⟨Z1112,(R (R Z4835 u12 12) u76 76),Z1112,Z1112⟩,⟨(R u100 Z2074 100),(R Z5367 u90 90),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R (R (R u117 Z2771 117) u119 119) u125 125),Z6038,(R (R (R u117 Z2771 117) u119 119) u125 125),(R (R (R u117 Z2771 117) u119 119) u125 125)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4028 u12 12) u76 76),(R Z7736 u28 28),(R u71 Z332 71)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5077 u84 84) u90 90),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2243,(R Z5463 u91 91),Z2243,Z2243⟩,⟨(R u57 Z3032 57),(R Z6518 u88 88),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z651,(R Z4347 u91 91),Z651,Z651⟩,⟨(R Z1735 u36 36),(R Z5178 u84 84),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2432,Z5566,Z2432,Z2432⟩,⟨Z3386,Z6816,Z3386,Z3386⟩⟩,⟨⟨Z864,(R (R (R Z4760 u12 12) u76 76) u84 84),Z864,Z864⟩,⟨(R u117 Z1914 117),Z5271,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2599,Z5766,Z2599,Z2599⟩,⟨Z3645,Z7100,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3860,(R (R Z7578 u28 28) u88 88),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z4863 u12 12) u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2128 121),(R Z5388 u90 90),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2846 u53 53),(R Z6190 u88 88),(R Z2846 u53 53),(R Z2846 u53 53)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4163 u84 84),(R Z7759 u28 28),(R u71 Z365 71)⟩,⟨Z1564,(R (R Z5100 u84 84) u91 91),Z1564,Z1564⟩,⟨(R u100 Z2282 100),(R Z5486 u91 91),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3106,Z6614,Z3106,Z3106⟩⟩,⟨⟨(R u7 Z707 7),Z4402,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1763,(R Z5200 u90 90),Z1763,Z1763⟩,⟨Z2452,Z5600,Z2452,Z2452⟩,⟨Z3445,Z6866,Z3445,Z3445⟩⟩,⟨⟨Z924,(R (R Z4778 u12 12) u76 76),Z924,Z924⟩,⟨Z1957,Z5290,Z1957,Z1957⟩,⟨Z2634,Z5800,Z2634,Z2634⟩,⟨Z3694,Z7225,Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3750,(R Z7412 u88 88),(R u1 Z16 1)⟩,⟨Z983,(R (R (R Z4802 u12 12) u76 76) u91 91),Z983,Z983⟩,⟨(R u7 Z1996 7),(R (R Z5321 u90 90) u91 91),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2671,Z5840,Z2671,Z2671⟩⟩,⟨⟨Z270,(R (R (R Z3986 u12 12) u76 76) u90 90),Z7620,Z270⟩,⟨(R u57 Z1248 57),(R (R Z4887 u12 12) u76 76),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2191,(R Z5415 u90 90),Z2191,Z2191⟩,⟨(R u57 Z2940 57),Z6374,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z460,Z4233,Z7828,Z460⟩,⟨Z1606,(R Z5126 u84 84),Z1606,Z1606⟩,⟨(R u126 Z2377 126),Z5518,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R (R Z3260 u125 125) u128 128),Z6718,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z758,Z4584,Z758,Z758⟩,⟨(R u100 Z1853 100),Z5227,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R Z2503 u128 128),Z5632,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3521,Z6895,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3780,Z7486,(R u65 Z34 65)⟩,⟨(R u117 Z1064 117),(R (R Z4820 u12 12) u76 76),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2056 u36 36),(R Z5343 u90 90),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z2703,Z5978,Z2703,Z2703⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4012 u12 12) u76 76),(R (R (R Z7696 u28 28) u88 88) u119 119),(R u71 Z318 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5062 u84 84),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2228,(R Z5436 u91 91),Z2228,Z2228⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6446 u119 119),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),(R Z4291 u90 90),(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨(R u65 Z1692 65),(R Z5159 u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2411,Z5549,Z2411,Z2411⟩,⟨Z3353,Z6793,Z3353,Z3353⟩⟩,⟨⟨(R u1 Z825 1),Z4683,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u100 Z1869 100),Z5258,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u121 Z2548 121),Z5736,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3591,(R Z6993 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3827,(R Z7524 u28 28),(R u65 Z67 65)⟩,⟨(R (R Z1126 u88 88) u94 94),(R (R Z4850 u12 12) u76 76),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2083,(R Z5372 u90 90),Z2083,Z2083⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6086,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4038 u12 12) u76 76),(R (R Z7740 u28 28) u119 119),(R u7 Z336 7)⟩,⟨(R Z1499 u125 125),(R (R Z5081 u84 84) u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z5470 u91 91),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R u121 Z3046 121),(R Z6534 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4367 u91 91),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u100 Z1741 100),(R Z5184 u84 84),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2437,Z5571,Z2437,Z2437⟩,⟨Z3413,(R Z6837 u88 88),Z3413,Z3413⟩⟩,⟨⟨Z882,(R (R (R Z4765 u12 12) u76 76) u84 84),Z882,Z882⟩,⟨Z1928,Z5276,Z1928,Z1928⟩,⟨Z2608,Z5776,Z2608,Z2608⟩,⟨Z3661,(R Z7132 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3864,(R Z7586 u88 88),(R Z164 u36 36)⟩,⟨(R u71 Z1172 71),(R (R Z4868 u12 12) u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2145,(R Z5392 u90 90),Z2145,Z2145⟩,⟨Z2850,Z6270,Z2850,Z2850⟩⟩,⟨⟨Z387,(R Z4184 u84 84),(R Z7763 u28 28),Z387⟩,⟨Z1572,(R Z5106 u84 84),Z1572,Z1572⟩,⟨Z2310,(R Z5493 u91 91),Z2310,Z2310⟩,⟨(R Z3119 u128 128),Z6634,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u7 Z716 7),Z4414,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1788 u36 36),(R Z5205 u90 90),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2461,Z5607,Z2461,Z2461⟩,⟨Z3470,Z6875,Z3470,Z3470⟩⟩,⟨⟨Z938,(R (R Z4783 u12 12) u76 76),Z938,Z938⟩,⟨Z1963,Z5296,Z1963,Z1963⟩,⟨Z2643,Z5810,Z2643,Z2643⟩,⟨Z3710,(R Z7252 u28 28),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3755,(R Z7439 u88 88),(R u65 Z20 65)⟩,⟨(R Z994 u28 28),(R (R (R Z4806 u12 12) u76 76) u91 91),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u71 Z2012 71),(R (R Z5326 u90 90) u91 91),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2679,Z5851,Z2679,Z2679⟩⟩,⟨⟨(R u78 Z288 78),(R (R (R Z3991 u12 12) u76 76) u91 91),(R Z7626 u119 119),(R u78 Z288 78)⟩,⟨(R u30 Z1294 30),(R (R Z4892 u12 12) u76 76),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2198,(R Z5421 u91 91),Z2198,Z2198⟩,⟨(R u57 Z2947 57),Z6394,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z484 78),Z4246,Z7844,(R u78 Z484 78)⟩,⟨(R (R Z1653 u88 88) u94 94),(R Z5141 u84 84),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u126 Z2386 126),Z5534,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3318,(R Z6738 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R Z783 u12 12),Z4598,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u100 Z1857 100),Z5233,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2507,Z5640,Z2507,Z2507⟩,⟨Z3545,Z6899,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3786,Z7494,(R u1 Z38 1)⟩,⟨Z1077,(R (R Z4825 u12 12) u76 76),Z1077,Z1077⟩,⟨(R u100 Z2062 100),(R Z5347 u90 90),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R Z2714 u84 84),Z5998,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4018 u12 12) u76 76),(R Z7723 u88 88),(R u71 Z322 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5066 u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2235,(R Z5441 u91 91),Z2235,Z2235⟩,⟨Z3018,Z6478,Z3018,Z3018⟩⟩,⟨⟨(R Z621 u14 14),(R Z4311 u90 90),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u65 Z1701 65),(R Z5165 u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2422,Z5554,Z2422,Z2422⟩,⟨Z3372,Z6801,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z845 65),Z4724,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1894 u53 53),Z5262,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2570,Z5742,Z2570,Z2570⟩,⟨Z3620,(R Z6997 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3831,(R Z7529 u28 28),(R u65 Z71 65)⟩,⟨(R u7 Z1132 7),(R (R Z4854 u12 12) u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2099 57),(R Z5376 u90 90),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z2815 126),(R Z6126 u88 88),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4043 u12 12) u76 76),(R (R Z7747 u28 28) u119 119),(R u7 Z340 7)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R Z5086 u84 84) u90 90),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2269,(R Z5475 u91 91),Z2269,Z2269⟩,⟨(R u121 Z3058 121),(R Z6554 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u78 Z693 78),Z4382,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u100 Z1750 100),(R Z5191 u84 84),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2441,Z5576,Z2441,Z2441⟩,⟨Z3422,(R Z6843 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z909,(R (R (R Z4769 u12 12) u76 76) u91 91),Z909,Z909⟩,⟨(R (R Z1948 u46 46) u54 54),Z5280,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2613,Z5782,Z2613,Z2613⟩,⟨Z3670,Z7179,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z194,Z3880,(R Z7591 u28 28),Z194⟩,⟨Z1191,(R (R Z4873 u12 12) u76 76),Z1191,Z1191⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5397 u90 90),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z2885,(R Z6310 u28 28),Z2885,Z2885⟩⟩,⟨⟨(R u65 Z415 65),Z4200,(R (R Z7767 u28 28) u119 119),(R u65 Z415 65)⟩,⟨Z1582,(R Z5110 u84 84),Z1582,Z1582⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5498 u91 91),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R u126 Z3204 126),(R Z6650 u119 119),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z723 7),Z4437,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1796 100),(R Z5209 u91 91),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R (R Z2477 u46 46) u64 64),Z5612,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3491,(R Z6882 u119 119),Z3491,Z3491⟩⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R (R (R Z4788 u12 12) u76 76) u90 90),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1974,Z5301,Z1974,Z1974⟩,⟨Z2655,Z5817,Z2655,Z2655⟩,⟨Z3718,(R (R Z7256 u28 28) u119 119),Z3718,Z3718⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37680 ok37680)
