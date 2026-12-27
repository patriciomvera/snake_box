import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1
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
private def s36007 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260747) (lf 1071961177267748926) (lf 90117)) (node (lf 53328528777233) (lf 1144000075715215388) (lf 53328528777233) (lf 53328528777233)) (node (lf 125907840311491) (lf 7822284278442500816950) (lf 125907840311491) (lf 125907840311491)) (node (lf 1892579) (lf 1103500668712976446) (lf 1892579) (lf 1892579))) (node (node (lf 79174032212100) (lf 85771235524636) (lf 79174032212100) (lf 79174032212100)) (node (lf 1035927981531652230) (lf 125351036878888) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14832738445) (lf 1144039658134208570) (lf 14832738445) (lf 14832738445)) (node (lf 129757540335786) (lf 6493992579054663139336) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 11879587985) (lf 126450682724363) (lf 11879587985) (lf 11879587985)) (node (lf 35737416605737) (lf 1144046255204073512) (lf 35737416605737) (lf 35737416605737)) (node (lf 1761367) (lf 8412679184486756958292) (lf 1761367) (lf 1761367)) (node (lf 7986798679) (lf 828747003226963980) (lf 7986798679) (lf 7986798679))) (node (node (lf 828750302433935496) (lf 963886874261880843) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 434221) (lf 131948912001076) (lf 434221) (lf 434221)) (node (lf 999920078253867210) (lf 1103490770289606676) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3244303) (lf 7305658335394219212826) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597573) (lf 3359067) (lf 7969903275824812474438) (lf 1597573)) (node (lf 106113677893777) (lf 1144000075715264540) (lf 106113677893777) (lf 106113677893777)) (node (lf 98531217785703672605851654) (lf 8855419040162426601526) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449927719) (lf 7231754255613330292744) (lf 7449927719) (lf 7449927719))) (node (node (lf 81000834017446539126980612) (lf 9060122664) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 10994466657705893576714) (lf 125351036928040) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 13893198023) (lf 8265096213702441074752) (lf 13893198023) (lf 13893198023)) (node (lf 13503584177088541343790) (lf 7453250292487068925960) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 7748434236364146507923) (lf 1116992772206690358) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1080961229026328720) (lf 94562832302124) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 135804653068487) (lf 9150612004428334268512) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905708437720) (lf 7305793435686459179020) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 8043492070650799079562) (lf 1144031962157006934) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 140200686117039) (lf 119852807815220) (lf 140200686117039) (lf 140200686117039)) (node (lf 1826911) (lf 1103503964563554326) (lf 1826911) (lf 1826911)) (node (lf 3195163) (lf 891813892027105312) (lf 3195163) (lf 3195163)))) (node (node (node (lf 4630585349) (lf 3162479) (lf 4630585349) (lf 4630585349)) (node (lf 12013854883) (lf 8265105201110486532124) (lf 12013854883) (lf 12013854883)) (node (lf 4899528713) (lf 1144019866924613690) (lf 4899528713) (lf 4899528713)) (node (lf 9076870067985174806694) (lf 5682272789415183171592) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 647199) (lf 125353654517800) (lf 647199) (lf 647199)) (node (lf 97318390243469) (lf 123151745351720) (lf 97318390243469) (lf 97318390243469)) (node (lf 1080987069697327248) (lf 1008922871206674504) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 9372026984762097385646) (lf 7969849198544423469064) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10256777044239291965446) (lf 126453166161978) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 105015777091751) (lf 981879282807144492) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426882121) (lf 1103475376321282056) (lf 66526426882121) (lf 66526426882121)) (node (lf 140204310257855) (lf 999900282278887444) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 88521223348365) (lf 1117019160754192486) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691323553) (lf 1080980466318344244) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025162911) (lf 1103489671583268896) (lf 123710025162911) (lf 123710025162911)) (node (lf 3326247) (lf 855785095410728998) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221798021) (lf 3449251) (lf 13221798021) (lf 13221798021)) (node (lf 1026915284114751620) (lf 864785690750451752) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1679437) (lf 1144030862041055290) (lf 1679437) (lf 1679437)) (node (lf 6778593321) (lf 7010456377123196321800) (lf 6778593321) (lf 6778593321))) (node (node (lf 1695919) (lf 3892740107) (lf 1695919) (lf 1695919)) (node (lf 7449468971) (lf 1117010363385823272) (lf 7449468971) (lf 7449468971)) (node (lf 1744981) (lf 1035951066443415624) (lf 1744981) (lf 1744981)) (node (lf 2023603) (lf 6051198665889813790732) (lf 2023603) (lf 2023603))) (node (node (lf 10805764233) (lf 116553870278663) (lf 10805764233) (lf 10805764233)) (node (lf 9076653869361651826838) (lf 864791188308672564) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101272277) (lf 134702523580428) (lf 15101272277) (lf 15101272277)) (node (lf 3482023) (lf 999900282413105174) (lf 3482023) (lf 3482023))) (node (node (lf 4228112407) (lf 774704901707366428) (lf 4228112407) (lf 4228112407)) (node (lf 14161600707) (lf 1035953265466703924) (lf 14161600707) (lf 14161600707)) (node (lf 1585320401457315872) (lf 1103490771497566246) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3309887) (lf 828759099868315690) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 155655) (lf 3457357) (lf 999906881764573252) (lf 155655)) (node (lf 10625756967207516225564) (lf 8412535038512355262492) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 125908377182341) (lf 954863182198407222) (lf 125908377182341) (lf 125908377182341)) (node (lf 1859747) (lf 1103503967650562116) (lf 1859747) (lf 1859747))) (node (node (lf 352267) (lf 864776899690758172) (lf 352267) (lf 352267)) (node (lf 2751782949) (lf 139646432870440) (lf 2751782949) (lf 2751782949)) (node (lf 8707854107422429315212) (lf 1117024657037197370) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941709) (lf 7453223270889304653832) (lf 1941709) (lf 1941709))) (node (node (lf 1543675923) (lf 136347495333899) (lf 1543675923) (lf 1543675923)) (node (lf 91880723694654925561987088) (lf 864785690750517292) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 47834326425623) (lf 8486484175180238897236) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130791) (lf 828750301761896460) (lf 16712130791) (lf 16712130791))) (node (node (lf 972878685320429704) (lf 1026937272333533268) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 35738356244535) (lf 954868679756480564) (lf 35738356244535) (lf 35738356244535)) (node (lf 999919527894007962) (lf 1103512760522489876) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3178773) (lf 882806692369694746) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597575) (lf 3211615) (lf 1597575) (lf 1597575)) (node (lf 15100813457) (lf 9150449837458353291292) (lf 15100813457) (lf 15100813457)) (node (lf 127008023044291) (lf 9371972910223507357750) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407143526599) (lf 8190984947447971807240) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 112711552966797) (lf 100059182333963) (lf 112711552966797) (lf 112711552966797)) (node (lf 11611234467) (lf 139646432919592) (lf 11611234467) (lf 11611234467)) (node (lf 16040714439) (lf 8265105220901695832128) (lf 16040714439) (lf 16040714439)) (node (lf 17114734831) (lf 7231916385199915925512) (lf 17114734831) (lf 17114734831))) (node (node (lf 10182836931262867980292) (lf 9060286522) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3691421747) (lf 1008900880973905964) (lf 3691421747) (lf 3691421747)) (node (lf 9076798002144061571270) (lf 9371981942711529554020) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905573990584) (lf 6272586620770541846548) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 1286173) (lf 1026943869403299936) (lf 1286173) (lf 1286173)) (node (lf 864796144030826654) (lf 131948912115764) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 69825498701855) (lf 1103473178505953306) (lf 69825498701855) (lf 69825498701855)) (node (lf 3326235) (lf 6494001601647080685604) (lf 3326235) (lf 3326235)))) (node (node (node (lf 2483200005) (lf 3285391) (lf 2483200005) (lf 2483200005)) (node (lf 1351717) (lf 8265123215508996046876) (lf 1351717) (lf 1351717)) (node (lf 5973286921) (lf 119852807815226) (lf 5973286921) (lf 5973286921)) (node (lf 6913040425) (lf 7010438362724686807048) (lf 6913040425) (lf 6913040425))) (node (node (lf 1187975) (lf 131950724382760) (lf 1187975) (lf 1187975)) (node (lf 792728653582860428) (lf 136347495497768) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107603027) (lf 1117009263874179144) (lf 6107603027) (lf 6107603027)) (node (lf 16175194349) (lf 7969876220142187741192) (lf 16175194349) (lf 16175194349))) (node (node (lf 14429642899) (lf 105562176553024) (lf 14429642899) (lf 14429642899)) (node (lf 135802102669463) (lf 1080958476085690412) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526963769417) (lf 1103489669972656136) (lf 66526963769417) (lf 66526963769417)) (node (lf 140204243140798) (lf 8191246162823429537812) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 990879889489084564) (lf 1117024658312331376) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 106115624272032) (lf 1026938369496236084) (lf 106115624272032) (lf 106115624272032)) (node (lf 140202699612367) (lf 1103512761327796256) (lf 140202699612367) (lf 140202699612367)) (node (lf 3260715) (lf 972878685722574886) (lf 3260715) (lf 3260715)))) (node (node (node (lf 319495) (lf 3416479) (lf 319495) (lf 319495)) (node (lf 56628540153895) (lf 1026915279751708712) (lf 56628540153895) (lf 56628540153895)) (node (lf 13758980293) (lf 1026940568519524410) (lf 13758980293) (lf 13758980293)) (node (lf 8120770601) (lf 8191047997842755108872) (lf 8120770601) (lf 8120770601))) (node (node (lf 2214731789) (lf 9060286516) (lf 2214731789) (lf 2214731789)) (node (lf 11879702699) (lf 1080983764853276712) (lf 11879702699) (lf 11879702699)) (node (lf 1531270608053633044) (lf 1080989262411497544) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1108019663920054450) (lf 828743704692031500) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14563860617) (lf 123154362794056) (lf 14563860617) (lf 14563860617)) (node (lf 16711622839) (lf 1035927976698888244) (lf 16711622839) (lf 16711622839)) (node (lf 1794139) (lf 1103500665357533196) (lf 1794139) (lf 1794139)) (node (lf 3227913) (lf 7305793441184017317910) (lf 3227913) (lf 3227913))) (node (node (lf 10805829783) (lf 819740897712701468) (lf 10805829783) (lf 10805829783)) (node (lf 8338874188302428700867) (lf 1080990361923141684) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101321433) (lf 1103489672254357546) (lf 15101321433) (lf 15101321433)) (node (lf 3227973) (lf 855785096081817648) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 286739) (lf 3473749) (lf 1071965575314260038) (lf 286739)) (node (lf 106113677910173) (lf 954848888547131420) (lf 106113677910173) (lf 106113677910173)) (node (lf 1026937276495052932) (lf 1144014369366540342) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 130307497435301) (lf 1103512765085892696) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1400971) (lf 981870489734168604) (lf 1400971) (lf 1400971)) (node (lf 26940786647049) (lf 1026920777309929512) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449731147) (lf 1026926274868215872) (lf 7449731147) (lf 7449731147)) (node (lf 16175177901) (lf 7010510420318724866056) (lf 16175177901) (lf 16175177901))) (node (node (lf 10403094675) (lf 100064618414134) (lf 10403094675) (lf 10403094675)) (node (lf 132503030849709) (lf 981879282806980652) (lf 132503030849709) (lf 132503030849709)) (node (lf 122610110881991) (lf 8486529211176512684116) (lf 122610110881991) (lf 122610110881991)) (node (lf 17114783959) (lf 6272640659568023879692) (lf 17114783959) (lf 17114783959))) (node (node (lf 50031738740763) (lf 981902375839809622) (lf 50031738740763) (lf 50031738740763)) (node (lf 69823350956063) (lf 1026926274868150324) (lf 69823350956063) (lf 69823350956063)) (node (lf 14832853149) (lf 1103473178237517846) (lf 14832853149) (lf 14832853149)) (node (lf 3326229) (lf 7305793443383040573466) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1335443) (lf 3342687) (lf 1335443) (lf 1335443)) (node (lf 2617548835) (lf 1035913683047874588) (lf 2617548835) (lf 2617548835)) (node (lf 1035945575395639430) (lf 954868679756480570) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 135805726941351) (lf 6493920521460625080328) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 7527046286980976582794) (lf 105562444922920) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 26941055131661) (lf 1026926274868150312) (lf 26941055131661) (lf 26941055131661)) (node (lf 16175079631) (lf 9150593972437638709312) (lf 16175079631) (lf 16175079631)) (node (lf 132507192058031) (lf 855785093397463048) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10537312389) (lf 116557561364538) (lf 10537312389) (lf 10537312389)) (node (lf 100067571941522) (lf 1144008871808286764) (lf 100067571941522) (lf 100067571941522)) (node (lf 9076798002144061472918) (lf 9372063008604333998182) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16376496348) (lf 6272613642368306118676) (lf 16376496348) (lf 16376496348))) (node (node (lf 18143888187405) (lf 1117015862219309152) (lf 18143888187405) (lf 18143888187405)) (node (lf 9371810785588483047582) (lf 981896874993221684) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 105785658228184424395685918) (lf 1103489671180615706) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3277089) (lf 882806693040783396) (lf 3277089) (lf 3277089)))) (node (node (node (lf 10000343173) (lf 3482023) (lf 10000343173) (lf 10000343173)) (node (lf 55528894308389) (lf 9371954881531346681884) (lf 55528894308389) (lf 55528894308389)) (node (lf 12175256455500821782538) (lf 131948912115770) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 8121016393) (lf 7969669054559328321544) (lf 8121016393) (lf 8121016393))) (node (node (lf 1302667) (lf 139647305891880) (lf 1302667) (lf 1302667)) (node (lf 1062946280693858444) (lf 963886874261880872) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14295916739) (lf 1035945568885194824) (lf 14295916739) (lf 14295916739)) (node (lf 132507124990128) (lf 7969885227341442498568) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 100615985488019) (lf 1008911878707740736) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015642742935) (lf 9150539918246993887276) (lf 105015642742935) (lf 105015642742935)) (node (lf 12691900407449987481672) (lf 1103503963624030216) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3187075) (lf 8191048005539336503318) (lf 3187075) (lf 3187075))) (node (node (lf 1302559) (lf 864776894657396764) (lf 1302559) (lf 1302559)) (node (lf 4765294659) (lf 1026940568519524404) (lf 4765294659) (lf 4765294659)) (node (lf 8265145767599913156766) (lf 1103489671851704356) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3244337) (lf 7453340380972290916390) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1368199) (lf 3441023) (lf 1368199) (lf 1368199)) (node (lf 88859811120682653817520134) (lf 100059182432296) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 121509793849541) (lf 1144034160575987770) (lf 121509793849541) (lf 121509793849541)) (node (lf 15906463915) (lf 7010483398720960593928) (lf 15906463915) (lf 15906463915))) (node (node (lf 3288604689) (lf 117656804573236) (lf 3288604689) (lf 3288604689)) (node (lf 11745452199) (lf 1035953265466703912) (lf 11745452199) (lf 11745452199)) (node (lf 121510599237829) (lf 1117019159478976584) (lf 121510599237829) (lf 121510599237829)) (node (lf 2023543) (lf 7453151215494289850380) (lf 2023543) (lf 2023543))) (node (node (lf 14563942549) (lf 136348502523976) (lf 14563942549) (lf 14563942549)) (node (lf 34638576050203) (lf 4832313396) (lf 34638576050203) (lf 34638576050203)) (node (lf 1558295504352788506) (lf 1103466581033435156) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178765) (lf 6125039693076896153626) (lf 3178765) (lf 3178765))) (node (node (lf 12819095707) (lf 954848888547082268) (lf 12819095707) (lf 12819095707)) (node (lf 46734412161093) (lf 1144046255204073524) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101304993) (lf 1103490772168654896) (lf 15101304993) (lf 15101304993)) (node (lf 3211591) (lf 7305793455477668479024) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1106053) (lf 3178841) (lf 7969885257028256448574) (lf 1106053)) (node (lf 123708011454623) (lf 1026906483658801180) (lf 123708011454623) (lf 123708011454623)) (node (lf 47833655337027) (lf 8043744286519220420662) (lf 47833655337027) (lf 47833655337027)) (node (lf 9003074083391570215076) (lf 5903588682303826657288) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 42334217707533) (lf 1035913685262712860) (lf 42334217707533) (lf 42334217707533)) (node (lf 1400875) (lf 4832313384) (lf 1400875) (lf 1400875)) (node (lf 1695947) (lf 1144019866924679232) (lf 1695947) (lf 1695947)) (node (lf 1957999) (lf 7969741112153366380552) (lf 1957999) (lf 1957999))) (node (node (lf 12013723795) (lf 981884783653765174) (lf 12013723795) (lf 12013723795)) (node (lf 132503030833297) (lf 1116987273641361452) (lf 132503030833297) (lf 132503030833297)) (node (lf 119311441649815) (lf 9371981935014948159574) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577650871) (lf 828755799320117260) (lf 16577650871) (lf 16577650871))) (node (node (lf 85232590957989897410068490) (lf 1026938372113596502) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 96114251522628260181950494) (lf 1144019866924613684) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 14832804045) (lf 1103489670912180246) (lf 14832804045) (lf 14832804045)) (node (lf 3277079) (lf 828753601639006240) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1089541) (lf 3490145) (lf 1089541) (lf 1089541)) (node (lf 11476967587) (lf 8265096193911231774748) (lf 11476967587) (lf 11476967587)) (node (lf 4899528773) (lf 1026926274868150330) (lf 4899528773) (lf 4899528773)) (node (lf 1108016365720846502) (lf 7453151213295266594824) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 647185) (lf 117656804573224) (lf 647185) (lf 647185)) (node (lf 97318390292645) (lf 1144019866924613672) (lf 97318390292645) (lf 97318390292645)) (node (lf 16175079569) (lf 9371981922920320254016) (lf 16175079569) (lf 16175079569)) (node (lf 16040911055) (lf 972878683709308936) (lf 16040911055) (lf 16040911055))) (node (node (lf 1237015) (lf 123154631229498) (lf 1237015) (lf 1237015)) (node (lf 34638307581975) (lf 8486367059599694495788) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106603593) (lf 1103466580228128776) (lf 48934106603593) (lf 48934106603593)) (node (lf 1720444884563640382) (lf 6494001592850987663380) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 121506840682651) (lf 1117018061242564708) (lf 121506840682651) (lf 121506840682651)) (node (lf 35738356162593) (lf 963886874261880884) (lf 35738356162593) (lf 35738356162593)) (node (lf 140202833862875) (lf 1103473178908606496) (lf 140202833862875) (lf 140202833862875)) (node (lf 3211559) (lf 7453250308979743342630) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074117765) (lf 3252619) (lf 11074117765) (lf 11074117765)) (node (lf 125905692565667) (lf 9150666010240467468316) (lf 125905692565667) (lf 125905692565667)) (node (lf 13893198019) (lf 1035940071326974010) (lf 13893198019) (lf 13893198019)) (node (lf 7584129097) (lf 6125012661583527231496) (lf 7584129097) (lf 7584129097))) (node (node (lf 1433735) (lf 94567328596012) (lf 1433735) (lf 1433735)) (node (lf 4228259887) (lf 1117009263874179112) (lf 4228259887) (lf 4228259887)) (node (lf 14430134419) (lf 1008926169741606984) (lf 14430134419) (lf 14430134419)) (node (lf 2007251) (lf 8191327221019652587528) (lf 2007251) (lf 2007251))) (node (node (lf 10805764245) (lf 1035933476740448320) (lf 10805764245) (lf 10805764245)) (node (lf 7010591510958326464662) (lf 9371972904725949218860) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136904298930391) (lf 1103466580496564236) (lf 136904298930391) (lf 136904298930391)) (node (lf 3260675) (lf 7969741119849947774998) (lf 3260675) (lf 3260675))) (node (node (lf 6375612447) (lf 1080949679992406044) (lf 6375612447) (lf 6375612447)) (node (lf 13624713411) (lf 1026943867054456884) (lf 13624713411) (lf 13624713411)) (node (lf 9371950412022486253726) (lf 1103503965503078436) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3162431) (lf 7969885243834116915238) (lf 3162431) (lf 3162431)))) (node (node (node (lf 9740205138888510980100) (lf 116557292929035) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 127005875364007) (lf 116553870114856) (lf 127005875364007) (lf 127005875364007)) (node (lf 130305886871693) (lf 1117015860944044090) (lf 130305886871693) (lf 130305886871693)) (node (lf 15235375275) (lf 8191075019440519381000) (lf 15235375275) (lf 15235375275))) (node (node (lf 1187981) (lf 123154362794036) (lf 1187981) (lf 1187981)) (node (lf 16040452263) (lf 1080990361923141672) (lf 16040452263) (lf 16040452263)) (node (lf 9003002018649834406036) (lf 1144050653250650184) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8121147447) (lf 5682272791614206427148) (lf 8121147447) (lf 8121147447))) (node (node (lf 12416458889) (lf 1026932874287022156) (lf 12416458889) (lf 12416458889)) (node (lf 483357) (lf 119852807700532) (lf 483357) (lf 483357)) (node (lf 122610245066955) (lf 1103475377126588436) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293453) (lf 7305631313796454940698) (lf 3293453) (lf 3293453))) (node (node (lf 14966841503) (lf 1026906483658752028) (lf 14966841503) (lf 14966841503)) (node (lf 97926090784102505085681668) (lf 963870381587251254) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504023779) (lf 134704671424600) (lf 15504023779) (lf 15504023779)) (node (lf 3342663) (lf 882809992917844030) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 155653) (lf 3293515) (lf 891820490707484740) (lf 155653)) (node (lf 53330676293661) (lf 819740897981153308) (lf 53330676293661) (lf 53330676293661)) (node (lf 125908377182403) (lf 7896071254737473241142) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007363) (lf 1103490773510832196) (lf 15504007363) (lf 15504007363))) (node (node (lf 1138699) (lf 819740903148535836) (lf 1138699) (lf 1138699)) (node (lf 8486322024707295297670) (lf 126450682724392) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15906480269) (lf 1080990361923141690) (lf 15906480269) (lf 15906480269)) (node (lf 130857051963562) (lf 828752500516749320) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1319057) (lf 131948911951883) (lf 1319057) (lf 1319057)) (node (lf 62125695672361) (lf 1144050653250650152) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232775721031) (lf 9150548947436481200212) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986798647) (lf 7010456379322219577356) (lf 7986798647) (lf 7986798647))) (node (node (lf 972865490509791368) (lf 963886877818667092) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 434205) (lf 136347495383092) (lf 434205) (lf 434205)) (node (lf 999920078253867162) (lf 1103492969312894996) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3260687) (lf 7453232287984164061210) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1138823) (lf 3391835) (lf 8191327255104513048646) (lf 1138823)) (node (lf 123705863938193) (lf 864776895194464284) (lf 123705863938193) (lf 123705863938193)) (node (lf 98531217821732469624815622) (lf 9150593966940080570422) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6912794663) (lf 7305541231908302716936) (lf 6912794663) (lf 6912794663))) (node (node (lf 81000834017453136196747268) (lf 3489988619) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 10994520702001000833034) (lf 126450682773544) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 14966972619) (lf 8412670166292385923136) (lf 14966972619) (lf 14966972619)) (node (lf 110621361578709332299202606) (lf 8191120055436793167880) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1220629) (lf 1144014369970962486) (lf 1220629) (lf 1220629)) (node (lf 8855301943827497320592) (lf 954857684640153644) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 122609976533143) (lf 9371981940512506298464) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905708437688) (lf 7969885229540465754124) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 981871590655615114) (lf 1144031961552699403) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 140200686117023) (lf 123151745351732) (lf 140200686117023) (lf 140200686117023)) (node (lf 53332690034775) (lf 1103512760656707606) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244315) (lf 972878685319921696) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1409392645) (lf 3211631) (lf 1409392645) (lf 1409392645)) (node (lf 15235080355) (lf 8412679153700431380508) (lf 15235080355) (lf 15235080355)) (node (lf 5973286981) (lf 112155286896698) (lf 5973286981) (lf 5973286981)) (node (lf 7584145509) (lf 6124994647185017716744) (lf 7584145509) (lf 7584145509))) (node (node (lf 647215) (lf 126452897726504) (lf 647215) (lf 647215)) (node (lf 130304007577765) (lf 125351037042728) (lf 130304007577765) (lf 130304007577765)) (node (lf 131956429406352) (lf 1026937269984591944) (lf 131956429406352) (lf 131956429406352)) (node (lf 1974385) (lf 8191210127429340741640) (lf 1974385) (lf 1974385))) (node (node (lf 84023517546408279781031942) (lf 136347495383051) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015777091735) (lf 1008900880974020652) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287332425) (lf 1103478674856214536) (lf 53332287332425) (lf 53332287332425)) (node (lf 140203773386943) (lf 7305793440084505690132) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 121506840682637) (lf 1144040758250029158) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115288670369) (lf 1117009263874179124) (lf 106115288670369) (lf 106115288670369)) (node (lf 140202833862863) (lf 1103490771094913056) (lf 140202833862863) (lf 140202833862863)) (node (lf 3162411) (lf 882806693175001126) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1105927) (lf 3506553) (lf 1105927) (lf 1105927)) (node (lf 125355399856260) (lf 94562832187432) (lf 125355399856260) (lf 125355399856260)) (node (lf 42336231399437) (lf 1035945568885194810) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121098313) (lf 7305604282303086018568) (lf 8121098313) (lf 8121098313))) (node (node (lf 7600842271574581133446) (lf 9328607284) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4228243495) (lf 1008926169741606952) (lf 4228243495) (lf 4228243495)) (node (lf 48933972254741) (lf 1117015860944044104) (lf 48933972254741) (lf 48933972254741)) (node (lf 1859795) (lf 6124985642184786214924) (lf 1859795) (lf 1859795))) (node (node (lf 12416458903) (lf 116557292929096) (lf 12416458903) (lf 12416458903)) (node (lf 9076653868811560468630) (lf 954863182198259764) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711885013) (lf 1103486371706159116) (lf 16711885013) (lf 16711885013)) (node (lf 3514795) (lf 7305766419586253045782) (lf 3514795) (lf 3514795))) (node (node (lf 6375596055) (lf 7084324429206577840156) (lf 6375596055) (lf 6375596055)) (node (lf 15235342531) (lf 1080989262411497524) (lf 15235342531) (lf 15235342531)) (node (lf 193520556769312) (lf 1103500667102363686) (lf 193520556769312) (lf 193520556769312)) (node (lf 3350935) (lf 855785095679164458) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155659) (lf 3375445) (lf 909835988728627270) (lf 155659)) (node (lf 10625756967207516225552) (lf 9371765730346996776988) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1026937276964839618) (lf 1008906378532159542) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1876069) (lf 1103512763743715396) (lf 1876069) (lf 1876069))) (node (node (lf 614411) (lf 85770967253020) (lf 614411) (lf 614411)) (node (lf 26940786663433) (lf 100059450884136) (lf 26940786663433) (lf 26940786663433)) (node (lf 1695823) (lf 954868679756546112) (lf 1695823) (lf 1695823)) (node (lf 1941677) (lf 6272640657369000624136) (lf 1941677) (lf 1941677))) (node (node (lf 1812111379) (lf 136348770959412) (lf 1812111379) (lf 1812111379)) (node (lf 91882494582086001678942224) (lf 94562832252972) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 52232641372183) (lf 8855419056655101018196) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712130775) (lf 7010483400919983849484) (lf 16712130775) (lf 16712130775))) (node (node (lf 972878685320413320) (lf 1035944471588290644) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 69823350956091) (lf 963875879145439284) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101305051) (lf 1103466581167652886) (lf 15101305051) (lf 15101305051)) (node (lf 3195157) (lf 891813891624452122) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1204363) (lf 3244383) (lf 1204363) (lf 1204363)) (node (lf 15101075617) (lf 9371810766343270563868) (lf 15101075617) (lf 15101075617)) (node (lf 127008023109831) (lf 8855473083357955145782) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407143526567) (lf 5534689829625983565832) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 6346382602072256233604) (lf 3892641803) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 783720904639398026) (lf 105557948629032) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040845519) (lf 9371909865326282195008) (lf 16040845519) (lf 16040845519)) (node (lf 16175194319) (lf 7305703361494888349704) (lf 16175194319) (lf 16175194319))) (node (node (lf 10182981046450943836164) (lf 4832313355) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3959873587) (lf 1026915279751823404) (lf 3959873587) (lf 3959873587)) (node (lf 8191327264458147414166) (lf 9150666049822886068324) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2007277) (lf 828747003763834900) (lf 2007277) (lf 2007277))) (node (node (lf 18143888236565) (lf 1035951068658057312) (lf 18143888236565) (lf 18143888236565)) (node (lf 1144019871287656622) (lf 136347495497780) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 69825364451415) (lf 1103475377529241626) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178785) (lf 828753601907441700) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4630683653) (lf 3309935) (lf 4630683653) (lf 4630683653)) (node (lf 29139809902627) (lf 9371927859933582409756) (lf 29139809902627) (lf 29139809902627)) (node (lf 1663051) (lf 123151745351738) (lf 1663051) (lf 1663051)) (node (lf 8121098343) (lf 7231799291609604079624) (lf 8121098343) (lf 8121098343))) (node (node (lf 1302673) (lf 136348502523944) (lf 1302673) (lf 1302673)) (node (lf 1062946280693907620) (lf 139646433034280) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6107619411) (lf 981902372551442504) (lf 6107619411) (lf 6107619411)) (node (lf 132507192107185) (lf 8191237149027105013768) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12282224791) (lf 954868683447631936) (lf 12282224791) (lf 12282224791)) (node (lf 105015642841255) (lf 1116987273641525292) (lf 105015642841255) (lf 105015642841255)) (node (lf 12691792317210438565960) (lf 1103490769484300296) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 140203706269886) (lf 5903651740395191353366) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 990879889489084556) (lf 1144050654123114616) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 106115624206496) (lf 1035945568885194804) (lf 106115624206496) (lf 106115624206496)) (node (lf 140202699612319) (lf 1103473179177041956) (lf 140202699612319) (lf 140202699612319)) (node (lf 3309867) (lf 999900283486847014) (lf 3309867) (lf 3309867)))) (node (node (node (lf 581639) (lf 3359103) (lf 581639) (lf 581639)) (node (lf 30239724199971) (lf 1035922479140667432) (lf 30239724199971) (lf 30239724199971)) (node (lf 14832738507) (lf 1035947767908483130) (lf 14832738507) (lf 14832738507)) (node (lf 13282160192310947151912) (lf 6125039683181291503624) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 3288473613) (lf 4832264203) (lf 3288473613) (lf 3288473613)) (node (lf 11879702695) (lf 1026943867054456872) (lf 11879702695) (lf 11879702695)) (node (lf 1531272257522401300) (lf 1117018059967332424) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2040053) (lf 7010429357724455305228) (lf 2040053) (lf 2040053))) (node (node (lf 14564139159) (lf 125353386082376) (lf 14564139159) (lf 14564139159)) (node (lf 16711688377) (lf 1080963973643681844) (lf 16711688377) (lf 16711688377)) (node (lf 52232909840411) (lf 1103503963892465676) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260681) (lf 7969885235038023893014) (lf 3260681) (lf 3260681))) (node (node (lf 12819112095) (lf 85765799706652) (lf 12819112095) (lf 12819112095)) (node (lf 1613893) (lf 1117019159478976564) (lf 1613893) (lf 1613893)) (node (lf 123710025179297) (lf 1103490771766001706) (lf 123710025179297) (lf 123710025179297)) (node (lf 3260741) (lf 891813893100847152) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 548883) (lf 3490133) (lf 999917876880851032) (lf 548883)) (node (lf 123705863954589) (lf 963856087936090140) (lf 123705863954589) (lf 123705863954589)) (node (lf 8412670172895966150788) (lf 8265096208204882935862) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1099008066820260036) (lf 5460866824533992112136) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 1663115) (lf 1008892087498440732) (lf 1663115) (lf 1663115)) (node (lf 3288670245) (lf 1035927976698888232) (lf 3288670245) (lf 3288670245)) (node (lf 6375989319) (lf 1035933474257174592) (lf 6375989319) (lf 6375989319)) (node (lf 15906676941) (lf 7231871349203642138632) (lf 15906676941) (lf 15906676941))) (node (node (lf 12013707411) (lf 954863185621057590) (lf 12013707411) (lf 12013707411)) (node (lf 132504104607919) (lf 1008900880973856812) (lf 132504104607919) (lf 132504104607919)) (node (lf 135804653084887) (lf 9150611997831264501844) (lf 135804653084887) (lf 135804653084887)) (node (lf 17114783927) (lf 6494001588452941152268) (lf 17114783927) (lf 17114783927))) (node (node (lf 85231410240267290920763402) (lf 1008923973335646294) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823216705591) (lf 1035933474257109044) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101305045) (lf 1103475377260806166) (lf 15101305045) (lf 15101305045)) (node (lf 3162391) (lf 7305649331493499338784) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597587) (lf 3375457) (lf 1597587) (lf 1597587)) (node (lf 2885984291) (lf 1116978477548503068) (lf 2885984291) (lf 2885984291)) (node (lf 1035945575865442438) (lf 963875879145439290) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 131407143297191) (lf 828743704423596040) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 139275) (lf 9060286504) (lf 139275) (lf 139275)) (node (lf 24741897609229) (lf 1035933474257109032) (lf 24741897609229) (lf 24741897609229)) (node (lf 16175079629) (lf 8486529200181396406336) (lf 16175079629) (lf 16175079629)) (node (lf 140203907735759) (lf 882806691161735176) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14295474325) (lf 117653516009483) (lf 14295474325) (lf 14295474325)) (node (lf 3557072917) (lf 864785691287486508) (lf 3557072917) (lf 3557072917)) (node (lf 9076798001593970114710) (lf 1103458883646619656) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2089087) (lf 828750302298767380) (lf 2089087) (lf 2089087))) (node (node (lf 1946329101) (lf 1035953267681312868) (lf 1946329101) (lf 1946329101)) (node (lf 1144019320927797406) (lf 1026932871938015284) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 105785658223678075989245982) (lf 1103490770692259866) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3195173) (lf 891813892295540772) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074084997) (lf 3359091) (lf 11074084997) (lf 11074084997)) (node (lf 55528894341157) (lf 8486529180390187106332) (lf 55528894341157) (lf 55528894341157)) (node (lf 12175256455500754599946) (lf 136347495497786) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8121016361) (lf 8191029983444245594120) (lf 8121016361) (lf 8121016361))) (node (node (lf 1433739) (lf 94567328546860) (lf 1433739) (lf 1433739)) (node (lf 1433647) (lf 1008922871206674472) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 1080981565829988424) (lf 14295916691) (lf 14295916691)) (node (lf 1666396739890462770) (lf 8191246156226359771144) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 118209782145171) (lf 1008911878976176192) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802505322663) (lf 9150593961442522431532) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709622509781) (lf 1103512759717183496) (lf 123709622509781) (lf 123709622509781)) (node (lf 3195139) (lf 7305631311597431685142) (lf 3195139) (lf 3195139))) (node (node (lf 2214846491) (lf 85766739132444) (lf 2214846491) (lf 2214846491)) (node (lf 5033730115) (lf 1080983764853276724) (lf 5033730115) (lf 5033730115)) (node (lf 9371954918371161194654) (lf 1103490771363348516) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3260721) (lf 7969849215037097885734) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1630343) (lf 3506559) (lf 1630343) (lf 1630343)) (node (lf 88859811120685952419553286) (lf 3892740136) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 130305886871749) (lf 1026943867054456890) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040878283) (lf 7231844327605877866504) (lf 16040878283) (lf 16040878283))) (node (node (lf 9731940489) (lf 117653515960331) (lf 9731940489) (lf 9731940489)) (node (lf 12819226795) (lf 1080989262411497512) (lf 12819226795) (lf 12819226795)) (node (lf 119311307415701) (lf 1144040757645852744) (lf 119311307415701) (lf 119311307415701)) (node (lf 8523817079) (lf 7969660049559096819724) (lf 8523817079) (lf 8523817079))) (node (node (lf 12416360585) (lf 136348770959432) (lf 12416360585) (lf 12416360585)) (node (lf 532539) (lf 112155286782004) (lf 532539) (lf 532539)) (node (lf 122610379350219) (lf 1103469879568367636) (lf 122610379350219) (lf 122610379350219)) (node (lf 3195149) (lf 6272613645666841002010) (lf 3195149) (lf 3195149))) (node (node (lf 14966579355) (lf 963856087936040988) (lf 14966579355) (lf 14966579355)) (node (lf 55530505183301) (lf 864791188308705334) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101272225) (lf 134702926594110) (lf 15101272225) (lf 15101272225)) (node (lf 3227975) (lf 7969876242132420296752) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1138821) (lf 3227993) (lf 8191246185913173721150) (lf 1138821)) (node (lf 10805813393) (lf 1035913683047759900) (lf 10805813393) (lf 10805813393)) (node (lf 47834058006599) (lf 9371909859828724056118) (lf 47834058006599) (lf 47834058006599)) (node (lf 1099008066820014244) (lf 6124949611188743929864) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 42334217805837) (lf 1116978478555529244) (lf 42334217805837) (lf 42334217805837)) (node (lf 32438747504683) (lf 117653516009512) (lf 32438747504683) (lf 32438747504683)) (node (lf 1695943) (lf 8412634137495366893632) (lf 1695943) (lf 1695943)) (node (lf 69826572574823) (lf 8191102041038283653128) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14161207443) (lf 1008906381149601846) (lf 14161207443) (lf 14161207443)) (node (lf 132504104607889) (lf 1144008871808237612) (lf 132504104607889) (lf 132504104607889)) (node (lf 122609976631495) (lf 8486529214475047567450) (lf 122609976631495) (lf 122609976631495)) (node (lf 2039929) (lf 828759097855049740) (lf 2039929) (lf 2039929))) (node (node (lf 120407194837147) (lf 1035945571099918422) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115691372719) (lf 112155286896692) (lf 106115691372719) (lf 106115691372719)) (node (lf 14832803997) (lf 1103490770423824406) (lf 14832803997) (lf 14832803997)) (node (lf 3293463) (lf 7305658338692754096160) (lf 3293463) (lf 3293463)))) (node (node (node (lf 872488965) (lf 3514795) (lf 872488965) (lf 872488965)) (node (lf 12013838499) (lf 8412670146501176623132) (lf 12013838499) (lf 12013838499)) (node (lf 40136939708425) (lf 1035933474257109050) (lf 40136939708425) (lf 40136939708425)) (node (lf 1071983720075411622) (lf 7969660047360073564168) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 253963) (lf 119855827861544) (lf 253963) (lf 253963)) (node (lf 97318390292621) (lf 112155286896680) (lf 97318390292621) (lf 97318390292621)) (node (lf 131956429406412) (lf 9150666030031676768320) (lf 131956429406412) (lf 131956429406412)) (node (lf 16040911023) (lf 999900281473581064) (lf 16040911023) (lf 16040911023))) (node (node (lf 10256632915856606773254) (lf 125353654517818) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015777091763) (lf 9150449846254446313516) (lf 105015777091763) (lf 105015777091763)) (node (lf 66526426882133) (lf 1103469878763061256) (lf 66526426882133) (lf 66526426882133)) (node (lf 1720444884563509310) (lf 828753600833699860) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 86322065875085) (lf 1144039659006836836) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362477601) (lf 1008922871206674484) (lf 4362477601) (lf 4362477601)) (node (lf 123710025195679) (lf 1103475377931894816) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227943) (lf 8191120071929467584550) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221601413) (lf 3375481) (lf 13221601413) (lf 13221601413)) (node (lf 125905692565637) (lf 94561490010152) (lf 125905692565637) (lf 125905692565637)) (node (lf 14698537163) (lf 1008922871206674490) (lf 14698537163) (lf 14698537163)) (node (lf 7584129065) (lf 6272586614173472079880) (lf 7584129065) (lf 7584129065))) (node (node (lf 1695879) (lf 1035922481624170540) (lf 1695879) (lf 1695879)) (node (lf 7449485359) (lf 981902372551442472) (lf 7449485359) (lf 7449485359)) (node (lf 14698569923) (lf 1035947767908483144) (lf 14698569923) (lf 14698569923)) (node (lf 2007219) (lf 5534689831825006821388) (lf 2007219) (lf 2007219))) (node (node (lf 10134659209) (lf 1116998270033264704) (lf 10134659209) (lf 10134659209)) (node (lf 9076653869361651925158) (lf 8855473077860397006892) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272279) (lf 1103469879031496716) (lf 15101272279) (lf 15101272279)) (node (lf 3285391) (lf 8191102048734865047574) (lf 3285391) (lf 3285391))) (node (node (lf 2080595991) (lf 1116978477548240924) (lf 2080595991) (lf 2080595991)) (node (lf 14161584323) (lf 1035951066443415604) (lf 14161584323) (lf 14161584323)) (node (lf 1843297) (lf 1103512761596231716) (lf 1843297) (lf 1843297)) (node (lf 3211583) (lf 8191246172719034187814) (lf 3211583) (lf 3211583)))) (node (node (node (lf 79791760605864921497911300) (lf 123154362793995) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 819750800901554310) (lf 117653515960360) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14832738501) (lf 1035953265466703930) (lf 14832738501) (lf 14832738501)) (node (lf 130857723248842) (lf 8781370829800298774536) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 10805715081) (lf 123154631229492) (lf 10805715081) (lf 10805715081)) (node (lf 16040583343) (lf 1117019159478976552) (lf 16040583343) (lf 16040583343)) (node (lf 9002984002601856041108) (lf 8412724216084984234060) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523800679) (lf 7305586270103599759372) (lf 8523800679) (lf 8523800679))) (node (node (lf 14563942537) (lf 1035940073810214988) (lf 14563942537) (lf 14563942537)) (node (lf 532533) (lf 123151745237044) (lf 532533) (lf 532533)) (node (lf 122610245066907) (lf 134702523645972) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326221) (lf 6272640667264605274138) (lf 3326221) (lf 3326221))) (node (node (lf 8191210140627843104918) (lf 1035913683047710748) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 97926681079912863791333380) (lf 1026920777309962294) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876195) (lf 134705074077790) (lf 1876195) (lf 1876195)) (node (lf 3162443) (lf 891817192172601406) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 286725) (lf 3342667) (lf 909834889216999492) (lf 286725)) (node (lf 10625612834976808796176) (lf 7084369465202851627036) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 125908377247941) (lf 8412580088802280210486) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504007331) (lf 1103492972534120516) (lf 15504007331) (lf 15504007331))) (node (node (lf 106507) (lf 85765799510027) (lf 106507) (lf 106507)) (node (lf 26940786663461) (lf 131948911951912) (lf 26940786663461) (lf 26940786663461)) (node (lf 121509793800333) (lf 1117019159478976570) (lf 121509793800333) (lf 121509793800333)) (node (lf 1974509) (lf 7010501413119470108680) (lf 1974509) (lf 1974509))) (node (node (lf 1450129) (lf 131950724382772) (lf 1450129) (lf 1450129)) (node (lf 62126769446957) (lf 819749693805723692) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232775720983) (lf 8265123246295321624660) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986667575) (lf 7305604284502109274124) (lf 7986667575) (lf 7986667575))) (node (node (lf 972878685320429716) (lf 1008922873824018516) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 368669) (lf 139646432919604) (lf 368669) (lf 368669)) (node (lf 999920078253801626) (lf 1103500665894404116) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3293455) (lf 8191102050933888303130) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1204359) (lf 3440987) (lf 1204359) (lf 1204359)) (node (lf 123708011454621) (lf 8412580074508629049372) (lf 123708011454621) (lf 123708011454621)) (node (lf 98531217821735768226848774) (lf 8486529194683838267446) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61029808365639) (lf 7453115184498247565320) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 95118293082253) (lf 9328558120) (lf 95118293082253) (lf 95118293082253)) (node (lf 10994520702000933650442) (lf 131948912001064) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 16040714443) (lf 9150539929242110165056) (lf 16040714443) (lf 16040714443)) (node (lf 13503584176538181550126) (lf 828759097586614280) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 46732801187861) (lf 105557411708939) (lf 46732801187861) (lf 46732801187861)) (node (lf 1080969475564880016) (lf 963864884029112364) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 135804653068439) (lf 8855473108646722584676) (lf 135804653068439) (lf 135804653068439)) (node (lf 1121531563521802424) (lf 5682272796012252938260) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 981870491076804746) (lf 1144031962425442390) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 140200551833775) (lf 125351037042740) (lf 140200551833775) (lf 140200551833775)) (node (lf 69825498701915) (lf 1103469879971020826) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277083) (lf 7305793446681575456800) (lf 3277083) (lf 3277083)))) (node (node (node (lf 2483134469) (lf 3244399) (lf 2483134469) (lf 2483134469)) (node (lf 12013887651) (lf 9150548916650155622428) (lf 12013887651) (lf 12013887651)) (node (lf 48933166948361) (lf 116553870278714) (lf 48933166948361) (lf 48933166948361)) (node (lf 8121016421) (lf 6272568599774962565128) (lf 8121016421) (lf 8121016421))) (node (node (lf 81605370723245044590002182) (lf 126453166161960) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 130304007577741) (lf 126450682888232) (lf 130304007577741) (lf 130304007577741)) (node (lf 131956429389968) (lf 1035944469373550664) (lf 131956429389968) (lf 131956429389968)) (node (lf 7584210993) (lf 7305793433487435923464) (lf 7584210993) (lf 7584210993))) (node (node (lf 10671546515) (lf 136348770959418) (lf 10671546515) (lf 10671546515)) (node (lf 101717107859607) (lf 1026915279751938092) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526963769429) (lf 134702523547656) (lf 66526963769429) (lf 66526963769429)) (node (lf 140204243271902) (lf 7969876226739257507860) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 121506572181645) (lf 1144040758518464614) (lf 121506572181645) (lf 121506572181645)) (node (lf 869299194036617376) (lf 1144030862041055284) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 140202833862815) (lf 1103500666699710496) (lf 140202833862815) (lf 140202833862815)) (node (lf 3195179) (lf 891813892429758502) (lf 3195179) (lf 3195179)))) (node (node (node (lf 73735) (lf 3187075) (lf 73735) (lf 73735)) (node (lf 1026915284114751620) (lf 954857684640038952) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 182524098199620) (lf 1117010363385823290) (lf 182524098199620) (lf 182524098199620)) (node (lf 8121098281) (lf 7453178234893030866952) (lf 8121098281) (lf 8121098281))) (node (node (lf 1187857) (lf 105557411659787) (lf 1187857) (lf 1187857)) (node (lf 7449468967) (lf 1026940568519524392) (lf 7449468967) (lf 7449468967)) (node (lf 1531272257522516036) (lf 1144037459110920264) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1859763) (lf 6272559594774731063308) (lf 1859763) (lf 1859763))) (node (node (lf 14563942551) (lf 117656804573256) (lf 14563942551) (lf 14563942551)) (node (lf 12953526455) (lf 963870381587218484) (lf 12953526455) (lf 12953526455)) (node (lf 16711950553) (lf 1103489670241091596) (lf 16711950553) (lf 16711950553)) (node (lf 3178761) (lf 7969849206241004863510) (lf 3178761) (lf 3178761))) (node (node (lf 6375858207) (lf 8412490002516081475612) (lf 6375858207) (lf 6375858207)) (node (lf 14161633475) (lf 1117018059967332404) (lf 14161633475) (lf 14161633475)) (node (lf 15101321437) (lf 1103512761730449446) (lf 15101321437) (lf 15101321437)) (node (lf 3178821) (lf 972878685991010346) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 286731) (lf 3391829) (lf 972886383511928902) (lf 286731)) (node (lf 10625756967207516209168) (lf 864776894657544220) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 954875284410613892) (lf 1035927976699035702) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 6778560549) (lf 1103500669249847366) (lf 6778560549) (lf 6778560549))) (node (node (lf 1155211) (lf 85771235688476) (lf 1155211) (lf 1155211)) (node (lf 3288670247) (lf 864791188308672552) (lf 3288670247) (lf 3288670247)) (node (lf 5302214727) (lf 981890277923422272) (lf 5302214727) (lf 5302214727)) (node (lf 16175177957) (lf 6494001586253917896712) (lf 16175177957) (lf 16175177957))) (node (node (lf 1812127763) (lf 139647037456436) (lf 1812127763) (lf 1812127763)) (node (lf 91882494649641645491159056) (lf 954857684640104492) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 103367511432038939215151174) (lf 8412724220483030745172) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712130743) (lf 7305631306099873546252) (lf 16712130743) (lf 16712130743))) (node (node (lf 1269787) (lf 1117009264881107028) (lf 1269787) (lf 1269787)) (node (lf 35738356211759) (lf 981890277923356724) (lf 35738356211759) (lf 35738356211759)) (node (lf 14832853205) (lf 1103469879702585366) (lf 14832853205) (lf 14832853205)) (node (lf 3227925) (lf 972878684917268506) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1335435) (lf 3277151) (lf 1335435) (lf 1335435)) (node (lf 8265006124671624773776) (lf 1008892084880998428) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 963883583311200390) (lf 9371981917422762115126) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 127008828350631) (lf 5903624711100845686792) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 7526974222789667537028) (lf 9328607272) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1417261) (lf 954868679756480552) (lf 1417261) (lf 1417261)) (node (lf 15101190349) (lf 9150566950839874437184) (lf 15101190349) (lf 15101190349)) (node (lf 16175194287) (lf 7453277314084833198088) (lf 16175194287) (lf 16175194287))) (node (node (lf 10537312403) (lf 9328721978) (lf 10537312403) (lf 10537312403)) (node (lf 12282388643) (lf 1035922479140782124) (lf 12282388643) (lf 12282388643)) (node (lf 9076798002144061571222) (lf 9372026978707803340900) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2007261) (lf 7010456383720266088468) (lf 2007261) (lf 2007261))) (node (node (lf 18143888236557) (lf 1117015861950873696) (lf 18143888236557) (lf 18143888236557)) (node (lf 1144019871287656606) (lf 139646433034292) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 105784551419033653416149022) (lf 134702523695130) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211553) (lf 828755800930730020) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4630814725) (lf 3342703) (lf 4630814725) (lf 4630814725)) (node (lf 29140078370853) (lf 8412724189696705167388) (lf 29140078370853) (lf 29140078370853)) (node (lf 99739700883462732043010058) (lf 125351037042746) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584145481) (lf 7305586267904576503816) (lf 7584145481) (lf 7584145481))) (node (node (lf 1433745) (lf 136348770959400) (lf 1433745) (lf 1433745)) (node (lf 1062946280693907596) (lf 954875276826345512) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14430150867) (lf 1008923970718318664) (lf 14430150867) (lf 14430150867)) (node (lf 16175194289) (lf 8781532959386884407304) (lf 16175194289) (lf 16175194289))) (node (node (lf 14429708439) (lf 963875882433953856) (lf 14429708439) (lf 14429708439)) (node (lf 105015642841239) (lf 8265096202707324796972) (lf 105015642841239) (lf 105015642841239)) (node (lf 12691900403601495457864) (lf 1103492968507588616) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 1148553160883421374) (lf 6125012669280108625942) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 990878240020267148) (lf 85765396955164) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115221553312) (lf 1080981565829988404) (lf 106115221553312) (lf 106115221553312)) (node (lf 140202699579599) (lf 134702523777060) (lf 140202699579599) (lf 140202699579599)) (node (lf 3178801) (lf 1071957877524906022) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1122439) (lf 3383707) (lf 1122439) (lf 1122439)) (node (lf 88858040197222780681601030) (lf 1116987273641295912) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15906480331) (lf 1080983764853276730) (lf 15906480331) (lf 15906480331)) (node (lf 16040960203) (lf 6493974564656153624584) (lf 16040960203) (lf 16040960203))) (node (node (lf 2214731785) (lf 116553870114827) (lf 2214731785) (lf 2214731785)) (node (lf 12819243183) (lf 1035951066443415592) (lf 12819243183) (lf 12819243183)) (node (lf 119311307530437) (lf 1144039658134208584) (lf 119311307530437) (lf 119311307530437)) (node (lf 2007269) (lf 7231790286609372577804) (lf 2007269) (lf 2007269))) (node (node (lf 10805747849) (lf 126452897726536) (lf 10805747849) (lf 10805747849)) (node (lf 136352328261814) (lf 1144014369366392884) (lf 136352328261814) (lf 136352328261814)) (node (lf 1558297154224275530) (lf 1103512759985618956) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3293449) (lf 8191246163922941165590) (lf 3293449) (lf 3293449))) (node (node (lf 14966595743) (lf 864776894657495068) (lf 14966595743) (lf 14966595743)) (node (lf 42336097181763) (lf 1144040757645852724) (lf 42336097181763) (lf 42336097181763)) (node (lf 15101321377) (lf 1103500667370799146) (lf 15101321377) (lf 15101321377)) (node (lf 3342661) (lf 972878686393663536) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 548899) (lf 3359063) (lf 7305793463174249873470) (lf 548899)) (node (lf 12953329823) (lf 981870486714007580) (lf 12953329823) (lf 12953329823)) (node (lf 1026937276964839556) (lf 9150539923744552026166) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1099008066820260004) (lf 5534653800828964536328) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1155085) (lf 1026906486007955484) (lf 1155085) (lf 1155085)) (node (lf 2751766537) (lf 1144014369366392872) (lf 2751766537) (lf 2751766537)) (node (lf 7449731143) (lf 1080969471201968192) (lf 7449731143) (lf 7449731143)) (node (lf 15906676909) (lf 7305658325498614562824) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161191059) (lf 954863185889493046) (lf 14161191059) (lf 14161191059)) (node (lf 106114751766673) (lf 1026915279751774252) (lf 106114751766673) (lf 106114751766673)) (node (lf 122610110881943) (lf 8486511197877514797142) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577781975) (lf 828753600296828940) (lf 16577781975) (lf 16577781975))) (node (node (lf 85232590831888008332066826) (lf 1008923973604081750) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 96111964126363120197550110) (lf 1080969471201902644) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101305037) (lf 134702523662358) (lf 15101305037) (lf 15101305037)) (node (lf 3211543) (lf 6272640670563140157472) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597603) (lf 3408225) (lf 1597603) (lf 1597603)) (node (lf 2886000675) (lf 8412634117704157593628) (lf 2886000675) (lf 2886000675)) (node (lf 8486466157489704943750) (lf 981890277923356730) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 135805189808295) (lf 7231790284410349322248) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 253969) (lf 9328721960) (lf 253969) (lf 253969)) (node (lf 26941055082509) (lf 1080969471201902632) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101173905) (lf 9371972915721065496640) (lf 15101173905) (lf 15101173905)) (node (lf 140203907735727) (lf 891813890416492552) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14295408773) (lf 119852807700491) (lf 14295408773) (lf 14295408773)) (node (lf 1387137825643986964) (lf 7822284272944942678060) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1777753) (lf 1103463281693196296) (lf 1777753) (lf 1777753)) (node (lf 69826438225983) (lf 7010483405318030360596) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 88521223397525) (lf 1035953267949748324) (lf 88521223397525) (lf 88521223397525)) (node (lf 1581121) (lf 1035940071326974004) (lf 1581121) (lf 1581121)) (node (lf 123710025195735) (lf 1103500666297057306) (lf 123710025195735) (lf 123710025195735)) (node (lf 3227941) (lf 828755801064947750) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221568645) (lf 3391859) (lf 13221568645) (lf 13221568645)) (node (lf 88253503491431971867082756) (lf 9150611967044938924060) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13893214411) (lf 139646433034298) (lf 13893214411) (lf 13893214411)) (node (lf 6912811049) (lf 5903651732698609958920) (lf 6912811049) (lf 6912811049))) (node (node (lf 1695883) (lf 94567060160556) (lf 1695883) (lf 1695883)) (node (lf 3288719403) (lf 1026937269984591912) (lf 3288719403) (lf 3288719403)) (node (lf 14698602707) (lf 1117010363385823304) (lf 14698602707) (lf 14698602707)) (node (lf 2023669) (lf 7969903241739952013320) (lf 2023669) (lf 2023669))) (node (node (lf 118209782210711) (lf 1026926277485690944) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802505322647) (lf 8486529189186280128556) (lf 135802505322647) (lf 135802505322647)) (node (lf 136903762043093) (lf 1103463281961631756) (lf 136903762043093) (lf 136903762043093)) (node (lf 3227907) (lf 828753600967917590) (lf 3227907) (lf 3227907))) (node (node (lf 2214846487) (lf 1026906483658653724) (lf 2214846487) (lf 2214846487)) (node (lf 5033746499) (lf 1117012562409111604) (lf 5033746499) (lf 5033746499)) (node (lf 9371954918371161129118) (lf 1103492970386636836) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3309873) (lf 8191210143922015158310) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1122313) (lf 85771235328007) (lf 1122313) (lf 1122313)) (node (lf 88859811120685952352403462) (lf 105557411659816) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 112713566560397) (lf 1035951066443415610) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040878251) (lf 7305631303900850290696) (lf 16040878251) (lf 16040878251))) (node (node (lf 10805715085) (lf 119852807651339) (lf 10805715085) (lf 10805715085)) (node (lf 16040452267) (lf 1117018059967332392) (lf 16040452267) (lf 16040452267)) (node (lf 121510330671253) (lf 1117024657037197384) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121147495) (lf 8191020978444014092300) (lf 8121147495) (lf 8121147495))) (node (node (lf 14563844233) (lf 139647037456456) (lf 14563844233) (lf 14563844233)) (node (lf 483381) (lf 116553870164020) (lf 483381) (lf 483381)) (node (lf 122610379350171) (lf 1103472078591655956) (lf 122610379350171) (lf 122610379350171)) (node (lf 3244301) (lf 828750302701420570) (lf 3244301) (lf 3244301))) (node (node (lf 12819095703) (lf 981870486713958428) (lf 12819095703) (lf 12819095703)) (node (lf 55531042054213) (lf 100060390441014) (lf 55531042054213) (lf 55531042054213)) (node (lf 1013431976714764448) (lf 134703329247300) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3260743) (lf 7969885249331675054128) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1204357) (lf 3277145) (lf 8191327250706466537534) (lf 1204357)) (node (lf 12953329821) (lf 1080949679992553500) (lf 12953329821) (lf 12953329821)) (node (lf 56630687899719) (lf 8265123229802647207990) (lf 56630687899719) (lf 56630687899719)) (node (lf 1892455) (lf 6493884492663606050824) (lf 1892455) (lf 1892455))) (node (node (lf 80999653353768227677749252) (lf 1116978478823964700) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 32438613270563) (lf 119852807700520) (lf 32438613270563) (lf 32438613270563)) (node (lf 1827023) (lf 9150503900445091135552) (lf 1827023) (lf 1827023)) (node (lf 13503584177088541540398) (lf 8781397851398063046664) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 12013756563) (lf 1008906381418037302) (lf 12013756563) (lf 12013756563)) (node (lf 864788446912544912) (lf 8412535047308448284716) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122609976631447) (lf 8855473103149164445786) (lf 122609976631447) (lf 122609976631447)) (node (lf 206716307161176) (lf 882806691430170636) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 120407060603027) (lf 1117010364392734806) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691372703) (lf 116553870278708) (lf 106115691372703) (lf 106115691372703)) (node (lf 14832738461) (lf 1103492969447112726) (lf 14832738461) (lf 14832738461)) (node (lf 3326231) (lf 7305676353091263610912) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1409359877) (lf 3309929) (lf 1409359877) (lf 1409359877)) (node (lf 15235063971) (lf 9150539909450900865052) (lf 15235063971) (lf 15235063971)) (node (lf 5973286983) (lf 1080969471201902650) (lf 5973286983) (lf 5973286983)) (node (lf 1108012517094375590) (lf 8191020976244990836744) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 385031) (lf 123154362794024) (lf 385031) (lf 385031)) (node (lf 95119232770189) (lf 116553870278696) (lf 95119232770189) (lf 95119232770189)) (node (lf 123159128408208) (lf 9372062987713613070400) (lf 123159128408208) (lf 123159128408208)) (node (lf 17114718415) (lf 7305766411889671651336) (lf 17114718415) (lf 17114718415))) (node (node (lf 10256777031044682629126) (lf 126452897726522) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 101717107957927) (lf 918828887084433452) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287348809) (lf 1103472077786349576) (lf 53332287348809) (lf 53332287348809)) (node (lf 140204310388959) (lf 891813891221798932) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 121506572230805) (lf 1080990363735162982) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115691389105) (lf 1026937269984591924) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025162959) (lf 134702523744288) (lf 123710025162959) (lf 123710025162959)) (node (lf 3260711) (lf 828759099599880230) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074183301) (lf 3408249) (lf 11074183301) (lf 11074183301)) (node (lf 94569074278532) (lf 819749693805658152) (lf 94569074278532) (lf 94569074278532)) (node (lf 14698504387) (lf 1035944469373550650) (lf 14698504387) (lf 14698504387)) (node (lf 8121000009) (lf 6493947543058389352456) (lf 8121000009) (lf 8121000009))) (node (node (lf 1433759) (lf 100064618266676) (lf 1433759) (lf 1433759)) (node (lf 3154468903) (lf 1026938369496236072) (lf 3154468903) (lf 3154468903)) (node (lf 14698569875) (lf 1144034160575987784) (lf 14698569875) (lf 14698569875)) (node (lf 2023651) (lf 5682263784414951669772) (lf 2023651) (lf 2023651))) (node (node (lf 12416376981) (lf 1144019867529101376) (lf 12416376981) (lf 12416376981)) (node (lf 9076653869361651925142) (lf 9150666019036560490540) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711885015) (lf 1103472078054785036) (lf 16711885015) (lf 16711885015)) (node (lf 3318163) (lf 891813891356016662) (lf 3318163) (lf 3318163))) (node (node (lf 4228112411) (lf 1144000075715117084) (lf 4228112411) (lf 4228112411)) (node (lf 15235326147) (lf 1080987063388209204) (lf 15235326147) (lf 15235326147)) (node (lf 53332690018337) (lf 134702523793446) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244351) (lf 8191327237512327004198) (lf 3244351) (lf 3244351)))) (node (node (node (lf 9740205152082650513412) (lf 85770966990876) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1035923583015338118) (lf 119852807651368) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15906480325) (lf 1080989262411497530) (lf 15906480325) (lf 15906480325)) (node (lf 130857723248810) (lf 6125057697579801018376) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 11879456905) (lf 125351036878859) (lf 11879456905) (lf 11879456905)) (node (lf 8781505959783715651750) (lf 1144040757645852712) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9003002017000365523092) (lf 8043744303011894837332) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523800663) (lf 6125012663782550487052) (lf 8523800663) (lf 8523800663))) (node (node (lf 14564139169) (lf 1117004867103031372) (lf 14564139169) (lf 14564139169)) (node (lf 532525) (lf 125351036928052) (lf 532525) (lf 532525)) (node (lf 122610245001371) (lf 1103486372243030036) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162383) (lf 828753601236353050) (lf 3162383) (lf 3162383))) (node (node (lf 1318945) (lf 1080949679992504348) (lf 1318945) (lf 1318945)) (node (lf 97926681115941660810297348) (lf 1035927976698921014) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369789635) (lf 134706147819630) (lf 15369789635) (lf 15369789635)) (node (lf 3195211) (lf 972881985465417790) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 548869) (lf 3391821) (lf 972885284000301124) (lf 548869)) (node (lf 10625756950164884652048) (lf 7822239228152575868956) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 125907840311429) (lf 8486367065097252634678) (lf 125907840311429) (lf 125907840311429)) (node (lf 1859779) (lf 1103500669115629636) (lf 1859779) (lf 1859779))) (node (node (lf 221195) (lf 85771235573788) (lf 221195) (lf 221195)) (node (lf 22542605918217) (lf 136347495333928) (lf 22542605918217) (lf 22542605918217)) (node (lf 130305886822541) (lf 1144040757645852730) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941733) (lf 7305649318299359805448) (lf 1941733) (lf 1941733))) (node (node (lf 1204243) (lf 136348502523956) (lf 1204243) (lf 1204243)) (node (lf 62126769446953) (lf 94561892728876) (lf 62126769446953) (lf 62126769446953)) (node (lf 48934106488855) (lf 8412697198885266473044) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114800375) (lf 6272613637970259607564) (lf 17114800375) (lf 17114800375))) (node (node (lf 972878684649324680) (lf 1008922874092453972) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1564735) (lf 105557948629044) (lf 1564735) (lf 1564735)) (node (lf 990912328639266970) (lf 1103503964429336596) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3326223) (lf 855785094605422618) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1335431) (lf 3162463) (lf 1335431) (lf 1335431)) (node (lf 12953329809) (lf 8486367050803601473564) (lf 12953329809) (lf 12953329809)) (node (lf 98531217821735768159698950) (lf 8855464076158700388406) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61029808136231) (lf 7969624018563054534664) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 95118293049477) (lf 100064618266664) (lf 95118293049477) (lf 95118293049477)) (node (lf 11745468587) (lf 136347495383080) (lf 11745468587) (lf 11745468587)) (node (lf 14966972615) (lf 9371900858127027437632) (lf 14966972615) (lf 14966972615)) (node (lf 16175194343) (lf 7010555456314998652936) (lf 16175194343) (lf 16175194343))) (node (node (lf 46732801122309) (lf 105562444922938) (lf 46732801122309) (lf 46732801122309)) (node (lf 1080969475564863632) (lf 981879282807029804) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 135804116066455) (lf 9150621013826612281444) (lf 135804116066455) (lf 135804116066455)) (node (lf 1121531563521802424) (lf 6125012668180596998164) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 981871590588432522) (lf 1117012563684425818) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 140200551833759) (lf 126450682888244) (lf 140200551833759) (lf 140200551833759)) (node (lf 69825498701911) (lf 1103472078994309146) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293467) (lf 7453376406470775062560) (lf 3293467) (lf 3293467)))) (node (node (node (lf 4630618117) (lf 3260783) (lf 4630618117) (lf 4630618117)) (node (lf 15235113123) (lf 9371909845535072895004) (lf 15235113123) (lf 15235113123)) (node (lf 4899512329) (lf 117653516124218) (lf 4899512329) (lf 4899512329)) (node (lf 6913040457) (lf 828744803935240200) (lf 6913040457) (lf 6913040457))) (node (node (lf 1187979) (lf 131950455947304) (lf 1187979) (lf 1187979)) (node (lf 130303739076749) (lf 131948912115752) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839167571) (lf 1080980466318344264) (lf 5839167571) (lf 5839167571)) (node (lf 202317723713584) (lf 7453367386077380771848) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 12282159251) (lf 139647305891898) (lf 12282159251) (lf 12282159251)) (node (lf 135802102669479) (lf 1035922479140896812) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426865737) (lf 1103486371437723656) (lf 66526426865737) (lf 66526426865737)) (node (lf 140204243271870) (lf 7969885233938512265236) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 720662262378037388) (lf 1117024658043895920) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115624272048) (lf 1008923970718318644) (lf 106115624272048) (lf 106115624272048)) (node (lf 140202699612375) (lf 1103503965234642976) (lf 140202699612375) (lf 140202699612375)) (node (lf 3244331) (lf 909828290939273254) (lf 3244331) (lf 3244331)))) (node (node (node (lf 188423) (lf 3219847) (lf 188423) (lf 188423)) (node (lf 125355869642884) (lf 981879282806915112) (lf 125355869642884) (lf 125355869642884)) (node (lf 182524098150412) (lf 1144031961552699450) (lf 182524098150412) (lf 182524098150412)) (node (lf 7583899689) (lf 7969687068957837836296) (lf 7583899689) (lf 7583899689))) (node (node (lf 1140957193) (lf 105562444922932) (lf 1140957193) (lf 1140957193)) (node (lf 7449600047) (lf 1035947767908483112) (lf 7449600047) (lf 7449600047)) (node (lf 1531272257522515988) (lf 1035953265466703944) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1728691) (lf 6493920523659648335884) (lf 1728691) (lf 1728691))) (node (node (lf 12416376969) (lf 119856096297032) (lf 12416376969) (lf 12416376969)) (node (lf 136902151184567) (lf 1026920777309929524) (lf 136902151184567) (lf 136902151184567)) (node (lf 1117015867454570708) (lf 1103490769752735756) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3211529) (lf 8191210135125922136086) (lf 3211529) (lf 3211529))) (node (node (lf 10805829787) (lf 8486276978811053899804) (lf 10805829787) (lf 10805829787)) (node (lf 15235375299) (lf 1144039658134208564) (lf 15235375299) (lf 15235375299)) (node (lf 123710025212065) (lf 134702523826218) (lf 123710025212065) (lf 123710025212065)) (node (lf 3195205) (lf 8191327239711350259754) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548875) (lf 3424597) (lf 999907981276201030) (lf 548875)) (node (lf 10805829789) (lf 85766739279900) (lf 10805829789) (lf 10805829789)) (node (lf 1026932878448541828) (lf 1116992771199664182) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 125909316706469) (lf 1103512763877933126) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1269899) (lf 963856091224653852) (lf 1269899) (lf 1269899)) (node (lf 2751782921) (lf 954863182198259752) (lf 2751782921) (lf 2751782921)) (node (lf 6375989323) (lf 1008911876090298432) (lf 6375989323) (lf 6375989323)) (node (lf 16175177933) (lf 828753600028393480) (lf 16175177933) (lf 16175177933))) (node (node (lf 10134659219) (lf 100064886734902) (lf 10134659219) (lf 10134659219)) (node (lf 106114751783085) (lf 963864884029063212) (lf 106114751783085) (lf 106114751783085)) (node (lf 119311441748167) (lf 9150593983432754987092) (lf 119311441748167) (lf 119311441748167)) (node (lf 17114783975) (lf 828752500785184780) (lf 17114783975) (lf 17114783975))) (node (node (lf 50031738724379) (lf 1117009265149542484) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823350956087) (lf 1008911876090232884) (lf 69823350956087) (lf 69823350956087)) (node (lf 14832853197) (lf 1103472078725873686) (lf 14832853197) (lf 14832853197)) (node (lf 3277077) (lf 8191210137324945391642) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597579) (lf 3318163) (lf 1597579) (lf 1597579)) (node (lf 1335331) (lf 1026906483658915868) (lf 1335331) (lf 1335331)) (node (lf 1035941177349128326) (lf 105557948629050) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 135805726941383) (lf 6124985639985762959368) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 7527046280383705464964) (lf 105562176487464) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941055131685) (lf 963875879145439272) (lf 26941055131685) (lf 26941055131685)) (node (lf 16174932173) (lf 8412724209487914467392) (lf 16174932173) (lf 16174932173)) (node (lf 140203907735783) (lf 7969786148149640167432) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14295408787) (lf 116553870163979) (lf 14295408787) (lf 14295408787)) (node (lf 12282388627) (lf 1116987273641410604) (lf 12282388627) (lf 12282388627)) (node (lf 9076770979996205891734) (lf 9150666050922397696102) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1941725) (lf 6125039689778361270292) (lf 1941725) (lf 1941725))) (node (node (lf 15944730714125) (lf 1117015860944044043) (lf 15944730714125) (lf 15944730714125)) (node (lf 1144019871287591070) (lf 954875276826345524) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 105785658228184424664121374) (lf 1103486372645683226) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3244321) (lf 828759099465662500) (lf 3244321) (lf 3244321)))) (node (node (node (lf 9463472261) (lf 3457393) (lf 9463472261) (lf 9463472261)) (node (lf 55528357437477) (lf 9150593952646429409308) (lf 55528357437477) (lf 55528357437477)) (node (lf 12175202411205714526218) (lf 126450682888250) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 7584145449) (lf 7453160220494521352200) (lf 7584145449) (lf 7584145449))) (node (node (lf 1695889) (lf 139646432772107) (lf 1695889) (lf 1695889)) (node (lf 1062944631225090188) (lf 1026932871938015272) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14698586323) (lf 1026938369496236104) (lf 14698586323) (lf 14698586323)) (node (lf 16175177905) (lf 7453376393276635529224) (lf 16175177905) (lf 16175177905))) (node (node (lf 14429905047) (lf 981890281211904064) (lf 14429905047) (lf 14429905047)) (node (lf 100617327796375) (lf 8412670155297269645356) (lf 100617327796375) (lf 100617327796375)) (node (lf 12691900407449987498056) (lf 1103500665089097736) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3162371) (lf 7010456384819777716246) (lf 3162371) (lf 3162371))) (node (node (lf 990879889489035404) (lf 85765799608348) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1597507) (lf 1117010363385823284) (lf 1597507) (lf 1597507)) (node (lf 9371954918371161194702) (lf 1103486373316771876) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3211569) (lf 7305766428382346068006) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1237127) (lf 3408255) (lf 1237127) (lf 1237127)) (node (lf 88859811084653856798556166) (lf 1144008871808172072) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13758980237) (lf 1117012562409111610) (lf 13758980237) (lf 13758980237)) (node (lf 16040960171) (lf 828750301493461000) (lf 16040960171) (lf 16040960171))) (node (node (lf 3288473609) (lf 116557561364532) (lf 3288473609) (lf 3288473609)) (node (lf 16040468655) (lf 1117015860944044072) (lf 16040468655) (lf 16040468655)) (node (lf 117112149942421) (lf 1080990361923141704) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007253) (lf 7305577262904345001996) (lf 2007253) (lf 2007253))) (node (node (lf 12416458901) (lf 126453166161992) (lf 12416458901) (lf 12416458901)) (node (lf 3959775259) (lf 105557411708980) (lf 3959775259) (lf 3959775259)) (node (lf 1558297154224275482) (lf 1103464382010146836) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3326217) (lf 8191327228716233981974) (lf 3326217) (lf 3326217))) (node (node (lf 10671579287) (lf 85766739230748) (lf 10671579287) (lf 10671579287)) (node (lf 46734143692867) (lf 1117024657037197364) (lf 46734143692867) (lf 46734143692867)) (node (lf 15101305049) (lf 1103512761998884906) (lf 15101305049) (lf 15101305049)) (node (lf 3162439) (lf 7969849220534656024624) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424599) (lf 7969876249829001691198) (lf 77978150488493595035746308)) (node (lf 15100813471) (lf 1008892084880883740) (lf 15100813471) (lf 15100813471)) (node (lf 1630279) (lf 9371900852629469298742) (lf 1630279) (lf 1630279)) (node (lf 1099004218327990436) (lf 5682227753418909384712) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 24740957921293) (lf 1026906486276390940) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288670217) (lf 105557411708968) (lf 3288670217) (lf 3288670217)) (node (lf 7449862223) (lf 1116998268757803072) (lf 7449862223) (lf 7449862223)) (node (lf 15906480301) (lf 7453232278088559411208) (lf 15906480301) (lf 15906480301))) (node (node (lf 10403111059) (lf 963870384875814966) (lf 10403111059) (lf 10403111059)) (node (lf 132504104607917) (lf 1035922479140732972) (lf 132504104607917) (lf 132504104607917)) (node (lf 135804250415303) (lf 9150593984532266614870) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577781943) (lf 7305658327697637818380) (lf 16577781943) (lf 16577781943))) (node (node (lf 85232590957989897477251082) (lf 1026938371845161046) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 96114251527134608588390430) (lf 1116998268757737524) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15101304989) (lf 1103486372377247766) (lf 15101304989) (lf 15101304989)) (node (lf 3227927) (lf 6494001599448057430048) (lf 3227927) (lf 3227927)))) (node (node (node (lf 7158066364012550996100) (lf 3440993) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11208532131) (lf 7896161312436369653788) (lf 11208532131) (lf 11208532131)) (node (lf 48933166964805) (lf 1008911876090232890) (lf 48933166964805) (lf 48933166964805)) (node (lf 1108016365720846534) (lf 7305577260705321746440) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 385041) (lf 116557292929064) (lf 385041) (lf 385041)) (node (lf 3288702989) (lf 1116998268757737512) (lf 3288702989) (lf 3288702989)) (node (lf 16174915729) (lf 8855473088855513284672) (lf 16174915729) (lf 16174915729)) (node (lf 17114718439) (lf 909828288926007304) (lf 17114718439) (lf 17114718439))) (node (node (lf 954848892909928580) (lf 119856096297018) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1499191) (lf 8412580083304722071596) (lf 1499191) (lf 1499191)) (node (lf 53332287348821) (lf 1103464381204840456) (lf 53332287348821) (lf 53332287348821)) (node (lf 1720444884563640414) (lf 6272640663966070390804) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 88521223397517) (lf 1080989264223535204) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362592289) (lf 1117004865827602484) (lf 4362592289) (lf 4362592289)) (node (lf 123710025195727) (lf 1103472079396962336) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162407) (lf 7010528451209908797478) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000375941) (lf 3424627) (lf 10000375941) (lf 10000375941)) (node (lf 88255274378863047984037892) (lf 9371972895929856196636) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14698520779) (lf 981896874993221690) (lf 14698520779) (lf 14698520779)) (node (lf 8121098341) (lf 6051225685288554807304) (lf 8121098341) (lf 8121098341))) (node (node (lf 1302663) (lf 94561892663307) (lf 1302663) (lf 1302663)) (node (lf 3288719399) (lf 1035944469373550632) (lf 3288719399) (lf 3288719399)) (node (lf 14430134467) (lf 1144031961552699464) (lf 14430134467) (lf 14430134467)) (node (lf 2007267) (lf 8191264170624869285896) (lf 2007267) (lf 2007267))) (node (node (lf 7896026205551422750854) (lf 1035933476472012864) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135801968320663) (lf 9150611975841031946284) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564384981) (lf 1103464381473275916) (lf 14564384981) (lf 14564384981)) (node (lf 3252619) (lf 7305658333195195957270) (lf 3252619) (lf 3252619))) (node (node (lf 4228128799) (lf 1035913683047612444) (lf 4228128799) (lf 4228128799)) (node (lf 13356277955) (lf 1144034160575987764) (lf 13356277955) (lf 13356277955)) (node (lf 9371954918370892693662) (lf 1103500666968145956) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3391797) (lf 7305793449980110340134) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9740061023700435124228) (lf 112159246352395) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 127005875298467) (lf 4832264232) (lf 127005875298467) (lf 127005875298467)) (node (lf 121509793849485) (lf 1080987063388209210) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040681643) (lf 7453205256490795139080) (lf 16040681643) (lf 16040681643))) (node (node (lf 11879456909) (lf 119856096297012) (lf 11879456909) (lf 11879456909)) (node (lf 12819226791) (lf 1144039658134208552) (lf 12819226791) (lf 12819226791)) (node (lf 9003002018649834406084) (lf 1144046255204073544) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8121147479) (lf 8781316788803793485836) (lf 8121147479) (lf 8121147479))) (node (node (lf 14564139157) (lf 954875280248963148) (lf 14564139157) (lf 14564139157)) (node (lf 483373) (lf 117653516009524) (lf 483373) (lf 483373)) (node (lf 121510733373595) (lf 1103473178103300116) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260685) (lf 7010483408616565243930) (lf 3260685) (lf 3260685))) (node (node (lf 14966579351) (lf 1008892084880834588) (lf 14966579351) (lf 14966579351)) (node (lf 55531042086981) (lf 954863182198292534) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859683) (lf 134703463465030) (lf 1859683) (lf 1859683)) (node (lf 3293511) (lf 8191327243009885143088) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1335429) (lf 3342681) (lf 7969885260326791331908) (lf 1335429)) (node (lf 15100813469) (lf 1116978477548388380) (lf 15100813469) (lf 15100813469)) (node (lf 98530627489893313900199942) (lf 8412697182392592056374) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449927751) (lf 828739306377019400) (lf 7449927751) (lf 7449927751))) (node (node (lf 81000833945388945089052676) (lf 94567328481320) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90067113590792198824411146) (lf 123151745237032) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1958095) (lf 7896161332227578953792) (lf 1958095) (lf 1958095)) (node (lf 13503521126143398363182) (lf 7305676339897124077576) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 14161240211) (lf 1035927978913873974) (lf 14161240211) (lf 14161240211)) (node (lf 1080969475564880044) (lf 864785690750566444) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 118211661586583) (lf 8486529217773582450784) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775325369) (lf 891813890684928012) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 711654513434574986) (lf 1117010364661170262) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 140200686117047) (lf 117653516124212) (lf 140200686117047) (lf 140200686117047)) (node (lf 8265136760400524181660) (lf 1103500666028621846) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3162395) (lf 7305703374689027883040) (lf 3162395) (lf 3162395)))) (node (node (node (lf 2483101701) (lf 3342697) (lf 2483101701) (lf 2483101701)) (node (lf 11476983971) (lf 8043744272225569259548) (lf 11476983971) (lf 11476983971)) (node (lf 48933166964745) (lf 1116998268757737530) (lf 48933166964745) (lf 48933166964745)) (node (lf 1108016365720617126) (lf 8781316786604770230280) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 385055) (lf 125353386082344) (lf 385055) (lf 385055)) (node (lf 130303739125901) (lf 117653516124200) (lf 130303739125901) (lf 130303739125901)) (node (lf 131955221430416) (lf 963886874261880904) (lf 131955221430416) (lf 131955221430416)) (node (lf 17114718383) (lf 7453340364479616499720) (lf 17114718383) (lf 17114718383))) (node (node (lf 10256777044238822162438) (lf 126450682773515) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 101717107957911) (lf 954857684640268332) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526963769431) (lf 1103473177297993736) (lf 66526963769431) (lf 66526963769431)) (node (lf 140204310388927) (lf 972878684514615316) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 121506572230797) (lf 1117019160485757030) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115691389089) (lf 1035944469373550644) (lf 106115691389089) (lf 106115691389089)) (node (lf 140202833862871) (lf 1103486373048336416) (lf 140202833862871) (lf 140202833862871)) (node (lf 3309863) (lf 7010555472807673069606) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221666949) (lf 3424633) (lf 13221666949) (lf 13221666949)) (node (lf 125355869642914) (lf 94561892663336) (lf 125355869642914) (lf 125355869642914)) (node (lf 8043708269824413548682) (lf 1117009263874179130) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8120999977) (lf 828747002958528520) (lf 8120999977) (lf 8120999977))) (node (node (lf 1695903) (lf 100064886702132) (lf 1695903) (lf 1695903)) (node (lf 4228243499) (lf 1035945568885194792) (lf 4228243499) (lf 4228243499)) (node (lf 8043744303020015894674) (lf 1026943867054456904) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023635) (lf 5903624713299868942348) (lf 2023635) (lf 2023635))) (node (node (lf 14563860629) (lf 112159246352456) (lf 14563860629) (lf 14563860629)) (node (lf 9076626847213796245654) (lf 100059450884148) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136904298930389) (lf 1103473177566429196) (lf 136904298930389) (lf 136904298930389)) (node (lf 3350935) (lf 972878684648833046) (lf 3350935) (lf 3350935))) (node (node (lf 6375596059) (lf 774704901304713244) (lf 6375596059) (lf 6375596059)) (node (lf 13624729795) (lf 1117015860944044084) (lf 13624729795) (lf 13624729795)) (node (lf 193520556818520) (lf 1103486373450989606) (lf 193520556818520) (lf 193520556818520)) (node (lf 3277119) (lf 8781650069469870669862) (lf 3277119) (lf 3277119)))) (node (node (node (lf 9740205152083120300038) (lf 85765396856843) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1035927981061849222) (lf 123151745187880) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13758931085) (lf 1117018059967332410) (lf 13758931085) (lf 13758931085)) (node (lf 130857723052202) (lf 6272631650169745866760) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 1187977) (lf 126452897726516) (lf 1187977) (lf 1187977)) (node (lf 1450033) (lf 1117024657037197352) (lf 1450033) (lf 1450033)) (node (lf 9003002018649834291348) (lf 8265105231896812109908) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8523800631) (lf 6272586616372495335436) (lf 8523800631) (lf 8523800631))) (node (node (lf 14564139145) (lf 963886877550231636) (lf 14564139145) (lf 14564139145)) (node (lf 532509) (lf 126450682773556) (lf 532509) (lf 532509)) (node (lf 120410684874907) (lf 1103489670777962516) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211535) (lf 7010510430214329516058) (lf 3211535) (lf 3211535))) (node (node (lf 35736342749213) (lf 1116978477548339228) (lf 35736342749213) (lf 35736342749213)) (node (lf 117111747289283) (lf 864791188845625398) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369789603) (lf 1103489673596534846) (lf 15369789603) (lf 15369789603)) (node (lf 3244363) (lf 999903583229689918) (lf 3244363) (lf 3244363)))))))
set_option maxRecDepth 524288 in
private def p36007 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c41dc8308a23f07740348339223d416e2f6905a886b01cc21a518f83da17628c6c5d50bae13542c3518b8d160b323e4c6a90e951e963e487a4a31343a43f0c82f0fc120163f188048f3f21943cf5187810a03ac15a804501394616084813aa307023c0f99174a30307a4071517f806a104a8bec23704c51f163e282a4a2f701b402980808f07176c10540c58f0603128bcc10522ef126c0715175820a451624e80e28f6f1edc050479794060e3c506478f90921e3a3c0c065018a01943c088590f2e451409d5173877208128b8c1e122b145be04490fea2db1fbc3b2516b8f421fc2838c06520e1446688c820aa2d30f5422950dfa1be031285ac2dd2169459e0829162a2cb1fc43fec8670ff9458e04882e901c5458618c80e2a1c31cd42d947f3818a438409e477d818a1df43c0886510b21d943f98079000e107a8afc10522bb01c417580e2a2b70414071515986721efa8abc33921fd45560678324a2a70cdc1d95151807602828a1c0ef091a450a838c28b061a41c485a514f81de124c3119142a29b03143c0876900f51e1e3c380c4a2971cd41cc514980ca04f28a3c3890409451619b827aa2870a5c220875780ca1d5a8a0c77d0189099e133826e90ab21a442a86d295170e2c545513f80ca0a1c01f8076a27b1da43e8513b81da0a2c16b87bea2730194020844700f144de1dc830ca187074406580dd0e6a1a8c1cb86c3076a0c923dfc06521d220bc3df826d0022001486150e980ca1db43cd90e8a1bf437c13947df90921f7a89ac2ed214144ce87187a28f9720bc3e5513181c2130a3f4c8590fd144be11c82cc8ff31f8c3fc512d86ea283a3dbc7b7018944ae02c82bd225308e412e477f8efe0312867c371018a433c0c95127a2060812892c37518f9448e03280e7013a01e4890c7690ee9447e086813a853f0dc414f44cb8996168c2b7484f80e2213a88ec4c909c9446e044829ea233438c3d747c990921f223bcc7cb105e1de288bc0f705820c7287dc08d01ee0b0487d511585d609ea837c53302ca14a2427c2eb109d208e43488228f0b1e14062480d90d220323e1c7c320de0c22889c2250795444637e85a70e7542860f883b290d721b443590a08f171e2c4338766a21f127c071510d895617523afc0f30ebd43361ba89e08f8b031486687c4a21721943e151098bd214ba883c1f901c5441611a862704e91eee42c87baa2071ebc3b4c8590ed144060d58204a1fb01a414590fca1ff019c06290e102851f3e3e287cf061543f601e80768ee7219c3b950b1a1620c2a87dc059015543e63dc90f790ce1f1286fd0df0f7543d611283cca1db01a487650dd83a606b4062809f0f6f1df443287708ebf023402780aa8ebb1fe4062875f0f0d1d463db87bf0ea21d743b287f721b943ce3c080c48eaf03143be87810ea21d5c3b287f321bb437403d50f190b21fca877c7bf105e1fda876c23504dd43ae1ea850b084d43a603b800302751f3e43387cea1cf024c872c49901c51d6e3ad80c4a1c721643cb50e18f2e437e42c87808eb71d6c3c147d58eba1f5286ec00708411e4e4328792a1b7019c01f80ed21b301dc857c0c5215e1d923ccc8490f491d6e3ad8799027542fe85f87b6a1af076c09d50d590ca1eda869c36507991e8643387a08fdf21943f750d1818a433e3d090cd90ce1dfa865c3c1075d43263d582068347023c0d150c781960c72862c79910921ef2861c13b00ee43063c990bf90ca1d9285ec7ad2177219c3c550b986820eca85bc75d0f7d099e3df80c50eba1e1212fc25f003e099a0d3c08f034d42d611a826c834f045c0d350b3861242c606287cd215f21943be50ad80e20bdc427c23704f51d863b0884ea157008401a825ca153015482043ad811e069a1d5c3ad01ba0eaa853c6af0e8d090612082430dd1204e273876390261c743b18862a14b053c1af50a38246060a850c6f30e751f5e43487d6a13f040c116509d8e021074286509b8de61c7284cd063006d425e2f084c7106e203c27350958dfe1cea849c5df101a21a441a509182660722847c6ef099a155c2cd813309f1423626484e6a117163c39850898e16421e2ae872090af215c369480f90c2203a842c7070e8d420e08e86e8a103040c1e6482190da2082390c6eb0e4141fe286880b102b21b440a507d86360c4c071507b8dae40ca42fc2f3055513162ef885f10c220da25dc4bb019e131283cc53920ef131c2725075803a00cc20650738a46146c090453187be14c2838c7b720df21943e6506d894e07dc29185d08fb321943ec506b80e610bc38a842ca0d31fd4833c8490f31419606a80db006d418e11d823d0dd1418603984a10859417e383870b0b9d417625580e2a0b7127482cc1ed0ba11c9e3848726a0af00cc09b482790ca209a82ac0c901ae08b2829c6970e611ca63758728a0a31bac3838724a09f17b4826c49d0985412e06e822ca09301b407e8080a08f0bbc36045318126128422f452b8a621b7c29550458be21cc2821c5e50e6140ee04983d92075174e24d807307ae10ba2e7c5d301be173a820c06d01fe020281fc1ed0bda12742ea503d80da126c217503b88d2126422f5039893610b281bc697206b1b64819c59d0e6140c611f82aaa05f1654398502d8c66409a815c86d10d540a626884d3006d409e11f82f1050540962d184cb0ad9) (ReplayFast.packedGroup 6 0x4a1600e825ca507163c2c3528187ae10b28f6c20523da027293fc05b01593e3e1b883989ea301741314f4f9e9e076c93f4f4f9ea23d3c0f18f8e9ea307840ee81e51ea148260819208a4ff077c0ee8f66a4fb0f54220927b884245b403d527983da040c8a2527780ce142c42c9069028549d6021806701d249c442992738f261dc2938c1b1013949be16c83b9072949b63768262a4d701040778297088e01ea934c6010cf5499e0758463008e0282932c597039d498e020843b08423fce8b680789fe33fcc7fa84451fe13fce21d843f1fe5498602780aca4bf07bc08b819ea4bb033c30091bea4b71c443a35259813a47b4103525783c20ce409d525589aa162c2da8580a4a704440f381b5033d49461eb91db8a46476a3bcc2dd046a1de28f1c68723c5493e0cf81a3023e16023e7c2af04661f3a877c2dd046a0dc419c90eea49b17bc398524b807606b404f51958c124652924c2ef2489491e314862f0dd149163668324a4871664920c6ef0e6148fe04681cca47b0a1c85a523b8b361cc291cc7130e8948de1f183e10dd1433e04482df219d1f1604482df06e21f1288fc339223e43141365235893610ba8dac2c5236943be87782a4a4671acc3a252318b46081a917c231227e42fc136522d870204a2915c4a7086948a603781f501c5489e38885bf0e91489603c9223a242027a910c6890d01487e35e8744a43b0ef41d450c98f26432290dc5fb0c25486634292178d5219fa90ac2ef063946060379180a427118404f52118d9e1cc2907c0e10979483608084bd097e1b3c822520ba08a12f2904c5ed0459481e1b881dd0325481619292038d220b3a900c2ed03f245d28ffc1f920b947f636091fb8c021a028fcc3d1083d47de35580e2a3eb1a7c3f187c0a3e7043c0ab51f180c210328ccc1f500de46628f7c207013e47b63b987aca3b312ac8ec51eb86aa0d3437451e985ae18848f3c6c50d3d417617d905ca3cb129c2918432a3c717ec34051e18f1a1dd28efc6010c7947768818206a3b7129c21651d98e8646fa8ebc79f032945e63b4878d21c645e403c51d5807601da8e9c13d218a09d28e8c49b0979473e1eb840ca39b00d420751cb8dd61cc28e4c13d238f1e4c3c451c58a16050a8e1c83f219147063068256a37f0bec36051bd89c604aa8ddc3d7086946e6013825ca36f140430e8434a1df43bc3e351b5890602ba8d9c68b059546c617d91af8952038a3e7c2d50f9e0a828d6c6890e6146ae3a182fb076146a62408730a34f04340e987750eee438c3d8813b040a0cdc8d2c3b5075144ee04e913b0ee9468e3b4807ea34303e423f80aea30b0f5c2084779813a1de415047c381120abc11987c2a2f304ac29c813ca2d3070c39851518b2a08b28a7c3dd07b61ba28a4c059058e121c057514380ee430486b51418e2216fc3a2513b8ed201da89bc8390bbd448e08184bca20b13241f884e4a1df1eec85a47db86ea04a21b0d0f70fb50d661ac86e106c143ae87784208f0301c43c050c3892e430a3e1c2d50f851ede04287b684cf01a413350df80d2437a86ec0e921b9415e02f9056a1c3022c8a150db85ae453a838c2d720e11d46035875090db075486d429f81120a7a434c2d9226d219e045916890cb125c870486180d6441242cc48f21d5215e042912290a707548c2485180e645e2426c1d52291212e0ea913a909302148a8407b80ca01ea03bc06500ed01f6032807c80f3019403c407f80ca01fa0c9c087032509b6034826c8143021405040a3810a028a150c0890541065604381948333021c0cc442380d6108a210c06b08410276042809c889f022c227441f80d6107a213c06b084d10960358424832f021c0cb427180d209c213ac06904e909be034826e84e701a4139414380ce050a09ec067027904fe033813e8283019c0a0413b80ce04ea226c08b089911460458450813f021404f42a581120a92229c08b08a50a8e04482a29083218442b481790c2205a403c869100d1d5642c87549037216440d47b590b21ed23c6c8590f1920fe43291408e9f21943a7483b90ca21023fdc8650ff520e641d88389013214440446d390da1b4a3f1c7e3109920f63f1883e90631f8c418481f8fc6207a3f6c7e30fd920be417884a905b20bc41e481d909220b23f3c84910391ec642487b08ea7219c3a947b390ce1f9a3acc8670f651b4e42986d2802f1d6400b47558eaa005a3a9c753002d1d3e3a78016a24f03b40329126a33f0dc40ee82df072942d603490b4a1af043403390d6a32f074c8cb511580e2445242fc09110bd1c9e3758726a07301cc81c504f8206413a22fc09308bd02be04680ae8c2b1bb430a502d80e240b213dc07104f50a0e038828284ff01c413f427d80e209f2140c07105010aae04882aaa063024481844f98dde13e2217c073085d055e0378156815b023405640ab811a02aa058c08d0161184e37686128c371bb430d46178dda185a30cc6ed0c3113fe37784fe89f71bbc27d44f78dde13da27ec6ef09f9020603680808e471bac39147258dd61c920d0c08f0341067e047819e834b023c0d2443180e610c2219c073086510b6039842ca33b1c24390506187be41828cdc0532091409e0389026a3330bec88747c38f860a82893d12700ed465e043810b0356064a8cac607006d43f607790fca3271a4c398519185b2)) (q (ReplayFast.packedGroup 6 0x2c3e383870d09d218945098b8510822dea509c36b0aca08ac0c283c9079a07d44f0c2ed0765235631284e90e1a1c1c1c188d518d62f3450b48d587020e0c1b588d511b22f144f0822b258e316249ed20107992106312836b09d21c34383884107060e0449e89e1142308741e483cd05da0ecc06581f103ea07240e381810b3a013c057493d90820e0c312836b0e1213a4596870d0e161c1c6358a130b4e24f41e683c703fa0e1c96f8a10927b280c18b830f143a273c140869b04d23f2c7e684ab208d2106312836b0e1213a4596870b16ee210449e89eb070a2c1c5918b0f078d2c8e4f58385160e169c1c3911110e620e458783cd03fa178429e8b70961f0c5c5c0864f14e524f62d3821d07920e1c888887310722c3a420c4e90c4a0dac3848b2d0e1a1c1c36a873110822c1c1c289eb043a0f241e691350391189638484e9165a1c3438587070daa2c8c312837d06fe0dec58389eb16ee2d7c1c7893d16f6169c8888873107221043988b0f8b3627c45ba493d89d218941bd837f13d60df45838709165a1b542cb873110831a4434a8b810c862df2312c70709d22c8c5b78625127a30da312c381163e0e0c506870d17e60ca43858c330e122cb437886d50b4e189439b887310722c3c39886910d2a2dcc61e46258e1630cc2d386f10dba1b5434c869b187a1a4433d87310896166c2c88c31186a131c29b9025104a205c3128840961f166c61889f18a6e177a49ec4e916de0e0458f8383141a1c2459686d50b2e1cc43488bec89d31c2c38386f1024624f44f88b0f16462c94274838306f628346198c3d02661a6c6188c5d17e230da62ecfdf0b4e202c620d02b0e6d2fc649e89f1161e2c94274837b17db30f41c08b1f0706283436a85970e621a545b9c643187113a6592870713e22c3c591893d02461c3438586f10daa2ddc5af8b8116de0e3c34d837d06fe1ce458389eb10de04cc4068b751fbe131c5bd84e90b2e1cc434b869516e60fdc5be4b258e0e27c45878b2302461c3438586d5164a2ddc5af8b6f071e0df41bf8b0713d61a44099873116ea165c5f68b7a964b1c1c4f88b0f164624f4091870d0e161bc436a838307020dec5068b1f17e630cc0998691065230c439884c70b22165c61a8c370b463f7c29b880b2056205436987370c4b18942864b2398820dec5c24b0f93e2048c386870b0e0e0dac587821d02660f241e682ed0766032c06f81f918b2130c18b8b23164a2f149708b8507022cc25e2cb7b07022ca2592cb2507022dda591cb7507022c8a587c36b13e2048c3858707178a0e0c5098a21179a285c9708a11961e28425e6c36b16d92f161b589f102461c2c3838b8516ee2f045ba92e116da2dea5e0c36b161d27c649e92e506d627c4587c5630e5127c649e92e506d60dd41bc81230e1a1c2c3838b0f140227cc4f489f107262fb44fb8b6d8aca1ca2587c93d25ca0dac1bb837502461c343858707043a0f241e6838705da0ecc06f81f918b22c3c18b8bf117822d8c5b68bed16c92f06383870b06ea0ddc1c38bc1161f2c4c5878b0d17da2c6a5e0c2ed070e1c3438587070e120c5c8df828117822f343278a7a97832fc45e28bc097e32f743278a7e978b2fb45f8864f15112f065e28bbb178229e42d38c5ca5cb0ddc1ba837906e6048c386870b0e0e1b545848b6113da2e645c5839302662e245f68b8f0b2e4b8e39886910d2a2e543218b90a5c32fb429b85a71fbe0e1c40683c9106a07f42f04fdf898e14dc2734c5d84d21a6c7ef4bed898e317249ec70d0e161c1c3848bed12794b7e29b85a722221784964c83910e52fb61ba837906e6048c5c98bed179627ec5b4836b043a04cc1c983c9079a2efc17684c7076607e462c8bdb18bb14dc88884e710e3203c4384c598aca165c2fa493d8e122dfc1c1837b143630ec1b5893d0e121c2c6318707190e048c378821d02660f2462e8387098e139c408880b101240ac62c873a927b1c2449e89410a6a4b7c5bf8c7507060dec50d8c3b043a165c1b592c8965b1c343838b7f07060e041bd8a1b165a30ec635c21d06d60f241e682ed062a0ecc0f881f5038e0604053808098b31c2c6318707190e1b5436f85a10b56169c6358c750b161604398844b08da313c62c83f108c94b7e9708c850a8a14fc62e8c63211e4b7a970c5350e16318c29b8c5d25c204cc96f52e18dbe13e42cd92df96fe0e0c50d52dd8b2613da96dc70d0e454b6626a8582a5af04440cf52d58dc6184a969c4cf09ed4b463428730a59f03e426052cd87be10ba965c6df0e414b262fa92c7879a48041e444158d161cc2205c40b00421052962c0f9015d4b0e1ec840ca583163426784f8a57f131c40684e4a57b1bb439852bb899e13f295cc14f0e3214ca95bc71906b94ad626684faa5671b8c30a861300c20f6c20652b1899a13e2957c719029e0d72956c5fb0cf54aae11283c8a553163c22b8580a54f2034952c5a7254720d42ef52a18e32053c2ab852ca53f17fc01b529d85e60eba8c9c6ed23254a6e2ff85fd006d4a662678580a52f1b7c2c0516186224582111c6b501c5084e111821301c54a5609984f8a5271a1c39852918cda1cc2947c31707954a360bb81c8927f17ec30a490192020dd449f528b893a12e40714571899215c2850c2f321414a2603487f721e242dc879800d04dd4a1e0458491107d) (q (ReplayFast.packedGroup 6 0x90413d53498ad606628a5c1e505ce452a9a3c1db021a050a9a2c3e70dd14d0e2be8530a6830b7413a533f83c2050a99ec0f301014cee1bd8b80a6730dec5b553378396499408883aca66b01bc036822b03054cce35793318e1e1d12997c7190dd14cb6389839f0e914cae0f58c5ca6531cbc993c1cb0392015c05753238bf2184a961c6150c260184961527d8bf60a9c33e52178d2e02a416651fb812602448fd51219d1e3f0c21d8fc4a14f139c471d0a70e4523662b187248da71b4c47188d8a14f0354069809301221b74384870711ed3c6638790a6934b0ad478c4991932226542d289a49eef024c04785910b093cce38487229e57034c783c02d04f53bfe06a80d10126023c36f87070bae162277cc559263d1b4e1bb86d292a708ac1e649158d0a2452482c68d0e6123de34086830d0a1b02477c6a70da1234e7998f2b035a3ba244bc58b1e0d2206342867e89cf0cac1b5888724fa448427386d386ea234a273c4e7120a00b436988811eee3d44991488186f2195c44b4813811a006c048802d04c60b3a369d32701a600b413d83c3077a023404786ed0d2a1cc440981c71df21b4a409c12311021be47f192170b2223bc4a9881291df1c7442e880d06ea23bc84688f6920b4c941ba89049df33bfc47d83711df14c9e0468091059a0b2434a8f02a64b023404883171e5144861b58887224222b2991c08d0122023c0e381cd07864c5639782cca4fb0ddc4715217811a023c2cd813303993f8e046808f1fc5238e1c088e2a24319a44964fe58b26154c9584f3189221a8c41787849df302340478ef911f53c1e049808f0b72161277fc0911dfe3c1c0d681af1e613c1e77f808d01223b940d58f069fc7165c11281ca9f1b155438587209f0f024c047858d1f0d221e44389449f0f133c2c34f77811a024404782c9059e0f0c7a5c72f03953c9600d802d04b93be67b883391e4a3d2c0d88ef89ee302340478f711e4e06c477e4f73811a006c048802d0e623cd693682ce9e531a441664eff811a02440478eff1ee606c47944f2d891a49f2785c2cf1e07006c0168262922b024c04892169193197c32b88c891f7023404788df91be4c5479a81af1e15237e7818f7690270dd447d432b8656204c440c3790da70dd4440436f807601e489088488657204c01580d102ae4c749918f2d06de2454796802b01a2055c847881301a6023404783a9043a24740e381cb0246164419584e786ea237a195c09301220cac37c837511de23ec47b84c90a8a139c40586d30bee1a024a9c54506ea23ba1b7c36f129708741e44915811a023c39781cb02b207321b7cf8d211e0244047891d122a3f8c1b78f86923b02340478597043e072a48ac91d0a8a252c1c48914923b254c1c4891c9f1b02440478f8d1fca0dc47fe5323811a023c0b1815d038d3cb601580d1263a055c4098f2d043a058c98f837312b53cb601580d1263a055c046808f038e057498f888786ea242a409c02b01a2055c7968887263a4c8c0ae8813263e2512409cf2d110e00ac068932302b2048c0ab908f1262243c046808f0df2072c2c88597126e24e4264854510254c8e7968887011a023c0e3821d2643249c1bd88e2a63f1c2c392531d811a023c0af8165038d4c6e09288e2a633034c0638320a62f1c2c2ae87249e5b0e0c4714f039e5a06c47815315835606b4775531385e208fc13e5311888e0a543068ac2a61f44e4986d0c102754c2e1759304a613016c0574acd95aa2b341f98abc848b091412386e8a60f022416a8784a60b08dc13e5303891a0f54213916508a54c062f585d6a5ff041426052fd80d208c43a752fb82020f0c18e52f989220f543138426a5ef189c21252f5821a1fca979c08b091e20fa978c2e303ca43ca977c0eb01e23862976c0f7057602ba975c1f1033d4ba608092e783d6038a972c10125c707b407152e1895210ca963c2e9057225e611c82aa90d721ac42d496b80de4b1a4afc96b12be0fd44bc496b87ee0fc44b552df9fe6107a966c6830d12117a963c0730a55484e2b5844ca37f18cc14151bd8f321ddc04f513583b604340c9513385da0c72823c0e7007648242f684bd0352484a635c04b2379317604882f301c5316629886890cf92fce81d8ef08f171114271878b00f12fc608e83ad0b8e0eaa5f6c109021a3b723c5c78b0255179e2f381c304591fce03387f2978b076c0c9913302792e2e030803696ef180c5b9c7170dd12cc616a8233055e0a82596c4950c3e1082592c0e1019e09f4591c01f01012c3e0f7811702ad284e28884a70865284625092cc93ef07c417983a893e7177c41a880d087213aa4f8c2c5064f03dc057431f864e033418f48418b3a02a40e746258c4a2104543865b17c921063328657150118965f78a850cbe2f8a274c7070e1a13a4312837906ea0ddc42089f1142627dc6358b1293e30ddc1ba837906e61b544f68b09171e23562cb841490831c1c38684e90c4a0dcc1bc837506ee210438587090daa23545c98b8b13da2d8458485a707264444439883925c6166c4f88b8891ab0ddc1ba837906d6235450889de91ab0dac1b9837906ea0ddc4208c6b13f627cc4f485a707264444439883911aa0f340fe85e10a7a27ba46ac31713fa193c4e6484197322c6c6358a008c4b13a438687070c4a2c3c1c1838111aa21045108c6b1661) (ReplayFast.packedGroup 6 0x38fc71c8e1305ca03a4798451381b6035c064806d0bb618fc28688a7120e38f471d84c3097a118428985670ba2166426784fd08d210144ba8e388a2701b471d80711c5e38f40398e37005200642ab85130872188c71a841126ea4dda4c5c7f521e2419c879800b027925d603680711c5e01cc71b8d811243188c4d989be920f229c2ed863f00e601b44838eb502ee3b42453c5db0a1a18fc06d80d700e601c4037806d0a6a15242a1853d1eb626344ce89bf0a5625d445385d50e324b0449089071d2a09a446549078a1a241c4c549f388723b324c5d3810c7e143406d80c900e201b40bb8ed91d32130c25e84390c46118476484691daa36044df89f3136610144c5538180da18fc75c80711d1e143401480190872188c75984f30ace10447ef937793e6262a97ac5f90c2926ce328865d13654ac601280190b32167409b527b8dc61b7429750dd810e4372931c7fd0f713de61719158920f15242a1898d0266241c1c1889a9eb715242a1853d133a263438a88a69117036c06b80c900e6408c2618f610bae1c54445463f8c7e3de406d80c900e61104224844702ee38347ad901e8c7f110431f4f5b897a1c0c9c04d8187aa123406d80d70c3a3d842eb85d50a0215a47ad84268c7f036c06480731b0212f4381844727023d0a31dc63f0dba18ea8f0c5992561427601480190dde1bb42088d7e9ef301cc7bc84411e793de67bc817101b60324039909d1bf2403421d84bd0e064e04803509d80e6143406d80d70192152421f85430a7a1114807898d133a400c25e846908f625d4929918ca0271124220900c9ef301bc03681891ef21434039856709e63e86223844120053de62208f1f8a02036c064807300de3d747d084bd01da3de47c5810d109a419c3b5901300ee00ec0208f1f08fe400a809c07300e20a3c7e24f798e06036c06484bd00e637dc41080731bee1c124b1c1b112c53c167828f79035e3c32782c1b103563c127ffc79302753f7e38a93749fb7115c33d4f6f80520064347868d081d3d8638793849eb745942264c4187aa11324d0c6270d45266e0ed92f49043035c0129033034115be26484e5101620842b781ab0fb6465a4bac711114d25a62c6873092cb259470c81af1ca925960d881ab1c2d258e04f91e10255257600a800524f5255e45e8655135525462ae85d692931c1c39149298d1a184a491c04100f20fec3d98766923f131c84e491b862e0f32488c37512510d9e38683670e4520de1e892629067094473e450d8a1a20dc4198720921b243429b854312c924364b48539132523fe29e85431172229c45b488b81b6035c039806f0bae222c2ea48a780e601bc266852e9067036c06b870b106520de41b836b0a1a24440388fdd00de3dbc47f890d106e036406b8369051e229c19c891b2039244628688ff122201bc0398f6d00e23d6c4868623051e46744614911906e0dac038807311fe141c7ed850d121a20dc06c80d706d2244445383392036246e1d889178e0e1c82488c07100e60a3c7ed490d80e601bc0368ed91ca6141c76948ff906e0dac037850d00e614ac4a6837b11e120de286883700de01cc29580712026403c7b08fcb0a0e1c94384870d1167266c48b82691171222e26a852e906f036c06b8725263e20ce38385d68e0b036c06484bd21161c0e06d80c909861a3c25e450d906e14d403980710ac61574381836b0e3e0da4459850d10664ddc31f87050d3226844c986ff270d1c16382807300e218fc34c888b12ba0dec486488ba70e25441bd88f8906701cc038891b122e248c48f86fd0c7e177c34c8c411065143630e850c8e0715742b1853525b63ccc3818911123d1c0e41b8f3325b6035c06d855d0bae14d406c938d11160ec47ff88ff12921c0c20e938e929325d41c7894891ff255c1c789c29117035c41b80db0aba175c9c685630a6a1c8c378870927164e3c445841d1356262c2ef88350792203410e8fdf1132049447f488b8ac614d44b189690bbe20d41e4880d043a3f7c445812511d14e3e4d089931336177c419902b0c3e1cda9c5c387271e4e4420e89a12716264a9c8c9c3271626aa9c7c975271625a29c6c073201d4e2e3789389a26e1cea9c3c737226f44dc439538580e601c4357863ea7072034275538188f61cc2457c8af06f622829bfce6b051a39b2922c0d9019249127cbc28f052e3e5a9bec2b906394dee2c887309c6338c41478f38a6f3424c272496d85160a1c7d748378e0e1c8c2ae85630e0e14d406d80c900e601c41b5836911664de4286d37b12da26ac4c5899b123e131c38285df106a20dc406881709ca10e4286537ba6f619544b2537b8caa25a44b185df098e20dc40b909d12920dec47449119222246c48b881512254de631f86af09854dde4ab837b11fd4dd6039807126e522ce0398071117a22e445988b7098e177c41a8837101a205c83c909d07ea230c45f93738bf218f27f5c07300da3ad41458fea902b131c84e85df102a20ca937c1d724dd4dc616b9288a6df0b5c13347518ea209ba9b6c591039d4dae1e88437083d4da6118936785ca09ba9b2c59b09ed4d8e0108029005e00d481484faa0cb41942175361895210ba9afc6010d054d7635c935b8c0218da9acc47526af0f6422f5355821606bc0ca53538e261d1a9a8c2db01d643ca9a7c57b07594d362e383aca697)))) (q (q (ReplayFast.packedGroup 6 0x3d7490d8892918f26a43348663118d26a64e386671195255e02188f981d2258a45ec8bd117f01b40378182917b01b4039806f1c9a17b42f98ed30a0a3b4245dc8bd0e06036c06484c3097a01b40398eb500de393447c8ed10a0222ec2b389571196197432888bf11861014991495780e601b40388e950cd2195414689bf1d561b3431d48bb80e601b406d80c9098601bc72688f91da201c474a8d4b0a1a1c7c2b185a10b46169c4ab93751176195414689c31d561b343a248bb8e0a22ea4abc07100e601b474a80290032009c20882631d8a3a1c144860d117d22f6289806d00e63ad409189571352198445e49578e06036c06484bd00e601b40378e4d11f23b4428089570ace38d62cc840525aa13f24abc71f26ea255a47cc5050a7a150428689ac8a2701cc036851311f23abc7f58e3502ee38da71ac06d087238d27f8c623051a0b5c0789289084e003c00a936e9fd73abc47c807300da3faa71ac1771c693fae4ba8eb49edf388c766c73101b603242418ecd097d3d8603980710e2a18f27aec0db019212fc34688929e8f01bc0368e4b8872392a7a2c33910953d0e8ee80769e7f1c542994eaf888e3aba78fc2b501413ae62f987029d5f110447c851300e6400c0bb8f429c7710342b084bc9c7338ec2f78e389c77036c06484bd08f638e247cc8f91c733d6c6f8c9070e6123e62898029003213c423d840c91171b9c37085328a27036c06480290032222c28988f91be211ec2068593097937c6039806d1be23ad422290029be310fc21b8eb291f3144c445807300da3cfc75c900d11f210ec8034513911600a401280190a2616542cb8593081a37c409b8e3a9be3009400c813700e601b46f88e37088a3d0a6f8c43f086e38d2289c88b0a2616844b580db019201bc03684bd08f616642ce8e391c7637c40c1836b20a938ee039806d1c763d1c21d8f449c73222c06d80c9256212f26f8c90d1e3e25fa445ce39088238e40398071111611247ec488b9c7201cc037888b117311247b5488b911638e403988b91fe237c47b048b99c720a2c289888b11723d742d0896b1d5e01cc8098f469ebf03bc14582d7107e1fcc3b2800300ed3d76220844901b6032425e807300e201bc0318ff51ed63f644d580ef03c60a2c16b846908fe408479192f300763b263b28076917338e4039888b0a2616844b5807100de3b248068f5f1f923fb4285828b11713b2603985130b4225ac038806f087e3d747e28feb1d5f141445c4e3980e601b471c8eb5087a3ae271ccf6f1116144c2d0896b213a3abc0b7843d00e601bc0368e389d5f036c06484bd00e601c4037806d00c63abc7688e511d32124c0f184390c460a34764846908fe3b54713885901d64dc28c9cd4f0e614276289909d1edd43b621e84431d8942762d0901382de17d27b7c07300da404a445c07300da222c7b790139c6e34d471d84371ec238d27b7c88b1ede10ec21f909d1ec23d127b7c07308923d1a71cce4d1cea14142ee89929117036c064807300de01b44458f6f1d6a3ae46a2843724223acc71c84c29edf01cc8094e399eb641140c4488b9116144a4d5c4470892407a445c0731116241c71c84411c1a1114701488b8b421cc40b785f50e05144e44584410a2518fe11a82668a27144c31f888b135601cc2f28f6f1c1a111c7b0901e9fbf0b748764f6f8892222a7b0c7311eb7036c064847d1ede12fa7a4c287245d3c7e2a08539131926ae0398449204526262ca840c9117144c31f888b01b60324039806d131212fc4d5843d0886352c7628f6f208526ae06480db097e17940368d4f00e63b443988f6f13553b3600c92c51c571a4439849898a2618fc44589891c7238aa71fc3a91d7938e6039806d1a9e352c21b8d489c5b26ac7684e2b8d12410a4d9c28526dd2626289863f111611f4483904292ef0754105495f8d6e1d1a483c02900321bbc376841091f300a400c847b09ea1032445c06d00e63b4c21e8ed88c7f144c31f806d111617a40bb8eba9127257c4bb83f31311222e289863f111610ec03985e91125222e289863f0bd2222a453c02900321044349840c912705dc807488b8bde158444581772011222e01480190822464c20645138a2614344d688f91126222c289863f120e143403688a702ee25d621c8eb2914f26b427988a70acd241e2868073005200640bb8fa109e6159c7ef84109127224c44585130a1a26b403689850a8e241c4ba89ab88723b224bac5130a1a26b44c2854700da241c76c888b00520064206846100da036c06484c308d23b54038806d1d32360431189aa920f110444548a78ca2229a445c5130a1a26b431f807300da224c4c28547111605dc2b381711e3e3ad2445c50d135a222c47cc6511355224e289863f0266224c1c188f890f74e0c42e463f8a2618fc03680731c6e3d2406d80d7019211247a385e90a1a26b426186510cba26ac4d48f611fbe175a31fc4410c7e21ec28685598e161564390487b8c7e01b40388e2f1c7a144c43d89ad0c46229e32e89ab1fbe26a243dc06f00da17b42ad81828c7f01b471e806f1c5638cc289863f1c5a05f471d85070bda264a31fc06d1c7a01bc0fe81830bd201b471e851301b6035c286887b1326175c2e88567083a133c2c689ab09fa1ccc037806d1c5607540388e2f01b6032403184c3097a1b0c357846908fe) (ReplayFast.packedGroup 6 0x11bc0564895861601b444a88b912e92256036806f1172391c0388e8f1a8a0c2c06d80c91b361184234847b1d6e12341ea88950986387c3ca89bf03c63aec9088d811d4a188c14688c29c3f1ff422749bf917201b4031851300e23a3c0378e471a8a231c70f8d9b08c20c2c2348eb7091a0f541358e6f112a042409e85010a163aec382905a84d7010c042810903aa270c07487750ee2438c3aa883f04d604ea44ac8950a26048c037806d137d366e289812301b60324037806d097a22544dfc5f3030d231e7ad80db019211fc25e88c70e6122e6220830a87df078c1f6c50b02790c2e039830b07da3e8471c83ee912313c439843ef8a2601bc1f6806d0246061a1f6c3ed061601cc1f78eb9112211247fa48919d7239d448383ed0a260c2c45c807301b603244488d9b241522e645c812300e63bec78b844901de036c06b80c900e601c40318fd9137e408416b90fd077e1d943b38773208e3b348114f1780520064786c46920763c16960840c9df711247914ecd83c64bca45cc07300de22e275cc17d07d93abe15a809c9ceb0fb4185807302fa26aa6d9c3f50a72407a4dfc0ef00e601c40378f6b1fb2406414582d722e10fbe6d983ef137d36ce75c8d9b80e63d6c4d549bf81b648341e18731114f035c064859d22a1224623f89aa87df01cc48388a687db0c2c289807311220fbc7cf83ed137e0b146cd80c9003202b40398dc301b61cc42cb84bc9b3726fc16280731b8646a24dfc073019200644df80ae87db01cc0378f53021201c47cd803d00c600a400c8f0d010a039c73a8d9b0eea027404f82ad08c236cc7c9913f04621d9c3a990bb07da04ac7d284e10819366e0398f0d01ce01c47cd803d1b3539d603980d7004a06a473a4d9b8ed20a3c03b43ef8a2601cc448830b01ae00941f781a91b3639d60cf8f049b37144c185889100e60fbc0d480711f3643f43b687d505ae0a2c07780c9003202ac156837f061126fe223847f1f490fbe039806f1ea604240388f9b21fa1d943b390bb0ee603bc01e8063025613844df8fa507e20fbc04f8e371e1a3e748958f9325fa022c43b846f1f4d26fe039802900321034230847f013e3c3245dc4e10255226e1bd8204912b144c091806f00da0602448c89103aa01bc03981d91eda0c2c289806d024622542f48182912b01bc03980711eae03b401e80db019212f42308447051e3da403b847f0ece3bec3b989c291230c2c28980ed007a036c06b80c900e6009444d84bd0e06118444888bb112a1cc42ce858f08f60684782844701b2035c039806f1e423da47c889c30212469c3ba901521c6495a44ac12300e601bc376872d120e366c7018d67039e04240d8896307ea225245dc0db01921c0c25e807308fe120439888a7888e380a448c0db019212f418580730a2601c44488f1708fe111c7eb489180de01cc0388f570212378406d80c9097a118438180ed007a06c44e189630eea1ddc27090e322f21ec44268fd9040e14042b3850d0b461cc4382859d1121226e1858513137e1ebc44d88a70ed203b401e807300e201bc45d8f571bc204248bc8dd31fb122ee076806d024601bc89f88bb0306374e2f78ecc917701cc00c802724da374a44dc30b0a2603b401e87af0ed201dc091806f00da499445d81830aca19a444d4db3803246e24dfc5db061603b410388bb81ae06a401280730a260c2c4538f050342162c0d888bb1eb6111c79048bb80e6359c39848a7835606a403980d70192009400c80ad0b2a11fc45381a11176380c76648bb81920064056846f0b2a01cc22288bb0db238342f485809177032400c80ad0b2a3b32453c0731b663b32185c07300da144c0378d4b1d6a393408488bb114e3b444df8e7503aa04f487187af061617bc75780e91edd3abe2f785db00da01cc0378e4d03aa352c10381b11edd0c2e036807300de39342898eb5117626fc73a81d5021204f43cd87d520ce1e5403680731cea036c06484bd0e06130c3618eaf0616010c0258e2308fe3b12185c4610ee601b4039806f1c9a04240388e9500c6270c711847f1d8a11bc1858ecf1d3e0f4c71b430b8192006405582ad00e201cc0368e951fd60aec7438eab050a0b5c078830a938706c44e14feb8192006415e80aa9d5f11843b9806d00e601bc7268e75021201c474a812300c6006401381a91082271c711847f08de3b14767804b07a6022c00b82311d0e486c1324e37811208d43a949c78086270e074809e937f01cc03688a702fa3b424c6c71906c5229e036807301ae03240148019131a13842a184e30a8e3b1420689bf1386229c2ca822d06d626b24e1c06d00de14d485149bf931a1384014801900e601b42718ec5081a1674453c8a700e601b46a58730931b01b4039806f0a6a048c06b8025131a26fc71189c31cc606840db8182938701b40398123131a26fc7118d4b019200644e180ad01561a5c8d449c380da01cc0378e4d0212076c09e8795217626fc7118535024606a4095804b00923b1474381830192452403680731a9645a24dfc06d00e601bc7268109137e398c0ed91c9135126fe06b80250759263629a807300de4b044bf852b0b4216d42868985930a15244c649a9808606bc09549898f1a1e8a463c0290032164c4c448bd836247ba45dc8bb00da01cc28981230052006445e85610aca231c259840d1d8a)) (q (ReplayFast.packedGroup 6 0x37c631387509ba712ac17a80e29b37129c2889280924b0dec1ba892491af23f434583750702235a6c0c7230e4218e431b82f70682129c28892810c2e240e11b827a91fb23f4342890291fb228c343865b11f9350e1cf935298ff0bac1404abb80620074131477d8efa000400792de945f0f0c11649f3846e09fa4e3c45f23c526fe372863c936717ec3438614935b4b3433e49a187a2108a4ced1f30315265e07c80b092bb0abc8c8475192ba1d424c9c4ab03f21d0c2ea4985846a4d024bfc05d026d25ae32b864b18f525962c984f88e031c0437b86fd1a6123fe32c88fe92c71c5c2fc8636929b2534325866515892536564864f19e124865d28cc3024a28ba489c7190a460d7a486c8ff19d6199456148ff8cce198c57a48f987ee0fd455d48938076224a478c11f269d237603680f320b9231e8628140917f03cc93042618472098245ec4cf0b0522e6302803691672f94450c37518fd22561eb90389127039c89d488f83e20d0c08b8157214205ac1d684d5269a1c442944879875e48e41d44843894615f42ea4703863a1a4419245138b2e38aa1abc63b0c6e0d5c38a815686170bac13e40db8c4e4d9a031c30b00c6036c220806f00da10f472840db8616110428980db019212f4031806f00da144c1858703108611ec725484380da01bc69b8730906716740e7456f83623aba289c30b088201bc0368063061634dc9268f5b1e8d13c60db80ac890306dc0d044738d261bb4817441b808622f220cc231136509ae343840e80c720cc2898895061622e4240841902fa15bc0148019082215842b1855704d6210c20784610212036c06b806d00c6223c7128e19011612341ea847303aa387407882d71132106c28587fd1c5213c4226484380e201b44478e1a84d70064014840f08c21044270810900e201b4021826b11f239aa135c043012a0064014840f08c2036c06b80c900da018c1358e77098612343618879114239b4977889303c6076c0f08e791caa39c42eb88b30e661d0c42189a11cf5228603980710d9a18ec490487985ae0b9473686cd1cf515be43c890707d605f4450846108f6101445f80430a6a0424038806d118e39ac74b80e90add231e021809500da018c1358e6d1cee4bbc16b848d07aa224c0f181db03c239e472a8e710bd214342b3850111661fc43118426916700943b988a7813e06a4975489380c609ac0218095010a042403680250eb6106c19c87731ce2027c0d492eb12c909ae021808502120754074826b138521e60be810901b6035c038806d00c6223c4508e251c32386c230808b091a0f540ea84731c3a03c416b88990836140428587fd1c52113443bc5e909e315a42e84473914211ec48388be8833006424080290832103c3438833081a13c443b4419890211c4239887684d71dd43b990e3083604f4061841904d521de6f884808d9f15f40d04481917220cc44a817d0a26042418580db019201c403680630d9e21dc24088a703aa21e425e846108de10e47498ea91c420b5c07881b1138e1dcc20d487982fa21dc45381090bb617a42b088b307a2012c43c88930dda3d74926487983aa01b4230846f10f202e424988bd1c5121e6038806d00c621e4746826b1c3921e60ea810900e201b407888bd1c3621e471448b383aa01c40368e931d523b2c16b80f10a16124c3f948a780da10e47394481861620cc45c88770d9e22540be851302120364038806d00c6009c2408e771d2e3b1c75681d507a2012c07882d708361dcc3a98e3704623a8474482ab055a0af49388e249133075407887f289030c2c1ea848d112a20cc45c88770d9e05f428980db0192120444c84bd08c210e4459489982fa01b42f785e90ac222640ea81e31cf1226644c8731091a1a2445348b380e201b40318e931ce609ac71048a780e201b47ae8e931ce63aa4765850b1fe12266036872b0dda3524244889289031234084807100da12042f48dd31aa234ec69f8d4310f3078c28580f105ae1fca240c0db019212f4381848100da22cc39848779132022c0368877090211bc2418d4d0e6121de06d80c900da12f443b85611ba621e41f88d489133021403684391c41106e3ca841b0efd208619b89f68837106c09e46cf917220cc44a830b0d9e144a382c1b101d247b2367c17d01b60324039807100da22cc45386cf0d9a18ec4f988c70bde1c1425e88210b3a12044b2861f1131231e03688b3117f4844453c0db019212fc26188a7116f17bc82948b388723522453c0d901920c82450c0db019200a400c8e3a911f241c463456f9386258c24683d50eea1dc43c690e30f3e1fec1f7856f0899220e280884c90fb22dc43e8125114120ce18584410a26220c1858507112a048c45388330bda4cd410f896b129a0dfc447483381b60324038806d0032009c25e88bf121a264c4bf85490b3213e44ce84ff0dbe0da48ce840511e2098c47f88b31066265a45fc07300de14ac8f085a10a1a26142a185471359229e09188be9107144c091806f00da060c0368d4f00e23a6444a830b0a26036c06489bf097a1c0c45383bf1d821cc419c8365043a16644898883024a2372453c06d0616032428989bf01b612f44538703232526fe08480d7019201b401280190bb617b44b58ed903c6124c28583ef0f3a087c418888f0b5a15a40d08e67035e15ac7138ed512eb) (q (ReplayFast.packedGroup 6 0x19947a38a74a7bb2e041b98b94a7b70dd455353d986f64f5e1ba8a96a7ab0a3414b8e8ea7a7442c3d553d18b2e1cc29e7c46d0e614f3610f85f4a7971c5431c53c98c8a195c5f453c7819a032c1d853c587ae10c29e1c65d0cbe195c56353c185da0ec2574c66115d14efe06785d8896b12d425680e2a77b41f41e653bb8e2a1ba445cc603117121ae379886aa7731abc99992010da14ede3fd8770a75b191432f8aeca5e312742e84f6b818a20742d64b1b9ed64eb42e84a6784a2299a537ca6f07024bc2537ca6f16354cf62ce933ca76b0dac4a553b38e124ec61b48722a75f04cc2b184f8a75b42142558f6aa757128c2e851af80e646ba9d4c03509bd4e565d2837b19214c069ca9301170d4e561bd9394a74f48dc21a53a58a5a14bc25385d4a7470fac49453a18c26018412e539f819e175a9cec0df097936062fc8d80a4b7038417a925b0ba21d2a9cdc70f0e8d4e6626b86e8a72f42ec3f852a78a864a9c83c539586fa2c2a9c9c3f10a86424e849911ca7230dac4a4528d82fa4a329c7c3f120f14e362d085de8c2f17e430b538b8d1a4bd2404c68d0c351196232880910211be637c876322391316262871c931b053c4c64f35803e00d42064cc5829e208a5b9c6ed0bf22dca59acb350ca2194c55e4b35998a19a456b4b0d966a2c324f6c9ed1785308e6118543181d335666a8ca0961b2c341be8b8899c7338c5d58bdf0a862f0a671cce31e6a15245ce4ce39746151c5dd4cd58a92322a609cc130a8e302a65fce250301208e6718cd5197e208a671d38d2716338a9c6ccff1a1e1504660538b8a76151c6664d17885a18ea671cce30a72345a411cd030a7a3322265c4cb0b46208a9c3c4a3094a49629c2d3830cc6199453b5383950a19a45d453818cca194c5f4523f811e48fa9bbc2e31e9142f609590bd040d24163768904a6e31a4c309536786d61ca29a8c5a3104640929a7c22107954d3609992dea6931b7c2768720a68b18f431c84a90859425e29b9096a6831a4c8195071899a41c2055c05701554cf634791caa2230e3c88850718aaa41c299bc2eb0da1181638b86050dd14cd6129825114d94bde37186df25ed4c5e32e8aaaa6030e0459952fd87022ce2533c25314cd4bde13b8640a5e3093c54452ef8d1a4c8a905c7150dd127b61c08b5093c7278c4f64a6184a6094453049eda41627b24f1c37b0706278a4f2c38313c9279e1c189e6a5d30e045aa4b1797260df458b52df843a073a96ac27b0c814b360308410a5631c2c37452ad8daa1b5c31b52a38a163bd2416c82d0fed29be1288a6ea53f007c88a501f8e12407a39bc5a70e6d27e61c289f8a5031b7c3a4527d8c361854203929ea4ef20e42d385dea4e30dec4fc52618e32053c29652598e0e1d124f1c38113c527b64ef837d13d948e61f29344a45f041418e520b86fe482a59ac37b07022cd24f2c38113c9483636f8582a4170e14584520980b202b28f9c0f9015947b65e18383147947761bd8a26a3931a6436850978b4e425a8dfc3f720ed46e638a8636a36b14ec520488587060dd4442487f90fe0de447051ab82b214aa896c7090c8140c6334865115e13c7e78f8383225927be1bc89ee945328a481851a981be0ec2790cf2106f60dd461751a786f6464e1ba8c3ca2f3089477f482390464a8a7d3c3751f4d45c61b98b7ea2a345445c14b8f96f60dcc5c7515186e62e5a61fc375187d45261bd8c3586ea30d2638c37518e144ee5bc83731719447e10e83caa1fb06340e5433586520cd2867c37b1945428e37f838f0e71427610780e293eb0de44fa50718e1614a282ec70f0c8141564fd837f1725411e0f78117034128a61c1837b145140c64ff837f172d40862fc900ca03f0dac39146fb8df61a6c39b4a578706295a809c105064940363848636a00f16942d38cfc997f14fc2a48cbea00713643744ff5829214ca7f8c35103013fae17387b69faf00841314fa786f630fa7d2c99d03113e8618a82d09f3f3e7c1ba837b18613e7e5ba837317113e761b98b8490d721ac38e4f9b84b618627c9cd871afa1cd46c44f9183ce038a7c7c383142d23a603188e89edf150c2a28cea9e4728347914f6d86ea31924fecb8106f227f27b5c7070e913da6088813699ab150c2a2853719a93d760f3822c941b0dec1c1837514193d6e5be837913f13c8e7a98f229eaf151429b8bce9ea70dfc1b989ea9e8f0dcc5394f4386da37e279ac5430a8a2eaa791c9ed06f22dba790cb8706e62dc278fc9ef06f22dc278bc0ed1e853bfe2cb93369df703a492c4ed583ba433a3e2c1dd0f8915be078856e883703a420d4ecd8e563cd275cc08526a13abe03492f09d5b03b41034bf183f22fc2754c1e324ed3a8616f8f8e9d130b8c88f4e7b81de41c2517c101145d237604688dc9353042c4d44045808a3c7a4d5c441135539de0ef93489ceb125497b45e783da179a739c2ed25d139c60f69300978b04345e24e6f808649c214fc2df053d21a607888689cdb1234433486583ca2192430c2e110c12166035885890af00ec42b484383e6210a367c1f30d9d270e02189c29cd71a2c93e4e678e163bfa72ac2f9237d392e1c790949c8f07e48d54e3b83da482271cc68d127d38de07c91b490a7019c429484981ce2122713c687255923c60f988f09c4b013c99e4e2186d64c5a70cc2f12061) (ReplayFast.packedGroup 6 0x400a7d3c5911f4d4e6634a9398a5a7163496950c385ce430a798c08b1e611d6e033875a9317019c4c54d818e123602875c62721d6036aa19c1d527f150c63de876b00ee0014137499b810e266aa17c053213150b618a830f01c550ae08283cca8531a349dcd3b91e31509e2b28724a84b017c20649658206443a359c56112c9088e3598222a5cb0bbc972542387460e8407145e18406178284ac5a521293e860528fa0a84302340498488a83f023c04985869c5b26ac7165023a046110476c541d891e15ac620541b96a64682a0cc14706bd505e36f86e1024103ce07980aea82b17f42018612993b327430d54138ab649eaa08c7a10ecd18c631886e8a81f0894932540d83f20ebaa05c4990979305638b863c9813302460a5409899e134c1d640298052166c48253998bfe096430a4c0b8bf21a349618c0aa41f079c1d64e39865e0eb25d0cc4906ea2e82014c0290b3a2412014c68d00524af25dbc5ff274124fe066920e805300a42fd89288e031c649cc4029976e164471c80291c721a34206825b127d1bd638086f480530f640148e26a80f0dcc58350038b6a4b627f0c6a70cf93eb638a9002934b3f844d28faca573024c95c540596a64cbaa01c0c701a60c729e5c63b27964182a00c6690ca22bf27d3c19d1f4d4cbe26a932e9a2f4f2c68b53ff85d20bbc33e4e399c722412863c2e9055538e62ce859b1c713e8e2fd861527fa3e8a477c68d11dd3f9e06e90c69c733f9c71c53a18d1a18525dbc68d0dda4f4434686ed24761a343768731043a2eda942c6e504764e825dbcbb7250a1a3418b82cd07960bcc48d859d06ca0ecc0658cfe9fcf1a342fd92c31fcd4e760f883aca50b167471c868d250a04c412e80350bfe103430952858b22167471c8bb7038e216c1d691c981964e7242dc03125091ce6379909b10b640ac8e48738a7fb018430952b987b200da637c49908bd316e6378c4b0a8e316a637c54525712ca61c08b2897ab2f541ba8c6ea7f7002c41f53f9821204f29fbc0ed04090f961f2845e9ffb01649624c138bf63ff2604cc130a9230229dfc0cb277d4fd60a78cad256e4fce17b827ca7e306dc0dd818aa7d7129c21753d78dda4dea5dbd3eb00b24f5c5db868d04ba17fc3094fe78bf61a3471386810472429273dced91fce3fdc73d8fdca7af1a3437693d10152029434693d727d72edc40453e589b20482607c19b0b05302e3538e26981330246058545181d4f7e3298b46a7af0b0467f53938e2e2d4c3744d3187162fd2618c03d00f12a56679865315952a361bb8aa695172a545548389157125b66988a8b15190a161428e8312da3eaa5c4cb8906ea30c295cc54918894a765dd837518b5468638c9002976f2edc5a850a58d021ab41554b3f9686151459f4fa38bf61a04894861496a70cb47d14b5180b646825a5cb4b16a6150c5a84b2986ea2ca2841c1470305401e26a93e0850b0a148414ffda7be19f27d1c32f006d3d7e24e84bc9a630e3c1c98a969a0b0be413e4bb78dda1a345db82c127a202940548cff897a127c3684cf9893a175a65ec0691ebd32c68038cfe993b10342fe8614976f016c0548bb6850b0a441428e8e976f1a3437686150bfa48ec2064b038e32136419786e880531a2c37693df055217ec01491cb0b36184c959907527620cc49f540298d161bb491d802890f721ec1b9837b14e521ee9eb8a7480531a2c376802927a21aac35393df05520a9c2fd86130c2a4acc15e92b91ffa4b1c83a83eb160612f40658103253a17541d681c7024621ec64e8d05193a0db41bd90a5176e2f7c5e18bd517563e8c9c9487b8de621ea64ecc9d19612eb6629837517552c0e5d68b0319f219546984bad997a0dec5d68669151107360e781cd041e0eb295cc27d00c210341eb92c70a6a41d41f590a9097a032c08185d5075a308c0e3836d0662048c37486f107b621ec59aca8706f62ada43dc71d10f62cd2852c14f24c214ac26b842e9ffb323c1bd8ce299ab052c0c14cad8e324292652c6e706b5308e95c856697f30e2c1c78bf8982b308c60a4c8f991e325c65285431961323e66a85470a8a323a64eccad193932f665e8cb90ca232627d1cbd50b562f3a682cffd1fda0ee47d140298bf61a2c014861499ff33fc2d58d04a1073ef44b68ea4987f0cc48a7477d80d61df25cbcb9706f60dcc5c14b97987e2e5a600cc3107263002656ccad0b4a32c27a3c14b03f500a601493df057a096c15480910bf61bb434586131e8e4f94384908327df044c08a86e8a10700cc9f793f1210607329f7c59b27dd4fc60198025023e40a40e693ef8b3a10329f6c68b23954fae27486e8a7d3464c33293d6a7ab166c27c817d039d4dd60f685d6a13b086c84e48af83d60eba014d3df258e096c154809127ca00a401b806d00e24dd4384871706da22bc1edd3d51f7a0a3c75240298d1617ec9ef8091054e19dc9f286b90c261bb4014840107b61a2c9f484bb20864f829f4c4bb097e032c77f53e7875a071a9f2d3df054e4f8e24f86c0a7631c349d853e18b2216029efc5fb0dda1a2c34084a50c260f649ee937b08bd4f763459032993b32746568ca52726325a3e2c2350f894f661d78358a34f02940e54eff8426038c0528efe9f4f13742c14d19871629ca37ac6f51a313d1e7a391a71f4e19949ec4c8986ea32227a3d3dd22a2))))) (q (q (q (ReplayFast.packedGroup 6 0x1cb410b85c10be934ae37586ef19922eac0928a329a071cb410b81f90be917362e692329a032afc2de86d50db2519c0714cdf9a263dbc6904bcf8a8e2f3a661c6ed0dd61bbc642ccdf1ede330a5e7c5491a192b8637686ef23092b4684e80e303e6531255fc6d50db207b40f4852c94ab1b5436c814d0a5a07b40c145bd8daa1b6403780730a5d14a629484e31a0114a6375821b0a5216f45708547157d16f62de86eb1eda2f3a2dec6ed0a8e197c66745298dd61bbc5688d02843714d4680821b0b7a151c2a285291a02232e53b812513a514a609186d50db2232c297806f1582087c396923f0dda2b0c9e186450a522b12465c72d1582087c2fa81cf0a4653f22dec21b0dda1bac57a85bd15f6191c56445bd8dd614d46808a87024a276c46588cd02461bb4564854311fe2bbc57f821f0a51086e29a85bd1a02192432f86610cb6086a4b8cbeb06ea321210dc1230dae1b54375872b12e22eac4b98cf119ea04945198529041e086c52a91b90da218e4215915c94ab1ac44b245298e5a1bac0e78e250316060c0a7814d06da1cac07c8529085641f407186b10da114a636b86d50db214a431b863d093a1ac478345bd9a02048c37686eb0dde16f42a38543089223fc5f28d211a56049452a821f24ca3894259840b1a9116f637686eb19d614d468081230e5a1bb437785450ca619942de93cd0a46337c490821f039e53f67128182a79b14d439686ed0dde337c9e689208b7b14d4091872d0dda1b5c36a86ef0db214bc294806f03ee337c673892119d2053c2de86370c7a087c0e786b101f23c1a680c6ed0dd61bbc68094fd1a2619a466154fd8dd61bbc32f86611991340637686eb0dde2b5456c865d15792b4637686ef1a02197c568544f8096513aa7dc72d0db20354a0f85d0a9f31a2c300867ca9ab1a1435494d50da153de8bf8c7f0da153d630086b70cf953ce08886cea9e30294168523b8dde48eaa77c51120c153b617b934a8c831ba432094e9848253a2a75c6b70c6d473600f91cca9d30bdc1a5827aa9cf1a5485554e58d2a18526c0d0851b024962a71c599080a13daa0dd41b006d4b9625592e4a9c312ac2519268a9bf1c3c35b8638a9bb13541f24e4d80ca019c0358e4ca9b7019407782d50189536611b8f50a27b5274148913ca9af51b41cf9353078a089c11149698dde25a2a6ad2592402421285ec10903aa42f2a69c58b0b2e0682079c04f01e54a8626692a0a9a33f942c985532987017c27b507fa0ee131c83f4f758c023f82780d4c31eea3c02a67c6930c35533623780572589532e08881150b0553262cd84fca98f1a9c93454c58e5a0722a61c1b11e0153060d881ab1df932e61718272994b1b7c6524c07997230ec1c98c069be312546f8524987864922a5fc49b086552f6a5e829305123ef2a5ecfaf051a3eaaa5dd4230e914c6e2af87209ab34c6c6d281b11ab14c6e0d781ab1ab53c267848ee2a3bf477c3604931a63624c2797d0391e4f00840404f099e4e06b47974f019e1206ac7804f75835e3dd2697cb1d1a5e2bd457f864315f552e657a8a8704a629b2a5bc24d049e2f9258ed4b729722bcc3258af0960b2c145b3824d16392c16128824f160952e6322865715f152de329865f0cca3492697cd2f1a56193c6934d2f8c92196c69754b58cc234aa783cf0701c5527601f949ca9670a5c03f54b1807e01e2a57c28b286152b6140827d068e0902a55c03b013952a6086813ca483164c92054a7821a0652a52c2450555528e0f8924e9d9f3b4c2b58ecea6af128c9ab54a187ba103aa4fc24510bd44f689e8308a93b0a4403b549b820a12faa4cc5070a95525e1ea848d0841525601d8078a927032c06f84bea923046c0ab426b80660074344826a8f873b9c77087c31dc943be7758edb1dba3b8c8778ee4987f00d40198c3ea233075488c813aa91f0b54186548d80a6098c12e948b8d2a184aa44c23f05e209ea688cd1f1a221514693548789420f7c21a5485a5121084a41c00f002a099aa23c687288d520624b86a4a8ff1a44165547d88ae4a0aa3dc58b0b72160a8bfc2f9050116de2db84990b010996030917f04c951e69a2827704b951de2c891caa8eb128c22f54738b5a06543d08828a8e3180431c46ab89321aac33d546f8d5619f2883c4b7220d51b610a839d0789117622e8580a8d7018495c52cf88de4b3aa1bc53b286d51a62b58f7ca8cf49e424d8528a1cb079c047810321c951960f3819e802f0f4c0268016a19707ac865514d80ca4532a31c03d021606ac0768195282201e2a30c1e30a0a4fe2a2fc49326d5517607f806d03f24512a2dc3df18b2180421a545981220bc40715457891a0f5420f54558216074c0ca5225888a118c91242478556091c33d54538bba07647565451822e1b3a3c5c03d0f1547160f191c4a89f0f4421b84e307f151364e1927310a5512e07f85e91ebd512607c849908de02b4010845ea88f17ec33e54458d521b42a21c6a90cf922f62c688bca88303bc03d52958fea419c09e5001a002189c7fd49118b364a52474c8e900c62442a1fcfc5287b142c7e5543b80e201bc37286dd06bd50e634883170da150de84d92bf10b950d63198d048adf010c2b74ea183ba3a827f0c6851fc14ebe2cd93ae91bb07e446e4f5386f63d4a022c0eb0089179e07a85e69cdf03a473750038b16) (ReplayFast.packedGroup 6 0x31c0698f07051e2314195808f07623d3c0328093011a020c04d8f831f023bf47a68f7f091e1104073850b05be1d74a2b409b913a034c06883b1051e008c06a80c71e0e024c04d8fd11f9e15ac2208966918b034c06883b10122023c7dd8fd501363e1244ec367214d21661478297052a3ea2422c89d0706242a415c08d0122023c7bd8f11035a06bc7ca816f1e6d025e7cd80968f5342a4a46455592160dec4ad44e78dc226fa1b0cee10c1a3bb204cc093011e1b7c04c8e66831f175c04cc58b0b0d025e04b80c70036020204bc4e70132025c0c785551396187c3118733066e034c046801b012200b4047894904fa098c73e8e8b1cb2386c74e823305661ea47488ea106c20a7a3d4c73306861d0c721882b1d3515564e0894106ce2112273c099012e034c06884e7138227144a08367075e25641c580d3003600b413e88c504c63a441448e8489cf026404b818f0c46139c32488cd01a603440168367075e09f446888ad12fa3a42273c0d301a200b44dc89bb12760d9c1d78955071609f47484099812e063c42c85550132188c4e086230e46139c3d4484586e625623d4c95906e6250204cc0d3005a0a0c06a80d10122023c7458e5901321b041d98e91264a026e1b88927121e0e3c4a3409981a600b414180931d2e12340468e1b011e39640488e8b00d6034474e861f138219fc34586890e42236c4bd83b30f52026c04c8ed51d211556069802d0506024c04887330aaa23dc7458e971d3a12341ea861f05c21a944da8845243243c44de8659084115562aa88f78c4626d431188f68aab15544da88f792de198446247a9811e3964085810d1c5e057c721455581a600b414185550656390a2aac0d3005a0a0c0498e9707aa12340478e5901223a2c39980d501a204340ed882b1d361d0c74883710aaa14042838e990bd217442b481990f522014229455581223a2c0478e591d220dc4017801b125a191c21e84391372266474c8e930aaa1042415c08f1cb2076c0498e9707aa1234017801b0a1615ac2d9882b105243c43fe841f089a10e4230840f1d252166069802d0506034401588590e0e1c444e08157133e188c30f8e431d3a142c39e8e9a90b31b74400c0d501a6024c04888f6812f034c068889f012e200438b83b29003180431e8097113e3a1c39189b9119a19844b94197835a081a04bc89f031e01ac049808d01060244047894527660cac7248e231e9e21647208e151c8a394c727856b09260f5422982df0ad60dc44018801100a1f2c3cc87871cee065c04b8011053d22d606a80d10baa15642ec4859a7663ccc1958e4903c218740358093011a020c048808f10b23b5c7148e691d4612341b882df116a1fc487887a121e644d407481af1cf205bc71e48b581263b5c1ea848d005e006c21384210a0e10e48118ecb0ac6104242cc7090c3a024c017801b0926142c42c88b5084e0f4476384111f0e4c6c8388990916b023c0498e65021a1fd483383ee90b31874046808f10b21fc43d088b5134e385c1b8810d1ced22d642c87f5103a419c285849303c202440478e5b021a15ac9a388b5072616ca4d3c61d10b243c424981e100d603540698083011e0b7c4d390f301d63974795863b0d9a477a724c61d0126023c75f8e611c4639244d38ec29c471c247118e3f8bd21c82711c09301aa0344063808f231a17542c784bc934f076c086850b252a21624bec01b005a098c048808f0716255447388b104a225f24a2c90b1372006c048802d011e2514466826304a23a144bece5706e239fa45ac091011e396c7228ea310b245ac73b489f8e1e1804a75418f916a227c75a818f0e5e47ea0c7ce3f031e1c3c9ad87431c45063e71f8e95283e269c0478e6301223a7c4be8945031e0dc475e4e9581a6034436f86e326b618f4711874321713a1e06980d12171063e06980d1128a0ebc0c78fe3113938fe0478e630126547a711c08f1cc6024474f8ebd06e2251244fc7090e46023406980c7003602440168e3f06ce098c743889f240a0b2244fc08d1c46024474f82b32806227c1498eaa9c7f187427380d3005a09ec74a801b2a32024474f82891c7e43e47ef4e3f81223a7c11a808f1cc6023471180d301a20acc14f8e3e916b547476286490c8e22d2762c0d3003600b4a8d88c0939726e432488cc92fb272c4dc80d501a2024c017801b011e26c4767918d0baa163c7c3897d0826263c1fb8ec49d9f023c73180931da63b3c2d389a7133e13542c4551f8b0a3b3c4d3551d918a034c00d802d2a3709f474a82892a33098c743527d8d2649f2a8bc03500660cc2a8ac69123954af634a92bc9f37024404991e299471a542048f9a969f0dec1c08ca3062e2d3aa89c6ed2a111d7e15d875ea0df14b4253852e885707ac36b86d51ec25454071842b2a2641baa8ac6d70daa0bdc17d8638a0df1b5436c906ea64b4c943695513a3fe18da9e4d3c917c2192c5f155118212078c09e550f8afa4162138c231050e09c2a86cd1304a22b62a85c5b527395426160825eaa0f0bbc8ba550581da01e2166c6ed00a6098c11c825f0e5638948cd82cc9a1b1fbc40c4ad38dda1bbc6868ad304a22eea8b6d16d28ad540e23780f9093212faa80c2250be953fe3b989c2a9fb076420d4a2d9982049451654678bb613029e6c475082546e607c847f24fd3dbe0f093f89edb)) (q (ReplayFast.packedGroup 6 0x480461187b6918b1bb437782cf121e4b32424d31326160b3a3dbc6d50dd61bbc36c852f104638342208d4e84371bac1b68df71bea11048548d448137028436b86d50dd60c4418b86cd04360db46fa8ae10ba6007c04d421b8dae1a4436689370622008c42886cd043601cc05086d70daa0c6434882ad0f6e352457085d3112a053c030805f277218e4167892d14a91ede188802310a2126c19b80a1118a2254830842d1aca381442487b7121d231622481d1066e086c050831906220ab42808155121624c40a0484988920c4401188510936086c0508319055a48a40f8890b1262212486b8db08f6f0ae4224831100462144366821b01421b5c36a83190d220ab43a387b71c1638442e988950c72055449647b78daa1d1c01d80e7010a0194011885103a20cdc37686ef092225043db80c50f0e11843ef87e3081647447038dd11bfe17a414a8e0921861cd446249418daa1d1c17382e51bfe38046ef88950a3224b2050c447014124ee24b886c859b126c28c814b085a00bc42840a18dd60c5c21c80a106da37dc10d8d448143110c21c86d70daa1b6c34880a11a963834366817f059a38940b4863706be4c4c16740a1866e008c36b83110d221b34428893b0296028448c493b8dae24de15d867c921f00d40108ecc909300ec07381d101be1bb4377840b07ae2b84230842d00c2017c42485010eea4fe43b48d75052a01da485c0d10dae1b546cf8d991b361b342e98ae112161d1431c801f00c2017c13d890f1add24c6833876b0892086c37586ef062e0ab449b89310582242c6e88d991c0e00fc14a893b00ee159c07682171b8124ee156844904361bac18b8139127624dc19b893106da242c6fa493ba0ce1dac3cd882f0fc21e543ac821b062e0ab4224893712620aec160890b1bd23744703803f04660a54366851100ee095c7058e0901da191c8618dc103d637fa49bd0670ed61e543b986eb01ce00ec04e8077035219a4514493181a201cc36b86d506321a441568d651ad2174c57086cd277218e4030892d059d02860e88501043624c40a080a1088e34ca498c4471a6d028602383eb04361bb43778319055a1e543b9869f01420fc41f98b4f17790286050884901d234ec10b91d08d3f1e6c41787950ee61cb434882ad0d86118424480a110921b3450880b70172354c30e869e925b522419b931303a2024448789270a02156c8e8846112622b8402f8d351aaa24b46b749319aca35246cc892d909249cc0a049278dae2466830867a921f0cdc0e886eb0dde10ac44a85671aca366410b891888571b5436d855b0a224744230890f085605f41ae490f82460cdc0c08341121e35746998d6d1aae356c6b58d63052a125c1738735119e21b2487c043121e51340d88d371b1e0a54449490f9b9234ec6e38dbf00ca039c24b8fea84371b5c36a831906221a4415682cd1c4a020402882cf0036008402a890f1aca35fc3668851246a40e40a6863904363664a448e07066e05ec48cd2751b81243e156831106321a4471282cd059e110c04080210036014471286d70daa1b344289235207207440a6863929120cdc0518d691b0a2afc6cf92751b89028e04080212072140401c801d00a2389439686d50db605fc0bd855b06ba073c8e892eb08c235ec6ac890f0eea028c6b0490fa1c64fe46ca490b80b62b82350c2e10d4123ee38486a728e123de009841e91cf239c14782891d05239e7d582951d1d23062b28720916322c470e828d1c3522c614782971e2515d628686850dd61cc482188b111821c820d1c1f30aea068a471cf9726fd21660bf8858918b2bdc3238aca91831274409855d0b1e47242eb46e19c621b841468e2e90b3231442c88c1118a216474048db871e34c2468cc1718c20e2465348cd98ce306c1c48caa919329d45308ab0918b0a4c14a82891d1923061468e7c916b1a149ff86ad0da122c638586df093a417c2eb91c903e651f2452c37f06e6283a44ecc9306f62e9a438c8712239222608687750ee21ddc871879f0f62435c8a38192910f03f4422c0550101204e2b2855d0b9d2006961840a8ae711c42b993568a1b245c48a86a929aa49642d085e90a19008e011932100460dcc1ba88e680474c94011475d899a482a04cc6911025008e0118f9b01310cae195853b0a8a2652195c9830a7e261a06ac08d0122480a04cc099118219944db40999192008e011875d1f3624544dc89c90c86270435b809880470cac011802f0056006c01680d50c02419206ac0d5018e024c04888011fc24884260482ba8420fac9bc475d804600bc015801b005a419406a802f004610b438490868dc30a3c14b8f388aab0234015801b011e04dc0b781ca8657008c06a802f06561564216432b8aaa3f8c422409b84f618e204cc09301224d7a04bc6e10dca18da041c08d01223ca2011c097110e4ec444e802311620dec452402391c622741478083122e034c06883a9004603540638f07011a023c2b1817702fa071c04c8f5311110266046808f105623ec7b88f0906e224c2041c083116a026406880d50126023c04d85870b162544390409b916a026406a80d109aa38fc2eb40838126023c04185850b16163c06380d50979020e44e802301a2035406380d31e0e0a3c46283b10126024404780831ef63ee47db856b126e253c1c489188107227401180d101aa) (q (ReplayFast.packedGroup 6 0x51400c8333120e0aec046836f06320c4418b82ad1bce08cc6bd896f035206dc10f820f1b5a1edc0858df902ca25f46f9829f0f4a481a4becd951b5a379c36a86db0d860ea41d7833706be1ccc86b807122ba1e6c111848b105e1a846fe496f8dde051400c8333120e35ec496c09b0141241e0e0892086670dbc14a8dbd01da0dbc00c82bb1bce08cc01f8319055a01dc3b3875904ae0954496890703520ccc0dd8dad03a60dec8934333866635ea496c60d08fe37d2483d27f0c1a37d243cc09b00f9086e6d58d931b7603b48a1401981361a441b78249059e0514377831906220c5c156821b120e21e409b801900be24b40738857292a1d944b792eb130606b44be8dc0930725f46d8496f81ce0194366896f12fb1bb414a860d12f72ac41bd8a8092df02146ff8e0b1b82075c17381ad107e36c424b91831c1124b63768d65052a1834558837f13a921e601f872d0dd606a40e588571ab61b340768079052a1d943b587930f6221e46b181d7040e35842ed836d02ee057419b8d691aae09440a048799ada024436b86d503e2214443c86371ace460c30f88c2920f024437586ef02e205bc0ac892d120e06a410f88571ad2340441149078dde04dc00c8906925b1b5436d835d291236546b08df31bba039c19c9376920f07ac4968c5c8437026c1b78065028a1b541888317055a086c6aa86cd010a039c42b94951b1206a43b28295120e35cc71d87451b0e125c4b78d7103be20fc17390cb1af925be36a8e3b0e8a4bac7c98aca920f06a404281ad1ae24bac6be81d705ce20fc94384971b061b3c6c3421b81361a441b78249059e1cb415689070436073c050490b8dae1b5431b890a84370c5c375836d0d9a024436b86d506320c44348817d1a02086c42886371092242a10dc6cd0dae1b5434881eb0436212433d90610c6d241e6b08857035202823ecc06108250dbe1b782b912dd0dbe4b9890700ca0c6418883170d220ab41678d5d01220214073803b013601e41b788570eca06a436687d91c76376c6e88dd908c6125c6ea84992302363c0f1883f05ce0b946e78dcb03d601c462e492180ae04da050c6ed0dde34ac490865f0141256602d86ed0dde25624b9c2bb12df1b5c34886cd0cf9241e1888317120e03b40738db7222e356a4adc05f026d25661ec93cc920f1b5c34886cd120e25646db49078fb2026c36686d70daa0c4418b8691120e18e431b80710936231436b891903a20ab4280895b222e08dc427926d066e055401c805d00f21d943c981411b3244e43b287670f261dcc0a08d6f1cde355a4adc50103a237444ad9489066e05546c7814112cf430489c495b8dae19f2483c6cd0dae1a4448393130cf9242e37686eb121633c4562865f19cd241e36686910dae026c4838959857219f24a7ca83128f0dd455149079bb6372c310828f15891f6637686ef0fb2102a462c6ed06321a448b09163011a3c2a3ecc09b0d220ab4230847f118a0ae41b78d5c828b1bb43758319062e00740838abb120e051408781110fb20db40b7812d066e251c6c78da71b6e076c86b80ed20ce1dac04d9495261e35746e8847f0159251e019801d0dda1bbc2088907007e0c5c37587d906da0cdc0a2816f0222043c3768abb128e256414a894e928f03b44a34959920e1bb4988494f9b62450c6cc49478dda36dc9888dc08fb305140878907062e0c643ec8025005645844a780750622251c0c4494f825a24b6258822c8fb3037c0a2810f022236b43768abb1b9a241c01883110fb207e46fd8907004a00ac1888031028a043c3768abb1b9a04446d687d91ce636f40768d9503b6041c019894f0eca1dac3c9892d07de04f40d68df70a02358421a82bb1ee924b60ed90670f321ec409e923103291f666ca86d50db60d746f9827b1bba0a1c1188e88828b241c03a86ed1576041c36d86eb0db20c5c49681d1028a04840f3818106da0cdc3ec8d751b1e36dc01e813b12ab03b44a8d0670ed6250604d80788fb30c44018892d0db61b640a2812103e21b5418b86eb120e01d40f3818106da0d8c13e861d066e07cc083803f0d9a026c3ec876512811f660e887d90f2620ec09d8da31b2e430c6d0492d925a0c44012802b128e45824a7c09b2961251e012802b0daa1bac37786d910a245d42588ff50acd24b6496890700ea1bb455d8107062e375c01f8931066e051c0c38d9f126e251609d90670ed6026c4a0c29500f924de19b80bf016a07847a48e010682378a498c6eb1e8524b64838075004a00ac36a86d90a6a24b452a814920de4582496c535120e01d4012802b06320c4448780e30db61b640a2812103ce060a487c6eb0dde12c441147b78a52094637586ef04a21edc29b853f17851ede12886eb0f6e2b4a128c6ed0dd6243c569853b1a420944577490f8dda1bac37785370a7e5432483c319120e0074040490b921618843118e0e9217379430f8de0920f0c5c04d89068d3f1a7c69949078dda2aec69e801d00661bbc2088d490c1a4e52465c6eb06da35123dbc53b17bd086e36a86db02960d8a050c8cb1579026e18b80a10136086c36b86d50db61a4436686370f6e380c21e84411c0e35240bf8e2502d221241af47b78dae026c36a86cd0c6e0c5c050821b0dda1bbc18c8691120e102c85484af08fe12cc42488c50122458c0a586d50db61bac37786d906c6) (ReplayFast.packedGroup 6 0x1b6c6ca835d0a0e14140f58df71bf6028e25388c4813701240b9816d1b79012600c8319062e012419b88cb017e0c5c02483370dd60db40fe872d1af6026c0e7892c81430f44596409b862e012419b80191c4a232a024c14502ba006436b86d506220c5c3668049013618dc1408169068a351204dc51906660b34465404981361b340a2815d00e207f400c86ed0daa1b6c18c8311062e0ab4024849b118a03440e880a30e8e083c128904915c2232c6a98d3d1a8e35241ae860d02ee33b469a873501422b446a842518daa1d1c36d82ad003e008413d827d20720d740bf81770ab634d48e880a1015210aa107d17b222e094469b8d3300ba49d469a40a380e2126c46281d100320c641888317055a083c00f827b0682028c01090390a0200e40e88019063234dc0c0855b0282015c02f869f23a1083e82488cb06823512024c09b0d9a05140ae807100321b5c36a86db0db20c6418886910c6e4c2c424931304fa0a04046801f045e01241ae92010a6602046a98d371a96354430f850b19a101260bf81771a6e352c7268d3d1a8234d402480890212214c3ca875307a20f546a489591a9905160ae81fd041e09c40a2818500a241220a2c257076e1b3403881450dae0c4418b89310296008c462885106ae2c921dbc6eb0dde3314604427183fa09c40c4420f82ba07f400c81450e5a1bb437586ef062e0db41a28341041e34dc0c18d470aaa536469e83b70dde0ab415d89211a8206ec11987a51a710ede00c86cd1a9e1b5c36a8311062e1a44424863710a2249c37586ef1eda0edc647420f862e1bac1b6815d0dae1b54188869102e6083c6c286cd2152026c6bf80231c4a212431b827710a20ccca468f6d1aea1834661420f82e61bac18b815d06da0d041a282ad06de367c1078e0110a60aec16087951bda375c87b823305be0a821b7c6d70daa1a4429485010d9a0ccc31b8e2510910cce81c802120910946376917c82bb0064156815d1a7e37740b981671aee364493a8e251abd057600c815d04a209c40b58d4484e301bc18b80191196052c462814f121e353a128c15d02b6059c6bd81fd02ba0c5c0b4825702ce0c441288df884af01bc39685f5096207dc4624251855a1edc6e69117057235846f380e90362010c3bc421b83aa141c0a0415d81361b34485897300321cb436a86db0dd61bbc1888317055a05741b68363043634dc69992751a6a15540bb8d4f00e61b5c36a86d90d9a214490086391aa6340c9308d510c4214142ee8d1484371b5436b83190d9a126c31c8081004210ba107cd691b3e49d46c2415d80321b5436d8319062e0ab41af88cb1ac2365493a8d7b017f01440404019843603b410783170dd60db40ae834306820cdc00c82bb06de00fc0a282ad013652c43b287670f2643543ac82511e9209c405f82e5050e187411890b504ae364c31181410c1a37bc6f585011bd212a48dd42518dde364442990d71aee36a40dd89208437083c18b86eb06da05741a08333066e006415d836f007e36ec6dc8287216a43543b2887882bb0ccc18b86eb041e0db419b836f007e05740b58177043636fc6b98d8d03c204244a2421b8436083c375831702ba05ac1288d9705be075c076836f0466022436d86d506da0d8c0388019007e0ab404d94b1052a1d943b3914d22161d64245829f04ae23146c5860d03e636646d08959091e3672128c0ed06de086c119820f02ba05dc01f82ad04a235f416f809b29620a543b2876722161d6412ad11b06ea0952128c0ed06de0c5c375820f06da0cdc01f895110a5086e18b86eb041e0db40ae816b02ee0ccc19b801905760dbc01f8d931af236ec4aa885282bb0ccc18b86eb041e0db419b801905760dbc01f8075028a1bbc43e815d030624840dd8251052a086a128c01900ea1bac18b820f06660dbc15d836d10fa05740c186ef028a24840dd8337055a08cc48380ed04a1241e6df8d8d0f4a3692128c01900ea1bac18b820f06660dbc15d836d10fa05740c186ef028a24840dd8337007e09446cb8daf052a450a128c36f0466006403a86eb062e083c19981830dde051449081bb06da0cdc15682511b3e36d43d2c7a521ad09461b78233003201d419981830dde051449081bb007e0ab41288d8b053e1f1c3b4894084a3075c00c80750666060c3778145124206a41b7803f04a20a5478b425183ae0dbc18b86eb041e0db419b803f0bb609444a8814082bb0cdc0ae83451ae635e46be8d7701da0b7c7a4487d86660c5c375820f06da0cdc00c82bb06de01d4091818319aa01bc1a2814f118a243c6e28ded1bc603b416e8f4886670c5c375820f06da006415d808d06de051436a86db06320c44156816f02c60ccc10b821f120e21f41b184b122b921f636a86ef21960a5443e8e73126f170c91949079af235bc48394651ae1241e119833721ae1e543cd90f7216e0a7c49b4333841e1bac18b816302fa05bc1b6833700320aec1b78319055a0ccc6c28d791ade09441198907035206dc6b890d7178a1e6c1b890b7126f35f41a0923d1aed241e5178f5d03a207ac6b881411afa1e963ca90f7053d0cce10786eb062e058c0be836d066e006415d836f06320ab43db8ded1b3e08cc084893702761e5487b8333145e3d740f58db5053e3802199c2bb1bda1b5c1888691055a06dc6da829f1c02510c865420f8dde)))) (q (q (ReplayFast.packedGroup 6 0x384c6aa8d33006a090c11b823f02de3b8421a82950c6a21b41208491135a3bc2699c10d1a6a03747098d3709223bc469c8d329a771b141864d3987be074406f80dd01ae008c7098d5512060cdc9878eed00c2174c95c8b530c5a46842164d37821a021c0e880dd0f0134d606e8e13016e0b8417382db1dca3bac773823f03ea07c476d8edd258e34ce770803f052a450c698c33704f534ae03282e50c4234861338d15907e00147644c0f80e6008c0718c5d05a60bdc1768ee51dc63b9c11a8c0f04de1f043f191e8927707ac0fc8edf12763bd24d6c579135934064628e1292e708fc77282371dc200b40138d010c662e2c4b98eee9a03140401a8cc51dde142c2838ef51de633b60fc89c0998b12a421a4cc385aa32ae0828ee6994f07d40ab4c8785b20b9c6434c8f85aa0b84643cee71dee041424f915c98cf5224772470381fa0bac13e808105d601c4774834100aa3bb40bf8ef308863bac029861706c203f40118365064a1c0c64893b919da0e2c6264c6182024602616c071069e1ba48a7811b2052137a227c3d3089d20b677683d1105930a6793903c98370ce485a87c10ff2141c4d04c17888e10bc1eb8eec981f008c31186211dde46c477b4c098c3a0bc4772808905d63b9c17c8ef700ce0b4c983883f105e1eac60486c50d45302607080dd0e661cd477a85d70bb617b476f8c078772082a13ac1e100ce0ce460290f321fe1eec0088274980b002c00691d297fb0b4c17582ed1dc63bac11a833917f709d4862934697e33bdc07080cd092a125c7778ef5085218047ba89ad0b6a130a5e2c1d503ae3b6c1a88eea97172e2c07f8e12971718cc77780e5007e110414a807b0eca442c0828b311dcd2dbe1de8e46969f0b5415791a522792646280850b13212c9622084248ef311240778778869723c46aa823f1c321a2c1a58e55204e49a439893430b3a068a1a5cd5506952b4e90e8ee886974c4c38b834b0c5a1ba23acc50105ca03fc5698eef093609543108b1e84ab01b43dc87bd21ee1d648338141027a0ce40018bed1dd6023c8bd81f118ba3b840718ee505da09547734b1fa6d22bbe8bd8ee095c3004c00a813d218a09ba569c50101fe0b9431384950fee4be428b84271de23bb41e7849908d201542068fe509791fde3fa87f720ce42dc09e8ad1802209ba565c0ff157f45ec1448ee0957b01b407e80e2955f10fc2f48ef294ab06a40cf4a2f83ae0b6441f4a2981120b7c87949bd8a8227244de89cb82c63ba24e4c16b1dd115060b48540938b0b5c16e8ee722ce3b924e0c49f0e8617a42eb4541829e35540b085411dd60d341aa89bf1dde125442982fb1ded26f60c583431dd6150676f814f1de626f408280ff1dce384c0c583b9068a0d941b48ee305162adc5578541155526f60a7814b00de0cdc7798d550a36384c0c5834506920cfc77189bd1dde26fe91b9038937b02e4061848b087e123424a8ef11dee024c07182f505de3b947738235051609b44ddd0bf00fd26e677483451dc526de8a78b8a936b01c46aa949d00ee3b8401c8237008200dc8a78eec934f3ba44ccc3451db526560b28ef29323055c76d4987847e08dc16480fd05d648124c1c0ff164525f67728ee11dce0b24157829314d125ce8ff92a290a7124c4298ef492df4dac8548eec92b30d14774482d8c3e3bb41b08439165a20b43354955a53e02024a8c07d051e0a54771894592063b824a0d3a71ddd24c61a08ee8925b435c76e492780d21e1c1338805002a114a31fc0890c7d243e13990df21aa0004764490b81fe45ea483c1791dd1234e313849521e21eec210801501b5232e77988c582fe3ba2447c0f103b21e9243ec06d01fe21e601191fe90a71234778809328b921262348eec8f6f1a3c36847a58d8a188414682d70f4a00348fa826e8f4b0b5c0348267216208bc11a82ad10be3b923bcc76529651a7e03f8e128c1b456476d45559dd214860b3816b1c2610fc77942878a4207440e981d903ae3b7477a8eeb161e14742928d55050e53b47714287961e148c4478ee51dde059c709816b1de610fc28082871dee0bec299c74307650a1e1438e75000e3fca143c4950c4e08d404482e500de01a46aa90eb08420a2c14387f721e21fe47738ee1216e1dbc43083370a5243cc0b1883700f23b7c776803903a607640eb8edd1dea3bac0478117161e149428e83bd20c62fc48a780368a5303b4290c1631dbd146e0b38ee88a2f189c1e88495084d095611982af04a910ae1608b50876f02940e7436f8d1e4ca21abc09b06ee0df45b743339e02234a166cc07190e0e246164271985232d41c48c8084af095c60283931871095e1c7838b17f50946603838f07162ff2107c5170a1e1ba20b7c51b0a4209020aec5270dd105565a992b6829b05340c3414582aa1c6429640a38b22303a04dc37b07020dd458f404986e20a9200cc0190092026c69d814502de05f40b18d351a9e34dc29485070a0a352c6a880730145051600c8d45013701243758317028a0db46de809b02f624c204dc3170dd605141b680491b7a05846ca809b1af601b429485070a0a37dc6fd80a383da028a0a2c09b00da012436a86db028a05e40bf81671ae637146c6836f0a52141c28283631b86371c0fc80a2828b01246de814502f637e20a2c09b1af601246de806d0a5205840248dbd0daa) (ReplayFast.packedGroup 6 0x130c5f6856b0bb606641b9820a92e719dc772427387be0544771828f01be2844835861d04e63bb4020844700f61d9486a8fdf1dca180433b863884e7418450880df019611a48e484bf1fca1a14300880080930544771828f01be032c05c82731dee25bc77a8493091e3bbc7788049088e284477684690d4e12fa024c2731dee02e44b78ef509263bbc024876500fd25be0a88ee303a207dc0fc8edb1ef23baa139c0b90186054477181d1092e3bd40fb81f90c1a3baa024d0d50f26030c0a88ee3009218747ef826f04e63b94008896f1db60ce477581eb03f23b7c77a884d091e14048308ef092df07dc77a848f127719dc77840498f26442c05c81511dc6074449d8eeb00923bd40fb8f791db524ee0f581f503e207e476f8edb17da3bd4426848f0a02521c77840498172030c0a88ee303a2123c778860d03de3b7433b8ee5046a0122496c0f101de3b7c4838e1287db07440fa81f103f23b6c5f683ed1de90f0e16d8d3a863b03bca4e42c980fa111c2208eed0ba63bba0fdc1e903ce24b476d415183f605447098959078505460a881fb03d23b7c076806503ee3bd40f78edd03ea3bac18e81d10196037403b87650eda1da488587d5059209eca44822f046e3b94770895d14520a7c7738497055a0c84381c6cd1ded0b264ac81fa82a307ec06e80d701a2355401f80411dc23bb411b827d04f61c5c1a78151136d07ee18e8edb05923bdc3818e1303f624ec4b747a992623baa0fdcedb063a0744709896f01da07ec77987a90282419c3b5844900fd0b2618e8d4505921c0e462870285930b2476d81fd03f6060a164c237047e3b9418e80cb1dbe079c0f58edd1dd63ba41b892491dca3b8477382c9055e297a4b7cedf03d63bac0f68ef503ce3b7418e80dd12de09f413d8d450c3a0cdc77b90d7092e0b9c3cd8d370fc220bc0778bf292df3b7c0f58eeb03ce3b7418e80df01ba035c068823f1dca0dc484e8215139e0dfc54b41fb9c260c74076896f1dee351411b8ee1007e01dc3b2879303f607440f8897317da04f24b7ce1301da0c740e88d33127625bc0008003007e1d6c77082db05c22a7e77392c71dc925be18e893b01da07444b7807700164c324b7c065063a0744076893b2286436476e82e703e23baa3d4cef30a0a352477a47039db60f0c19b89071dbe0c740e88d55030a0d0419e83471dd61ea44c18d451dee1c0c1738ee701e21b141dc830d0fa2438c4df850102811ea648381851de63b6c1e183371dbe3bbc283821b0f2a1e6c3ce87a10fc21fe43d48ef5092625ba3d4c3c3068e0d0419b89071dbe0c740f98bed0f5208fc9898d4526b51ea60f98edd1dd63b941b8919f240e2a6c10185c1153d0f0e06e827b01962c8a18ec7a9063a0f0a4c3c79d0ff210923d4c0dd04f6007c065808107850c7618e82770e063b9c1498ee100a6098c2fc87a8863b032c06e930504fa0a0477082931dd23b9c1b2898706390f0e70980cb01ba0a5414b8ee11dd23b9c4819305068a0d0476d81fb1dbe0f0c97d832505723dd26a2d4351dde351c6a24d4983ee07e40f68edb03f63b7a6a3c0dd04f6052c76d8d470a163bd40fc81ed1dbe23140fd4d4781ba09ec0a58edb066e09f430e81d102821e7483387f90ed62314709844100fa001c2114d4581ba09f4a1a8eef04f60cdc30e81d11de610f40a58edb0a0e05043ce90670ff21dac21189a1000e3bb403e90a91c253506281945f0b6234fe40e87f49a67125424b84911dde3bd4a778ef097e7430c77349ad8a16109249dc3370196037413d9489046e3b94770808905c226b449d8b231c2526b619b80dd04f6260c0fd47c3801e3b94213861d262507ee70980ed1dd6074406e80d701a235540fd8ef70f8634fc14a8ee11dd208dc481930b1a660d1c19e83370c3a18ac77786e9088226b477a81f31dba2fb486b930f0f3a419c77687f90ed626dc03c84dd000e10842468bf29a7f1f0c0fd8ef71c2603b477581d101ba019469f8337109e3b8401f917f04f6522403b8633045e3b943b287691dde0b7c514910b09263bd40f980491db934fe0fd8ef71c2603b40e88d3f1dc200fc8a180771dba1d940f987931dea0504280850b1dde18cc9704d3f83f63bdc70980ed1dd634cc7778441135a01fc77a876503e634e63c9892c8f8707ec77b8e1301da3bac0e880df01ba3b9c16c83b9052e34d419b839721d21ccc3f087d524de464418682ad0d8638643608ee50c660dc477787c31dba26b40f98ef49a6b384c14b8eeb07720b6407689031dc200fc89e82af1dca40b48138eef0c3a19dc7968ef083f7384c0768eeb03a2037469a81fb1dba07cc77a87351a723b9c3628297072e21a419b87d112061da4a4e8ee09a73384c07681fb1dba07cc77a84971a6a3bac0e880dd01ae03440328d551a720a547708ee9046e240c4d6930b066e0d1c19e8eef0c5a1ba408f89b71dda44e498793fb0ec934e677a84971a720cdc4278ee110db21b469ed48901123b9269cceeb1dea1cd424b869901da074487487e1105e430c30e874b2616233c4368ee0872f03b41dc829723120e5a699c0dd0c664c124d6c0ed03a2032c06e84410a16124c3be82e705b20b7c77b8ee71dca1b34121c2b9064107ee69a81d11c26021c0fd8eef0c3e125422087571a6e0a5411b8ee083f707f409c818d03f6021c69a80df0d32)) (q (ReplayFast.packedGroup 6 0x3bac0c78ee906860a1a0c7c499022e3b7404382dd091618c477180690f0e20140c78ef10916021c16e80690f0e2014713830d0ad6127477a430d891600cc00e845308a20f4c230840f1dd9063e24584a9095612947778ef5061a3bc206bc6311dc601a408b8edd010e0b740ee80d70402063c24584a9095612943c38eef1dea3bc4402830d8ad6219a0c7c0d70402045c76e81dd0c623b8c043811b02320b7401580491aaa0c3430e92471dde1f144328ee5031e19dc77a8ef1092615ac493486585ba08d41b88fdf0f72211e87b82a48f8b0124146828f1dce2af4709418f8cea19dc35b86e90e2a063c432430d8056009402480e301ae080408b8edd0c623b8c08d811900661f4c18688471de10c3601980d7061a18d47778201022e3b7404382dd03ba18c477180690232046c01580250092038c3e98787100a0f5403480491aaa114c2b488650dd219d43e248658e7a14942ec430d81ae080408b8edd010e0b740ee86311dc601a40198119023600ac012804901c61f4c3c38805061a1e640838d551dea2194778856b1cee0dc477286750dd2114c1ea8eef0a4e3312432cedd108f01a433b87c58f8a3b923e9cd550fa63bd4249848f1dde3bc40aeccc50ce605723e9c0491aaa18d477787d3091a3bc23e9c865097219cc35486e90a4a175a31ac52319890c3601981190236035c08b8edd03ba021c16e86311dc601a410080c500560094024848b01c618d477a87d30f7a3554081917501fe3b7c7738e1307720a2c18686c3108e3bbc2468ef110ca18747ef897290cb1b04339873d0dd1211e6aa85ae8c6b35542498eef0b5f491c9b04201804a00ac02480e5221d035e08b8edd03ba18c477182dd020e009401580491dee035c07280e30936127424c8eef1dea3bc431387350ad618d42818ef30402211ca404201893a3bd424c8ef10ad602e43cc881d032a16bc10081651dbd18d697c8d3f10c9035e77b86350292045c76e808705ba07743188ee300d21ea43c2882f01ae3bd4310873505ba520206bc7a9006648ac7778ee90c623b8c3138069022e3b7404382dd03ba43cc3b490f102ce148406b8e128f53046408b8497092a124477a8eef1de241cca4346359dee18c47718069022e00cc31a86dd0e2a1c3c3d4849520723bba3d4c61d1dee3b740ee808705ba00c43c280c5105e1e643d886a50e6a3bd43d484a329c21a0c34582aa8f53077408380250056012407185d90bae15a42ed822903323b7c1c5820a8c6b046c08c8d550c021ba2318c95917f518b631686350dd10b76169803116460b7413d462b820a03fc7738e13088252ca16ecc871dee1ea47778b23020e00ac0248d55066e0cbc647861d0c561adc35c86312342046c26e8edb0bb23bd47548ef10cee0b747724c8f96460b4c018827c990f2c8c169803104f60b9c6478eea8f532c8c64387a9065e2c8c0198d5505ce0b7c77b8ee50c6619d48d08cc49a57009401580ff22ed323e4988b22990f2c8c1698bfb806209ea5f9cea91db518c631586309647009477189c585ca3bdc024849f13890b7664782dd1dc52c7e39f86750dd12afe3a286dd0cf52a7e0f2828706863baa54bc9cb1dbd25f638b82770c7125be19692f70c09232e172850b0c4e2fea463c49509223bbc778809310a10e5e3998edf03aa0cdc0638ee700923ba41a08eeb190e0e5a43ec1d5020e000c5f68a55224d20f61459440905b12a402482ef00462af2404c2ef221d1d663e090d50ff21d94210800700f91c0e17082a08cd7232c07f849d02a23bbc4838edf00da0124011843d01c619ac77380f10e0621f417c82f51dd63b8c77281d707722b2c3118fdf0f7a1eec3d887d10416523c2ed86c309851c0e77380ff1dde3bdc36290a922f63b84149882c8cd701b424e80ff0092008c0718eef22ba0bbc77186230c762b2c562415182a203fc7934151894e4fac0a8866b1dc50b2602482d305b60b22335c02300da012407f90a922f651648ae861706c225f2164cabd1dcd095619c88c7197105464838edf094e10b42918edb03aa14049f5861d00da012407f81511dee21f477580230672038c0a082f50f363b940fdd0b7130905464838edf1db60754565875881af01e400384208093054477180cb0092384c55f81fb1dce012470981511dc6032c164825501ae2c7c38142558092384c0a88ee301963c9c12a43ed8a36384a164c0491c26232c3e080491c26054477180cb21520204164802104a90b260248e1303f63b9c8cd883d1dda0d84221866b0d86035a12ac61d0c4640f477741fb82a23b8c16b828d0092384c0e880df019642a4040917b1dda0d840108ee10462035c4048ac30872110c7778ef3207205a481e85011db6187412a826e81af012470980cb0102008400e917b21520d8477680df01ae0344261949324fa2b0c579844311fe1594779404982a23b8c147804901da3b7c0f481e703d63b6c76e8eeb067207ec744879b20ce001485b876b0592187465c42738d9a130a024c04902a23b8c14781d104e63bbc3118441290a0b8c77583ed218201fa139c2731de2022c0a88ee3051e25bc77a804903a234ac77b8a97227244fc03b8eed1dc200142e9861d04ce4dbc16e8a9e952f022c0a88ee300d2074406f80cb0eca1dac3b4879f25e61ec475782d71dd63b9c0f581f503e21b3476f8edb1dba) (q (ReplayFast.packedGroup 6 0x18cca44851b04f50c361868e1309160fb401980250056012407f80e318ba0bec28dcbf120710c3628d848b027e0cdc015803100920c340668297051e3b9c8ae8ee2861b09ec186451b8a3602e4060848b07da187406b8edb05ba041c019807f085a140409e906728623b8c3198ef71a6618c228dc0330916041c06080d71db61d943c98451827a1404216442f8206060a1ccc0d71db60094015804907310fb60199234873348040828eeb22ba0ce4771430d851e3b8a09fc49b003a04fc8208e12827f0c347738033085a1364280842f01ae3b6c083813f0a223bd40f1814320ce24b430e80d71db60b746aa94af1dc618b4319811d1dee3b7424b899a827f0c34773892d006610b4779813f20ce1dac22494b2827f035c76d81070a0204fa186c0d71db6041c18682ef05d60bb41748ef71dc63bac7728621130a42dc3cd9256872b43144c2430d80560646024885082a7022406b8edb05ba041c018804903c2054c77381911dc60bac152875b118e3bdc319827c854b0bac14cc0311a61064606b8edb03c2022403382dd0672064424584a70952031477a8ef70fbe452a0aec7c50f7d054e06b8edb03c2022403382dd020e00cc0a98edd05323bc41528ee306720c340ae87dd21e60e541cc926f091e0ed43998edf1dea38ec0ce903e861b122c25384a9260e3bd41868ef6854b054c76e811f023a035c76d81e100ce00c46aa862d054a038424584a709520a0c9838ef51dee0cdc186c7e122950a966aa81531dba047408f862d006610ba14cc1531dba047c08e80331aaa128414c8ee30c5a10ba14cc4a10323035c76d81e105ba041c0198235067205743e382a482bb438c3dd8143236e26120a9c0d71db607841c38299020e06340ae81990ad206440a98ee3051a43ba0c8c4a709423bd42b58ef082a7022416e80d71db607840338299031a06440629067260e20bc019803102a63bdc186861d23cd0c3606b8edb03c20b740838033006210d4280829fa1fe0a1e19b827e82a70be431981528323035c01980310916064472a8633065e4f9421a419189163bdc24b84911dea3bc4a2d8c590dca41ca0aec0d71db6078414c808900ce0b7401987a30f321da487180c502363b8c0ae81910ba640f4776926b1c25064617c848b00662fc4216415d8916035c76d810700660094015804901c6040c6958edf085a220c7094153850610d419b8501268d046e3d387e10f961e8c3dd823506720a7c1368301233d035e16e81070066355408b811902363b7404380d70322054c77b82ef05f60bd417c8ee71dd63b94771892d06e201a4143830d1dde18d477a815d1de239dc24790d0861b035c0a98ef705de3b9c17c8ee3061a045c76e82fb1dd60bd47728371046a24b416e8ee902ce384c290807f0eca442c152430d85160fb2143c0d702a63bdc17c8ee305ea3b941778ee705f63bac08b8edd0c3a0a34432415381ae054c77382e905d63b94771830d0f72114430e82871fbd114618680d702a63b9c1758ee300d2045c76e8191010e0b743d4877f0a363ba42948e12861b045c76e80d702a63b9c1768eeb05d23b941b882eb1dc608d416e884682a7035c070811b023200cc0188d55061a3b8c2288eef0c5a10d40a9827e88a30c34771892d0a36384c24a82971dd2045c76e8191010e0b74018834504fe18742908756861b0a34496819101ae045c76e808705ba0c3477a84970b12384c31089071dbe01a449687850faa18fc77282f308a23baa20cc92d0c4e10644858ee08b13064403481171dba021c16e8785216e16247778d1501b5162606b80e10b1118c62248ef28b1300cc0a4842c861b00cc186849523b63bba186c92d061911463628868861b064403481171dba021c16e90f301ae0384019830d1dde1554469430d8a4610b20c8c0d701c2033408b8edd05ba009401580b50182077c0e981dd1dea3b7c77591ff120e39cc17b8ef71c263b9c771828b031e3bbc6f8843f1329063e0248c0e81af00940158049031e038c4ac830d1dde064477b803301ae125c8ed8ef481af045c76e81d308a2064477b802b004a01240c780e301ca18c47718069010e0b743c2882f01ae1a92228c1911dee18c43108ee281af045c76e81d30c623b8c0c88ef70e6618843188ee3022e3b7404382dd00560094024818f01c6039422880d710ce3baa186c1911dee114401580250092063c07180e50c623b8c08b8edd05ba189c24a89268323114401580250092063c07180e501ae3bac3188ee300d2045c76e80870236046416e80331aaa20745918ef115ce0c343e986e90cea0ecc772833702a608d485a87b90f7643dc3fe90f3054a06442c4430d8092035c1868eea95cf355402481190236035c7758b231de218749238ae71ddd2c8e339830d0dd12b9e228802b004a01240c780e301ca18c477181171dba0b742468927924e074c4acc1031dbd249e2aa948490cf454c86f481d80560094024818f01c6039406b8eeb0c623b8c03481171dba021c08d811905ba00cc6aa87330e7e1d0c3748ef503be19cc778848f0ad603143c3881d100a16cc28085898c02114c66283d51ddd1146015818f0c621f14771430d8e7e0d541d9418f831e18c477181170236080424e84990b120a1c76e84991de2127477a856b09363bdc31d8ee309363bbc3138ae6850f0a3c1f6418f81ae) (ReplayFast.packedGroup 6 0xbdc77581e10f0e201414c883f0f560384083804907720a943f9428781663bd410082f11dca022416e82eb1dce24b406b8edb00ce0bdc77581e10f0e201414c883f0f560384083803100920a1c76f83b9053e0a960f085010f06174214cc0971dba04fc77785690afa39b4778428784020bc4772808905ba0bac773892d01ae3b6c03382f71dd607843c3880501c202cc77a80971dba04fc77782870a02141c77985eb0506416477885691cd90a1e10082eb1dce24b406b8edb05ee3bac0f082f11dca022416e810700620a7a141c4a32a1d08060598ef502a6025c76e813f1dde035c76d82dd020e00940158031009249e424e8edf01c6075407f8e13040214042838ef30bd217442be8ef101161e02100c0b31dea025c76e813f1dde035c76d82dd020e1fcc3be808b08763bc4776857d2075054e012802b009203948a240b3806202cc771815305ee34c40598ee302a60bdc06b8edb03c604fc777850b012e3b7408f811d05ba041c0188d55238a1e743fc820121fe0224045800f1dca3bc4213861d050619e41a986e8840300c4143415381663b8c0188eeb02a608044968ee705d60a1e143861d04f908067758201027e3bbc08380d71db6054c8e2879d0ff2438c0598ee303c6142c04b8edd023a019c16e803121fe28a40078ee5084e0bc430e818d05063bdc1ae92b70e261cd44d14201827e3bbc08380d71db6054c8e2879d0ff2438c0598ee303c6142c03382dd040243fc51487c28403025c76e811f1aaa24b477382eb295a1874143415381663b8c1528ee7125a0cdc06b8edb03c604fc2d080971dba047c018827f04f63cfc60440b385323b9c09f8eef04023bdc313830b01ae3b6c0f1850b05ba01240a980b3180a09d419b83ec82a70a64773813f1dde080477b86270616035c76d804902a60a1c19b851a861704fc77780d71db6041c17482ed1dca3bac19c83952389080614c8ee701ae3b6c0f1813f1dde142c16e810705de0804185429981ae3b6c0f1813f1dde142c16e8107125a0a6477b830b831a1fca14cc92d01ae3b6c0f1813f1dde142c16e81998c4e0a3406d418d8112022c49d8ee482a7035c76d82dd03c604fc777850b020e1fca06dd2892906109a04bc0db012d046e0bf8e1281b7036c77b802500560124177915b01b6127c77b409781b63bdc24f8ee7125a035c76d81db05ba021c033818d0f0e20c404b8ee302a60ce477583370236036c77b80490a663bd41d9813f1dde035c76d850b01b63bdc0ed80331aaa1ccc2d985690ad63bc422f866d08d61cc20c6c0d71db6025c771815306723bac19b8ee70236036c77b813f1dde012424985331de9054e773811b012e3b8c09f8eef01ae3b6c012802b0092054c775818d0916214c07181031c26212c76f418d9dce054c775892d01b63bdc06b8edb03b6021c09f8eef05ba041c02490ff0a02142c2838ef513823bca0a9c11b125a025c771815301ae3b6c012802b0092122c07180ff0206384c7a28ede823724b406d8ef7012e3b8c06b818d282e3b6c0ed813f1dde0b74083804901c20bec17a8eeb1dca0ce41b8811b02a6066424985691dea1afc2ec910d09b2442206dc0971dc6035c76d81db010e04fc77782dd0c4e125406d830b1dce24b420c82991c260ce42948eea8617036c070813f1dde025c771862701ae3b6c0ed810700920ba41768ee51dd608d45fe83710672232c280850710c23bd477987b90f4221dc0cc40db827e3bbc04b8ee30c4e035c76d80490616036c49682871dce146e19c83ed95a63baa06dc13f1dde125404b8ee301ae3b6c0ed808700ce0b743c290b707da3b9c146841901b6345470943ed81ae3b6c04b8ee305323ba419c8eeb0616012490e4299827e0a64777430b827e3bbc24a80971dc6189c06b8edb03b6021c16e8107066e1d6c143c13f1dde035c76d8107004a00ac02480e501c6127424c8ef51d523bc204bc031012e0a1c496830b1dcd0a1e0c6809707da00c4143815288a312742f485d087db04fc77780d71db6009401580310092122c24a84931dee3bd417c896522ea0a0c071832f01fe048470984dd09b20e5c9df40978062025c186c2f7126209ea14cc49502a7035c76d808703b6031608382dd0eb5025e0c6813f1dde035c76d80250056012404b82f90402031424580e3020618ac08280ff1dbe1d94773879321ae0cdc69a40c581ae04fc0c6809705f2080476d81db010e3bbc03382dd020e00940158049107e03143b290670532471477a84ab0c56038a04bd417012e18dc3718120827f146c70983ed0c3a04fc19b80d71db60b7401980250056054c77183391dd63ba418680b503c607540ed8ef51dbe3b7425383bf13ee39cc7728ee7046a0a2c13790d50eca01fc21685110c610c360a98ee301ae3b6c09f83391dd60b741f6861d061a146c7098529066e012477484510b134874773445181ae3b6c28d8e1307da187416e8107006624b41458589095250c483384508b1324b418680d71db604fc19c8eeb0f4a3bda294c2ed05e63b9c772892d051618fa0a9c51b1c260c341f6813f066e035c76d8067006218cc88a948904f63bdc7738ee505ee1b1449682971dd607840a9930707121f54a47451b81ae00cc00e81510102033c216906b09b22314296430d8a360c34775451b87da04fc19b80d71db600cc01883391dc6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f48ae8acb1dc501a6011804900d23b8c0a88ee701fa45720a8c0691dc6260c12a81511de9095636280230592241c76f8255061a3baa12ac4970e6a21a4351883b0f9901a601182c9120e3b7c0a88ef503b2095477582871dce24b4362806910d10a1e0a88ef504aa3bac39a8023059201b402480fd22c63b947ef87c10fc6520212ac4970046241c76f8049111e3b9c1768abc80d301a4011806d004a1f443e687bb250e09bc9b48ef1045e3b841ef8053006d08c60b38eda840315040ab41fb83b23b7a0cec04922bd06365e283371dce24b4012804912623bac1dc818d1dd20d141a3833d1db626d443e930c831b3bac772808f1dba0dc44564141819a4c14770876d0faa063477581411db60d140ce41418eca063477580cd260a3b843b687d50f26033c6aa81e1033a0cdc1a3833d028214042838940833b409c772810312ba3b7a0c6c0cd260a3b8407280490682409c5a78ee482df0a2c49691a282a73b6c0f0860c828703b454b411f804624b4773804900ea04fc4288eef01da3b7c76d811f0a0e3bcc0be8ee8823f3b6c011892d1dce012403a813f10a23bbc22080b9016a02dc08f8ef522ea12740388ee30f8a188c57087f70841047e76d8023125a3b9c0248075027e21447778441017202d40a1811f135a01c43118ee2828711043fa87f920ce1dbc0a083ef066e000c4a8413f9c2624b477380b905de0bac1748ef71dc63b94310828f1fbe04fc77784410eb104fe70980ed1dbe272c76d892d1dce0bac77182ed1dd60ce414782ef1dee18841748ee51fbe43543b287bd20ce02d412a813b0a02000c03e8447112a3bb208fc04901ca008c4968ee710123bdc42880e31dde126408d83d51de1046e2208b2c81af012403894591dca1db43ea87651076019401180e322ba0be417b8ee71dee3bac49682970d8a124494383c307221a82062c1d925e5030e2ee8c068167041440440979dbe384c05c80c1018602cc03880971dc63b9c3668ee9018a3bac1478b6f066e1efa062c0731dde123477880b9018601c477180d90192122c6aa83391e923b8419082c30e62410c23584c08167008c02495070189025e04b804900e202cc77140c59dbe384c773809701720304245804901c6031477180d71dd60ee408f8337072e046c2ed928b2232082c36080030f5e18cc3b48eef0882541208dc3371dbe0ee470980970182122c0248d550bae175408d85011dba05043cd87e1233e3b9433a932f067a3ba208fce13012e34d208dc48b0092355408d85d681af3b7c70980c501ae3b8a08dc8431de21234777863302de09f206bc0490e86025c49883b2818b025c02480b390963d1419b85331dd5025e17c82fb1dc63d1477540258092355401580250066035c76d813f1dde025c76e811d023e02cc24584950926123477b8ef51de215f422f86730dd21cf481f88431dbe12d417c82ef05f63b8c7738eeb0cd63d1470940b3812e3b7406b8edb05ba041c012802b009202cc77a80c50236050c77b818d0956038c08191831dbe2264773414381663bd408d80971dba00940a191831dcd050e09f8eef04023b8c31380b31dea046c0a980c501ae3b6c16e802500560a3406d81d524f23b7a08dc0c504023b8c09f8eef01ae3b6c16e811b0286067477b862704ea3bac17682f31dce3b941468fdf0f821fe497c85171de240ec776414381c203141008ee301663bd409f8eef01ae3b6c08380b5125a3b9c1cc82ef05d2050c77b8ee50f36189c0fd419d818a080477180d71db60b7408382fb05ea3bac77281e1067245ba08dc0c504023b8c0598ef5012e3b7406b8edb05ba041c2be8ef10116046c0ce8ef705f63bac0f09156833b025c76e80b31dea15f47788569018a0804771813f1dde189c981411b81c203140598ef501ae3b6c08380b5125a3b9c1cc81430f2a1ff414c40c584023b8c0598ef5027e3bbc06b8edb009214042838ef3018a24b40a98ee701c217a41cc82ef05d2174477b8ee50c4e26149318298818b04fc77780d71db6141c779850101663bd404b8edd004a00ac06281d503c23b7c77592790bd603340708e7120b20e840ce8f5c818b0804771813f1dde0a7c77580c505da0bcc17d8ee71dca3bdc04482350c4e0a349b740c58a0203140c682871ded031606b8edb04023b8c0628ee9066e0a7c775813f1dde141c779806705ba01248798769054a08c42c4828b023508c61008ee3012e3b7406b8edb00ce0b74018863f04ce3b94118885f13ee3b8496382ad076a42cc77342a584d2107403f8d00818b035c76d850105ba041c062429f81ae3b6c28082011dc60b740838339018b031477b818d0eb5031606280d71db60b74083875b050f04fc77782011dc6189c34c80b31dea025c76e802500560124044808b12023b9477884a30afa038c9df867920b903161008ee301663bd404b8edd027e3bbc02480e1018a02240458ee51de20bd42be8ef70bb219e4313905d1201031606b80c51db508060598ef5027e3bbc06b8edb00ce0b74024820101c20bc417b82eb1dca3bac773808903c224b43c3880505320a7c76f82870a02141c2e885eb1de50a1e14f8edf120e384c143861d01ae3b6c033820105d63b9c49682dd05e23b9404482f71dd6078487990f1027e2c94777429f840202cc77a82f11dca022416e82eb1dce24b406b8edb00ce) (ReplayFast.packedGroup 6 0x38c17d80c2807300e4778808b1dee001c777849b00c601ec0698ee305ae01a4709828b125a019402486c50c42303c77580c31e624a1c86f838f0f9a0f0a061ceeb093601240f081e503ae3b6c77a8edf23ca148c82785ed1e32175a01cc0071dde284430e80d30092001c777807321ce01ec17f8ef701860bf477583df0126126c0318ee305ae24b40128d5520c241ac28082751db6147c29182450e9a00dc01c80c31dd6001c777906100c601ec49680d31dc60b5c28082751db6148c77a873503ca01a4709828b00ca233c86c40c3800e3bbc24d806300d2384c03d80d31dc60a2c0c74063800e3bbc039807b01a63b8c16b80691c260a2c49680490916018c0a98eeb18ba3b9406180d71dee174c776804100ee1d9486a86211fbd035e02480071dde01cc0618ef709223bc4873848b00f6034c77182d7125a01a4709828b00c6054c7758c5d17e24182061c0c31dea01ec0698ee305ae24b40348e130516018c0a98eeb000e3bbc0398878818701ec0698ee305ae24b40348e130516018c0a98eeb000e3bbc0398049092e123c77b8ef105f6439a031c0c1000e3bbc0348e1300f6034c771892d004a01244de81570a32148c7798ef5092e3bdc0118449233205bc77587af1dd2058c0618ede800f009402480d70182018c0038501137a055a06bc0d31dc6188c0348e1300f60a2c16b892d04a9001e031806f01ae12342498ef1000e3bd206bc07b01a63b8c16b80691c260a2c496862301b5001e24e80691c260124873800708762abc42484bc800f01ec0698ee305ae01a4709828b125a37c477b82f50c463b947ef87c121aa1fe43b28423000e20f2031c41700f6034c77182d700d2384c145892d00923b6c77480d70c3a018c77b849f0046110412a84931dea025c2f6814303223bac3a191ff0bae05f493d8f6083230a2c19c8cb90f7a43548338765267e000c41e41438a0e05f4779406381ae18740348e1300f6034c7718edb05ae0a2c49680491be212540cc843f00c618fc280850b1de63b9477a85e9093a41342eb8c5d1e31035e03d80d31dc60b5c0348e13051624b403280d71dee189c24a89011a41035e03d80d31dc60b5c0348e13051624b4311844121c23bc433b8ee513763f7a069c14305e23b9417c8ef700f624b40348e13052e1b1406987cf1dc1034e03d814305f23bdc36280691c260a5c1788071004a08dc069946b1dda111c5638f7514222b1430f8eee81a708dc03d80691c26050c17882f905a603840698071004a3bc406b926b1dda018401b83dd0d05050e038804921ce3bc40c881431ddd06460388049093606420a1c0710092050c77a849d0323008c071414380e201ec49680691c26012401180e3093e3bdc30f82db21c2050c774407b80f63b9a0a1ca9f03c63b6a09fc469097d047e174824281b30ba49be407b80d2384c01280490046036430e8231023e3b8c0ce930b02863b8401f849b1dde187c2208ef700f6129425587651de23bd43f794571dd2142c4cc8990823f036401180490c42188c77b8eef05de46ba06cc0691c2604fc0388ee3051e230c09f807300e201bc273811f01b21c5c1af83bd00e601c4922863a81b33ba409f811f00e601c431d80d900922dbc1de83b126660c9208fc0691c2601c4771828f00de047c77582e302a504fe01180691c2600940248d55027e0a3c14a8ee31dc23ba48ae884f046e0d1c1a2848b067a047c4db8eed093620dc777413f846a3bdc01180691c26012413381911dc618ec143916301c63b9409f82ed01123f7c77587bb21aa1d9403f80691c26111c2248eed1de6366c6998eaf1de9064613382351dee008c0348e13009245740c88eef0882126424e8ef11dea0f5408d87f90ede08044278ee1007e01f2100c0691c260f5408d87f90ede11040118717040201f20c8c2eb00460642133c02300920a4c771819d05d64c2c77081430532099a120c24104f90a660348e13088200fc245802500923cb403d8ef10eca128c3f78ef5084a26b44d38990852708d477b802300d2384c02482e5050e458c0718ee5027e3f7c86a876505263bbc24a8254852701a47098c1700d21a7a143c2e5004601a4709804901c2122c0a1825504cf2144777425588821d420a1c0691c26050c08f423580460a4a118c0691c260a3c14a8ee326163b82100c0691c2600946aa8003008200fc7768ee1109e08dc4db8337069e2fca034c06905323b9a034c0ff0462187412a8eef00d23bdc01189071dbe01b40128049125a127c85480e31dda0b4c17c82f505f610e41e88ee31dca3bac462828d011208d47ef81d71de6099c3e08c1b0ff23b6c2118501040108c607f82551dde0a1c771862300d23bdc01189071dbe01b402482991dce0a3424f90a901c63bb417a82fb08723b9477588c507723bcc5598c1b04620f1214cc0691dee008c0368293809202ca143c0691dee008c036804905f203fc887425581fe01a477b882d1dce12a401189071dbe01b402480e305a60be417a82fb1dc63b94775828d046a059c30e826f0f761f444ae8aee80d301a430e861f1dde059e07f8c2882a30b6c879406980d23bbc8548eed0872231477980ff22f60d843358ef50a063ba40b3852b19a2185c66740698936008c036802500d20544773828d05263b8c7708053046e00dc1eb83e32919054603480230092)) (q (ReplayFast.packedGroup 6 0x2fe4601416f82de190c3268ac282df2b1432c8af082d716ec05141638d123f6a0aec609001d054e02380e9035a46f40ca41518d220dba0a1c5cf03f23c62080c6a90e8d03de35691f681b731c45eb40d780ba014c0c340d3867a09dc8d089b681930e7c91340c38126128c97140bb83e64eaa04bc317078d01fe3488697097d01ee3428e27294219ea034c0710185018e29a8910809314ec8df403f8daa1cc2012c37716f500560fc85d6801f115c910400d8dca1b741ad400b85f64b9a003c0f700b202bc81990fa800b03c40a840038d1249a2000c003066e00147718001000e330c6334003800a3b8c0078edb00d2384c0068001000e0394012804900f63b9c16a82d900063b947758eef047e1104a59800b1a721d92005d2eb10be0eb42c883b6800b001c00080c91389000e00082d91dd60b5477282db1dee0b5c771893120590006003800502060004034800b1de23b7c00a8eef001e3b6c709803f1dc6000c3b2879321aa418450885010c3a2b44426400b801e3b6c0348491091e002a001cedf007e3b8c0078edb00d2384c03d80071dce000400a8eef01ca01dc03180031dda174c44a861d0a0252bc833884c807f00fc00380cd128a01a4709807b1dce00fc00380e5019a0124a4e876d0faa01fc772895d169e3baa03fc76d0faa1d9441d807b1dce00fc00080151dde001c0729027205a187477b86c5078621a41da8eeb278e1ccc34e403f800203040078edb000e039406780cd018e01a47098337007e0574771403f866e005477780c1001e3b6c00380e500d2384c01f8ee10206041476f8ee70522036c874818d17da1f5411f807f286a3bda03fc007020a3b9c0818edf002a3bbc362849710d23bd41a58eea807f001c06680151dde08dc007806904fa18cc77b8d33085d00560078edb000e01a424a84930206002e77b80971de900160348e1300f60a5c7734001801600047718005126201a470990ad01ad001605d8004801b040c0034005801600047718005001e3b6c00380e500d2384c03290d9000600fc3ad8ee1066e034a002c02500923554044808b010e3b947788edd047e217c1d6868b0aee1cc2000c00d0016003c76d800701ca01a4709807b1dce00541da80010ed61db403f87b10faa3b7c18481d5070a4fda000c00d000e03940348e1300ee02ec000800480ff0efc7744015801a002c0078edb000e005403f80048177001c0078edb00ff07544ac400580f63b9c006800f1db6001c07280cf00d2384c032883f21e6436465e87650f760014280807f04de107430e84331ddd00560078edb000e03940348e130112021c05d8ee51dba20843df400d800e033c06680c70f89002e0078edb000e03940348e131dd6078400580151dc5002e0078edb00d2384c003800d1dce040476f800b109e3b8443680691c26213c06bc2951dc1003600580691c260034148828b01ae3b8411b8ee2801b001c07280691c26003c76d8eeb03c200347bc8ee2801b002c0348e13001a00fc77080d3846e001c066827a801b003c76d8eeb03c201a47098065000e039400690d880c701a4709804101a500360058eeb001e3b6c00380cd011200040068ee500c63b8411c80d701a61d9486a814312063b8a0a1c33904d9035e00380cd00d2384c145827b1dc5034e00380e500d201dc70940638016003c76d8eeb00d2384c14880631dc60ce445440639a7a002e0078edb1dd6078400380e5019201a47098025066e018c77180d30112022c0058ee51de208fc06b8eed28d63b8408280db1dcd05062f5828281b704ec860949c81af001c65580d30016003c76d81e1066e003c76d8fff00d2384c3b2926a81a70cdc0078edb03c2001c07280691c26019441f90f30f56438c0078edb03c2001c0348e13004a012408181051dbe3b9c86b83b91dba29549fb40c3846e26da031c00f1db63bac0f0800701ca01a47098015851e3de2007c007020a018c0348e131dce003c77785191de61de4031800f1dde146477980691c2611240348e131dce030c771816f0f5e209c031800f1dde148c77a85191de63b9c0618ee305ae01a47098501000e039403281031dbe07642ee80c504163bc477483b507723bac1a193c70e6616c424b8ef70d6e2842007cee701863b8c16b80691c260a2c031850101a61d943f790d5001e188c13780150845003e06987651dce030c77182d700c614040348e13087e3bcc3118515001e3bd2069c0691c263b9c0618ee30516001c072855500fd030e0318007019a35540a780c31dde147c293934a8187018c0a78ee7000e039406680691c26030c3b2949d1289030e031814f1dce140400380e5019a01a470987ef1dd214840b5890328ae3bcc7708ef1052252740a0861d084a125477b8b8b12e5003e24987ef000e03940348e1300ca109c007810303f620fa031c0250092055c4dc80631dde188c03d8ee705ae01a4709828b00c63bbc012804902ae26f400380e50aaa1d4203dc105000d018e4e480250092055c4de8337000e039406780691c26355408181051dbe062c773834506860d2419f8ee31dd64e9c14582d703ae187448740398a7e151464f400780c6001c777807300f6034c77182d700d2384c145892d00ca012424d80390046038c17a8ee50112030c879863f0ed2187493585d31dd9030e01c80071dde01cc24d80490046) (q (ReplayFast.packedGroup 6 0x162c968458d8b1a4aea429c8e3036222c2427c5690329212e2858f5890931bb434a90448f9f1f3c7b34847816a01e241ec1d9040d20ee3e78f64906308848d3482d93ca27e458a4827904e20b4693866119e120b632a864919d5209e5648af50c8e2bea410c3771689207635b8d8090371a4c71a44ff8b3613fa404c6ef27de13bc21042378bfe08dc30a47f7949229042d58a508fc7023c7c8429185222ef41f88bb28fc30e741e447df8fbe4f0c4868ce90cd22bca3efc7df19ea52d457f47df91fe243432d8ac88fbb1284a6e90608fa7073c2c893e6855f0abc78744118822103434992f48f971d141d9434f869e053c3e58c2c8af315e425183e48e331c64297927b0dce1c023e2c6530f891f46180830716b91c06380941a8f9f1f3c285850520311f3e80d850720391f16641837517d1014e85482370f8a08dc13e8d0500a6097473582628f9b04bc27d43fd89c6012c1fe47cb8dd2136e26e84db006d1f1602982630bf252322ecc7470bb11f063e0813a8f872bfc5368305156d1f0628389868f7f04545b982628ef3404c07087788d8f1b1c34c891724b214d49c647bd822a25fa3ddc749068a17d230cc97f12b618621b4c3690e1a2362242c48524fd1ee61bc837513fd1e062dd94110f011ea63458609055219f23d3c0911ba51e9628284188d3f032c06f84c28c7f1a7c31f8a208f3716942d18cd68f333ec41448fc28f2f151c2a28b428a5b0e0c1c090cc8827015420944d589aa14b23c5c6850da11e1e2dc93308efb1df40e34785838e073c2c8939c8f0741a420c4781807a03b403b477da6da069a3bcc10509851d76313916528ad1d6e28185051ec51d6638985b90e911d5e9ff90128ea3236c62a47378d6e49a207dc0fb22f51bd6518865313a51b2e252845e8d9346e416841458b820512355c033004204da352c6a50cbe19a464846a5a62e2ac233ac6750f5d1a8629883e50a5d1a7e31f87968ceb438c20c463f8c7e19d4515469da0ea256a33ac393140919ae07391d48cb3133496e439187222df231fc38b0712282a1c8c37317210b8e1c88e4a85bf31ec1b98cb284e30b8c16f8fb484af095c138413593fa0dd41c18a1c82330464653412f825e04d401b419783a6065a19cc60106710d1608183448c6b14e493b463383a6518a11fc041047d18c637e87368c5b1bbc3ae40898112536a315c6850d55146e06e851a8c4f1234620418f8dae063a139c10504e509561a8825481fb03f44aa4357855a0d5a306c1052429181630094de8bc3039ca4a45d7862e51fa068c0d129f5173624c92ce8b7b140ca2f45bb835651522d9c685288516c61b2946c8a2f1c6c28b45ad8b1a4a620ccc1c1033106760da819c8b131a1c90d45558e2217322a0c685298d14ce26694d0834f07bc0d3406d80da50ba294c65915d1148638486388a3f04cc9ea451b8742496a28bc6f30de90cb6196860489e3197481844e787ae0f8427e44d989360bc2245cccb19ba169c66c442f84be098c11c9314884f4d544c489a8884b03d4278442389422844830850f0c5a345a05dc57d0175108602e9098832f03a40cb441983b652a2003c2c1000d0fb615894aa87bb016c1ec8475081d04fe24c813e878707c462e43bf8a620f7c216900323a1028621c80a0831f1b74372818e876f0bdc14043b187ae103a14fc29f05a10e662d39388872f158c96593ae872b1a4491d4391a59217821b8c59b21210dbe2e4923286c316949c443538e1240849b992f505f2240a1a5c93d25550d262cb9500868f151c8824345893e002a1a1d0a9030509ce24f82728683493c2c2433f8676038c2e594ba8677172490f43398d6e49a4341868b1c310c3608c833086171a0433d82f50d810bf62cc84f685e317cc89142e990b625fa120c35d06be0bdc12042e59f6a0dc47e04287850e1d2216ec6870c350b5e1ba8b2e8587003431c429f84be098c348912e853342241b6402789560bec3a1829f03f2072c16e80270532023c9de836507650a668ec82c30dae1b5436d872b004e0a6414f82dd039e0bec3a181cb011e12ac17282d7108647f485090d303f20ef4a168e1912263052172d1d9011e1d0c0fc82fb09564efc2be91fd07660d941e6942d1c32217c01a934485af0444a8542c385f607e43a183b3004e0a643a1829f03960b7447882d70e621c5c16186e9067650aa164c375154901ce1ba8aa080e332245f7406f98a20dd45d44027853e072c16e874303f201bc013910c80df01cc037829f0e8607e425580270bb20b24a098f6105ad009e0398071004e1d0c0fc82fb0afa0ecc1b283cd287630548ec83170d96429216ec2fb0e86503216bd2d123b10b262ad85bc85871b2492e42a583aa081a14fc5910b2e264a14cc74303f20bec8ff808f075e072c7f1859122190a1e1e483c725ca1d1a141c283050e2b3a14ac09505622692149d23708590a465d2828b97360fdc5ce4287959a0a0c1f88ac2850723e4566427586ca252a137c6a91a8502e62a5881910361fbc3d7841f018202e4103426d89261774281841f1a1a152a133c7f10ece107c05c807884ab07d417b83a8848b0e241c98c988487123c2ee85ac847f1114a2991032a0908d6085878a8463123c90942018d2225a20fdc1110341078602b91f2833b04440f381a0833303d40c8c0570159063e91b8430831b) (ReplayFast.packedGroup 6 0xa1a396c37f07062e42369c4d713051aee12a8bac8cb3154c32c46b98b4a131212ac255119e197c396425584aa3132341c48b0b4a16ac66645ad815216740e544d3a9124f2a1a5c2251fc60d2c1a443898d721aec071424587122ffc1c48245185d133e35c935d094249a21c4c7510712236c60842478d521a14123810086df1c4c996836506de172c44c895887ef194c6734247848e0fda041c0831e3d0a1e3898365050d0b163dd874484d70334825413386ea2a62041cf21010609ac09982c4890f1b4c4a243dd8b8a1d22162c59b0dde1cc4162859b0dbe133c269821d0b5a0722162c59b2992121c96f426b81063c8416281330b361bbc398821d039e09ac36f86dd2992473402d83dd261227c406683cb05561cfc341426b8b3608740e4826b099e134c2d6426b8b3608740e7923f0dde1cc4a6491cd04d6016c46189f10dd20f2c1cf8330858b020c09982c48b5b4e7447887488a3f4e741e542c59e42020c2cd86ef0e62147c36f94c9043a07240e780a7058a0f7420783cb00661d042d6939c8a3f3c84041859b0dde1cc428f84cf299208740e780a7058a103c1e5839f187d147e79080830b361bbc398821d0392073c16283cb079a0e8c9ce94090066147a488c5c30b8a0e8449341cd8152073228fc91102fa04cc2cd84fd1082147c02d840e8427084c07180f924c9261e1c08b48930b0d242e2889e91d32e8c66c8a2d21190d3e474834e901323a440447a791d21e9a3f1c8e90fc51c6647487188f7723a43dd470191d21c023e6c8e90f9910864748420825f23a4097434591d20d121e1c8e907850d2e474834a867f23a419f428791d20a1a061c8e90185034e47480d2917323a445c498391d24eea07bc8e901ed25ce47490e692d323a44db496591d251aa059c8e90165002e474800a82ab23a40aa495f91d24e4a4aec8e92535256647494d692ab23a4a5d495191d250a24a5c8e9285925164749422928323a44b2493d91d24392111c8e9044524ee47492b8926323a4a0244b591d212d2496c8e916a5249e4748efe922f23a49de491391d249f2486c8e92655242e4749162920f23a462e48ff91d239ca47cc8e922c1084e474821291c723a493c48d991d247fa463c8e9240122964749182913f23a48ba489991d241f2071c8e901c500de4748036911f23a4814480f94660e0c5d547c18aca245a2b6c5b9255111964528a2307062e1a1f3cba7070628c2041c0830ada0f9a041cf2108ca020c47485910d521a1448a92d10daa1b5c1b781010e8a19eca11857d0442531441894cd03951cde35487c90e8a1b7c36e87130b0627dc2d946afa52e22b2264c6a90b7222b446287c90dbe1c4c2d989f728f5119623293910fbd11963ef83e701061bac1b9892706f2288c2c8841487cf0f9c6268c5304ab197c54c40838c82095426480830ada09542648465010723a49ee80190106485c36b86d50d52040431582a7220e1d12264c4c90c831abc320472d86ea29da357c37706ea2c2a320cb2107022dc2264c7df0dd609549ee84c90adb0dd44f744c98dd64f74232ca0f07062dc219cc69701520b3a123c2f3048e0f94a4f425584aa143419c43f7a43222642d9425584aa2362137c4651105095619c826f04aa0fdc38786af26663c646a183a10d0a18042a094e10a62132422f43f787ee209c290c65f0c8a2b12264c03525a90fde354837728722d1212ac26f120e09bc47c83390d52148420583f709921cb430e870f0c024ccc2a08f191eea1684a3a844b0a620f940fc82f30ada00cc82e8641075a0ea441282551c1636647018db1066e203c24a810d03b61f0488e472d8a421cb464b864519251cb61b9826e8df323a434286a91106245455f867b24021b74080452191c609ba232c8e90e264d4c900874484df0ce46268c451892314c1fb8f21188a1aa413787370df22fd21f3d3911e410ce61f386e308ca0f9439686b706721482410c031275111962328d2e8e6f311462d853b2282311a232c89f0c0a14c419c43e58dbe0f942bc921e87cf0f9c39784650e5a180439b853110411cb6469888f11a6196c0b7446587ce1cb43978d2f0e1e180435b87370e8e14c432043e7918e14c4489938708be0f9c410846518864fb448648218dd61c1c37486b7225a53a4842446591fe119462493ed12151196225892d08ca2082447ccef0c92223a232c3f7122e14d4232911c90434fb4410492d989a31443218c4e9227231c298889f1a5d23fe62283751739231e463891327da243c47f892d18a20ddc5a4492d8c86313c1bb8b46924f0ddc1b98b329227231c697890f8c021adc341490786e63232463c8c7120e1bac842866f0e6124361bb8b3c920f231c483490b86ee2d02483cd2f0e1e257a47fc821189923e61b98c8a91c70dcc64848d998860dd45cd48d3989a233e1ba8ba4918f0bcc463872b0d16529438787071a5d232e2b58cca918f472c39886d70cf61adc69744db8b1e115ca51858488bb23a426d845d006d23162c585b90dc61b742c086731159230e47491949163155c96048ad8b721d12454c58f235922663039474911f05bc56348838d0a511243ec58f08ae1a249548585206a13740cf4879873e252a43bc5b90be921b635b933087ff0ffc17e486987a20fe2433c68b0cf921961348fd4841b165c37692928413083405a820890c3)))) (q (q (ReplayFast.packedGroup 6 0xef439c400d801a01a413a80290d1a008c1b2809701ae03ec0a3806d03d6052c030860f22520554854818b044e33fc189946f18c1055613a802900d2003406b80fb0d1a051c03681eb06ca052c30786ed09de0564135414ba82a008c30986e30bfe1f32036c1470d1a4acc1b2809702aa42ac174928500da47c4494406d86ca1a3437680230dba17fc036814a82ab0d94346861b0c2a32745db869d0dca1b7402a814b831e062c11383c119fd03ee1b2868d0dda052c0aa89290c2a03ec27a873082ab1b940aa414b8d1a0d9404b814b0c36327434e8055030d052e17480fa81af09d4346806906ca025c0a5871b0dda159c06b814702ca07ac10784ed0c1e09ae8f583c8841f1c6c13a868d00d20d9404b814b0ace035c0a381eb250a057c29a820f0052184c2c686dd0bfe063c1c3826b0d0621aa135c6690ca20966551824186f2275a0f5c0230c361854204895c81af0d9434686ed03d64a1406b86dd112224a20f5c6ed0c36185427686e50dba09020a5c365122e1b940a5418f86b609f418983c682ab1b7406b414ba50a1852090c5a31a45003600690a904ea00a40068407029604841b28401004605540a38259006d055638d8275005201a40aa868d10360034203814b0242063c1b28023080224b42b3818304d64c141a186df06c607ac380434382960d9438d8275005201a40aa868d103600342038121031e159c0c18823041e426c431883910ba20340fe846908f638ec2c085e307ba23a20c7c7bd031d04860a58365004609d40068401080e24b438d81550d1a206c2b380690052185448986e3028e063c0908343004609ac0f38700831f083c9e28517024605cc7b4871b1046426c42e880d07d6159c23492830b9e13ac6589023098a23a20a5c02304ea00342008407125a01a40aa871b0d1a206c2b3802906ba183c0c78359028e052c30c90a90e36159c011818b04d61c021acc68d004624b41ae80fb0d1a206c174939906b206240408053019a032c9ec435984d609f4457835886bb1bb4011861512261b8c36e81470481063e00690a90e3609d4014800d080e100404b912902aa1a3440d856705d203ec92f814b04ba08dc42d80690dda0cdc0c5818f0dbe0ed410783eb0e36208c2b386c3004611a42579283231e22641ed8e7b0d0632c432883dd069f4a9c56f418fa0c6422c26f40fb830e03ec0c240979236008ca1c8345012d035e1af834f06b90036034815504ea1a34309818f0dba1b94371871b1036208c2b380290dda008c006895d028e035c25b808081af09041b28e2d08c90036034815504ea1a34a67871b1036159c014825b13c6533c34686130bfe008c1b280d7029624c4006839b0e0124c69f9930b078d206e0119415080a206c30985ff025d096612c89e291d323a46604917a7ea08dc656415580d209d40aa86a58052119433486510d4a275a380c4b7095e038a1eec6690ca22bb2107d40115290556107840708020d940a7868d004624b40aa8cad069f08dc9f9420f86ca1a34a678613047a1b949fa40698e3609d4014868d25de4e2c034820f00c217e438b8023069e50549a28277134d0d3e03085f90e2e1bb40118f35081a4acc2b383d726e6014c5b99057069e0cf40c3420f84ea0f7497740698e2e09d42fc92ef2716018434686ed0046053c0349415099a155c9508931125a4e940fc80d280d309d4605802900461bb4977938b0bf20184200892d01a6053c20290a916e61c0403487bd12fa0d140c140698bf21c5c37680231606083c034937281a7053c38b92af01a60d8a1eec47b12090e9e38983a707b920b61b9837b16f91f861bd8b1684df008c354826e8e832acc1bd8a828d4b0dfc55945b18a8a16c468846378c8a197c9d6854515ad180e00e80ae8b63194c56a44fd89fa16c2278c4f115d509d613a83508b632bdc3298d288a4326f432f865325d22f8227ec6450cbe2bf2278c6531a3d0fde01a82aa86a313c429084f107ee2b0a13ac74100461a941b28275097212c411582c30fc2038a13ac7410d4a0d940118275093e1b3435885b11282245a13ac4fd0e821c5c35283650e36008c13a839b073a180c31d863706a21b8c416821d12de245c24e8c22905b1a943a09439105925be0c2818900a24102301c0230936271213ac7410d4a50e413a44fd8e821a941b28023138213f43668345079913f635289c1073a0e6c3a08365004627143a086a52872008c4e086ef0e2e0d94067849b0c7618dc4b783510dc6180c097882d043a166c27e49c18d4a0d943a0809704eb09d4416c9c1105913f60c0884509f9271644c908101c5270632f89bd937a0dd41c08a5e937b29cc1bb8a5a93772aa41ba8a889373299c53e49b78196033c2ea49b581964e7a4d6c4f9006d269e377888f12bd268e95f886e93370e9407149998d220b424caca8906f62ae24c9d26513c5264638b9345182a13441eb92dc91b712e407146a58d4a0dcc1bd88da8de700647f344f9a98613e235cc6f30d71260e39786d092b3108427e48db96e219745be48cf83f2038a461c9d906f22a9243cc11103491eee99684ab1a851d063a0871b0c4a197c32b82c88b7f0d9443c43c58452002a162c5bf05890b0e1cd827905860f123a8c37519010b0e38b82ed05de0b0a197c32f28311d063a0912517c51d06332871b15420dd43124287873e) (ReplayFast.packedGroup 6 0xaac42f80dd01c21afc2ec874c8cff19f433f860708bd206e2e580a288b3116435e867a8e7b1cf4a3a867a894b12941a047e181ee19f23e6c3f107ea28d2162c55b05890f764b583dc8adb220c863803518dd091e35482470e89136e2dc856d09b64a023e2c689205d1efe0b580e28f7b405421e90168f3710e47fc4797887240623c2c0e12351135e26b92b087d31b7c36e83e886470bbc191418d919a06341c98bf918651ce66428bcf19bd0e2e4688c0107160e3c5fb472d81ba032c191471996ba0e1452c432b8656263c4d88537133d1bd671689ab21d91b9630086d28dc3214c37046d39f5a1b4c01b46e394224d8471346c98f0a0f2a359c49b09851ac64c183cd068a0f1a269c6a70a82134c7ba46a5852e0a3c7fb91151fb9187e30f86210c46404230fcfc50c3e3f3217ac2f505551a0e235940a869f2bb456b834f15f918de7d58f1505663ed2245c68309161e6c6724001807a00ec000420b81da082a316c4050975186680886231f990f262d5873a86430f341e489e105da0c8230bc713115917fe45c895e8bfb0dcc5af45b18ace3f222c6c58b10ed154e048808d059d15167128e8e8a6730d45c645178d2a4f5a06ac0d511f253c4071436386c62ee429f8bba89e30dec4e644ed8bf218b2262ca611192093c58443ed81ce1312162c71105890d461a88826869b039c1f641558bfa055208cc34d0231108e1ef842289d7019486c44df83ba2222262c047244912de0ef9472877f126c1df429585fe0a52121c1d9048512c60788a2e895f124c6a044a990b252f200bc08b002d11963438fa288531a2c609440796962cfc3cb8549169901a603485450a7e28da200c7e125fa2c5a1eecc830c8a31f21e0d0cf17790ef61d7919317290ebe1b9933a873720b461c837517210c9e160832684d709ac4ef837713d50d8e2a2853b178d0d764e6837914e50ba632f82e886b7127424f87ca86b30e0c1ba8a1886af41541c191dc8687062c0878188865f1cb49388a24865b45c45c942cd86ea0dec61d42c386ea0dec61c425184a20b3213ac2751542191455142758cbe194c63d426f8c6e1c6c2d893ad09e1073e0e78b7d06ee2c5204dc09b06ae501c584426b870a0de4583423786ea313a107c43d1d7907ae61f840c839f0dd41c08b2a81f717e401194150c264d1413b80fa82ab10049b8414fa88e478c35e845e828f053c0aa400d804600341438147039e07ac1b98a730cca2e020f5ca750cca2e520e7c37b27d1063e02c805d039d036626686ed004617e41968b0301b105569c08362829f0dec1ae86650ca632da0a3c26f001905161d286b526a5036606c80fb8806051206cc5f90c2e184ca73820e81a70e044f34053a7c2497a006c00d04d609d4006805301a603642b085f900461a1c2c49415132209dc0a240d984ea1bb401184cd0aa614cc13592dd0bf2100c4af4053801a09ac02986690cca00345d4827501b21a5402986690cca00344c340d980a609d42fc861307d6199400680d90cd2331c669943719ed0366029866901a6003413a80230ab6036434a80fb260103660a7855b0bf21bb401192f50c26018406c93990e3210a40c7803680a70034029826a81f71cbc1b2822b12a60f2446385f480a700349c2805306ca07aa029c27500a61a54006938501a607ac11583cd05860d62029c00d00a60d941a140d98bf2184c030871721564a14894825d081a08dc4be80fb268a263417d846923f9014e0aa82750bf2184c030800d270a1c5c06c9399028e10341eb937300a600349c280d304ea1bb419781eb04563fc41e4432fa7a21a720a3c02300c209d4200892d0e2e00dc0a3832f00a6034c006835b030208ac0f5435b80c21efa06cc5f90c26018438b90ab250a03621a1d38503d70dec0f586631569034e00680d306860d6a1b1ca830c962a121aec35d15690d7e06e832181960c821aec64b15650d6e00680d30592192c4a742c985922a1212cc3431186192c12c4359820a0c821a1c6650f890ba61c189d884fb033407084c084d709ac38d894d158e194c677426b8cd2198c3288af8841f1bb401186130e5e25620f5caab0cca32520a2c5f90812269a07dc5f90e2e08dc4be84a926e5036612e8237195a4d12069c2750bf2003438d80d90d2a184c85485f929ca096c34a8613273203ec37680230d3e12ec26184050802040c4968037019a1c5c0a283af01a64fbc2b39082828b051c1b293ef0301036613a800d01b103ee24d849f12c5036625d86930bf24dc42348fa2801b003413a868d004603642c99415028a03ec9cc812f911e04bc3594145803a10240a281ea81f7003413a802901b203ec13586f5070a4f7c5314145a82a1bb401186130dc61b744ac40fb896212e4346941500461c5c977938b0bf2018407d80e328f213342a9814481b300341078275005212cc34686ed004612e406c86d105d245ec2c4869d01ee212413e42e98d92186a06cc00d0972083c13a82790d9a0ba406c944685d300342588023041e23e413a84b30d1a1bb430d8c9d2152017c10b827da49a335213cc365012d09ae334865114d60e144eb4227897212c4914420f937a19a4320418f8dda17ec5814155936609d20a5c27d1a0a4cda07dc7170d6209e431c4039807232a429d8ca080d346d451c400d80d20034352827481af472484f406d870e)) (q (ReplayFast.packedGroup 6 0x19407c8f15007602140818f9901ca0a14258883f1f8207547aa8117114e118c7e3835f8afa069a142c0cb019a031c24a84911f8a3f1c9a1857d096a26dc3028a1083ff4fbc21040458eda1f543b387730ed23ef416d8e8f00ca0a147d5856f008a461c15a8f3b08c606a40d683091f8e3df40ff81111d721b3c24b8fca847b04147de82db01fe3a3c03280f91e2a00ec04281031f3203946ee835f1f8a12543be8fc9087e54143b287670eda1fbc258883f0ee61f547e081d903a607547e58f7d1eaa08f47d59187056a07fc1428308847b03fc081818b022e031c11e85010a4a147420f83cf084108f608b80ff0206032c063899d02320d544b4914f047a418c404857b10411df61af8fc5092a04147de82db01fe3a3c07c8f1500760214072877d052e13aa3bec1031f3203e40e981d51efa3d540af877d24bd244628a8f5486bf033c1eb906b0ba61a64a3841638dae058a053c68b05a246cc053835e920707dc67c48918a72247a2ecc9070f4e176222ac455093e389a360c8910d8121c637693dc907721c484a46fb8df620ea47bc50311ed18c62d391370c6123de21b85bd0fea1f9c2a748e98afa51d246fc777070239ba46dc3d308c608c49db809e9193127446745b78b6e2f92452c5690b9d227e2b584b6911352e444494b7266a2c62444caf5296e2d5a424c6ed26810be62fc8709268a240c07082f9085a4082420c36b012d1f865cf8375188d0c362b1919c8003000403c406980d2212211dc23b061918fe96386d089e33f4c7609019203a436c7f7428da3020f2c14686e111be13c44e8428d8c7e0a323e7c6e920c604744b2428d851a0a5c1478fbe851b3a9c1468e9081eb03d4904445788ae23245c8824d166d1e2e75b8ebb0ad6397a356c23905564b1c356878a858f3ff416390428f93148c58747b98f261fbc285849311ee0fba3adc82120c511ae23593ce864b037419247158a163b6237dc75b0f9d0c9606583248dc325b454546b781c2455232fd2cb09f518fe370863e876f0edc8bf90848caf3f142498fca89fb169427e463d87d616222efc5a70bbe4b2437d46258c6a21ca127c9b914ce093c588460787ea2eba2dbcbef0c862faa1bbc7b917060e0c50f42d785ae2c641bb8b8285af0e0416b44d3934618c2262d061112a122222ecbdf1eae2f0a22bc60b09890d7e154835c859f023c048808d1e960b3a113c4b908ba089a196c60109a50b36166832c82fb05f40bb884086bb16447d3835c83971b7c2db412d8b3a20cc0e5812d273902a62ce86971ee641ec81b80a91082072c088845706be0f2a22bd39d02c61d0c954435f807e1d243a381f305de227a1a4c59d08ae066c2c2430f86920c3c1af4603806a3f5a1a4c2251fc60d24889858d1221175e47486030759170e12f806c8af353d4a4486048a5b1974305825484eb250413a45218b1e115c45486d90dae1604941816303e61ab438044fd8b4e28fa26bc6a9228113461d3871310d61d149a985c31335133e0368f2288bb1a1406e82f30fc11166526838317b10096594802487ff1bac26b439d8c0e11621ccc4d107fd0de604788da80c7018c41141cd8b3a073206cc71501b10d7e7f1898486bb244c22e43598dfa0e620a9c1d302a5001ea89800680db01b44d9824686371b7c9f042e9a6320d7c059426fa41a1d12123c71b001a090469788890e1e1adc30094890e8e15e433e872b29d9090637c88830d520c5c189831b12e60e8c3a387c90daa172c12340d586b23d6a039c35d070614b2036c9b30a4203541bc80730cae197c120806d0591090603986570a4204d44d9865f0c8a50e4353824080e726cc290837901aa189427e806d00e61994892406d8d16025c18b94392476447c353826f00d9035600686250a4226cc38d80d5073a13f432b82e881ab1a2c46a80d51f42253c36c86d50dae34bc18788a5099e1efc340853108be18f401a9114873b50e4353835081ab235436b8225062e175c947894f0c560a9c1ce80d492830e0c1ba8a208f7f3f8c2cb85b70f7d22661ba8c5689fb18944d9835886f313f41bc87d18d4e50e21bcc7d1128109d650083791709090612082748c4b226429089b30e36191432f862528721a9c54148a5861e165c11282bb281e072c85092ab02ee22941a4494f91aa1a2c2cb90f522260b2c17990a107664a34681494d96fe0de44fd48998a4226cc38d8a810c4a194ca1c86a717c1148600689b3113214824a0cd2d0cca2bda44cc71b0c022262498c5490bbd14864d98520878f0e0453242f785020bdc1e34917aa2e48e2489c08f01261612487c01f04fd23e62cd934c8c07180c8bc48e9844a165c99348d186ea2c9a466cb1106ee2de2012c0251625230e5b18383140d22e61c18375140514b61ba89ce84d714b41354245831a091420e8250915f062c0c381e902ad160e2c585829133134c3ef47d18cbe195c58047c38fa21f0a2bcc86d0af2243a448cf9b10d5223e13e90128deb48d437a4859893e12743a547d18fa232ec3e888589113181458e487798f2317c29b8c6490d71afc35e80e2864f016419340d58d22035242cc3031675214e0ab81829093293c51e8537148920b61d1819e8a37146c4bc48278d6e53e4436939b054e209a2d9c6810cf61afc4bc456d829e0f648f142478df2091c2b686dd0b65209e2e283a88e9b) (q (ReplayFast.packedGroup 6 0x47447af8fc50cae47e2203c1991f860c2403d81751d1e01040b88f9901da057c7aa85670a02101c03c87650f26213400987df0c16248c266c4610975101e0cc80270d664482184c1991f863f242b78e8f088a0c2426686ba86133f2403d84cd19c601ec0cc84cd0ade3f0c7e48e8f088a01041bd83810706101c42b86951e2a186c160912b1f7a3ed407782d500f21db43ea83db06111336266931f0aa913367e5931f099914be05f8e8e899b1c6c7e481991f86009c2668f990bba23dc8ce8fc5086210cc392802101be1c340408fa4899b05b40ac8e8f1eaa111428287e08333009c02f85b11f8a06642978fc90d463f2c28184cc8d4714bc03d81991f92208c2aad051093a33e49ba81f712dd14be297847d08f612d2297c1751d1e06640af8f550b623f140138f5f1f96142c22087e0833314bc03d8027033205d4351840b097612f42aa802912b51a8e28085b10ce23f1233cc1711f3119c6747847f1e2a11a47e3866b888215ea0ccc5010b623f147e486291d1e066423f84691e2a18bc7e341998b623f1421f807b004e50941ec8fc70c5e515c78a87f5033249fc3d88f990352514c7af8fca8c53017c01380808a5f16c47e2807b022a043c08890751eaa3df40ed86290a02106487190670f5e19ac7e4852f0e16338c3388e8f02da3e6423f8f15035a03a444d46718ed610fc2f0847f1e2919ae0878f5502223df4314850108321e543b9807b20ea11840b881751f323a3c076847f24963c52314c07b20ea043c7aa8111022a16c47e2805f0c523f242b381751d1e1c8c38384410fc2142c7e5947d0b9d18a60138507099b1f8421f84cc8b63017c03d8ddd230a18a44ad81130cd617e47d693ef0e12208c2d8466b87ae1b8a314c07b00be46141eb840d0d26377481945d58a02141421684a71f9515be01380be847b056c747419d82b23e6203dc027033a01ec7e1856f1f8e0f4c8e88f5f1f8a3f2c2ea81752242155c3f0850b047917567e58fc509c23f2421b850304da1f848d58f988adf0674013940a8a7f34342a6407b833a009c02f91c9127e12ec25e8973093e01ea266c0811d1d067629f819d1f8a18a46ee82fd0dbe1b9c26689be833b14fc1cc8fc9033a3f0c17e92d3099a15ba0cec19d1f3214fc7e484e108fe11a42028f151f8e0f542ea815b1d1e10fc317808304da14044818fca8c5f10fc2bd45d588d23f1c202819d1f3214fc7e4846109c23d5421e850707aa020c13694570eba3f2c3fa8569093a175483381f308323df20cec53f033a18a623e92428b5f10fc283857ba2da17820cecfc91f860bf496984cd20b606740ac8fcb1efa3d5428287830b7914fe23084f31f8605d474784e102e23e64223853e8adf40e47e284370fc2141c2818f551f9607dc978453f81da010403c87650ece1e4c3d9886907f23f141e78013093610b42808519109a3d5215ac2ad05620ad47da86ad1f5514960b68f988a3b18cc7be450fa4be3d5225acddd0e611046086815b1ea90ade0d68569052f07ec7be41ff8ed21782081c1b1219250ca063c1d5008b05a47aa4027820a03e407f8fbd1e2a3a3c01382970cd5009e0228fcd01fe3a3c0818f9901f23c540828fbd018e377401384491f920adc79d84b101ca13cc2e983d7112a017c31786290822143c0ff44b19d1e0eee2208fc481cb111c7e14027808a3f3407c81031f3203940ec81d703a607547e58fc11efa3d54013925e81cb1d9c3b980ff1d1e040c7cc80f91e2a04147de80cd01ca3cec0d8856f1cde0d347d582ad12f23ed2072c0e50775125e3678f7c86870ac433b8fb481cb03943b38773008a3f3407f8e8f02063e6407c8f15020a3ef406586771f6a0d340d481ad1efa0d0c0cf43bb9f8e125c7e280451f9a37741dd8033022604542d7449781ca3f243b287ef008a3f3407f8e8f00ca03e478a808502063e640828fbd01961234a2b949709621404281861d1f823f2c8ec8743097233e21ddcfc701ca1dac3d887670ee603fc74781031f3203e478a81051f7a032c14b83bb0bb612e40cb8ead041601bc7be81a9060a06849339255112a3f0a1ddcfc9008a3f3407f810307763f247cc81891582148c2ee8fca87774b843f0862f0e4a2b0429f8ac881cb040c7cc80451f9a108407281051f7a03e478a82b71e761dac3d880cb077608140d481ad09234b5c7be43bb820a3ef408183bb1f310ade3b38773056e39ba210c1d903ae07547e58fc11eaa145467642858f7208f60af8f54808b03fc74780f91e2a00ec072823d008a448403c80451f8a12542108fcb020a3ef416d80ff1d1e019407c8f15010a040c7cc80e50eca0a1441f81d31ef901160228fc908423f2c2f4823d1f8604147de82db01fe3a3c03280f91e2a00ec0818f99019e032c2888a13085a114483089b50c3a0f3c2b48fc70e66124423190dd089a3df44018805050a20bc3bd866b0d460c0c933442182063e640ec80f91e2a03fc7478497020a3ef411e8fc300ca3ae43b4926a808b08f47e181051f7a0b6c07f8e8f00ca03e478a803b010a040c7cc80e5088a54143b280451f96125c0ec883e808b039408280ff01f23c540818f99047a3f0c747803b088a541402287670ee63ef41428f7d035a0fb41a6809d046a3f1c7da82ad1e76017433c86710c260982142c7670ee61d9411e8fc3020a3ef416d80ff1d1e) (ReplayFast.packedGroup 6 0x47e43fa90670fce10642a78f7d099e04444bf404d80f602242c5804d1f8a05b4086903b1f8d05b60ce804d811213d4023804d12b5043602380270112121478a807b0b1600ec7e485db091a0f540868e8f02b63d540b685071f32107c0ea80e9036a1fd44c581ad20ce1ec47be821b12ee07ec1c681c183e23f02086c047004e02242428f1500763f2403d862f0a0617947e5408980763f24023807b0bb602247e291b91e2a04347e381c104163a3c2f0862f0ed6140c28387b11f963d542f681f71f32065c248420b838202247e2810d1f8e123402391b91e2a00ec7e4807b0bb6056c0b68f551f32141c07481b50fc206b492a852b0b820a5a0e0c089033b3f1401d8fc9087e04c2086c0891f8a00ec7e490a91d1e10fc01d90a91d1e011c8dc8f1501123f1402f8fc90bc21d943b587930f621f9c08684e1026e043c0888f551efa141c20c410d80763f24023807b0bb652642a58f550a06043c0ac8fcb0d9e3df40cb8f988113013401d804700f6225477c895b09de022425994e30fbd022624d805f004e113a026c047009a015e8dc8f14809b0f5c0878f5502223df40ed810700763f2403d85db0baa04f487190670f5e1dac0cb8f9902da3a3c22485e08077011c03d8ddd009a015c01d8fc300be13cc1eb895b230a509408985950d26131491a85f91f5900ee044807b02ea3a3c02b8f150076039c2ed85f30bde17a47cc8fcb03b204347e3848f07a6118c0e08f7d033a082c11e82b50ffd08f61da8fc7008e3774226856903f607c47e083b91f7a4844396419d81ce06720e0c1ad11b5043603d804d0ab64182044c02700f601346ee849b00fe493202bc02700f6011c6ee80ab116e0642026cfc500f6011c0ba85e91f9601347e184f302be3d5428586710d39013603d85f31f3217a47e581751d1e03b47e2843b008201e41428764808f02247e180471e2a07047cc81bb1efa074c03d81a90bb6013474780ed033a081a026c0471e2a06ec7be8057035201ec0138ddd02ea3f24026849b02b63d5408680af0a2612fa086c10d0bb6377423784831f8e410c7e5856b0a0a123c25b404d82ea3f240448fc3008e3c540dd8f7d00f6165c6ee8fc5086e013423784831f8e410c0ad8fcb0b0a14ac28188ca809b02247e183d102ea3f2403580471e2a07047cc81bb1efa074c0438057035201ec0138ddd015e08f471b82c125da410c7d58fb51f96013411985bd0fe210443a9423d855a176c6ee8fbd01e2081c3d790f10f6a16f47e582c720863eac15f804d1f6a52f411991c08113011c78a81c11f3206ec7be81d300ae06a403d802708fe14940448131a1523a3a044cfc50bb6377407682070f5e1ec43b480891f5652c418e843f1f7a3f2471b924c81132d4423f8ddd08560af41638fbd1f6a195c044404786863df411e8f9902623a3c0238fc300be01ec6ee83551f9213cc926847d0d0e102a1aac08f01ce06a42ed802706aa14947e2843f0bc21d9c3b587730f62081ca2981d71f963f0424e83c3118e0d367da834d1f7914962cb849b089f0ec448284be86ab00ec0738ddd08c211f404f90430eee3f2c3d89452868708f404a807b0b2e43f211ec21f00f506d60ea82a50a0e0c243d54131808e18a47e14047808e039c07485251d1d011e03d80471f9204c47aa81750352176c74785f31f320a940cec2b50f5d04c62e6804786863d54023823d02333df403d85db088a17843b587b1032e0672023c3431eaa043c0d481ef036a3e6408c8fc5086e011c2318fc702b63a3c11f8fcb0afa0eb2023c04708ba08f208cc1b51f32023c1a18f55021e011c0d4807b0bb637742278461013e1ddc3d8820703b2075c7e58fc10a46129c3e4811906aa04c49d3923711e217fa227c1b51f32011c0d4807b0bb61a8c04f87710eee1fec3d88207018207647e59343089e3f1a1a1c3430a02141c7e2807b008e06a42ed8679013e1ddc3d882a50d5b087c7cc467988c641847e3434380f614d41a58047035219e43fa87770686027c7e284610d47118c7e38531093601ec0138ddd10c212fa33cc1a900f6176c83387b108320a947be81b51f310d0e1e88437008e176c2de841f28ae3f2c06084951f8e17b47e68f991df60ab430683431f7911762f080e724450d8e1b1845c8b9b057c7e445b1821e24822b7ce8f00fa17841ed88e721f63c52184c7ef0f26107c009813c833305b4747417180ea0622072c1911e2901ee184867902e2009c18481751d1e03b40cc8fc30082039403d86ab0aba057c7aa81d520723f1489083d100f21f843b287670a161e7c3fd87b31f963d7c23083fb0c16020c67c881303e615a47be94a70c4e06b47e3840788de3c520b8c1fd01ca0c2401381751d1e03b42038f7d02e207142b787650ff616c482684bb098617347e5849b1f8e3f14230941c8b6305448e5456f83323f0c184817522723a3a0b8c1991f860c240ba8e8f008206a40b8440783323f0c18481751d1e01040d481bb02e33c540b8809f0eea0ad63b4913882e3009c2308463239224fc4b98fc681cb0c240cc8fc300f637742b381710a0205d40af8f991d1e3d540768041080e039403c856f0eca1e4c20c8f7d0b6206a40de81bb24223c547de82b510ad16c6296880e81cb0c240ba8e8f033203922b7c04101da140401380790eca1d9c3f787930f66213400983fb08c2))))) (q (q (q (ReplayFast.packedGroup 6 0x4b0a0b8d061004e40ec234857d20063d7a0adc02b1e7606bc08587650ece1e7c3b9815b032905b60158f3b1efa06bc74780e7007a01940858087004e3f0c11a8fc909320efc2f984c11f8a44841e888570bc21d943b387ef0f3e1d3c3b9811b045e056c7e681930ce60a7445a82ab1f69056e0158f3b035e009c0ef81dd1f963f04251890d11fe0d320a9c02b1e7606c40218f5502120754050850102a61e3409584e102b611844e1841b0ee2176c29b87fb1f92159c26586271f8a3ccca5f415b9eaa02840ea802b1e7607f40ac8fc308c6106c2ed80e482b314047aa802b112a06147e2944b2879039601380e482a702840158f3b036203a401387750f5e270c15284610bb603968e88f5f287d02860158f3b021206c402194330f2a419c85d88df02510116230802b1e76112c234846f026e3f0c78a87750eee1dcc04280e921c61ec40228f7d014205a48308f550a0250ca022c02b1e7614d4085819702a64d4420c8044814300ac79d80a103e615f422885010a2a50cc7aa40a19f8a01ac0158f3b004e3f2c32b81d9008e1dfc9fc82d31eaa07bc4b9400b9f8a12640138ddd01ca0284747944b097e12f47e5800b1e2a013c0578513117d02860728fc500563cec03a80ed02b21d943b587ef0f6202840d481b11e2a51248dc857d22423f2c3dc850e81431264013815b1f8605b426080a11f9a1b3421081151f7a25cc07581c082db176c2f4820703b23f2a0adc499004e0f6447484bd1f96176c41e415981da00ac79d803d1f8a110403c40e59f8a07f40158f3b1efa042c0d581d301ca3a3c01e80ed02b21ebc3d687690f4201e40ca810f224105660fe8fc501ca3a3c076802b1e763df40e981ab0932009c10385db097903967be84990056009ca2584bd1f9617bc0728f15009e0724056411180563cec0d5810b1f9204446358e8f0273044c7e1413780563cec230846f0233270c78a4005804e25cc24c802b1e761e8c8cb80051f7a242c17682e4800b00ac79d810b03a61e8c0ca8569004e25cc08a8fcd01d63f0417980051f8a0f7c62c8601246900160e9808700d61254002411585de0bec7de80eb1f81044e1ec80551e1904460158f3b021a03b4a2982351f963f0c928903b1f8a15a421f8632821f15a481d410d83fa00ac29a818481d703c48b9400b8932176c049802b1e76009c021810d1f3217cc0f387e305a603ac05a81e503c63f047aa82f3001623fc08b8fb51f7a0ac40878a550139043e7da8fc900561dd43b890f1221616f47e183d9207611a4960944716621f647d540eb9f92021424c80930056009c08780e701d63a3c7de80b3121623fc7e68fc10e6a12bc7e183d9207611a496094470825043e281849300d643cc7b590f10ad216f481d8fc2821b0214249806b00563cec01381d901d206c48e1820705a61ebc4b990e303de3d5428593f881cb00ac79d8043010a124c03585db0216077c0d780bf1f9217cc7cc80e9032e3bec8e187ad055a0b4c3d08195232e15a414d8c6f07ee3ed205fc02b1e76042c2498503096e15a481d8fc3011316f49cb8c6a80f7400c2c184350dbe18e2026c56b26a9011e281850b008a3f22020c17b1d1d00ee90484ce805702247e2804d007601ec6ee849b008200ac2c9865909ee1b7c3738292805700ac7aa810f009a3f0c01d8fc902b63a3c22280e4808302247e2849b00563d540268fc300763f2403d85db0ed61f9c05f842d0a02056c74784450a9e013401d804700563d5403d80891f8a10b432c8523021e25fc2678595008102fe0448fc5009a00ec023807b07c24b74355404182b217d2015c0891f8a01347e1803b1f92011c05f803302223df4086802b1d1e01042b787650f26175420c402b80f602fc086811300660074015803101123f146ee9039207a3be436985f90d7504360268fc30076110c7e440bf809a3f0c01d8fc9004e02fc222852e817f04e40448fc5009a00ec023807b1bba02fc0868e8f00a204dc2c9865909ee1b7c37389be821b00ec0b840bf80f602fc2f68fca817f02fc7be803b1f9201ec2ed85050f4a1e74833881f0ed6152c270819901cb011c2f089211e2902fe929803b0272009c05f818881570104a824089809a3f0c01d8fc9008e01ec2ed8437011213842c984f7022a02ac7aa8507293220643f787930f72515c20c8fcb092e3f1a055c07b0112013401d92d309c23f0c7e48437008e176c0138159208e3e647be815b1d1e010407680790ece1dac3d987b110d2065c23080e48113011c0868f15011216c47aa408980763f240268fc3086e141c3f0803b027202240138047021a3c540558697082e01ec6ee90430a55043601d8fc9009a3f0c21b8417008e01ec2ed810d1eaa141c3f0852b0b6a17042f681fb1f3204647be410d811201ec02680950b2a04343448488811300ec7e4804d1f8610dc023802703223c540448fc708c605b47aa815b1d1e0fb42f0862f0eca140c3fd81591f96189c7cc81f7056d05b60448fc7091a009c02381911e2a01347e1846300763f2421b850723f21d743fa856920ce106443c8f7c8113009c02381911e2a105c01d8fc900f6176c0868f550a0e022432b85ed1f320464a798f7c823319d40cb410d80763f240268fc3086e011c0ad8e8f0bc21d943f785bd1f96514408c4089808e00ec7e4804d1f8610dc03d85db0a0e) (ReplayFast.packedGroup 6 0x377409f800a800300140008f15093211bc1784001800a05ec0208095006e3f0c0028e8f01ce00042888fcb12ce064a000ce8f0a0200dc7e1800500563cec7e2912100021d943f7879323f2030432b93f91221010601b800502f601048309120808300ac00280371e7601047be81af02f63a3c7e1804b0126117442b8461055a05b2020c085000a00ac79d81651eaa04240a08fcb03c624f416990611f8a195c28580410fe501de1f7850b0f3a1fe48fc403783220016015810f1e2a01dc02780af000a3f0c23a819c800b02c40d480af07be128401b8f7d000a3f2c0ef802b1e76042c0878f151f9231ac3c4879f032a15a4237845e8163043c78a8077009e009c4ba40af821e3c5403b804f004e25d40028fcb1f923f1403b802b1e7600dc7be810b0352022409c4077800a3f2c01b8f7d021e3c547e4844b004e3774747807701de03b47de8f99093211bc0d683271f8a10fc05781a9038602fc9089466815f140c0158f3b2372133c7e184e30a7e16f2002c005021e101a051c47908ee12d2002c4a300563cec01b8f7d0216043c78a8fc9004e028c7e18005016202bc07981a900423a3c635823508be1e2405a856923ad00160158f3b01463f0c02584a3006e3df40858087021e3c547e48027055a0014010804f00b2117c7478fab0ad2019422286331f32030c16982a71f6a08cc15087c70eaa0f440d68fc4800b028c7e1810f1e2a009c05681a9000a3e640e180b8800b00ac79d8fc9006e3df40858c6b0f1a00140fb810c8173377420a40a3821e3c540138ddd261215cc20a4037821e3c546ee846f022615dc01b81a9082a265a01bc1130afe043c78a81111f9611bc7e480370146079c45f91b91f323a3c11f8fc2806f044c2bb802b2582009c0878f1508de3f2479d8973006e265c8dc92091f86133c27193ed147900de089810f1e2a04447e5846f1f92024c22581b71f4e3e640ec80b9006e3a3c0768076806f0b4c02780f3006e0ab4153822f0f523ed415093d3022902e62ee802b1e760f3c1ec83df1f863f1427184370a0602e2089c10f1e2a04447e5846f09323f240158f3b28924d64298845f036e3f0c7e283cf1f32138c21b826c822311bc2be81f311d200cc1d6410f9f9200ac79d8043021e3e6407481b102263f2c24c81111efa15f481d8fc309c60d7c7aa8109217a255c2ed8461108602ec38886a08223043c7cc81131f9600ac79d81b11f92042c0e9810d03ee00143c68c6b02223f0c3d6903b0f42213a002c7af0009043e7e4809300563cec08d8e8f01ce04747e2843f0bc205c47be81af046a056c0878fc282e3046c7478fc9023a3f1421f85e10ed61f9c3b387b30eca1fbc22581c11f9600ac79d857d2076416c7e1850109c60f440d989a0823b112c08d81c11f963a3c7e4802b023a3df42be85ed20da061a08ec0e700563cec0d7823502e23f0a08dcfc900563cec6ee811b07be06d47e184e3207206640b085011eaa04747be89a9238e106208ed20f142241840498031003a047437241b5804e211208dc02b02723f147e481611eaa10dc7e283d100563cec27181090a0e046c9b589a101824fe43ca879d0f66207c0d9c3fd0c8a153208dc7f1217606cc6354113889607040158f3b00863f240138ddd01d207640d885dd23de081c23081130f5e3f0c87885bd02363f120ccc02b1e763f246ee8027023611a47e184e308da11841ef84a120d6284483081b51f9613540cc84c30bb64114a7e8f9883833a3c073807683333f2c0158f3b1f923f0c27191e10966467497787390a5a332468784450bba066474741b58ad200ac79d85230afa3d547be81db084d046e2508531023612fa0d6c0271bba11bc09fc5310942540c08dc86109790106073804080ef01dc7e3407b80563cec0f481ef0a3a3e6203bc027093201dc25e8ddd08d501de7e4802b1e763a3c01e807708c211bc2348f151f8611140d9845c80ef176c24c85a11f92024c0158f3b1d1e00f4013811b00ee1d943b587ef0f261f9ca308f55027e3f0c22284e30b7a152c2a88fc50a0214c41ef94870ad218040068b0f1efa01ec3c08389042e3e6209fc02b20764b0409f8685100217ec205413f804e04fa08dce8f0056009c0d6903b2582046c09f41ad8bb63f240158f3b007a3f0c22284e300f21d943b587ef0fce16f42a58fc50a02418208dc6851002102c30788e6820f45b403c40138262008c0158f3b0086009c073845d0bc2215c23087650ece1dac15687ef21761ec40d68fbd00263df44d484e104ca041c24f80b30d9a0c8c97f81d1076a08641028f98820f4b1ca2340139f7a0ab4030802300563cec08381b51f9a511c1d88fc502360f3c00988bb0fb106d6013849f0d9a0bbc19192ff0fc60ed42ed82091f31041e7de82ad00c200ac79d826104721844307922d00563cec083810912763d5433d81ef016506b61568061056244a47da419d87b23c14298419982c23e6204fc06700563cec0218027013e437426f82d3119e3f020cbc1611ea9050e50984a7028617420c9c02b1e76140428c95111ea906460b8849908d2002c1788f9882e305c41ec84a120d62844830802b004e377423487dd0c021f3c09f84bd27163f942054189810a00ac79d80270212078c3f993f905a61e543f1877313863e620b8c17108d2284483086010a6222f496c840b0e5e)) (q (ReplayFast.packedGroup 6 0x22c0058fc30012123c0ec801100263a3c1e980271bba1fbc3fd85bd008f11347e2846108c6126c8e884bf010a3c5200bc10b035615ac63589890b75004601380110a02005c74780471e5e3f12023c0470011005e0058fc3088e002c03a80110a020b4c0158fc3001207f401380571f8a126c81c802f01c6005c0c0405780563cec02580b700f21d9416980011f8e123c0138417106e1ee430e8f5500ae3ef400b861f093e1b349f186c10105005e0008fc703de51a403d4011816e00ac79d800b1f86012c0008fc700223d5400b8e8f00ce02247e29121020d022628c84470fc1019e0fe802b0315005e0088f5500ae3ef4169800b1f8600242d0800100563cec00b810b1efa023c0f78851034e497c7e290070fc210dc04a401780223d5402b8fbd23363eac05e80b700163f0c00481d900023f1c0158f3b004e019c7da827105c208cc7e08fcd002e466413987b1011e02342ed94c1040d019e0088f5500ae3ef4169800b1f8600240158f3b0122019c7e682e71f8207d44288fc50126022404ac1691f91024e0158f3b035206c43af8f1480cf00047e38009091e00ac79d80b304e607bc2ed8f7d0356227a02bc02705b20b5416d8fc11f6a3f340489198802300ac79d943300223a3c05080448023419c3b580b7001644e47e1400b83fa00ac00590a90301002e00590a91d1e11242208fc91f8a146444a400b801600447e480671efa023c02b81ef012a00047e38009091e07640158f3b004e019401e80ed00f21d943b587ef0ff603143d882d3040e038c24d8fc507aa515c2d1845280af00240158f3b1eaa024c747803d01da01e43b287930f72015a049c0671efa00447e481fd00023f1c0a98f15237211fc0df81590fc2155c2ad840b120a12ea033c0111f9200240008fc700563cec085856b0c6616ec74787a321c605a47aa83ef00af50cc7e280378a022252008c00b001207640158f3b0bba04c401e950522063ab2005c02b1e7606a40d88056801307f47e5800b00023f1c004848d1f8a00447e4802b1e7600dc7e184e3008607dc29191e520721c9c0199363199200340ab4043805607f40c240119f9200ac01b84431f8500260058fc900121124747801121523f0a008c00b1f92110c004c0091f9a00447e081d700163f247e580011f8e022c0158f3b004e019c747803d01da541404e87670ed60b6413887730f623ef43d3804303e63c547be82bb035608d45a88fc280cf00247e680111f82002c7e581fd0056009c0558067012609c404f87a680cf002c7e5806b1f8a019c7aa85231f9200ac79d925120723f0c9b184e312c102ae7e5800b03fa00ac07480f11e2a3ef404680b3013f07dc0c2409380123f340088fc103ae00047e3808b004e1dfc41f87730f56010c78a804f0101010e0eb802b1e7606c473780eb040a0ab47de83b50c1900260088fc103ae00047e3808b00563cec17380091f86024c78a804301d2027c098809d80ca027204fc02b00123f0c0058fc91f9607f40c29251087a3f1204ed0af2a09024e0048fc31f96009c6ee849d16a211fc03f9043097900260088fc105ce075c0058fc900023f1c045802b1e76138c0098e8f01260024022846312ad024e0008fc70116002c7e480111f82075c17380131d1e00ac79d8e251e2a03a42318041a9fe1dfa009c065088a03b485780aa8023002c0fe802b031600ac79d800b1f9200447e184e31f9600047e3802700263f3446e88d91e2a023c231895702163df2009c02b1e7600447e1804b1f9607e4013849d120e3ed400581fd00023f1c1708013118e023c0468f7d038e0ccc78a887508c64372009cfbd00021a647e48fc308861b14440806e802304c40058fc9089203b40158f3b007a3f2c0fc8027093a241ca8287670ee6004478a81b1013a004c31b40118ece42ec3b2910b00563cec01e81f9004e12744838fb5011a2d448dc88d911920ab40d48fcd05a61c0c15180110fb500de9288184801700dc7e5800b1f8a010421c8fc2808b389478a40419f9612742f48027097a130c3478461006e00047e3800b1f8a123429a802b1e7611ec23f8f1501d206c44e187750f1a438c02080c702d2106c7aa81532866142404f882b135101062208e8e806f3f2c0158f3b004e00dc0208e8f007a03b403c87670ee612742f484bd08c211fc08c4041836a00de01b80e901da151478a4037893a00047e3800b1f8a12341ea80371f8617a402087ad0f2a1d9c0158f3b009601ac045802700f23a3c063877f05a605a47aa81090276011404680e3119207cc7e08f7d071a4402022c027006e12740158f3b1f86012c0008fc700163f1424683d50bd201043b380791d1e05a47aa84bd09861a3c2308f15091206c40a9859d111a027a020c7b30ffa00ac79d804b00023f1c013849d097a118422683fb0ad2182c04185ce806f002c7e280011f8e00ac79d85010a2a515c0498f54801700ac01380058a22129c2f484bd098610b450981430b1e139c79985668003001400080af29de3f2a000c0411e2a00047cc802b1e7606c401b8fc3009600140058461008a3a3c890845c815f00047cc81d900823c540158f3b093203a4002802720c2140428c81931eaa1e5408187730bb604dc25e40a380ce01947aa809582d23a3a020c0a30081024e8349432810b22fc28980f2808300047cc8005004e) (q (ReplayFast.packedGroup 6 0x5c74780031f86111c0058fcb000a00ac79d80171d1e00f400980091f323774000819320ce1dac2f08f1509b2120c01d4001800a000c7e18017002600247cc80011f8e00ac79d80271f924ad427181870a4e004423084631e2a47442309427043e332407a84ce8023001401580031e763f0c7e484e3002e061c0a4814d00023f1c0058fcb091e0f4c747803d00123e641fc87e50fda1fec3b7844d046217842b48f7d09023c52005c005002e004c01585230a22061a002c017002600247cc802b004e00dc216802f00660f84008800b1f9607b42f6904f000a416c67c8043045a0dbc457401180063f0c00b84471d1d002e0098037085a00840158f3b002e3a3c01e80091f32009c6ee80110bc23c54005803ba2d215ba008c0011f8e123c0088013006e10b401980031f860f4c0158f3b002e3a3c01e80091f321d943b387fb0f660fec22682310c1615a47be808303ce068410f848a8023004c01b842d0042000c7e180011f8e009c6ee846108c6004478a40378936004a001c013006e005c747801300123e640008fc700563cec0138ddd093622542e9803b1eaa011478a80e7000611247e4800509b23f2c230848f03c6064c0c487951efa1e84026400380563cec0848023002e3a3c0048f990002009c2f087650f2604f47b781e31f823f2c46c80030081011623f805b002100ee00985d30936008c1eb802b1e76005c747803d00123e640008fc70116009c0f4925123023f2c169848f008a3f040f2803b01663ef41ed80ef09d50116009849b0046009c8cc803b8c02345a00bc0091f3205ec85480091f32065c00b802b1e763f247e184e300023f1c1e9804b00123e6401384431c4a3c5423183f90fca1fac3c9878f28c226a47e58f7d0082413c34781a30911005e0158f3b1f923f0c27180011f8e0f4c025801300123e6401381a902c2087c7aa91d10212118409587910fda110c1fc401380123e6400981611d1e0eec0158f3b007a00ec0d4801700023f1c7e283d500d600247cc808b1bba15eca2b82671e2a1fe485d81b70ede3df403e8c31021603bc3a981291f7a092c8b48fab00b238da01dc01700123e6400980011f8e3f141ea802b1e76009c0b08e8f02ca00f47e4862f087e3c54a2b826723721fd43d98fc30fce513c27184610076153200bc0091f32004c0f48fc50056009c2808017008a3f242818fcb008e08b482d8cf9258241441958069050e00247cc81e9000200ac79d80272922055c587801d1efa4a0c0d780ad1e29011e7e280451f92140c7e580090bda3e62022c0091f320594009401780123e640098165002d010e7e4855500c5005e0048f99043a14047e280091f32004c0f48001002e524458780430b22161a021cfc90a063f2c280800920b63e6200bc0091f32004c0f48501002e3f147e485031f96010c747843f008a32940238f15011a33e41d288e2808f00247cc80011f8e3f141ea848d0bc2416c3b285690ff6114a022cfc51f92140c7e580171d1e10fc0158f3b007a06a428080091f32004c0f48027008a3c5422e849d20b633e42308591283e13040a288e2808b00247cc8fc51f92140c7e58501000206dc2f3858720b5010e00486ac802f00247cc816100273f140048f991eaa005c009850702f63f22009c017002600047e38fc50086515c0048f9902f610f47e4404380023f1c1ea848d1c3e1fc200bcf551f8a00047e3802b1e763a3c01e80170962010ca2b4017808a3a3c0098f551f8a140428585071f963f242208fc500123e640008fc720b6005c2b4847f0c4e3c540ff87fe808b00ac79d8e8f007a004c7aa810900023f1c7e283d5091a00247cc8fc3224201dc0228fcb0a02416c2b486270ffe43c43b487e9292e01f432483fa802f00247cc85eb03da3f140008fc7004e127482d8cf9098215a431380230ffe088c878861f292d004e0158f3b1eaa04240008fc71f8a12340048f99004e11840098fc308c63c5400b8e8f224201dc7e581ed093a17b426080450a021be467c4045809647e4021c7f50ff2419c3b7884727f1005e0158f3b021200047e3848d00123e6402788bf084a05ec0d48f7d1f92076c21b850718d60c243c440139eaa11847e280091f32009c0098f1500823f2c0f18016808317b47af401780123e6400b8e8f02f63f24283802b1e7600047e393f90f3a1fe421e9456802f00047e380170b5e3f2200bc0011f8e00247cc85f301ca19aa009cf5508c200047e38fc5091a00247cc802b1e7637748dc8b51036e070c7be81db00263ef48548e8f007a03bc00b8fc90be60bc425d849f2a2a18ec4828350802f10fc283807906121d92009d1b900b638dc8b440118936002c8e893d10159002e241807f25890026008800b1f8600047e38009091e076404580131e2a005c0208e8f00ca0ad487940418026011200bc0ed0a89004e009801100163f0c0008fc70012123c0ec808b00563cec074846301460102009c0011f8e002c7e1800900563cec7e484e3002e3df40098569008607bc08b904709fe110c0048fc90bba16840fe8cc129a617d2009cfc900ae20640158f3b00023f1c004800b1f86005c7be808b091e076400880131d1e138c2ee83d3004e377402180530486152c41484370ffa011a029c1ef0b4200046ee85010a062c3c7e2849b207210cc1f08b7700a638e202bc0011f8e) (ReplayFast.packedGroup 6 0x25607280e7012a1c02073c0e70f824722073c7c1127e422458d894927620dac1d440e58a522e82070c55f26cd036606288cc819f2f4c1ba8c6c80971aa402540cda29244ea00bcc1f1a36005c57240c7819a033c49340c587022342061c9a5052a0acc7d740c186ea21da045c52d01a9021e383837680eb188c807405780ae022c03a82c90cd201ba03ac08700ae003403a408b80ae1994043c8a306ea22aa03ac0570ca60cb4480405780ae2494472837311c1015e02b8bcd0185015e0608057018601d447a8375126901d69b3856306d6388403a8375011501d603a8825102e23cc475808711d9022e03a8825102e24bc499892b010f168c4488f33120101d6043808b0ae240944c04057935e015c03a40c18182030e48483751285030637580c111fa4dec43f40c191ae1bac9bd888480931bdc024853b0ec5029e2c880a7031e0d7205cc201062e02e2016c01b005902fe89782d08173483c28f4035806a02e2016c02d1f3602fa05cc68b0c120aa405c40bf8e5e02f61318552817319f43658680816f22645d840b586f6324a059c8491e4502c605880b30e2a3942059c28f10961a92058cfd9051e3b4204ec5010fee169c04e40afa91231fc16540ad819a44c2055c375153500ae0158be881470dd463140a18a7a0d6204fc38306ea286a01cc37b007102762d18a4a812b1a4418886b50da1024e29e85de812314dc269408f8b2e4af2017c2c9005e023c2868994805f00bc28093b100c500be9d885630d1a023c01786fd0b4e14d4952880d0122024c263907707d6184c2fb8855065201a440a8a9281272a3c1c78aac81231bf42d3873b10e6024431a806881230dec556402f94e229d42b18a79005e01a2047c3670a0214d40348063011e169c37e8091150610741b585630e4629e436e93a320fd024604780690a6a0dac2b18723012e1b749528929101a0fac83c83c6811f4e443468a8906d6158c39180970dba24a49d0805321560e0c206933d13b902362ce81c9106638949f88cbf0aba2c3a03ec0d900f902261f892a680f7037c03d4085a7062fba03fc6dd0e7901f638b80fa80f703841ad407986d615941a54069826629da005c2f902aa42ac34a94150015018e346806925de018c201800a8097012c4d94077a872127c49f91c922464a3c35483b280d7009402bc37500ad009603a8bdf004a2e3c0358bdd062e01dc29688ef17b101de53f807517be194c5ed4075971e01ac5ee8841004901ae53f8667174501a69c5815505f1019e2fd868700421024651814f05ba25e42d980e108bd016e35b949a80af019c02b8c7716f60e0c50b802510e2019202bc05718f2312c02d865118e9016e033893912a200a402d406780ce015c63c406798e6197462540658d8612ea02bc03b00ad018e17c92f480b73e3c5bd40598b324af202bcb7b06f630da01dc36b09d21c8a01bcc7f05ed001600285b910d9001600280570aca1632002c5b9000a0164a49834909b5001644b803b00ae162c162805b006e001436f871328f62c3c0334005912e018c00280e301f216e4032803b0166162c1a08677231600dc04d4065807616e444b805b00ae3e9c2c582c5006e01943ac815700cf0db40c080ff10d5019601d889700b6018c17d821280c716e42c58499093e1aba02dc0570b1a159402d805709b6162c2dc80370e6e532c2c685610d3a25fc16e8d2e807716e401b88c50c2e22b43a586df28f627dc01d405b80b61b5401b858b082a026a02dc58b0b720014456849f00b61604a3d816b06f219b49e891cb0dda34ba02dc8ad0b721d2401b88970db2016c0f881bb26f602cc337918b0135016e36c88ad0b72162c2c2866d27a1015e02b87590c2e16e41d388970b16087c25283c480b300dc2644057912e16e402b87490e961b7ca3d81e7045221aa02bc897068a00dc45686df28f627dc45686dd006e00ee433809a806f015c01b822504d500de01d80570b72162c2c6803700b21e1c137874b0746121c0cf84b90062217ca23805a80b316e4436858b0b72016401b80630dda032c948834080c7016425c858d00b71594697405980b200ec02b84870795016602b86cd05d100de2dc805922261d243a582ef020a00da02cc58d0076015c44b83a3090e0e84109810500c900ee02b85b9265a162c07080cf01be12642568859093e00ec1a040578b1616e402c805700b6160444b84150daa0014456833f0cee0c5407c918a80af01642dc932d112e0c3c0cd80570742018c109894b00cb05dc87a40638b16072c1ad405b8dbe1374416874880b3162ca3d86d90829015e88988591295014e9fe8614809f1bec27880570fc1013637687c5009a1a347cd84b90bf6184c4d989050b2e162c2c985ef0be21794242917b009e1a740c1822700a5015e224820e80a717ec45a89b311de4c1434686d11f3603dc441862b1e8e0a32027c5fb0d1a184c83a81a4809b01342fd868d0c264904400404d93661a342fd868105721192025c6850c7e511a023c34f158901165828a7114ba094c548404394de2bdc5ac824d17cd01064448dcc807b0e644d6403b8f96175c01bc6df0f7d00be312911080572dac1348a84804f42ac89489c6802f09a4000401380c2103a008d3c90b6d002e99192f506a601848e740098b2a165c26740058b7222b417d87488007005c31086188003)))) (q (q (ReplayFast.packedGroup 6 0x263200ad013003248ba008c6ed0dd60d42005c00b00222f34790400b80224ec4008800b203e3c82005c02d181a002c017802d19e61bfc1f3801126ce14d40168ce119e60054375937b276a336c1c38360805f00b444e400b8022020c40e802d174e02d4016802f001608dc5d3400b8022020c00a800b25e900be7108010805b00b4037864f00d100b6008800711a6192403440158d161902008cf210c822eb4008806f0cca01a2008cbad00ee0952002c0150a5a00241cd80050a2e00fa002c02d001a00fc4388035000a09ec30280090022051a016c52d00120e6a002c6bf0022001413e803f10e21ea4153833904c62aec02e81cc8023004435489150d0a03ea013c54701d5001600a803f123a001400a8027007e165c0048827257a2c72002c3a7000a031c2684027802224dc00284d70d521a1425987450cfe171425c85d8802b002479140118daa00540088009004e235479140278022002400a86d5004e1a1c9e889e2804f00440168027005e1c3c388803901462ed40248be0807300443288082802300b4013870f0e0e00e402582410021012e3838015041a0dda01cc0270e0e4542013c039004e002429682c2807f002404d4039802a1b5434393d1004e00245064027802a1b54013868727a2021a017c707005e27b40178009161900be01780091f3d00be00a802f011e1c1c8f6402f8e0e1c3c01789711a26192456c402f8a5a00241e0402d802a1b543e24015805e00b400a8b8906f600bc38380150a5a1c3c5de8bbf0096192c0424015805e1c3c01f86c3002a4f240178015007e0dd4361870f07b9005601786f10e1e005401f871d10ba20343888039098e192c051403f805e14b401f802d2706012c1c8403f805e14b41bd802d058600b40259192807318f4272402f8e0e00e401f8085005e012c5f2402f8e0e00bc543403f8e0e1c3c4b880390c9e2a1a01cc0390e0e4f6c383870f0c9e25c201cc0390e0e01c201cc04b004f009c38388a0804f009c383802f8e1e19244b840278e0e4f6a00ac7110e0e0054388870706c600b401c401581820d8a007c9a501860abc78d400980b2009c00a92bd005a164c2398695001e00241cf92b30dda17ec2c492c30ada015c0174009802a009c01692bd001211cc03b800f07960c5401f4059845600b201fc11f0ada1622016c027002a4af4007802d007e03dc2cf403f802a009c03b8059097500b600a8027109201dc25d4027802a009c424826a804f00fc00a86ed001e26cc01386870bf616cc1f289170a62418c374814f28ea08ec445874c804f018c064800f007e005437689b3004e1d6c3a6802c804f00543dd89b3001e019c0134063801e00544d9851b005900fe1358015041a005434386dd0dda003c4d990ab0b66146c0a7873108e21622016d0ab029d0056045852d002a0e8c1088247039e16b49ee81f30daa1d2200ac52d039e022c007868b00c60e8400a86d50dba00fc39f93dd0cf600b463789730932252c01080a5085e3e8200ac06307421a2c00a808b001e01ec035803500ea08744a580e300da014c7a880a50d9101ae2ce80a9044201aa03ac01b0179018e045800f0d16018c07383cb0152252c35e839d0e8e01fc3a54063843a022a029cabb00d900562df808a801f003c29680d50b22014c2e585c900c60054035c68b1ee600fc43589450e8d00560298015001e170a031c053002a003c031868b0b85018e0298221001e005403183cb0e8616442e3800526f61b5c33d80bb1062170a031c3150b8500562c885cb0b92171c00280e9235a1afc00a80d101c604149a7405380a601ac065887d001e014c031806b0b8608840658f770d16252c05280bf014d01ae0318f77128a25543a586df103621aa031c45b06360cea029c52d001e0352027c52d039d003e34386ed0b1226cc30780530b1e414c027800e80a71a1c120800d0dda4dec2bc8258809f17ec02980ec805f2c7c71340078aea013c9b380b102ca0d9c8448b0f178200bc1b587230dba4e8442d868d0c26014c035840d267a256c055800700960264031843129ee01340008333013a01d406989fa8163013c5e0802f06d61c8c36e93a110b61a34309805300d6103499e895b1e4a02ac078831303020854380409d813a1fdc27e8a4681573e6c027836b0d622412035c021215650540aa8c9c809f026c017c5fb020221c434a805329161bb49d88103005e1c1c0f5402fa916040c9d890890d2a51dc01793990d2a46740a58077075601342e7887100a6522c30a806b215241d48e78429258e47241d681571e9e013c0c686e1071614dc058402fa76221c4a45810321121a5430a805300d64e6436186ed00c642a4206814b187e1c7c21492c707b600bc05580f282074d249d7406b809a01aa080c0771e4503ee3688747118e1d12079c04d0d8603cc012407784f21a54376873100ee03de23d858880ef013403b40a381462f2a07ac6010a823dd435386eb233a3ccc47d900d29120cf421140f3805e29ea078d19b110e186a077c68d247609aa076d129136503ae2a4929c80af41d479a8330809f015c027401589561d0c00a40e982c622a2057c9f3015d039e78182ce81cb0a2c1f9860681331a3439180970dba4e84494805321560974894815d0819025604a939101350256072870701320254354810103f2496204cc60b0131) (q (ReplayFast.packedGroup 6 0x4bc9cc80671fda0054752404d800a1f7a007c0050c5a1f7a002c04d000a021c03c804d000a021c03f800e809b00a4346807d065900a60428075009a02341a8808b0c5a00a403b805880530d44014807501160186030838500c90236042837b00b9021604a808d009a3e340378099013a015c57680a315fa02142d38bc115660b8c1cb89d6813b3e34003806f15d62b7457b8085013a2f04558409d9f1a2b742d382e3072e275204cc0070116021c5e08cb306fe0df4529839516a9025604a804d0c5a012416480871a49025e9e3878509850236026809701320da4316808c8133025c003809906ce015c045897a812f025404b8c2b0133001c047409786ce1d04026809506ce021c04b800705bd025e25d84051a490256361804d00f612ec202816e811b02343278649184d023616486431521013604680e1072e0132047c08f0127015c0458a90811f2a4c0438c24809b01341ab80498092022c164404d809a023c02b832e811f0b7c0438740811b01d41a8804901160134164400b8876002a045c6550015021e330800a810b14f400540718a86002a00bc591002d01b60368070807b166401e405d80da021402e807b8cce002a014c06f0051003e03d80608007023c04a800f080202549d8800322fe1b3434c80ff2112001c037808d0a6a05fc2b2800b22f652f4323808715ee18c457540878caa191c56e400381fe4ec404a809300061ca40b990a90e421b7c27d9089001e059c047800700de002c71281791326025c043808a812f01bc3c291330f6e12f2001c16701fe05fc040890f000502568ce817f1e65024e007808f0801003e04793b1215203fc037936702fe1574005808122f638942b28f33003e059c13f8001001e187c05180930f320a2421c8fb281272a8c57e8aed15260e4c050400f8a6a001c03786990d9a0bd4254800f0126191c534409381462bf43188aec811f022404b817f26cd0236274872081134ec4854800701fe01bc040917b1c4a422401080512072266436680fd0112197c04640898c760eac0bf80890c3e0942046c0fd0c7642241d580870016022e3de84430f2d0226005817f0f363fea043c00b031a09141c58db304ad01be286806d80de01fc03640838d220a7a03fc08300fe0172041c7d100ea01dc324800480ff01dc00287d100ea1924031c37500c5001600288b280f700145464079800a2cd2038c00500e101d6002897080df00145cb406d800a0b5a035c00506ed01a6002871880cf00143e14065800a276a031c005154d01860028a6c80bb00145434059800a2ada02bc6470015014e2ce8026809f013c5ad83071671013e1808303196d012e04f894c801b1bd40054005801a0012021c3f10015010629c800a806f4024802856b1f1100d69b389e280230044715402f80221052016c0110a25009e00892d0801300448b44005800a002c3348663059100160048027000a3e6c017832d0a4200b2017c009004e00144d9802f00c210348558029020100be2c48008804f0024077800900ee0e547914009801619741cd804f006a14b40058041005e009c004854908b10026004852d14ae14b415683b50706426c431883910ba201c3eb84cf049228245268a35066a24c42f181230d7216a42d38017148622c451d87cd024e010a013c02f001214b401a8a57001600dc01a8041005e009c38d804b002e08043ef404b8a921ae201bc041005e14b422c40278a5a116401380090a5a295c34b80370d72005a01bc011211500be01a852d006e002c020804500a6012c013802e809708741b880b9097500be008800b0082426c42e880d008a14b425d8691005e4dec67d929d068e005a022c01127b9010600888d5011500e600888d4806f00243a840358a5a002c3348a80805f004434886b926f6005a016c5fb0b121a1c23d903b08aa24141854017819a015c02293670a6a00b400b8bc11c424ed494e8cfd070e00d41ac809501b5005e01b8017008a388456d804100ae118403280570082002c017808915c500be02280db019e0254017403780ae0104022802d0096002c60e8e21043a0dac60c83cd271e022417f8811101a036c3b08835012a1b1c01c40178082002c1f884e108c20114016804b043a0dac1e680590816017418b8f3304be00dc00b824f1f61017602b84cd00810166022804b0016001c7998037000209a43338d1c80af011403c802c808300b402b80b710920104022802d0096025410e836b276a02340968321037616b202bc045005a08741b5891b267a03145d8404ba7620112024c64d0015011602480450a6501261b9837b16f101165ea852d008203640228bd50cca29f41ba8a9c808b01dc06740438e0a119a020cc6906ea2f4201fc3f5001500e660f8007184100d60058bc1253a38841b58bc11a0e33f40038f331a1634249c8809301b500be0038ae4805b00b41ba89f4805b28541c18b788033110400540158892002a008c015005e1cac36886a70021005600a86ed0dd60d4435387de802b1bb43758351002a1b5c395891925590056016801506ca00b437686eb001a00d400c87de806b1bb4375825f008100b6016802f8dda1bac3ef402d865a004200ac015005a006439586d70ead00b601686eb06da1bb4377825f1b9a222422b8045000a4f04021838f1be500b63798324802b1b6c00a82ed05d6) (ReplayFast.packedGroup 5 0xc0b4801e801710c4219803301be055a004c0170021000e0108003009602d400e84bb001626f400381a9055a1a441ca801108160a0c7598009038a224c78e40099d6606a4449818100123c72005c0b50096000c00e84bb000e00dc027825f0c0600441ed8017000e004c18c92350d063d7c00581b9037a0602027c0b5000600744738037927e0a0200ec01d00a6012a00ec0b5009600dc00e80ab012e01a4056828127c6000402280b12002013c7f44069a46a52fc1f19517014d007602580b5000601ec022806b07b5000e00f80b5009605d40bd800301fe1a7c040801d1c4a1f4a025c04b000e01a409a407b815a0a02034c07b00e5012e01080730096192406a402b918622e40128b6916ca27a40368b670c86080c015909704e9010e000808f04d225341bd8042805300a4758404f809e29ac03483050591010e01e8125010d00ee01e803f00860212007c03b001d025e01d8096809f00ec027405d81ea0172059c03b0165001e003805c817300ec16640b79182017205acb6d00b902c601d86e0815700ec3bc40a9a5b60172053c3ff00b9029601d839a814700ec1de409b8076026a050c35300b9027e01d8298813b156402e4099a33a017204ac56500b90236390805c81131c2402e40878076289a042c03b1935020e01d8cae80ff00ec5c9407d80762e5203cc03b14e901de01d8b9080eb00ec5cc406d80762d82035c03b063d01a601d8ab280cf00ec65a4065807630f2031c03b1875018601d887a80bf158c02e405580760eaa028d3b100b901362ae805c807b3e7c01dc03b00b9006671980191e7900de4a4805c806b0394148402b80ba01bc1db802b000100c60248be900f62a0a005c00b006d00be140827f01ba00c40ab40219e66017200dc269005d003e3bc83da80171e2c005804c801b017439086df001a003a001c00300b9003e02e859b00690036002805d09ee1cbc96e82fd09f64d94007936703c2006c006888f017e3d44168400d80ba006c0f0802326ce02248ce8083020a1c8400694bf0d060fa200fc72900b9006e02e80070975003e00784fb00a20082007c05d09f2166c2c9801f0036007401e802309ea015400791c90e421c34429402180ba008402f919d0019017602e806300f601b202dc07110750166038911c809b403c7c5856b201500be05185ab024100a67fc800b1ff5008e8478f8d00d5005600b802e801f2f0406b4005800a0c340144005800a003c20487de801f0014026800f002a164c95e8b5111f2018403d8068802b00a402685f90806003c011801506da04bc38b892d04ee13b49a24015809a0014202805b2152100c00780230ac2))) (q (ReplayFast.packedGroup 4 0x2efc008805906fe00544fd401f8b4a424a008c01b002201fc00ec051065a006200dc0070033026c05180610c9e02e400c801d0166006a00ec0610146196c052401b800a096c34a80512646473c05040198146018432d89b30149005e7ce8074802726ec68c8078801b00d4002c05f001a023436f800509ed002e196800b0171003e2fe806c801701440058007001e024a005c051001e1a6c99c800a801f003c005c00b0d3601f4003801180ee192403c400f80161a6c1b9838f066e18743998f5301361a2c01c8025075e009c0078017015e29cc45285a500aa2192007c023007200940038053004e005c05280e500b62dd2005c0570d360dec052800706ea0192000c17d0001000e04f80018152003c0108003003e0134017816902be017c00580070026000400c8043002e004412f88e68003004c00780210006007c026802f00022c3c0b2815f02d2025402f800700de229400e81c700863d0400d802a803b239ca8483da8027003c0108003003e0134017809500be002c003806f00e6004c366861f008e2bc401f8ad68027007c026800f00de02540018b0f02ca057c0b4802100164c740e380f902a21b4467f919908fe00a2005c5190015003e00f804d003e008400e80950026003c0248947006100a60588028803b008401780028027) (q (ReplayFast.packedGroup 3 0xdd403140038006002c00380570036001401e801900de0024033802d008a020c01d8071003d002e00d805701a9001e1bd80008007015c00d81ce800300640008003013a29ec0058073000a000453c8007150200fc0209077101640ac03789bb0dfa002400983c8801700044de4003800226f4000801900e600140008a79004a01c403789bb000e2a0401f801f0011000600c808b001e001c5f08099011201bc5f38051016e002c0128005001e00640378be7177a00440018bc906fa3d6c0488b1500020032007c01900de005c02880050136002c008805d001e428c437880d0c922efc01f8015004a00e47a94015800a) (ReplayFast.packedGroup 0 0x20dec00e80030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36007 : (runProg 6 (evenMask 217) (s36007,get4 s36007 0) p36007).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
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
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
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
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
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
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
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
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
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
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h52 h64 h76 h84 h90 h93 h100 h104 h116 h117 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u94 := (R u30 Z1500 30)
  have u40 := (R u104 Z2030 104)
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
  have good : Claims4 f s36007 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3666,(R Z7740 u28 28),(R u1 Z4 1)⟩,⟨Z773,(R Z4951 u90 90),Z773,Z773⟩,⟨Z1744,Z5433,Z1744,Z1744⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6586,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R Z4060 u90 90),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z968 u84 84),(R (R Z5082 u84 84) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u104 Z1965 104),(R Z5576 u93 93),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R (R u117 Z2770 117) u125 125),Z6795,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4295 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1193,(R Z5191 u84 84),Z1193,Z1193⟩,⟨Z2189,Z5755,Z2189,Z2189⟩,⟨(R u57 Z3032 57),(R Z6922 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z593 76),Z4555,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5337 u90 90) u93 93),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R Z2342 u125 125),Z6142,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3385,Z7325,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3733,Z7819,(R u65 Z23 65)⟩,⟨Z798,(R Z4978 u93 93),Z798,Z798⟩,⟨Z1788,Z5485,Z1788,Z1788⟩,⟨(R u52 Z2620 52),Z6723,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨Z270,(R (R Z4126 u84 84) u90 90),Z270,Z270⟩,⟨(R Z1046 u53 53),(R (R Z5109 u84 84) u93 93),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u71 Z2016 71),Z5610,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2849 u53 53),Z6823,(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨Z436,Z4362,Z436,Z436⟩,⟨(R Z1231 u84 84),(R (R Z5223 u93 93) u100 100),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2232,Z5841,Z2232,Z2232⟩,⟨(R (R Z3118 u116 116) u128 128),Z7009,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z647,Z4618,Z647,Z647⟩,⟨Z1588,(R (R Z5355 u90 90) u100 100),Z1588,Z1588⟩,⟨Z2401,Z6222,Z2401,Z2401⟩,⟨Z3443,(R Z7446 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3818,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z851 65),Z5022,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u52 Z1828 52),(R Z5520 u93 93),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2665,Z6748,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z315 7),(R Z4168 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1114,(R (R Z5131 u84 84) u100 100),Z1114,Z1114⟩,⟨(R u104 Z2080 104),(R Z5665 u100 100),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z2876,Z6852,Z2876,Z2876⟩⟩,⟨⟨(R Z518 u12 12),(R Z4404 u93 93),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1372,(R Z5250 u100 100),Z1372,Z1372⟩,⟨Z2250,Z5982,Z2250,Z2250⟩,⟨Z3256,(R Z7134 u28 28),Z3256,Z3256⟩⟩,⟨⟨Z689,Z4704,Z689,Z689⟩,⟨Z1640,(R Z5379 u90 90),Z1640,Z1640⟩,⟨Z2434,Z6318,Z2434,Z2434⟩,⟨Z3506,(R Z7588 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3861,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z913 u84 84),(R Z5060 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1924,(R Z5550 u93 93),Z1924,Z1924⟩,⟨(R u52 Z2682 52),Z6770,(R u52 Z2682 52),(R u52 Z2682 52)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4259 u90 90) u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1145 7),(R Z5163 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2136,(R Z5688 u100 100),Z2136,Z2136⟩,⟨(R u121 Z2957 121),Z6887,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4473 u100 100),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1392,(R Z5314 u90 90),Z1392,Z1392⟩,⟨(R u76 Z2281 76),(R Z6062 u28 28),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3335,(R Z7254 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z722 7),(R Z4923 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1700 65),(R Z5403 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6422,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3611,(R Z7633 u28 28),Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3675,(R Z7745 u28 28),(R u1 Z9 1)⟩,⟨(R Z781 u12 12),Z4960,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1758,(R Z5444 u100 100),Z1758,Z1758⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6618,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4072,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u52 Z974 52),(R (R Z5087 u84 84) u90 90),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z1975,(R Z5584 u93 93),Z1975,Z1975⟩,⟨(R u126 (R u117 Z2806 117) 126),Z6800,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4307 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1203,(R Z5195 u90 90),Z1203,Z1203⟩,⟨Z2204,Z5763,Z2204,Z2204⟩,⟨(R u121 Z3046 121),(R Z6936 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z597 76),Z4566,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1554,(R Z5342 u90 90),Z1554,Z1554⟩,⟨(R Z2347 u125 125),Z6166,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3412,(R Z7354 u28 28),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3752,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u76 Z802 76),Z4989,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1805,Z5498,Z1805,Z1805⟩,⟨Z2651,Z6728,Z2651,Z2651⟩⟩,⟨⟨Z293,(R Z4131 u84 84),Z293,Z293⟩,⟨(R u117 Z1056 117),(R (R Z5114 u84 84) u93 93),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u71 Z2022 71),Z5618,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u117 Z2853 117),Z6831,(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4374 u93 93) u100 100),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u57 Z1239 57),(R Z5228 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2236,Z5856,Z2236,Z2236⟩,⟨(R (R Z3123 u116 116) u128 128),Z7056,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z652,Z4650,Z652,Z652⟩,⟨(R Z1600 u93 93),(R (R Z5360 u90 90) u100 100),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2411,Z6242,Z2411,Z2411⟩,⟨Z3449,Z7490,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3823,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z864,Z5029,Z864,Z864⟩,⟨(R u52 Z1838 52),(R (R Z5524 u93 93) u100 100),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u52 Z2670 52),Z6755,(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4180 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1123 u94 94),(R (R Z5136 u84 84) u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2089 57),(R Z5670 u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u104 Z2907 104),Z6859,(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R u76 Z523 76),(R Z4422 u100 100),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1377,(R Z5255 u100 100),Z1377,Z1377⟩,⟨Z2259,Z5998,Z2259,Z2259⟩,⟨(R (R Z3260 u125 125) u128 128),Z7155,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R Z701 u94 94),Z4724,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5384 u90 90),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2441,Z6346,Z2441,Z2441⟩,⟨Z3522,(R Z7593 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3875,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z926,(R Z5067 u84 84),Z926,Z926⟩,⟨(R u104 Z1951 104),(R Z5560 u93 93),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u52 Z2686 52),Z6776,(R u52 Z2686 52),(R u52 Z2686 52)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4266 u90 90) u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1158 71),(R Z5169 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5695 u100 100),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6891 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4486 u100 100),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u76 Z1430 76),(R Z5322 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2295,Z6086,Z2295,Z2295⟩,⟨Z3353,Z7265,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z736 71),(R Z4937 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1706,(R Z5409 u90 90),Z1706,Z1706⟩,⟨(R u104 Z2485 104),Z6462,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3635,(R Z7688 u28 28),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3712,(R Z7753 u28 28),(R u1 Z15 1)⟩,⟨Z787,(R Z4969 u93 93),Z787,Z787⟩,⟨(R Z1762 u100 100),(R Z5453 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2605,Z6698,Z2605,Z2605⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4090,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z982,(R Z5096 u84 84),Z982,Z982⟩,⟨(R u7 Z1993 7),(R Z5592 u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z2813 126),Z6809,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4322 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1212,(R Z5200 u90 90),Z1212,Z1212⟩,⟨Z2220,Z5774,Z2220,Z2220⟩,⟨(R u121 Z3056 121),Z6959,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z615,Z4592,Z615,Z615⟩,⟨Z1563,(R Z5346 u90 90),Z1563,Z1563⟩,⟨(R u126 Z2384 126),Z6182,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3420,Z7370,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3757,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z814 1),(R Z4997 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1815 u100 100),(R Z5511 u93 93),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2657,Z6737,Z2657,Z2657⟩⟩,⟨⟨Z297,(R Z4140 u84 84),Z297,Z297⟩,⟨Z1079,(R Z5121 u84 84),Z1079,Z1079⟩,⟨(R u104 Z2064 104),Z5636,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2858,(R Z6839 u28 28),Z2858,Z2858⟩⟩,⟨⟨(R u76 Z477 76),(R Z4384 u93 93),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5234 u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2240,Z5868,Z2240,Z2240⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7070,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z663,Z4668,Z663,Z663⟩,⟨Z1604,(R Z5365 u90 90),Z1604,Z1604⟩,⟨Z2426,Z6262,Z2426,Z2426⟩,⟨Z3472,(R Z7523 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3830,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z879,Z5041,Z879,Z879⟩,⟨(R Z1895 u53 53),(R (R Z5529 u93 93) u100 100),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u52 Z2674 52),Z6760,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4188 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1128 u94 94),(R Z5148 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2117 121),(R Z5675 u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6865,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z531,Z4442,Z531,Z531⟩,⟨Z1384,Z5275,Z1384,Z1384⟩,⟨(R Z2268 u12 12),Z6018,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3318,Z7185,Z3318,Z3318⟩⟩,⟨⟨Z705,(R Z4908 u84 84),Z705,Z705⟩,⟨(R u1 Z1663 1),(R Z5391 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2449,Z6370,Z2449,Z2449⟩,⟨Z3547,Z7599,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3883,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z941,(R (R Z5073 u84 84) u90 90),Z941,Z941⟩,⟨Z1955,(R Z5565 u93 93),Z1955,Z1955⟩,⟨(R u117 Z2755 117),Z6784,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4278 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1167 71),(R Z5178 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2173,(R Z5700 u100 100),Z2173,Z2173⟩,⟨Z3018,Z6895,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z585 76),(R Z4506 u100 100),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1461,(R (R (R Z5328 u90 90) u93 93) u100 100),Z1461,Z1461⟩,⟨(R (R Z2320 u46 46) u61 61),Z6106,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3372,Z7294,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z745 71),(R Z4942 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1723,(R Z5416 u90 90),Z1723,Z1723⟩,⟨(R u104 Z2495 104),Z6506,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3644,Z7705,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3725,Z7778,(R u65 Z19 65)⟩,⟨Z794,(R Z4973 u93 93),Z794,Z794⟩,⟨Z1767,Z5473,Z1767,Z1767⟩,⟨Z2611,Z6716,Z2611,Z2611⟩⟩,⟨⟨Z263,Z4102,Z263,Z263⟩,⟨Z1023,(R (R (R Z5103 u84 84) u93 93) u100 100),Z1023,Z1023⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5597 u100 100),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z2825,Z6814,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z427 65),Z4340,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1224,(R Z5206 u90 90),Z1224,Z1224⟩,⟨Z2224,Z5810,Z2224,Z2224⟩,⟨(R u121 Z3060 121),(R Z6972 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z625,Z4600,Z625,Z625⟩,⟨Z1579,(R Z5351 u90 90),Z1579,Z1579⟩,⟨(R u126 Z2391 126),Z6202,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3427,(R Z7413 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z35,Z3762,Z35,Z35⟩,⟨(R u65 Z843 65),Z5014,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u52 Z1821 52),(R Z5515 u93 93),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R Z2661 u116 116),Z6742,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4154 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1103,(R Z5126 u84 84),Z1103,Z1103⟩,⟨(R u104 Z2076 104),Z5646,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u117 Z2863 117),(R Z6844 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z493,(R Z4396 u93 93),Z493,Z493⟩,⟨Z1358,Z5242,Z1358,Z1358⟩,⟨Z2244,Z5966,Z2244,Z2244⟩,⟨(R (R Z3233 u61 61) u64 64),Z7096,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z682,Z4688,Z682,Z682⟩,⟨Z1614,(R Z5373 u90 90),Z1614,Z1614⟩,⟨Z2430,Z6298,Z2430,Z2430⟩,⟨Z3500,Z7572,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3854,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z897,Z5054,Z897,Z897⟩,⟨(R u117 Z1909 117),(R Z5537 u93 93),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u52 Z2678 52),Z6766,(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4200 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1137 7),(R Z5155 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2125 121),(R Z5680 u100 100),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2952 121),Z6878,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z573 76),Z4452,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1388,Z5302,Z1388,Z1388⟩,⟨Z2274,Z6038,Z2274,Z2274⟩,⟨Z3323,Z7223,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z714 7),(R Z4918 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1692 65),(R Z5397 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2453,Z6390,Z2453,Z2453⟩,⟨Z3606,Z7614,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3935,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z961,(R (R Z5078 u84 84) u90 90),Z961,Z961⟩,⟨Z1960,(R Z5570 u93 93),Z1960,Z1960⟩,⟨(R u117 Z2764 117),Z6790,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4286 u90 90),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u71 Z1174 71),(R Z5184 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2185,(R Z5707 u100 100),Z2185,Z2185⟩,⟨(R u57 Z3022 57),Z6901,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z589 76),Z4530,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z5332 u90 90) u93 93),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2332,Z6122,Z2332,Z2332⟩,⟨Z3378,Z7300,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z751 71),(R Z4946 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1734,(R Z5422 u93 93),Z1734,Z1734⟩,⟨(R u121 Z2535 121),(R Z6554 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3651,(R Z7733 u28 28),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3668,(R Z7741 u28 28),(R u1 Z5 1)⟩,⟨Z774,(R Z4952 u93 93),Z774,Z774⟩,⟨Z1746,Z5434,Z1746,Z1746⟩,⟨(R u121 Z2547 121),Z6602,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z194,Z4062,Z194,Z194⟩,⟨Z969,(R (R Z5083 u84 84) u90 90),Z969,Z969⟩,⟨(R u104 Z1966 104),(R Z5578 u93 93),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6796 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4303 u90 90),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1195,(R Z5192 u84 84),Z1195,Z1195⟩,⟨Z2194,Z5759,Z2194,Z2194⟩,⟨(R u57 Z3033 57),Z6923,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z594 76),Z4556,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z5338 u90 90) u93 93),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R Z2344 u125 125),Z6146,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3386,Z7326,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3735,Z7827,(R u65 Z24 65)⟩,⟨Z799,(R Z4979 u100 100),Z799,Z799⟩,⟨Z1789,Z5492,Z1789,Z1789⟩,⟨(R u52 Z2623 52),Z6724,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨Z272,(R (R Z4127 u84 84) u90 90),Z272,Z272⟩,⟨(R Z1047 u53 53),(R (R Z5110 u84 84) u93 93),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u71 Z2018 71),Z5611,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2850,Z6826,Z2850,Z2850⟩⟩,⟨⟨Z440,Z4366,Z440,Z440⟩,⟨Z1232,(R Z5225 u93 93),Z1232,Z1232⟩,⟨Z2233,Z5846,Z2233,Z2233⟩,⟨(R (R Z3119 u116 116) u128 128),Z7018,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R Z649 u93 93),Z4619,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1589,(R (R Z5356 u90 90) u100 100),Z1589,Z1589⟩,⟨Z2402,Z6230,Z2402,Z2402⟩,⟨Z3445,(R Z7449 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3820,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z853 65),Z5023,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u52 Z1832 52),(R (R Z5521 u93 93) u100 100),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u52 Z2667 52),Z6751,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4170 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1115,(R (R Z5132 u84 84) u100 100),Z1115,Z1115⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z5666 u100 100),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨Z2878,Z6853,Z2878,Z2878⟩⟩,⟨⟨Z519,(R Z4415 u93 93),Z519,Z519⟩,⟨Z1373,(R Z5251 u100 100),Z1373,Z1373⟩,⟨Z2253,Z5986,Z2253,Z2253⟩,⟨Z3257,Z7145,Z3257,Z3257⟩⟩,⟨⟨Z693,Z4706,Z693,Z693⟩,⟨Z1649,(R Z5380 u90 90),Z1649,Z1649⟩,⟨Z2435,Z6322,Z2435,Z2435⟩,⟨Z3517,(R Z7589 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z88,Z3863,Z88,Z88⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5061 u84 84) u100 100),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1931,(R Z5554 u93 93),Z1931,Z1931⟩,⟨(R u52 Z2683 52),Z6772,(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4260 u90 90) u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1146 7),(R Z5165 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2151,(R Z5691 u100 100),Z2151,Z2151⟩,⟨(R u121 Z2961 121),Z6888,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4474 u100 100),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1393,(R Z5317 u90 90),Z1393,Z1393⟩,⟨(R u76 Z2284 76),Z6066,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3337,Z7258,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z723 7),Z4924,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1701 65),(R Z5405 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6434,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3613,(R Z7643 u28 28),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3707,(R Z7748 u28 28),(R u1 Z12 1)⟩,⟨(R Z783 u12 12),Z4965,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1759 u100 100),(R Z5447 u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2560,Z6626,Z2560,Z2560⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4074 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z976,(R (R Z5088 u84 84) u93 93),Z976,Z976⟩,⟨Z1977,(R Z5588 u100 100),Z1977,Z1977⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6806,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4308 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1205,(R (R Z5196 u90 90) u100 100),Z1205,Z1205⟩,⟨Z2207,Z5765,Z2207,Z2207⟩,⟨(R u121 Z3047 121),Z6937,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u76 Z598 76),Z4570,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1557,(R Z5343 u90 90),Z1557,Z1557⟩,⟨(R u126 Z2377 126),Z6170,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3413,(R Z7355 u28 28),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3753,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u76 Z803 76),Z4990,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1808,Z5500,Z1808,Z1808⟩,⟨Z2652,Z6731,Z2652,Z2652⟩⟩,⟨⟨Z294,(R (R Z4135 u84 84) u93 93),Z294,Z294⟩,⟨(R Z1070 u93 93),(R (R Z5115 u84 84) u100 100),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u71 Z2023 71),Z5624,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u117 Z2854 117),Z6832,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4375 u93 93) u100 100),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u57 Z1248 57),(R Z5229 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2237,Z5860,Z2237,Z2237⟩,⟨(R u126 Z3204 126),(R Z7058 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z653,Z4654,Z653,Z653⟩,⟨(R Z1601 u93 93),(R (R Z5361 u90 90) u100 100),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2413,Z6246,Z2413,Z2413⟩,⟨Z3469,(R Z7491 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3824,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z866,Z5035,Z866,Z866⟩,⟨Z1871,(R (R Z5525 u93 93) u100 100),Z1871,Z1871⟩,⟨(R u52 Z2671 52),Z6756,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4182 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1124 u94 94),(R (R Z5137 u84 84) u100 100),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2095 57),(R Z5672 u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2908,Z6860,Z2908,Z2908⟩⟩,⟨⟨(R u76 Z525 76),Z4432,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1378,(R Z5256 u100 100),Z1378,Z1378⟩,⟨(R Z2264 u12 12),Z6002,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7173,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R Z702 u94 94),Z4732,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5385 u90 90),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2443,Z6350,Z2443,Z2443⟩,⟨Z3524,(R Z7594 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3880,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z928,(R Z5068 u84 84),Z928,Z928⟩,⟨(R u104 Z1952 104),(R Z5561 u93 93),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u52 Z2689 52),Z6780,(R u52 Z2689 52),(R u52 Z2689 52)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4267 u90 90) u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1161 71),(R Z5172 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5696 u100 100),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6892,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4490 u100 100),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u76 Z1439 76),(R Z5324 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2310,Z6090,Z2310,Z2310⟩,⟨Z3355,Z7274,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4938 u90 90) u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1712,(R Z5410 u90 90),Z1712,Z1712⟩,⟨Z2487,Z6466,Z2487,Z2487⟩,⟨Z3637,(R Z7690 u28 28),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3713,(R Z7763 u28 28),(R u1 Z16 1)⟩,⟨Z788,(R Z4970 u93 93),Z788,Z788⟩,⟨Z1763,Z5466,Z1763,Z1763⟩,⟨(R Z2607 u116 116),Z6713,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4094,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u52 Z983 52),(R Z5097 u84 84),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R u7 Z1995 7),(R Z5593 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2815 126),Z6810,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4330,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1217,(R Z5201 u90 90),Z1217,Z1217⟩,⟨Z2221,Z5777,Z2221,Z2221⟩,⟨(R u121 Z3057 121),Z6960,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z620,Z4594,Z620,Z620⟩,⟨Z1566,(R Z5347 u90 90),Z1566,Z1566⟩,⟨(R u126 Z2386 126),Z6186,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3422,Z7404,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3758,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z817 1),(R Z5000 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1816 u100 100),(R Z5512 u93 93),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2658,(R Z6738 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4142 u84 84) u100 100),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1082,(R Z5122 u84 84),Z1082,Z1082⟩,⟨(R u104 Z2070 104),Z5638,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z2859,(R Z6840 u28 28),Z2859,Z2859⟩⟩,⟨⟨(R u76 Z479 76),(R Z4387 u93 93),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u30 Z1305 30),(R Z5235 u100 100),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2241,Z5954,Z2241,Z2241⟩,⟨Z3211,(R Z7072 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u30 Z669 30),Z4674,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R Z1605 u93 93),(R Z5367 u90 90),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2427,Z6266,Z2427,Z2427⟩,⟨Z3489,(R Z7524 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3833,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z882,Z5042,Z882,Z882⟩,⟨(R Z1897 u53 53),(R (R Z5530 u93 93) u100 100),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u52 Z2675 52),Z6761,(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4192 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1129,(R Z5150 u84 84),Z1129,Z1129⟩,⟨(R u121 Z2119 121),(R Z5677 u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6866,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z535,Z4444,Z535,Z535⟩,⟨Z1385,Z5296,Z1385,Z1385⟩,⟨Z2269,Z6026,Z2269,Z2269⟩,⟨Z3319,Z7195,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4909 u84 84) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1666 1),(R Z5394 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2450,Z6374,Z2450,Z2450⟩,⟨Z3548,Z7601,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3885,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z942,(R (R (R Z5074 u84 84) u90 90) u93 93),Z942,Z942⟩,⟨Z1956,(R Z5566 u93 93),Z1956,Z1956⟩,⟨(R u117 Z2757 117),Z6785,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4279 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1169 71),(R Z5180 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2177,(R Z5701 u100 100),Z2177,Z2177⟩,⟨(R u57 Z3019 57),Z6897,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4508 u100 100),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R Z5329 u90 90) u93 93),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2323,Z6110,Z2323,Z2323⟩,⟨Z3373,Z7295,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z746 71),(R Z4943 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1724,(R Z5418 u93 93),Z1724,Z1724⟩,⟨(R u104 Z2498 104),(R Z6534 u28 28),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3645,Z7708,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3727,Z7779,(R u65 Z20 65)⟩,⟨(R u76 Z795 76),(R Z4974 u93 93),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1770,Z5480,Z1770,Z1770⟩,⟨(R Z2612 u116 116),Z6718,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨Z267,Z4114,Z267,Z267⟩,⟨Z1025,(R (R Z5106 u84 84) u93 93),Z1025,Z1025⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5602,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z2830,Z6815,Z2830,Z2830⟩⟩,⟨⟨(R u65 Z428 65),Z4342,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1228,(R Z5207 u90 90),Z1228,Z1228⟩,⟨Z2226,Z5823,Z2226,Z2226⟩,⟨Z3071,(R Z6982 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z629,Z4602,Z629,Z629⟩,⟨Z1584,(R (R Z5352 u90 90) u100 100),Z1584,Z1584⟩,⟨(R u126 Z2393 126),Z6206,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3428,Z7416,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3763,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z845 65),Z5015,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1822,(R Z5516 u93 93),Z1822,Z1822⟩,⟨(R Z2662 u116 116),Z6744,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4158 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1105,(R (R Z5127 u84 84) u100 100),Z1105,Z1105⟩,⟨(R u104 (R Z2077 u100 100) 104),Z5650,(R u104 (R Z2077 u100 100) 104),(R u104 (R Z2077 u100 100) 104)⟩,⟨(R u117 Z2864 117),(R Z6845 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4400 u93 93),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1368,Z5245,Z1368,Z1368⟩,⟨Z2245,Z5970,Z2245,Z2245⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7097 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z683,Z4692,Z683,Z683⟩,⟨(R u30 Z1620 30),(R Z5375 u90 90),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2431,Z6302,Z2431,Z2431⟩,⟨Z3501,Z7575,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3858,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z909,(R (R Z5057 u84 84) u90 90),Z909,Z909⟩,⟨(R u117 Z1911 117),(R Z5544 u93 93),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u52 Z2679 52),Z6767,(R u52 Z2679 52),(R u52 Z2679 52)⟩⟩,⟨⟨(R u71 Z329 71),Z4236,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1139 7),(R Z5157 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2126 121),(R Z5682 u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2953 121),Z6884,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z574 76),Z4464,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1389,Z5304,Z1389,Z1389⟩,⟨(R u76 Z2275 76),Z6042,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3324,Z7224,Z3324,Z3324⟩⟩,⟨⟨(R u7 Z716 7),(R Z4919 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1694 65),(R Z5398 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2454,Z6398,Z2454,Z2454⟩,⟨Z3608,Z7615,Z3608,Z3608⟩⟩⟩,⟨⟨⟨Z164,Z3947,Z164,Z164⟩,⟨(R Z964 u84 84),(R (R Z5079 u84 84) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 Z1961 104),(R Z5572 u93 93),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R (R u117 Z2766 117) u125 125),Z6792,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4288 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1175 71),(R Z5185 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2186,Z5732,Z2186,Z2186⟩,⟨(R u57 Z3029 57),Z6910,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u76 Z590 76),Z4536,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R Z5333 u90 90) u93 93),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2334,(R Z6130 u28 28),Z2334,Z2334⟩,⟨Z3380,Z7320,Z3380,Z3380⟩⟩,⟨⟨Z754,(R Z4947 u90 90),Z754,Z754⟩,⟨Z1735,(R Z5425 u93 93),Z1735,Z1735⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6558 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3661,(R Z7734 u28 28),Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3670,(R Z7742 u28 28),(R u1 Z6 1)⟩,⟨(R Z779 u12 12),Z4953,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1755,Z5437,Z1755,Z1755⟩,⟨(R u121 Z2548 121),Z6606,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4067 u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z971,(R (R Z5085 u84 84) u90 90),Z971,Z971⟩,⟨Z1968,(R Z5579 u93 93),Z1968,Z1968⟩,⟨(R u126 (R u117 Z2800 117) 126),Z6797,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4304 u90 90),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1197,(R Z5193 u90 90),Z1197,Z1197⟩,⟨Z2196,Z5761,Z2196,Z2196⟩,⟨(R u57 Z3034 57),Z6925,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z595 76),Z4562,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5339 u90 90) u93 93),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R Z2345 u125 125),Z6154,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3388,Z7329,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3737,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z800,Z4985,Z800,Z800⟩,⟨Z1790,Z5494,Z1790,Z1790⟩,⟨Z2625,Z6725,Z2625,Z2625⟩⟩,⟨⟨Z287,(R (R Z4128 u84 84) u90 90),Z287,Z287⟩,⟨(R Z1049 u53 53),(R (R Z5112 u84 84) u93 93),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u71 Z2019 71),Z5615,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2851 u53 53),(R Z6829 u28 28),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z459,(R Z4371 u93 93),Z459,Z459⟩,⟨(R Z1233 u84 84),(R Z5226 u93 93),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2234,Z5854,Z2234,Z2234⟩,⟨(R Z3120 u128 128),Z7037,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R Z650 u93 93),Z4620,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1597,(R (R Z5357 u90 90) u100 100),Z1597,Z1597⟩,⟨Z2404,Z6234,Z2404,Z2404⟩,⟨Z3446,Z7461,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3821,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z854 65),Z5027,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1833,(R (R Z5522 u93 93) u100 100),Z1833,Z1833⟩,⟨(R u52 Z2668 52),Z6752,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4172 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1118,(R (R Z5133 u84 84) u100 100),Z1118,Z1118⟩,⟨(R u104 (R Z2082 u100 100) 104),(R Z5667 u100 100),(R u104 (R Z2082 u100 100) 104),(R u104 (R Z2082 u100 100) 104)⟩,⟨(R u52 Z2885 52),Z6856,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u76 Z520 76),(R Z4416 u93 93),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1375,(R Z5252 u100 100),Z1375,Z1375⟩,⟨Z2254,(R Z5990 u28 28),Z2254,Z2254⟩,⟨(R (R Z3258 u125 125) u128 128),Z7148,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z696,Z4708,Z696,Z696⟩,⟨(R Z1653 u94 94),(R Z5381 u90 90),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2437,Z6334,Z2437,Z2437⟩,⟨Z3519,(R Z7590 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3866,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z915 u90 90),(R Z5063 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z5557 u93 93),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u52 Z2684 52),Z6773,(R u52 Z2684 52),(R u52 Z2684 52)⟩⟩,⟨⟨Z334,(R Z4263 u90 90),Z334,Z334⟩,⟨(R u7 Z1148 7),(R Z5166 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5692 u100 100),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2962 121),Z6889,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4478 u100 100),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u76 Z1426 76),(R Z5318 u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u76 Z2287 76),Z6070,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3351,Z7261,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z725 7),Z4931,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1703 65),(R Z5406 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u104 Z2482 104),Z6446,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3632,(R Z7648 u28 28),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3708,(R Z7750 u28 28),(R u1 Z13 1)⟩,⟨(R Z784 u12 12),(R Z4966 u93 93),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R Z1760 u100 100),(R Z5449 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u52 Z2576 52),Z6638,(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4076 u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u52 Z977 52),(R Z5089 u84 84),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R u7 Z1990 7),(R Z5590 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2809 126),Z6807,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4310 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1207,(R Z5198 u90 90),Z1207,Z1207⟩,⟨Z2210,Z5768,Z2210,Z2210⟩,⟨(R u121 Z3048 121),Z6939,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z599,Z4582,Z599,Z599⟩,⟨Z1558,(R Z5344 u90 90),Z1558,Z1558⟩,⟨(R u126 Z2380 126),Z6174,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3415,(R Z7358 u28 28),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3754,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z808,(R Z4995 u100 100),Z808,Z808⟩,⟨(R Z1813 u100 100),Z5502,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2655,Z6733,Z2655,Z2655⟩⟩,⟨⟨Z295,(R (R Z4136 u84 84) u93 93),Z295,Z295⟩,⟨Z1076,(R Z5117 u84 84),Z1076,Z1076⟩,⟨(R u104 Z2058 104),Z5630,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u117 Z2855 117),Z6833,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4376 u93 93) u100 100),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u121 Z1276 121),(R Z5230 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2238,Z5861,Z2238,Z2238⟩,⟨(R u126 Z3205 126),Z7059,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z654,Z4666,Z654,Z654⟩,⟨(R Z1602 u93 93),(R (R Z5362 u90 90) u100 100),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2423,(R Z6254 u28 28),Z2423,Z2423⟩,⟨Z3470,(R Z7502 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3825,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z875,Z5036,Z875,Z875⟩,⟨Z1893,(R (R Z5526 u93 93) u100 100),Z1893,Z1893⟩,⟨(R u52 Z2672 52),Z6757,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4184 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1126 u94 94),(R Z5138 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2112 121),(R Z5673 u100 100),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u104 Z2914 104),Z6862,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u76 Z526 76),Z4434,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1379,Z5270,Z1379,Z1379⟩,⟨(R Z2266 u12 12),Z6006,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R Z3263 u125 125),Z7175,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4905 u84 84) u90 90),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5387 u90 90),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2444,(R Z6362 u28 28),Z2444,Z2444⟩,⟨Z3545,(R Z7596 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3881,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z938,(R Z5071 u84 84),Z938,Z938⟩,⟨(R u104 Z1953 104),(R Z5563 u93 93),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u117 Z2748 117),Z6782,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4275 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1163 71),(R Z5173 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2164,(R Z5697 u100 100),Z2164,Z2164⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6893,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4494 u100 100),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5326 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6098,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3357,Z7275,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z740 71),(R Z4939 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1713,(R Z5411 u90 90),Z1713,Z1713⟩,⟨(R u104 Z2489 104),Z6478,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3641,(R Z7693 u28 28),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3716,Z7769,(R u1 Z17 1)⟩,⟨(R u76 Z790 76),(R Z4971 u93 93),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1764 u100 100),Z5471,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R Z2608 u116 116),Z6714,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨Z247,Z4098,Z247,Z247⟩,⟨(R u52 Z986 52),(R Z5101 u84 84),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R u7 Z1996 7),(R Z5595 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z2816 126),Z6811,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4332,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1222,(R Z5202 u90 90),Z1222,Z1222⟩,⟨Z2222,Z5797,Z2222,Z2222⟩,⟨(R u121 Z3058 121),(R Z6961 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z621,Z4596,Z621,Z621⟩,⟨Z1574,(R Z5349 u90 90),Z1574,Z1574⟩,⟨(R u126 Z2388 126),(R Z6194 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3424,Z7411,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3759,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z823 1),Z5006,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1817,(R Z5513 u93 93),Z1817,Z1817⟩,⟨Z2659,Z6740,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4144 u84 84) u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1088,(R Z5124 u84 84),Z1088,Z1088⟩,⟨(R u104 Z2071 104),Z5642,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z2860,(R Z6841 u28 28),Z2860,Z2860⟩⟩,⟨⟨(R u76 Z481 76),(R Z4391 u93 93),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5237,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2242,Z5958,Z2242,Z2242⟩,⟨Z3231,Z7073,Z3231,Z3231⟩⟩,⟨⟨Z679,Z4676,Z679,Z679⟩,⟨Z1606,(R Z5368 u90 90),Z1606,Z1606⟩,⟨Z2428,Z6278,Z2428,Z2428⟩,⟨Z3491,(R Z7568 u28 28),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3835,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z885,Z5045,Z885,Z885⟩,⟨(R u117 Z1900 117),(R (R Z5531 u93 93) u100 100),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u52 Z2676 52),Z6764,(R u52 Z2676 52),(R u52 Z2676 52)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4198 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1132 7),(R Z5151 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2121 121),(R Z5678 u100 100),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2949 121),Z6870,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z538,Z4448,Z538,Z538⟩,⟨Z1386,Z5298,Z1386,Z1386⟩,⟨Z2271,Z6030,Z2271,Z2271⟩,⟨Z3321,(R Z7217 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z710 7),(R Z4915 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1672 1),(R Z5395 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2451,Z6378,Z2451,Z2451⟩,⟨Z3550,Z7602,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z141,Z3898,Z141,Z141⟩,⟨Z943,(R (R Z5075 u84 84) u90 90),Z943,Z943⟩,⟨Z1957,(R Z5567 u93 93),Z1957,Z1957⟩,⟨(R u117 Z2758 117),Z6786,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4283 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1171 71),(R Z5181 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2180,(R Z5705 u100 100),Z2180,Z2180⟩,⟨(R u57 Z3020 57),Z6898,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4510 u100 100),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z5330 u90 90) u93 93),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2325,Z6114,Z2325,Z2325⟩,⟨Z3375,(R Z7297 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z748 71),(R Z4944 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1726,(R (R Z5419 u93 93) u100 100),Z1726,Z1726⟩,⟨(R Z2503 u128 128),(R Z6538 u28 28),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3647,Z7714,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3729,Z7791,(R u65 Z21 65)⟩,⟨(R u76 Z796 76),(R Z4976 u93 93),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1773,Z5481,Z1773,Z1773⟩,⟨Z2613,Z6720,Z2613,Z2613⟩⟩,⟨⟨Z268,Z4116,Z268,Z268⟩,⟨Z1028,(R (R Z5107 u84 84) u93 93),Z1028,Z1028⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5606,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R Z2847 u53 53),Z6817,(R Z2847 u53 53),(R Z2847 u53 53)⟩⟩,⟨⟨(R u65 Z430 65),Z4344,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1229 u84 84),Z5216,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2228,Z5829,Z2228,Z2228⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6993 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z632,Z4614,Z632,Z632⟩,⟨Z1585,(R (R Z5353 u90 90) u100 100),Z1585,Z1585⟩,⟨(R u126 Z2394 126),Z6210,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3430,Z7427,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3799,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z847 65),Z5019,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u52 Z1826 52),(R Z5518 u93 93),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R Z2663 u116 116),Z6745,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4162 u84 84),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1108,(R (R Z5128 u84 84) u100 100),Z1108,Z1108⟩,⟨(R u104 (R Z2078 u100 100) 104),Z5652,(R u104 (R Z2078 u100 100) 104),(R u104 (R Z2078 u100 100) 104)⟩,⟨(R u117 Z2865 117),Z6849,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4402 u93 93),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1369,(R Z5247 u100 100),Z1369,Z1369⟩,⟨Z2247,Z5974,Z2247,Z2247⟩,⟨Z3254,(R Z7130 u28 28),Z3254,Z3254⟩⟩,⟨⟨Z685,Z4700,Z685,Z685⟩,⟨Z1637,(R Z5376 u90 90),Z1637,Z1637⟩,⟨Z2432,(R Z6310 u28 28),Z2432,Z2432⟩,⟨Z3503,(R Z7578 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3859,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5058 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u117 Z1914 117),(R Z5546 u93 93),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u52 Z2680 52),Z6768,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4254 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1141 7),(R Z5159 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2128 121),(R Z5686 u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2955 121),Z6885,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z575 76),Z4466,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1390,Z5310,Z1390,Z1390⟩,⟨(R u76 Z2278 76),Z6046,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3326,(R Z7250 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z719 7),(R Z4920 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1695 65),(R Z5400 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2461,(R Z6410 u28 28),Z2461,Z2461⟩,⟨Z3609,Z7627,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4050 u84 84),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z966 u84 84),(R (R Z5080 u84 84) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 Z1962 104),(R Z5574 u93 93),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R (R u117 Z2767 117) u125 125),Z6793,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4291 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1177,(R Z5186 u84 84),Z1177,Z1177⟩,⟨Z2187,Z5753,Z2187,Z2187⟩,⟨(R u57 Z3030 57),Z6919,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u76 Z591 76),Z4548,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5334 u90 90) u93 93),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2336,Z6134,Z2336,Z2336⟩,⟨Z3382,(R Z7322 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z758,(R Z4949 u90 90),Z758,Z758⟩,⟨Z1736,(R Z5426 u93 93),Z1736,Z1736⟩,⟨(R u121 Z2541 121),(R Z6566 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3663,(R Z7737 u28 28),Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3672,(R Z7744 u28 28),(R u1 Z7 1)⟩,⟨(R Z780 u12 12),Z4956,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1757,Z5438,Z1757,Z1757⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6614,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4068 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z973,(R (R Z5086 u84 84) u90 90),Z973,Z973⟩,⟨Z1969,(R Z5580 u93 93),Z1969,Z1969⟩,⟨(R u126 (R u117 Z2803 117) 126),Z6799,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨Z387,(R Z4306 u90 90),Z387,Z387⟩,⟨Z1200,(R (R Z5194 u90 90) u93 93),Z1200,Z1200⟩,⟨Z2198,Z5762,Z2198,Z2198⟩,⟨(R u121 Z3045 121),Z6934,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u76 Z596 76),Z4564,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1553,(R (R Z5340 u90 90) u100 100),Z1553,Z1553⟩,⟨(R Z2346 u125 125),Z6158,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3390,(R Z7353 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3750,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u76 Z801 76),Z4986,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1791,Z5496,Z1791,Z1791⟩,⟨Z2632,Z6727,Z2632,Z2632⟩⟩,⟨⟨Z290,(R Z4130 u84 84),Z290,Z290⟩,⟨(R u117 Z1053 117),(R (R Z5113 u84 84) u93 93),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u71 Z2021 71),Z5616,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u117 Z2852 117),Z6830,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨Z460,(R Z4372 u93 93),Z460,Z460⟩,⟨(R Z1234 u84 84),(R Z5227 u93 93),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2235,Z5855,Z2235,Z2235⟩,⟨(R Z3121 u116 116),Z7055,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R Z651 u93 93),Z4644,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1598,(R (R Z5358 u90 90) u100 100),Z1598,Z1598⟩,⟨Z2407,Z6238,Z2407,Z2407⟩,⟨Z3447,Z7468,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3822,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z856 65),Z5028,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u52 Z1834 52),(R (R Z5523 u93 93) u100 100),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u52 Z2669 52),(R Z6754 u28 28),(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4178 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1121,(R (R Z5135 u84 84) u100 100),Z1121,Z1121⟩,⟨(R u57 Z2086 57),(R Z5669 u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),Z6857,(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4420 u93 93),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1376,(R Z5253 u100 100),Z1376,Z1376⟩,⟨Z2256,Z5994,Z2256,Z2256⟩,⟨(R (R Z3259 u125 125) u128 128),Z7154,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R Z699 u94 94),Z4722,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5383 u90 90),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2439,Z6338,Z2439,Z2439⟩,⟨Z3521,(R Z7591 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3868,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5065 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z5558 u93 93),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u52 Z2685 52),Z6775,(R u52 Z2685 52),(R u52 Z2685 52)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4264 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1149 7),(R Z5167 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5693 u100 100),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2963 121),Z6890,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4484 u100 100),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1427,(R Z5321 u90 90),Z1427,Z1427⟩,⟨(R Z2289 u100 100),Z6074,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3352,Z7262,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z733 71),Z4932,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1704 65),(R Z5407 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2484,(R Z6454 u28 28),Z2484,Z2484⟩,⟨Z3633,Z7682,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3710,(R Z7751 u28 28),(R u1 Z14 1)⟩,⟨(R u76 Z785 76),(R (R Z4967 u93 93) u100 100),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1761 u100 100),(R Z5452 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2596,Z6650,Z2596,Z2596⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4086,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u52 Z980 52),(R Z5092 u84 84),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R u7 Z1992 7),(R Z5591 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2812 126),(R Z6808 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4316 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1210,(R Z5199 u90 90),Z1210,Z1210⟩,⟨Z2217,Z5772,Z2217,Z2217⟩,⟨(R u121 Z3055 121),(R Z6949 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z609,Z4584,Z609,Z609⟩,⟨Z1560,(R Z5345 u90 90),Z1560,Z1560⟩,⟨(R u126 Z2382 126),Z6178,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3417,Z7367,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z811,(R Z4996 u100 100),Z811,Z811⟩,⟨(R Z1814 u100 100),(R (R Z5509 u93 93) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2656,Z6735,Z2656,Z2656⟩⟩,⟨⟨Z296,(R Z4138 u84 84),Z296,Z296⟩,⟨Z1077,(R Z5118 u84 84),Z1077,Z1077⟩,⟨(R u104 Z2059 104),Z5632,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨Z2856,Z6835,Z2856,Z2856⟩⟩,⟨⟨(R u76 Z470 76),(R Z4383 u93 93),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 Z1277 121),(R Z5233 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2239,Z5866,Z2239,Z2239⟩,⟨(R u126 Z3207 126),Z7069,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z657,Z4667,Z657,Z657⟩,⟨(R Z1603 u93 93),(R Z5363 u90 90),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2425,Z6258,Z2425,Z2425⟩,⟨Z3471,(R Z7512 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3829,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z877,Z5040,Z877,Z877⟩,⟨(R Z1894 u53 53),(R (R Z5527 u93 93) u100 100),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u52 Z2673 52),Z6758,(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4187 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1127 u94 94),(R Z5142 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2115 121),(R Z5674 u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u104 Z2920 104),Z6863,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u76 Z529 76),Z4440,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1381,Z5271,Z1381,Z1381⟩,⟨(R Z2267 u12 12),Z6014,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3317,Z7179,Z3317,Z3317⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4907 u84 84) u93 93),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1659,(R Z5388 u90 90),Z1659,Z1659⟩,⟨Z2448,Z6366,Z2448,Z2448⟩,⟨Z3546,Z7598,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3882,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z940,(R Z5072 u84 84),Z940,Z940⟩,⟨(R u104 Z1954 104),(R Z5564 u93 93),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u117 Z2749 117),(R Z6783 u28 28),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4276 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1165 71),(R Z5176 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2171,(R Z5699 u100 100),Z2171,Z2171⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6894,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4496 u100 100),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u30 Z1455 30),(R (R Z5327 u90 90) u93 93),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6102,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3359,Z7287,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4940 u90 90) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1714,(R Z5415 u90 90),Z1714,Z1714⟩,⟨(R u104 Z2491 104),Z6490,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3642,Z7701,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3719,Z7772,(R u1 Z18 1)⟩,⟨(R u76 Z791 76),(R Z4972 u93 93),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1765,Z5472,Z1765,Z1765⟩,⟨(R Z2610 u116 116),Z6715,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨Z261,Z4100,Z261,Z261⟩,⟨(R u52 Z989 52),(R (R Z5102 u84 84) u93 93),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R u7 Z1997 7),(R Z5596 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2818 126),Z6812,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4334,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1223,(R Z5203 u90 90),Z1223,Z1223⟩,⟨Z2223,Z5800,Z2223,Z2223⟩,⟨(R u121 Z3059 121),Z6964,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z623,Z4598,Z623,Z623⟩,⟨Z1578,(R Z5350 u90 90),Z1578,Z1578⟩,⟨(R u126 Z2390 126),Z6198,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3425,Z7412,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3760,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z840 65),Z5012,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1820,(R Z5514 u93 93),Z1820,Z1820⟩,⟨(R Z2660 u116 116),Z6741,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4150 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u30 Z1090 30),(R Z5125 u84 84),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u104 Z2072 104),Z5644,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u117 Z2862 117),(R Z6842 u28 28),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4392 u93 93),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1341,Z5241,Z1341,Z1341⟩,⟨Z2243,Z5962,Z2243,Z2243⟩,⟨(R (R Z3232 u61 61) u64 64),Z7095,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z680,Z4684,Z680,Z680⟩,⟨(R u30 Z1609 30),(R Z5371 u90 90),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2429,Z6294,Z2429,Z2429⟩,⟨Z3498,Z7569,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3837,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z887,Z5046,Z887,Z887⟩,⟨(R u117 Z1905 117),(R Z5534 u93 93),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u52 Z2677 52),Z6765,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4199 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1135 7),(R Z5152 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2123 121),(R Z5679 u100 100),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2951 121),Z6871,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z545,Z4450,Z545,Z545⟩,⟨Z1387,Z5301,Z1387,Z1387⟩,⟨(R u76 Z2272 76),Z6034,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3322,Z7220,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z713 7),(R Z4916 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1689 65),(R Z5396 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2452,Z6386,Z2452,Z2452⟩,⟨Z3564,Z7605,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3931,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z958,(R (R (R Z5076 u84 84) u90 90) u100 100),Z958,Z958⟩,⟨Z1959,(R Z5569 u93 93),Z1959,Z1959⟩,⟨(R u117 Z2761 117),Z6787,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4284 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1172 71),(R Z5182 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2183,(R Z5706 u100 100),Z2183,Z2183⟩,⟨(R u57 Z3021 57),Z6900,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z588 76),Z4514,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z5331 u90 90) u93 93),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2330,Z6118,Z2330,Z2330⟩,⟨Z3376,Z7298,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z749 71),(R Z4945 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1729,(R Z5421 u93 93),Z1729,Z1729⟩,⟨Z2507,(R Z6542 u28 28),Z2507,Z2507⟩,⟨Z3649,Z7727,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3732,Z7799,(R u65 Z22 65)⟩,⟨(R u76 Z797 76),(R Z4977 u93 93),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1787,Z5482,Z1787,Z1787⟩,⟨(R u52 Z2619 52),(R Z6721 u28 28),(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨Z269,(R Z4124 u84 84),Z269,Z269⟩,⟨Z1044,(R (R Z5108 u84 84) u93 93),Z1044,Z1044⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5608,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R Z2848 u53 53),Z6822,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u65 Z431 65),Z4350,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1230 u84 84),(R Z5222 u93 93),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2230,Z5838,Z2230,Z2230⟩,⟨Z3107,(R Z6994 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R Z646 u93 93),Z4616,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1586,(R (R Z5354 u90 90) u100 100),Z1586,Z1586⟩,⟨Z2396,Z6218,Z2396,Z2396⟩,⟨Z3441,Z7437,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3800,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z849 65),Z5021,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1827,(R Z5519 u93 93),Z1827,Z1827⟩,⟨(R Z2664 u116 116),Z6747,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4166 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1112,(R (R Z5129 u84 84) u100 100),Z1112,Z1112⟩,⟨(R u104 (R Z2079 u100 100) 104),(R Z5663 u100 100),(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,⟨(R u117 Z2866 117),Z6850,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4403 u93 93),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1370,(R Z5248 u100 100),Z1370,Z1370⟩,⟨Z2248,Z5978,Z2248,Z2248⟩,⟨Z3255,(R Z7133 u28 28),Z3255,Z3255⟩⟩,⟨⟨Z687,Z4702,Z687,Z687⟩,⟨Z1638,(R Z5377 u90 90),Z1638,Z1638⟩,⟨Z2433,Z6314,Z2433,Z2433⟩,⟨Z3505,Z7579,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3860,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5059 u84 84) u93 93),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1919,(R Z5549 u93 93),Z1919,Z1919⟩,⟨(R u52 Z2681 52),(R Z6769 u28 28),(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4256 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1143 7),(R Z5160 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2131,(R Z5687 u100 100),Z2131,Z2131⟩,⟨(R u121 Z2956 121),Z6886,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4470 u100 100),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1391,(R (R Z5313 u90 90) u93 93),Z1391,Z1391⟩,⟨Z2280,Z6050,Z2280,Z2280⟩,⟨Z3328,(R Z7253 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z720 7),(R Z4921 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1698 65),(R Z5401 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z6414,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3610,Z7631,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4059 u90 90),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z967 u84 84),(R (R Z5081 u84 84) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 Z1963 104),(R Z5575 u93 93),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R (R u117 Z2769 117) u125 125),Z6794,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4294 u90 90),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1182,(R Z5190 u84 84),Z1182,Z1182⟩,⟨Z2188,Z5754,Z2188,Z2188⟩,⟨(R u57 Z3031 57),Z6920,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u76 Z592 76),Z4554,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z5335 u90 90) u93 93),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2339,Z6138,Z2339,Z2339⟩,⟨Z3384,Z7323,Z3384,Z3384⟩⟩,⟨⟨Z761,(R Z4950 u90 90),Z761,Z761⟩,⟨Z1743,(R Z5431 u100 100),Z1743,Z1743⟩,⟨(R u121 Z2542 121),Z6570,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3665,(R Z7738 u28 28),Z3665,Z3665⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36007 ok36007)
