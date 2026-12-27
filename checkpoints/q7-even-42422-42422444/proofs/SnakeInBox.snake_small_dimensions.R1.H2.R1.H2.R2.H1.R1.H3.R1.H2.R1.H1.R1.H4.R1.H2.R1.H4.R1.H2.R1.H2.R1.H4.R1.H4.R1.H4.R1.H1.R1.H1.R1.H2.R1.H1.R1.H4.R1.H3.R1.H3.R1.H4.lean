import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s18910 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9150611983537613340730) (lf 155653) (lf 155653)) (node (lf 106115691405487) (lf 8781442900588476366880) (lf 106115691405487) (lf 106115691405487)) (lf 8781695141208057757862) (lf 119856096296988)) (node (node (lf 1695879) (lf 8634112172065223917654) (lf 1695879) (lf 1695879)) (node (lf 57730333745223) (lf 15570813032) (lf 57730333745223) (lf 57730333745223)) (lf 679987) (lf 1116998269764829248)) (node (node (lf 10805829783) (lf 1130512369530224682) (lf 10805829783) (lf 10805829783)) (lf 6107619411) (lf 3260681) (lf 1053936877918584860)) (node (node (lf 11068316686594672508940) (lf 8781343810401557757964) (lf 11068316686594672508940) (lf 11068316686594672508940)) (lf 1826911) (lf 3391829) (lf 1035945568885194792))) (node (node (node (lf 4630585349) (lf 8486466149786613104704) (lf 4630585349) (lf 4630585349)) (node (lf 140750441922720) (lf 1071944679627030560) (lf 140750441922720) (lf 140750441922720)) (lf 136904835916005) (lf 109960491499560)) (node (node (lf 10805715085) (lf 1130496974353940492) (lf 10805715085) (lf 10805715085)) (node (lf 128106595147913) (lf 14898937936) (lf 128106595147913) (lf 128106595147913)) (lf 974935) (lf 117657073008724)) (node (node (lf 12953329823) (lf 16846225512) (lf 12953329823) (lf 12953329823)) (lf 122610110881943) (lf 3277079) (lf 981894675969933340)) (node (node (lf 11879702699) (lf 8781541968785162420236) (lf 11879702699) (lf 11879702699)) (lf 5973352481) (lf 3375461) (lf 7379562415175108132908))) (node (node (node (lf 1138699) (lf 8043744296414825070664) (lf 1138699) (lf 1138699)) (node (lf 8338874188302428700867) (lf 855780697632538666) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 13355938164155175485482) (lf 981879282806915083)) (node (node (lf 1777815) (lf 1130525562327777302) (lf 1777815) (lf 1777815)) (node (lf 15772246211) (lf 999907975236288582) (lf 15772246211) (lf 15772246211)) (lf 136905708339416) (lf 1117010363385823243)) (node (node (lf 10846892702916925472774) (lf 1130525565817438282) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 8120901717) (lf 3244331) (lf 1053962166686400540)) (node (node (lf 11879702701) (lf 8781442895090918227990) (lf 11879702701) (lf 11879702701)) (lf 1876069) (lf 3473785) (lf 8486466138791496826924))) (node (node (node (lf 385041) (lf 1053959967663112276) (lf 385041) (lf 385041)) (node (lf 127007083520195) (lf 127555160834096) (lf 127007083520195) (lf 127007083520195)) (lf 16040911055) (lf 1116994971498381370)) (node (node (lf 119857371897994) (lf 137999447359520) (lf 119857371897994) (lf 119857371897994)) (lf 5302214727) (lf 25636487262) (lf 94560953106460)) (node (node (lf 58827831861283) (lf 107761266884616) (lf 58827831861283) (lf 58827831861283)) (lf 122610245066907) (lf 3547567) (lf 1026926274868150312)) (node (node (lf 1414163272303001642) (lf 7305703371390492999706) (lf 1414163272303001642) (lf 1414163272303001642)) (lf 131407277777123) (lf 3473791) (lf 8633977048683239768122)))) (node (node (node (node (lf 548875) (lf 7896107289032050409536) (lf 548875) (lf 548875)) (node (lf 12819325103) (lf 122056528871456) (lf 12819325103) (lf 12819325103)) (lf 1908841) (lf 126453166161948)) (node (node (lf 7600842271574581133446) (lf 8634103167064992415834) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 57729796874309) (lf 118760409858116) (lf 57729796874309) (lf 57729796874309)) (lf 2056419) (lf 109960491597896)) (node (node (lf 12819095707) (lf 1130531061228175402) (lf 12819095707) (lf 12819095707)) (lf 119861130453186) (lf 3195149) (lf 981886979388424220)) (node (node (lf 11879686315) (lf 7969741114352389636108) (lf 11879686315) (lf 11879686315)) (lf 778271) (lf 3490135) (lf 1053962166686400552))) (node (node (node (lf 319495) (lf 8634058116775067467840) (lf 319495) (lf 319495)) (node (lf 4765294659) (lf 8781415882289246978086) (lf 4765294659) (lf 4765294659)) (lf 16712016101) (lf 119852807553035)) (node (node (lf 11879587985) (lf 1130514566540247052) (lf 11879587985) (lf 11879587985)) (node (lf 1044953874296258756) (lf 127557845188696) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 16577781975) (lf 126450682986507)) (node (node (lf 2886000675) (lf 138002266832970) (lf 2886000675) (lf 2886000675)) (lf 122609976533143) (lf 3244315) (lf 117653516222492)) (node (node (lf 11745452199) (lf 8781623033578455236620) (lf 11745452199) (lf 11745452199)) (lf 6913040483) (lf 3359083) (lf 8412580083304722071596))) (node (node (node (lf 614411) (lf 9150548940839411433544) (lf 614411) (lf 614411)) (node (lf 11953940559313576148996) (lf 11409162282) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 1126030764498567338) (lf 864793387331960843)) (node (node (lf 118757994446984) (lf 1130494776270176282) (lf 118757994446984) (lf 118757994446984)) (node (lf 8634058124478159274122) (lf 8781623065464292442182) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 2056379) (lf 1035947767908483083)) (node (node (lf 11745419427) (lf 138004682096720) (lf 11745419427) (lf 11745419427)) (lf 14564384969) (lf 3457325) (lf 1117018059967332380)) (node (node (lf 11879686289) (lf 122055857782806) (lf 11879686289) (lf 11879686289)) (lf 13134604257418382426180) (lf 3219847) (lf 8486484153190006341676))) (node (node (node (lf 647215) (lf 1035953265466703956) (lf 647215) (lf 647215)) (node (lf 7896134315035445444742) (lf 891809488611885104) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16040927409) (lf 105562445086784)) (node (node (lf 51129505521677) (lf 1130496976098770982) (lf 51129505521677) (lf 51129505521677)) (lf 7449731143) (lf 3187075) (lf 119852807553052)) (node (node (lf 102815948431523) (lf 122054918258696) (lf 102815948431523) (lf 102815948431523)) (lf 9224371956933029675162) (lf 3211591) (lf 963880277192015912)) (node (node (lf 1414162721943142426) (lf 8781532969282489057306) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 131407277777095) (lf 2684583947) (lf 1053944574500307002)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150485886046581620800) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 175926223011888) (lf 7969876233336327274528) (lf 175926223011888) (lf 175926223011888)) (lf 66527500755017) (lf 136347495137291)) (node (node (lf 5435957261) (lf 9150639022727563657306) (lf 5435957261) (lf 5435957261)) (node (lf 57730333810761) (lf 118760544075846) (lf 57730333810761) (lf 57730333810761)) (lf 991349) (lf 1026930675263766600)) (node (node (lf 14966841503) (lf 138000521101360) (lf 14966841503) (lf 14966841503)) (lf 52232775721031) (lf 3211535) (lf 105558753935388)) (node (node (lf 96768634470540) (lf 118756651761676) (lf 96768634470540) (lf 96768634470540)) (lf 1004422578034032798) (lf 3473755) (lf 1053968763756265512))) (node (node (node (lf 1368199) (lf 9150611986836148224064) (lf 1368199) (lf 1368199)) (node (lf 13624713411) (lf 108862791794726) (lf 13624713411) (lf 13624713411)) (lf 1925227) (lf 128652189450280)) (node (node (lf 1252017190627065862) (lf 1130496975025029142) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 1044953874296258696) (lf 130857453863016) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 13872496543863466164312) (lf 136348770959444)) (node (node (lf 11476983971) (lf 138004280098920) (lf 11476983971) (lf 11476983971)) (lf 9076798002144061472918) (lf 3522845) (lf 128649974677532)) (node (node (lf 16040452263) (lf 855771900197208086) (lf 16040452263) (lf 16040452263)) (lf 15772459235) (lf 3539307) (lf 7896107278036934131756))) (node (node (node (lf 1663115) (lf 8486529204579442917448) (lf 1663115) (lf 1663115)) (node (lf 15369576645) (lf 8781541985277836836906) (lf 15369576645) (lf 15369576645)) (lf 7315693613) (lf 981886982677020730)) (node (node (lf 50029725442067) (lf 1130512368456482842) (lf 50029725442067) (lf 50029725442067)) (node (lf 14765605004) (lf 1071967769371213898) (lf 14765605004) (lf 14765605004)) (lf 1711431637323710524) (lf 1117012563684425818)) (node (node (lf 26940786663433) (lf 7969624018563054534664) (lf 26940786663433) (lf 26940786663433)) (lf 1794139) (lf 3391803) (lf 1035922479140667432)) (node (node (lf 16577454231) (lf 999881586957221910) (lf 16577454231) (lf 16577454231)) (lf 15638241477) (lf 3441021) (lf 9150620983040286703660))) (node (node (node (lf 1302673) (lf 1117021358502264916) (lf 1302673) (lf 1302673)) (node (lf 8486466157489704943750) (lf 999895880608383024) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 15973810352) (lf 981890281211904064)) (node (node (lf 1302559) (lf 1130512369261789222) (lf 1302559) (lf 1302559)) (lf 16040714443) (lf 3285391) (lf 837764092583575580)) (node (node (lf 129205167022243) (lf 7969885227341442498568) (lf 129205167022243) (lf 129205167022243)) (lf 1810525) (lf 3342663) (lf 1053952271081603112)) (node (node (lf 137451504222362) (lf 999883785980477466) (lf 137451504222362) (lf 137451504222362)) (lf 128108608413863) (lf 102258473926667) (lf 8486466146488078221370)))) (node (node (node (node (lf 1597579) (lf 1035933474257272896) (lf 1597579) (lf 1597579)) (node (lf 106115691323553) (lf 8781541979780278698016) (lf 106115691323553) (lf 106115691323553)) (lf 66527500738601) (lf 102263909990440)) (node (node (lf 3288604689) (lf 16845438984) (lf 3288604689) (lf 3288604689)) (node (lf 119310502125765) (lf 13556645962) (lf 119310502125765) (lf 119310502125765)) (lf 991351) (lf 1053952273296474184)) (node (node (lf 4362346527) (lf 16845946950) (lf 4362346527) (lf 4362346527)) (lf 103367511432038939215151174) (lf 3326223) (lf 1035933474257109020)) (node (node (lf 7449485359) (lf 7453376395475658784780) (lf 7449485359) (lf 7449485359)) (lf 1004422578034032798) (lf 3408225) (lf 7379535393577343860780))) (node (node (node (lf 79791760605864921497911300) (lf 981894675970031688) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 14161600707) (lf 122056931524646) (lf 14161600707) (lf 14161600707)) (lf 13355938164705535475786) (lf 864785690750451723)) (node (node (lf 1302679) (lf 1130511268676403222) (lf 1302679) (lf 1302679)) (node (lf 12175328519692063694858) (lf 8191327254005001420868) (lf 12175328519692063694858) (lf 12175328519692063694858)) (lf 136905775456473) (lf 1035945571368353878)) (node (node (lf 1876131) (lf 1130525565549002822) (lf 1876131) (lf 1876131)) (lf 66526426882133) (lf 3227943) (lf 1035945568885194780)) (node (node (lf 91880723694654925561987088) (lf 91269531746326) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 15504007363) (lf 3375481) (lf 981879282807242796))) (node (node (node (lf 9887652997286160605194) (lf 9150639012831959007304) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 98531217785703672605851654) (lf 12752126000) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7449960495) (lf 1035930178205564986)) (node (node (lf 85231410240267290920763402) (lf 16845635616) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5436465227) (lf 1044953867785797712) (lf 5436465227) (lf 5436465227)) (lf 17181917404) (lf 1053968763756265483)) (node (node (lf 1333122667527872550) (lf 855775197792616456) (lf 1333122667527872550) (lf 1333122667527872550)) (lf 12765570287955624935450) (lf 3408193) (lf 1035930175722176552)) (node (node (lf 16510337174) (lf 91269800181786) (lf 16510337174) (lf 16510337174)) (lf 61029942616103) (lf 3359103) (lf 9150449853951027707962))) (node (node (node (lf 1433739) (lf 9150566962934502342742) (lf 1433739) (lf 1433739)) (node (lf 40136939708425) (lf 13154893892) (lf 40136939708425) (lf 40136939708425)) (lf 974931) (lf 1026926277485690944)) (node (node (lf 2080595991) (lf 1130500274902138922) (lf 2080595991) (lf 2080595991)) (lf 1513254010252492816) (lf 3383707) (lf 963864884028997660)) (node (node (lf 8633913990596238000266) (lf 1044909887320621064) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 761941) (lf 3178833) (lf 126450682986536)) (node (node (lf 4362575917) (lf 7231916398394055458848) (lf 4362575917) (lf 4362575917)) (lf 131407143297191) (lf 9060384796) (lf 8634058113476532584506))))) (node (node (node (node (node (lf 286725) (lf 8634112156672061128762) (lf 286725) (lf 286725)) (node (lf 106115691405471) (lf 12751994912) (lf 106115691405471) (lf 106115691405471)) (lf 9076843046387410583718) (lf 125351036682251)) (node (node (lf 1433759) (lf 9150621006130030886998) (lf 1433759) (lf 1433759)) (node (lf 48933166964745) (lf 15973466222) (lf 48933166964745) (lf 48933166964745)) (lf 2056439) (lf 1116998268757737483)) (node (node (lf 12819112095) (lf 1130514568553513002) (lf 12819112095) (lf 12819112095)) (lf 14698602707) (lf 3293449) (lf 1116987273641295900)) (node (node (lf 11068532865974057410602) (lf 8191075021639542636556) (lf 11068532865974057410602) (lf 11068532865974057410602)) (lf 6376087639) (lf 3424597) (lf 1117010363385823272))) (node (node (node (lf 4630618117) (lf 8634040102376557953088) (lf 4630618117) (lf 4630618117)) (node (lf 1153027620231053472) (lf 8781650066171335786528) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 128108608659657) (lf 9060384808)) (node (node (lf 11879456909) (lf 16845471756) (lf 11879456909) (lf 11879456909)) (node (lf 128107668906181) (lf 15570108496) (lf 128107668906181) (lf 128107668906181)) (lf 16712130791) (lf 119852807913483)) (node (node (lf 12953329809) (lf 16846274670) (lf 12953329809) (lf 12953329809)) (lf 135804250415303) (lf 3293463) (lf 1026930672914726940)) (node (node (lf 11879702695) (lf 8781559983183671934988) (lf 11879702695) (lf 11879702695)) (lf 1585318752055656528) (lf 3391845) (lf 864785692092792876))) (node (node (node (lf 106507) (lf 8412679177889687191624) (lf 106507) (lf 106507)) (node (lf 1613893) (lf 7305703380186586021930) (lf 1613893) (lf 1613893)) (lf 131407411765419) (lf 981879286095626284)) (node (node (lf 1319049) (lf 1130531059885998102) (lf 1319049) (lf 1319049)) (node (lf 15772377291) (lf 1044943972181082182) (lf 15772377291) (lf 15772377291)) (lf 140754200363224) (lf 1117010364661170262)) (node (node (lf 88859811084653856798556166) (lf 1130534361910591562) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 66526426865737) (lf 3375405) (lf 1117012562409111580)) (node (node (lf 12953460911) (lf 12751912982) (lf 12953460911) (lf 12953460911)) (lf 107598678076773038304280644) (lf 3506553) (lf 8634040091381441675308))) (node (node (node (lf 647185) (lf 1117010363385823316) (lf 647185) (lf 647185)) (node (lf 127007486189767) (lf 130853695766576) (lf 127007486189767) (lf 127007486189767)) (lf 16040911023) (lf 900825487650652224)) (node (node (lf 119859250946186) (lf 1130525562998865952) (lf 119859250946186) (lf 119859250946186)) (lf 6375989323) (lf 2105593) (lf 105557411561500)) (node (node (lf 90068884532267570048622602) (lf 108860778528776) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 122610245001371) (lf 3178821) (lf 1035933474257109032)) (node (node (lf 1414163272303001626) (lf 12751945754) (lf 1414163272303001626) (lf 1414163272303001626)) (lf 128108608643271) (lf 3506559) (lf 9150485882748046737466)))) (node (node (node (node (lf 286739) (lf 8412616123096857378880) (lf 286739) (lf 286739)) (node (lf 12819325087) (lf 127554087092256) (lf 12819325087) (lf 12819325087)) (lf 66527500755045) (lf 128649974218763)) (node (node (lf 1187857) (lf 9150612001129799385178) (lf 1187857) (lf 1187857)) (node (lf 44535120437257) (lf 122058944790596) (lf 44535120437257) (lf 44535120437257)) (lf 2056403) (lf 963880280480464968)) (node (node (lf 14966579355) (lf 16845766704) (lf 14966579355) (lf 14966579355)) (lf 102762974726248130400632900) (lf 3244301) (lf 1026922976333217820)) (node (node (lf 97318390292621) (lf 93467883945996) (lf 97318390292621) (lf 97318390292621)) (lf 6376087639) (lf 3359067) (lf 1117012562409111592))) (node (node (node (lf 581639) (lf 9150566950839874437184) (lf 581639) (lf 581639)) (node (lf 5033730115) (lf 96768163708966) (lf 5033730115) (lf 5033730115)) (lf 15638241481) (lf 119856096297000)) (node (node (lf 792721505079361672) (lf 1130525561656688652) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 972888033719779464) (lf 130856380121176) (lf 972888033719779464) (lf 972888033719779464)) (lf 2023655) (lf 128652189450324)) (node (node (lf 1368227) (lf 16845881424) (lf 1368227) (lf 1368227)) (lf 8191327264458147414166) (lf 3375389) (lf 119852807913500)) (node (node (lf 12819226795) (lf 855768601662275606) (lf 12819226795) (lf 12819226795)) (lf 7181475939) (lf 3391851) (lf 8486367059599694495788))) (node (node (node (lf 1155211) (lf 8412697192288196706376) (lf 1155211) (lf 1155211)) (node (lf 13490495683) (lf 122057199960106) (lf 13490495683) (lf 13490495683)) (lf 1126029114627145898) (lf 900822189384204346)) (node (node (lf 1269787) (lf 1130496975293464602) (lf 1269787) (lf 1269787)) (node (lf 13624713357) (lf 8560289158177139441734) (lf 13624713357) (lf 13624713357)) (lf 893021) (lf 1053962166686400523)) (node (node (lf 15503515811) (lf 1130525566756962392) (lf 15503515811) (lf 15503515811)) (lf 16711885015) (lf 3178801) (lf 1117019159478976540)) (node (node (lf 12953460881) (lf 127553416003606) (lf 12953460881) (lf 12953460881)) (lf 13134604257418583777348) (lf 3375485) (lf 8634058105779951190060))) (node (node (node (lf 81605370723245044590002182) (lf 1053967664244621396) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8486430125394151096454) (lf 7969885249331675054128) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 17248936113) (lf 963875882433953856)) (node (node (lf 10478164982626875817996) (lf 1130500274633703462) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 7449862223) (lf 3195139) (lf 125351036780572)) (node (node (lf 129204227498147) (lf 127552476479496) (lf 129204227498147) (lf 129204227498147)) (lf 9224371956933029609626) (lf 3227975) (lf 981894675969933352)) (node (node (lf 105015911211163) (lf 8560181047596826542106) (lf 105015911211163) (lf 105015911211163)) (lf 131407277777063) (lf 9328459804) (lf 1116994970223018042)))) (node (node (node (node (lf 1335431) (lf 963875879145603136) (lf 1335431) (lf 1335431)) (node (lf 175926223011872) (lf 8191237162221244547104) (lf 175926223011872) (lf 175926223011872)) (lf 66527500754985) (lf 136348770959388)) (node (node (lf 2214731785) (lf 9150621013826612281444) (lf 2214731785) (lf 2214731785)) (node (lf 48933703852041) (lf 122059079008326) (lf 48933703852041) (lf 48933703852041)) (lf 958565) (lf 1035937874518523976)) (node (node (lf 8191210140627843104918) (lf 1130525564072607792) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 52232775720983) (lf 3244303) (lf 963875879145439260)) (node (node (lf 1433647) (lf 122055186694156) (lf 1433647) (lf 1433647)) (lf 122610177982622) (lf 3490139) (lf 1117019159478976552))) (node (node (node (lf 1630343) (lf 9150620994035402981440) (lf 1630343) (lf 1630343)) (node (lf 14161584323) (lf 111061815083046) (lf 14161584323) (lf 14161584323)) (lf 61030211084331) (lf 136348502523944)) (node (node (lf 10256777031044682629126) (lf 1130500273559961622) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1663051) (lf 891820483728162884) (lf 1663051) (lf 1663051)) (lf 1693419988264583272) (lf 1026938372113596502)) (node (node (lf 15235080355) (lf 138004682752110) (lf 15235080355) (lf 15235080355)) (lf 9076798001593970114710) (lf 3178785) (lf 136347495596060)) (node (node (lf 16040583343) (lf 7231844335302459260950) (lf 16040583343) (lf 16040583343)) (lf 15369789635) (lf 3285391) (lf 8412616112101741101100))) (node (node (node (lf 1155085) (lf 8634103157169387765832) (lf 1155085) (lf 1155085)) (node (lf 125357748953282) (lf 909820588586516522) (lf 125357748953282) (lf 125357748953282)) (lf 1957999) (lf 1026922976333217803)) (node (node (lf 50031738724379) (lf 1130514567479771162) (lf 50031738724379) (lf 50031738724379)) (node (lf 120959836651660) (lf 8560262138778398425162) (lf 120959836651660) (lf 120959836651660)) (lf 2105595) (lf 1035953265466703883)) (node (node (lf 57727649128487) (lf 7305604282303086018568) (lf 57727649128487) (lf 57727649128487)) (lf 52232909840411) (lf 3522875) (lf 900822184887795752)) (node (node (lf 16577257623) (lf 855771900465643546) (lf 16577257623) (lf 16577257623)) (lf 127558718603460) (lf 3473789) (lf 9150638997438796218412))) (node (node (node (lf 1433745) (lf 8412697199984778100822) (lf 1433745) (lf 1433745)) (node (lf 1646665) (lf 1071953475720052784) (lf 1646665) (lf 1646665)) (lf 17181819056) (lf 1026926274868150279)) (node (node (lf 2214846491) (lf 1130514568285077542) (lf 2214846491) (lf 2214846491)) (lf 14966972615) (lf 3318163) (lf 864785690750451740)) (node (node (lf 6862972516324592599178) (lf 8191246156226359771144) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 761947) (lf 3162443) (lf 1117002666804314152)) (node (node (lf 4362575931) (lf 8560262112390119358490) (lf 4362575931) (lf 4362575931)) (lf 131407143526599) (lf 105557411463179) (lf 9150548933142830039098)))) (node (node (node (node (lf 1597603) (lf 1053947873035190336) (lf 1597603) (lf 1597603)) (node (lf 141300197744817) (lf 8781559994178788212768) (lf 141300197744817) (lf 141300197744817)) (lf 57731139051561) (lf 105557411561483)) (node (node (lf 5436088337) (lf 1130512367248523272) (lf 5436088337) (lf 5436088337)) (node (lf 128106595147973) (lf 122059347443786) (lf 128106595147973) (lf 128106595147973)) (lf 8121147495) (lf 1117002667811340360)) (node (node (lf 2214830097) (lf 16845979722) (lf 2214830097) (lf 2214830097)) (lf 103367511432038939215151126) (lf 3162391) (lf 1053947873035026460)) (node (node (lf 3154468903) (lf 891789697402585100) (lf 3154468903) (lf 3154468903)) (lf 6376071249) (lf 3440993) (lf 8043618180232095678508))) (node (node (node (lf 9740205152083120300038) (lf 1026930672914825288) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 15235342531) (lf 127554489745446) (lf 15235342531) (lf 15235342531)) (lf 13355938164705535475754) (lf 900814492534374444)) (node (node (lf 1761431) (lf 1130512368188047382) (lf 1761431) (lf 1761431)) (node (lf 99740291233317385788735498) (lf 909835981749305414) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1153058410315186392) (lf 1053959969609433174)) (node (node (lf 1876141) (lf 1130531063107223622) (lf 1876141) (lf 1876141)) (lf 5973401673) (lf 3309863) (lf 1117010363385823260)) (node (node (lf 11215841098488869093392) (lf 6494019608349008805910) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 15504007331) (lf 3408249) (lf 1026915279752036396))) (node (node (node (lf 11611021453) (lf 981902372551442516) (lf 11611021453) (lf 11611021453)) (node (lf 98531217821735768226848774) (lf 11811815472) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 16040943847) (lf 1053944574500093963)) (node (node (lf 85232590831888008332066826) (lf 138001461280800) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5436465223) (lf 1071975465952673872) (lf 5436465223) (lf 5436465223)) (lf 210014640652382) (lf 1117019159478976523)) (node (node (lf 1400875) (lf 93467615510536) (lf 1400875) (lf 1400875)) (lf 12765561280206010400794) (lf 3440961) (lf 900825483422728232)) (node (node (lf 16510140566) (lf 93468823470106) (lf 16510140566) (lf 16510140566)) (lf 57731273252903) (lf 3383707) (lf 8043681238323460374586))) (node (node (node (lf 1695883) (lf 8486529212276024311894) (lf 1695883) (lf 1695883)) (node (lf 48933703852103) (lf 13289111622) (lf 48933703852103) (lf 48933703852103)) (lf 974899) (lf 1035933474257109003)) (node (node (lf 6375596059) (lf 16845717546) (lf 6375596059) (lf 6375596059)) (lf 1728595) (lf 3178761) (lf 981879282806915100)) (node (node (lf 8633913991695749628042) (lf 8560262102494514708488) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 761885) (lf 3244369) (lf 128649974677544)) (node (node (lf 4362575901) (lf 7305703374689027883040) (lf 4362575901) (lf 4362575901)) (lf 135805189808295) (lf 9328820252) (lf 9150566947541339553850))))) (node (node (node (node (node (lf 548869) (lf 9150620990736868098106) (lf 548869) (lf 548869)) (node (lf 12953575599) (lf 108862389141536) (lf 12953575599) (lf 12953575599)) (lf 9076870068535266164902) (lf 125353654517788)) (node (node (lf 1695903) (lf 9150639020528540401750) (lf 1695903) (lf 1695903)) (node (lf 57729259986953) (lf 108864805060676) (lf 57729259986953) (lf 57729259986953)) (lf 2023651) (lf 1116998270033264704)) (node (node (lf 14966595743) (lf 138000118448170) (lf 14966595743) (lf 14966595743)) (lf 14430134467) (lf 3326217) (lf 864793387331960860)) (node (node (lf 11068532865973856059404) (lf 91268860657676) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 778331) (lf 3490133) (lf 1026940568519524392))) (node (node (node (lf 73735) (lf 9150548936441364922432) (lf 73735) (lf 73735)) (node (lf 140750441808032) (lf 93469628776486) (lf 140750441808032) (lf 140750441808032)) (lf 16712016103) (lf 5637472267)) (node (node (lf 10805715081) (lf 138001461116940) (lf 10805715081) (lf 10805715081)) (node (lf 119310502109321) (lf 15972810832) (lf 119310502109321) (lf 119310502109321)) (lf 16712130775) (lf 125353654517844)) (node (node (lf 105563922088080) (lf 138001864179780) (lf 105563922088080) (lf 105563922088080)) (lf 119311441649815) (lf 3326231) (lf 1053952271081603100)) (node (node (lf 12819243183) (lf 972854491232206860) (lf 12819243183) (lf 12819243183)) (lf 1585318752055656480) (lf 3424613) (lf 7896071249239915102252))) (node (node (node (lf 221195) (lf 8486466154184659615816) (lf 221195) (lf 221195)) (node (lf 55531042054213) (lf 7969786166841337839658) (lf 55531042054213) (lf 55531042054213)) (lf 1126030764498763978) (lf 1035922479140667403)) (node (node (lf 1777825) (lf 1130534358420930582) (lf 1777825) (lf 1777825)) (node (lf 129206509461699) (lf 1071965570347958342) (lf 129206509461699) (lf 129206509461699)) (lf 2056427) (lf 1026940568519524363)) (node (node (lf 10847144907794660253702) (lf 138003608223824) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 8120901705) (lf 3391789) (lf 1035953265466703900)) (node (node (lf 106114751766673) (lf 108861718052886) (lf 106114751766673) (lf 106114751766673)) (lf 13134604257418583777378) (lf 3539321) (lf 9150548925446248644652))) (node (node (node (lf 385055) (lf 1026940568519524436) (lf 385055) (lf 385055)) (node (lf 127008023060679) (lf 7305793455477668479024) (lf 127008023060679) (lf 127008023060679)) (lf 1076488969238724782) (lf 900825483422728203)) (node (node (lf 981886983952621706) (lf 1130531060557086752) (lf 981886983952621706) (lf 981886983952621706)) (lf 7449731147) (lf 17249018049) (lf 109955994943516)) (node (node (lf 90068884532267569981440010) (lf 9127460872) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 120410684874907) (lf 3195205) (lf 1116998268757737512)) (node (node (lf 1414163272302936090) (lf 122056126218266) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 128108608643239) (lf 3539327) (lf 963872580610719802)))) (node (node (node (node (lf 548883) (lf 8486403099391829803072) (lf 548883) (lf 548883)) (node (lf 864796144299262110) (lf 7305793446681575456800) (lf 864796144299262110) (lf 864796144299262110)) (lf 57731273498697) (lf 128652189450268)) (node (node (lf 1140957193) (lf 8634112174264247173210) (lf 1140957193) (lf 1140957193)) (node (lf 48933166948361) (lf 127556503011396) (lf 48933166948361) (lf 48933166948361)) (lf 1859795) (lf 963880280748900424)) (node (node (lf 12819095703) (lf 138001461411888) (lf 12819095703) (lf 12819095703)) (lf 12544308438262711230546) (lf 3326221) (lf 1116994970222805020)) (node (node (lf 11611234445) (lf 7453250294686092181516) (lf 11611234445) (lf 11611234445)) (lf 122610245099727) (lf 3391835) (lf 1035953265466703912))) (node (node (node (lf 1122439) (lf 8486529200181396406336) (lf 1122439) (lf 1122439)) (node (lf 5033746499) (lf 12752044070) (lf 5033746499) (lf 5033746499)) (lf 16712016073) (lf 125353654517800)) (node (node (lf 1812127763) (lf 1130488178931875862) (lf 1812127763) (lf 1812127763)) (node (lf 1044945627757707400) (lf 127558247841886) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 2023639) (lf 136348502523988)) (node (node (lf 1400995) (lf 138003206357080) (lf 1400995) (lf 1400995)) (lf 9076798002144061571222) (lf 3391773) (lf 125351037141020)) (node (node (lf 16040452267) (lf 8781343815899115896854) (lf 16040452267) (lf 16040452267)) (lf 7181492323) (lf 3441003) (lf 8633941012189639344172))) (node (node (node (lf 1269899) (lf 8634058121173113978952) (lf 1269899) (lf 1269899)) (node (lf 125907571876035) (lf 127554758180906) (lf 125907571876035) (lf 125907571876035)) (lf 7315742821) (lf 102260219002891)) (node (node (lf 32437673631771) (lf 16845586458) (lf 32437673631771) (lf 32437673631771)) (node (lf 14765605060) (lf 8781650087062056714310) (lf 14765605060) (lf 14765605060)) (lf 892989) (lf 1053962168901124186)) (node (node (lf 15503581351) (lf 1130531064717836382) (lf 15503581351) (lf 15503581351)) (lf 16711885001) (lf 3309873) (lf 1117021358502264860)) (node (node (lf 864788446912544912) (lf 8191237156723686408214) (lf 864788446912544912) (lf 864788446912544912)) (lf 128108474425541) (lf 3391869) (lf 9150566939844758159404))) (node (node (node (lf 1187979) (lf 1117018059967332436) (lf 1187979) (lf 1187979)) (node (lf 8486466154191170060422) (lf 8191246178216592326704) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 17248886961) (lf 963875882702389312)) (node (node (lf 85837127663781805736280076) (lf 16845684774) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 13893198023) (lf 3219847) (lf 126450682626076)) (node (node (lf 129205167038635) (lf 7453376393276635529224) (lf 129205167038635) (lf 129205167038635)) (lf 9224362949183415074970) (lf 3260743) (lf 1026930672914726952)) (node (node (lf 137451705688234) (lf 8781541976481743814682) (lf 137451705688234) (lf 137451705688234)) (lf 135805324288199) (lf 94560953008135) (lf 8043744288718243676218)))) (node (node (node (node (lf 1597575) (lf 981890277923520576) (lf 1597575) (lf 1597575)) (node (lf 1441187618913386528) (lf 891800692518862880) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 57731273269289) (lf 94567328481320)) (node (node (lf 3288473609) (lf 9150639028225121796196) (lf 3288473609) (lf 3288473609)) (node (lf 57729796874249) (lf 127556637229126) (lf 57729796874249) (lf 57729796874249)) (lf 958549) (lf 1035937872303685643)) (node (node (lf 1318945) (lf 1130531061630828592) (lf 1318945) (lf 1318945)) (lf 48934106488855) (lf 3260687) (lf 981890277923356700)) (node (node (lf 3288719403) (lf 127552744914956) (lf 3288719403) (lf 3288719403)) (lf 122610177917086) (lf 3539291) (lf 1117021358502264872))) (node (node (node (lf 9740061023700435124228) (lf 9150639008433912496192) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 15235326147) (lf 11140726822) (lf 15235326147) (lf 15235326147)) (lf 59930564976683) (lf 136348770959400)) (node (node (lf 1252047977422446598) (lf 16845553686) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 12175256455500754599946) (lf 8781541999571487998020) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 1693419988264583256) (lf 1035945571099918422)) (node (node (lf 15235113123) (lf 1130514570432561222) (lf 15235113123) (lf 15235113123)) (lf 1777753) (lf 3244321) (lf 981902372551442460)) (node (node (lf 1450033) (lf 720658409120333846) (lf 1450033) (lf 1450033)) (lf 15369789603) (lf 3482023) (lf 8486403088396713525292))) (node (node (node (lf 9887580933094851559428) (lf 9150611991234194735176) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1630279) (lf 8560199070791429079082) (lf 1630279) (lf 1630279)) (lf 7449960551) (lf 1026922978950807610)) (node (node (lf 50031738740763) (lf 1130534358689366042) (lf 50031738740763) (lf 50031738740763)) (node (lf 14765555852) (lf 8781623067663315697738) (lf 14765555852) (lf 14765555852)) (lf 2056413) (lf 1035953267949748324)) (node (node (lf 57727112241161) (lf 87970057289736) (lf 57727112241161) (lf 57727112241161)) (lf 12765570287955625001034) (lf 3350935) (lf 981886979388424232)) (node (node (lf 12752044182) (lf 7305631313796454940698) (lf 12752044182) (lf 12752044182)) (lf 1892455) (lf 3506557) (lf 8043645209526441345082))) (node (node (node (lf 1695889) (lf 8486484176279750525014) (lf 1695889) (lf 1695889)) (node (lf 44535120453701) (lf 8191327243009885143088) (lf 44535120453701) (lf 44535120453701)) (lf 17181769904) (lf 1026926277217255488)) (node (node (lf 2214846487) (lf 137999850012710) (lf 2214846487) (lf 2214846487)) (lf 16040714439) (lf 3350935) (lf 900814488306286620)) (node (node (lf 8633859947400709554314) (lf 8560181037701221892104) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 6241869909) (lf 3195211) (lf 117653516222504)) (node (node (lf 4094124077) (lf 91270202834976) (lf 4094124077) (lf 4094124077)) (lf 131407143526567) (lf 109960223064092) (lf 8412697184591615311930)))) (node (node (node (node (lf 106663500660870) (lf 1116998268757901376) (lf 106663500660870) (lf 106663500660870)) (node (lf 106115624206496) (lf 972865486348484640) (lf 106115624206496) (lf 106115624206496)) (lf 66527500509225) (lf 105562444922920)) (node (node (lf 5436219409) (lf 1130522262853320712) (lf 5436219409) (lf 5436219409)) (node (lf 110514274869385) (lf 127556905664586) (lf 110514274869385) (lf 110514274869385)) (lf 8121147479) (lf 1117002668079775816)) (node (node (lf 4362346525) (lf 2056272) (lf 4362346525) (lf 4362346525)) (lf 119311441748167) (lf 3211543) (lf 1116998268757737500)) (node (node (lf 7449468971) (lf 7969885229540465754124) (lf 7449468971) (lf 7449468971)) (lf 6376071201) (lf 3490145) (lf 8412553061706957799468))) (node (node (node (lf 13490069641) (lf 1053952271081701448) (lf 13490069641) (lf 13490069641)) (node (lf 14161633475) (lf 130853024677926) (lf 14161633475) (lf 14161633475)) (lf 13355938164705535279146) (lf 900814492802809900)) (node (node (lf 1319063) (lf 1130514567211335702) (lf 1319063) (lf 1319063)) (node (lf 14698537163) (lf 8781560015069509140550) (lf 14698537163) (lf 14698537163)) (lf 140754200477928) (lf 1053959969877868630)) (node (node (lf 15302230178) (lf 1130534361642156102) (lf 15302230178) (lf 15302230178)) (lf 8120901719) (lf 3457321) (lf 1026940568519524380)) (node (node (lf 11215908654132681342992) (lf 8781415873493153955862) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 15772442819) (lf 3424633) (lf 1053936877918912556))) (node (node (node (lf 94567664820362) (lf 1026938369496236116) (lf 94567664820362) (lf 94567664820362)) (node (lf 98531217821735768159698950) (lf 118759067680816) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16040943823) (lf 1053944576715079738)) (node (node (lf 120409073901723) (lf 1130512368859136032) (lf 120409073901723) (lf 120409073901723)) (node (lf 6376005711) (lf 1044957166320730192) (lf 6376005711) (lf 6376005711)) (lf 25636552814) (lf 1117019160754192486)) (node (node (lf 58827831877675) (lf 96766150443016) (lf 58827831877675) (lf 58827831877675)) (lf 122610379350171) (lf 3506497) (lf 105558753935400)) (node (node (lf 135252682260630) (lf 8191120065332397817882) (lf 135252682260630) (lf 135252682260630)) (lf 65428391780423) (lf 3408255) (lf 8412616119798322495546))) (node (node (node (lf 1302663) (lf 8634103164865969160278) (lf 1302663) (lf 1302663)) (node (lf 57729796874311) (lf 13557547082) (lf 57729796874311) (lf 57729796874311)) (lf 811091) (lf 1053947874981527616)) (node (node (lf 6375596055) (lf 138001461362730) (lf 6375596055) (lf 6375596055)) (lf 5839167571) (lf 3211529) (lf 1026915279751708700)) (node (node (lf 1417261) (lf 8560289124092278980616) (lf 1417261) (lf 1417261)) (lf 6241820701) (lf 3342673) (lf 136347495596072)) (node (node (lf 4094009373) (lf 7969786161343779700768) (lf 4094009373) (lf 4094009373)) (lf 9076870068535266394310) (lf 117656804573212) (lf 8486529196882861523002))))) (node (node (node (node (node (lf 155659) (lf 9150639005135377612858) (lf 155659) (lf 155659)) (node (lf 12953575583) (lf 118757993938976) (lf 12953575583) (lf 12953575583)) (lf 9076870067985174806694) (lf 126450682527755)) (node (node (lf 1695919) (lf 8486529214475047567450) (lf 1695919) (lf 1695919)) (node (lf 48933703852101) (lf 13153992772) (lf 48933703852101) (lf 48933703852101)) (lf 2023635) (lf 109960223162440)) (node (node (lf 10671579287) (lf 1130525563669954602) (lf 10671579287) (lf 10671579287)) (lf 14698569923) (lf 3178765) (lf 102260219002908)) (node (node (lf 11068532865974057410572) (lf 7453232280287582666764) (lf 11068532865974057410572) (lf 11068532865974057410572)) (lf 778327) (lf 3359063) (lf 1035947767908483112))) (node (node (node (lf 188423) (lf 8412697187890150195264) (lf 188423) (lf 188423)) (node (lf 1597507) (lf 7305676356389798494246) (lf 1597507) (lf 1597507)) (lf 15638257865) (lf 117656804573224)) (node (node (lf 11879456905) (lf 1130512367516958732) (lf 11879456905) (lf 11879456905)) (node (lf 128106595131529) (lf 122060286967896) (lf 128106595131529) (lf 128106595131529)) (lf 2040055) (lf 126452897726548)) (node (node (lf 1335331) (lf 138001998397510) (lf 1335331) (lf 1335331)) (lf 118211661586583) (lf 3195163) (lf 1117002666804314140)) (node (node (lf 16040468655) (lf 999876089399083020) (lf 16040468655) (lf 16040468655)) (lf 1859683) (lf 3457381) (lf 8043645201829859950636))) (node (node (node (lf 352267) (lf 8634040106774604464200) (lf 352267) (lf 352267)) (node (lf 11953868501719538221060) (lf 12752076842) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 1126030764498763946) (lf 1116987274916986924)) (node (node (lf 1777801) (lf 1130491477735243802) (lf 1777801) (lf 1777801)) (node (lf 129207314768067) (lf 8560262136579375169606) (lf 129207314768067) (lf 129207314768067)) (lf 2056411) (lf 1026940571136852058)) (node (node (lf 10847144907794593103878) (lf 138004279394384) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 136903762043081) (lf 3440941) (lf 1053967664244621340)) (node (node (lf 12953460909) (lf 118757322850326) (lf 12953460909) (lf 12953460909)) (lf 13134604255219359170628) (lf 3187075) (lf 8412697176895033917484))) (node (node (node (lf 647199) (lf 1117012562409111636) (lf 647199) (lf 647199)) (node (lf 127008023044291) (lf 7453376415266868084784) (lf 127008023044291) (lf 127008023044291)) (lf 17248936169) (lf 900825487919087680)) (node (node (lf 18143888236557) (lf 1130534359092019232) (lf 18143888236557) (lf 18143888236557)) (lf 6375989319) (lf 2105537) (lf 5637472284)) (node (node (lf 129204361732267) (lf 118756383326216) (lf 129204361732267) (lf 129204361732267)) (lf 9224371956933029675210) (lf 3162439) (lf 109956800512040)) (node (node (lf 11584825526706189451290) (lf 127553684439066) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 135805726957799) (lf 126452897726475) (lf 1026922976333430842)))) (node (node (node (node (lf 548899) (lf 8633977051981774651456) (lf 548899) (lf 548899)) (node (lf 1581121) (lf 882793493264105504) (lf 1581121) (lf 1581121)) (lf 57731273498665) (lf 136348502523932)) (node (node (lf 3288473613) (lf 9150621008329054142554) (lf 3288473613) (lf 3288473613)) (node (lf 57729259970569) (lf 13288210502) (lf 57729259970569) (lf 57729259970569)) (lf 137455464104146) (lf 981894679258415176)) (node (node (lf 14966579351) (lf 1130512369932877872) (lf 14966579351) (lf 14966579351)) (lf 1761367) (lf 3162383) (lf 900825483422728220)) (node (node (lf 11879686285) (lf 7969786150348663422988) (lf 11879686285) (lf 11879686285)) (lf 122610177982670) (lf 3440987) (lf 1117018059967332392))) (node (node (node (lf 1237127) (lf 8634103152771341254720) (lf 1237127) (lf 1237127)) (node (lf 13356277955) (lf 107763280150566) (lf 13356277955) (lf 13356277955)) (lf 1117020816129425608) (lf 126453166161960)) (node (node (lf 1237015) (lf 1130491477466808342) (lf 1237015) (lf 1237015)) (node (lf 8560262138234951729288) (lf 130856782774366) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 2039929) (lf 136347495596043)) (node (node (lf 1859747) (lf 138003609010270) (lf 1859747) (lf 1859747)) (lf 9076770979996205891734) (lf 3490077) (lf 126450682986524)) (node (node (lf 12819226791) (lf 87970996813846) (lf 12819226791) (lf 12819226791)) (lf 15504023779) (lf 3457387) (lf 9150449846254446313516))) (node (node (node (lf 1400971) (lf 9150566955237920948296) (lf 1400971) (lf 1400971)) (node (lf 15369543875) (lf 130853293113386) (lf 15369543875) (lf 15369543875)) (lf 7315742765) (lf 981886979388424203)) (node (node (lf 32437539397651) (lf 138001461231642) (lf 32437539397651) (lf 32437539397651)) (node (lf 13557596300) (lf 1044946171204337738) (lf 13557596300) (lf 13557596300)) (lf 761917) (lf 1117012562409111563)) (node (node (lf 1035923583015338118) (lf 1130534363252768862) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 136354006221000) (lf 3359035) (lf 864785690750451752)) (node (node (lf 12819161239) (lf 8781541974282720559126) (lf 12819161239) (lf 12819161239)) (lf 15638241507) (lf 3416479) (lf 9150611975841031946284))) (node (node (node (lf 1187975) (lf 1117019159478976596) (lf 1187975) (lf 1187975)) (node (lf 8486466157489772093574) (lf 8781541988576371720240) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 17181819112) (lf 981890277923356683)) (node (node (lf 10478164998020038606860) (lf 138001461329958) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 14966972619) (lf 3252619) (lf 136347495235612)) (node (node (lf 102816082649251) (lf 891787498379329544) (lf 102816082649251) (lf 102816082649251)) (lf 9224371956382669815962) (lf 3293511) (lf 1035937872303685672)) (node (node (lf 137451705688218) (lf 8191264180520473935898) (lf 137451705688218) (lf 137451705688218)) (lf 135805324288167) (lf 94560953008139) (lf 8412679170193105797178)))) (node (node (node (node (lf 1335435) (lf 1026926274868314176) (lf 1335435) (lf 1335435)) (node (lf 1441187618913386528) (lf 7969885240535582031904) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 66527500738633) (lf 102258474024971)) (node (node (lf 5435957257) (lf 9150639029324633423974) (lf 5435957257) (lf 5435957257)) (node (lf 57730333745161) (lf 130855172161606) (lf 57730333745161) (lf 57730333745161)) (lf 2023543) (lf 1035937874786959432)) (node (node (lf 2214846493) (lf 2056382) (lf 2214846493) (lf 2214846493)) (lf 52232641372183) (lf 3293455) (lf 1026926274868150300)) (node (node (lf 3288719399) (lf 130851279847436) (lf 3288719399) (lf 3288719399)) (lf 122609909481630) (lf 3318163) (lf 7084387488397454164012))) (node (node (node (lf 9740205138888510980100) (lf 963880277192114248) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 13624729795) (lf 118758396592166) (lf 13624729795) (lf 13624729795)) (lf 61030076604459) (lf 837764092583575563)) (node (node (lf 10256777031044682629126) (lf 138001461198870) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12175328513094792527882) (lf 1071964470836330564) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 1693419988130267224) (lf 1035945568885194763)) (node (node (lf 1417379) (lf 138001997496390) (lf 1417379) (lf 1417379)) (lf 5973401685) (lf 3162407) (lf 1026938369496236060)) (node (node (lf 35737416605737) (lf 8781370837496880168982) (lf 35737416605737) (lf 35737416605737)) (lf 15772475619) (lf 3252619) (lf 963864884029325356))) (node (node (node (lf 9887652990688889487364) (lf 9150620998433449492552) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 98530627489893313900199942) (lf 8781623050071129653290) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 7449960527) (lf 1035930175722176523)) (node (node (lf 50031738707987) (lf 1130496975696117792) (lf 50031738707987) (lf 50031738707987)) (node (lf 1695823) (lf 999917870841004112) (lf 1695823) (lf 1695823)) (lf 2105565) (lf 1117018061242564708)) (node (node (lf 57727649128457) (lf 91268592222216) (lf 57727649128457) (lf 57727649128457)) (lf 12765570287955625000986) (lf 3375425) (lf 1026922976333217832)) (node (node (lf 16510337190) (lf 8781370839695903424538) (lf 16510337190) (lf 16510337190)) (lf 61029942616135) (lf 3539325) (lf 8412580091001303466042))) (node (node (node (lf 1302667) (lf 8634058128869695373398) (lf 1302667) (lf 1302667)) (node (lf 48933166964805) (lf 8781623053369664536624) (lf 48933166964805) (lf 48933166964805)) (lf 974947) (lf 1026926274868150283)) (node (node (lf 6375612447) (lf 1130525563401519142) (lf 6375612447) (lf 6375612447)) (lf 16040845519) (lf 3514795) (lf 94563637493788)) (node (node (lf 8633913991695816810634) (lf 972852292208951304) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 6241869853) (lf 3244363) (lf 125351037141032)) (node (node (lf 4094124061) (lf 93469226123296) (lf 4094124061) (lf 4094124061)) (lf 135805726941383) (lf 109960491499548) (lf 8486484160886587736122)))) (node (node (node (node (lf 872488965) (lf 8412679173491640680512) (lf 872488965) (lf 872488965)) (node (lf 140750441922736) (lf 999887084515360800) (lf 140750441922736) (lf 140750441922736)) (lf 15638257893) (lf 109960223064104)) (node (node (lf 9731940489) (lf 1130485979237498892) (lf 9731940489) (lf 9731940489)) (node (lf 128107668906183) (lf 14496235600) (lf 128107668906183) (lf 128107668906183)) (lf 974951) (lf 117656804573268)) (node (node (lf 10625612834976808796176) (lf 16846143582) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 122610110881991) (lf 3227927) (lf 109956800512028)) (node (node (lf 7449468967) (lf 8560181039900245147660) (lf 7449468967) (lf 7449468967)) (lf 6376005665) (lf 3514795) (lf 9150422824656682041388))) (node (node (node (lf 109960827576454) (lf 1117002666804412488) (lf 109960827576454) (lf 109960827576454)) (node (lf 15235375299) (lf 96768432144426) (lf 15235375299) (lf 15235375299)) (lf 13355929156955920744490) (lf 94563637493771)) (node (node (lf 1237129) (lf 137998776270870) (lf 1237129) (lf 1237129)) (node (lf 14698504387) (lf 972886377069412422) (lf 14698504387) (lf 14698504387)) (lf 140754200477912) (lf 1117010364392734806)) (node (node (lf 1368103) (lf 138002265931850) (lf 1368103) (lf 1368103)) (lf 5973385289) (lf 3195179) (lf 1035947767908483100)) (node (node (lf 11215908654132681310224) (lf 7305703369191469744150) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 15772442787) (lf 3449251) (lf 1116987273641623596))) (node (node (node (lf 139275) (lf 1035945568885194836) (lf 139275) (lf 139275)) (node (lf 118210990497987) (lf 122057602613296) (lf 118210990497987) (lf 118210990497987)) (lf 16040943791) (lf 1116994970222805003)) (node (node (lf 102265185853578) (lf 1130514567882424352) (lf 102265185853578) (lf 102265185853578)) (node (lf 7449747535) (lf 1071978764487606352) (lf 7449747535) (lf 7449747535)) (lf 25636552798) (lf 1117021359777448042)) (node (node (lf 58827831894059) (lf 12751798280) (lf 58827831894059) (lf 58827831894059)) (lf 122610245066955) (lf 3522881) (lf 963875879145439272)) (node (node (lf 1531963) (lf 8781415875692177211418) (lf 1531963) (lf 1531963)) (lf 61029808136231) (lf 3441023) (lf 8486403096093294919738))) (node (node (node (lf 1433735) (lf 9150611998930776129622) (lf 1433735) (lf 1433735)) (node (lf 44535120453641) (lf 14497071192) (lf 44535120453641) (lf 44535120453641)) (lf 811059) (lf 1053947873035026443)) (node (node (lf 10805829787) (lf 1130511270018580522) (lf 10805829787) (lf 10805829787)) (lf 6107603027) (lf 3227913) (lf 1035922479140667420)) (node (node (lf 26941055131661) (lf 5903633720499123699724) (lf 26941055131661) (lf 26941055131661)) (lf 1810651) (lf 3375445) (lf 1026938369496236072)) (node (node (lf 12953575611) (lf 8191147090228696973344) (lf 12953575611) (lf 12953575611)) (lf 9076870068535266394278) (lf 119852807454731) (lf 8634103149472806371386))))))
set_option maxRecDepth 524288 in
private def p18910 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x25025e5c0f11796131c26289290522249c5f1c3170a2d2f3e2698bcf08e513d627a893d05c2250a5eacbd5125d2f862948bdf978a23f25e7c52909a62f3a5eec50f00d52f3e2918474922b24541f4890e973311a44984529973204040868529179d2f6e499819f11dd2e2e5c58940857310dc15c4b5b96b6050a294c52902222f5608788b68a97131c26282e505d22f520a2cb1f028906fe035850f0b8e152c0df4b1f963e06fa467c1050222236a294c0af1731146e05680450a520362089cbd1119e02b408a80af0226024c0788025098e00dc27d85c70a362f62496c115015e2f44089892b04fe0a4c5ed8927063e24b25edc273010a01f413f828b124e249411782688a53131c29485b70a3e2f660598bd7861e0e3a0a0c09302a2065c0a04b8587aa11925afc1951219253e0428083098a0b841728939129e165e1fc84648a770f540a74523810a020c26283eb08c9050601285230b2e14ec0a0800b00062d7a291c0250a06148c5c24b5185d62d42472c8e508d2239a5eac8df052223725e9c093012e23825e8c0ff021604245e7c8db125e2f361cf892a97970b8c16e82e7173624a25b4c01100d62da42754bc9898a132447c804f16d52f1e0d3846482f304b40bc45718aaa15c20c5c04b098a13240c581768a6f14dc0354bc5809e2ec25e1cbb3042d2f0605181cc9147039c5da88a282f31314264804f031205e25dfc4ff0a152ef605680b08b830dcc180838306ad14f60d2820c82b32eb40ac853d0b812eb62488bac977707e40db8216977307cc1084bb1898a13245d84b61919a2d1e5a3848316c207622a8c5cf0aa114d6012809301ea047c0588b7f0a692ede2be85550a192ed602580a3031e01725d9c5bd0ab52ec609881a902f52ebe25984d10b76173c2e6453d8b6a14f22c2c0bd044113de27b8584942f285c1d24bad893212ca5d5c5dd0b1b173c2c645bd8b7e16f22c4c5890b3e178a2c0c5cf0b012ea6250838709bd2e9e49482e512652e962058af897472e441124b47820e2d1a5c8c0a116e52d2e03880a516952e260ca819711d12c86013890712022e2407e8b6e918f027c5b948af80e201dc02e41bd898a06f423244ef8366065c01484c5025213bc16b846507aa2c845c848ad918e22b407988ae974303c446b80f3168e232a5cfc4c7098a240c1488900973b013c0d584c9098a05ec09384ee8a2b14545ab44ff8b6e13fa28bc02700d6145c05b454f8bb6153a5cdc4c7098a0a4449b48c781ea03e44634b998906076a49ac8f307be24d2284c5c90a112d4e5a981ba95fb137c2688afd0bb12e3e2d084f989f2176426f4b79926e15bc4a245158a2a14e22b7c2f3171d14de28785c70a0d13d617282e9126913ce2b8806b09ea1462274c5370a7613a427984fb0ade2de25cbc51300d52de65bc8038972b01ac12c8513172716dc2b54b918252050a5c7c4c716352e3621b822d06a60aea5c5c29112712e260568b6111952e1e05684f0970b00d400080b0837b0b5c0de4b8389a611ca5c0c51700d513c6278806a96ff16dc28f4b7d862e22d228bc51f0a2b16dc28944f189e214520dec06b0a2e06f42a6c4f30a992dee07c80fb11812de6002825896ef10dc45e4b75808a011c4654b73809601725b8c5c70a3513b601384ec96df0c5c05b44f189e2148405844ef832e00a4035851309de14e40a04b6d81f202c20dcc1b9163e05025b5c12d02f5159e2e3856696d317242884b67820613240d2821904192d2e26984c916952d962418b63805e00c40ed44ed815a01ac288851309da13bc293851f01b60e0c0594b6182122d1a5afc0b1006a146c2e384fa96b31324262804f16b12c2e0288b0a96bb17742d5c5cf0b552d6e29d806b09e6145a5acc1ab02ed2d5e094814096ab06e45a9c06b0a96171c2874b51898e131417382e3169f24f41488942969b00c40d7812b029d2d2e03980a7044a08325a4c49909ba2bac5704b478992131c072c04d01c92bbe24c8aee968b021410641338266123a27bc4f70b852d0e05d81da9683126426f4b3582222cd41064b3f894e12fa596c4a716592cf62ae8212967702ec1974b39961e007259bc12d02792cd60438396966716042e78598896b124425a4b3186fe1362597c4a506962cb627284be8b0716fc2c1458b8bb6162a595c42d09752ca618c857f0b0f176c2c34b278396070c0444b25835205d2591c37f05860b3250bc5bd0b7e166a4bbc12d03e125c60f781f1009e04b40d5817485230144176823705910a061408a1704fa2872140c291050228524b7c96f12ee09f44b8496f92ea25e4140896e964306ec58fc5370b8e152a0f8c4c903e12c76038807507292c6e194839092eb0a4413d8974963315b458bc5b30a412c5613583ed87c60fb42474b1380f6020400e4b1189a216942df85d0961f04bc2474b0d80660bb41344b0b85de0b22584c4a5071d2c1e17b8088960b08cc11a848e960701bc03e8124872700b4053803e866304dc00e432b8662121c195438f872602141c74b0189a208442e685cf0ab12bfe09c801c95fb176c2e54afb826205ca57cc49109660f1457bc5bb0b47173c2d14af589a215242da85d295e7121c083810903b12bc61b9835695df12cc576c4dd15d716e4574c5db0bb12b9e248841d068a12da572c1f303c12b8e1b9838306020d52570c4910961) (ReplayFast.packedGroup 6 0x3665e9800b96c2036c5e88529178a2dd407880850106009400581010206041406c853b00d614442e48575124e165c089410182020ae408880db098e131427684f505222e9a27ac93d09ea0b7c5cd44ed89da040404180850a52036c15c811101b2043c0058bd1178a2dd40788025098e1314035850f0a22171c2e484fb0aea24cc4938291116e236c494892d1186001401b44ed89da0ae2080c083010a14a415c859702010ae62948bc50572146c491819d11f50ae628d852901b614ec0058bd1178a2dd4078802500d60ae4086892317a214a45e28b7501e2009403585110b9215d400584c7098a148429382910a7e003405688c3117914fe2938521098a131c1488bd10a522f145ba80f1004a01ac28985b70a3e14442e485750a1e171c27d800b116a24c4187853f1186246a29fc08500fa0094113800504d209cc01b452781b62462290c5290a332f1447d42b98a2217242ba8b750227131c26288fd1266249c14882b91251034628c806a8017036c0058103020a044a005c0db0a52021404184c7098a034408880d9001604041488597174d040608880db124d03665ef819d124e165c499400b82020344087811101b62f442948bc516ea03c40428083004a131c262806b0a221724293853f124e0a442cb84ed0a42036400580ad02ca2ddc462452181a2144c2db851f02220e0407884c701ae22e2276c11117c1040608084ed0a42152c473452181b62f3c073852105be0b945cd88a88a43148c16c894889db036c5e78529010a020c2cb84ec820303440888529178a04042d980d10222040406d8bcf17a214a45e28b7501e2009426384c500d6143c28885c70b9213ec29f8be109da0a4446780d3021e04445e780e70fb624cc2908bd10a522f145ba802502ca000c49680368fb72ed444f44ed91ba039c5da88a68203036c29480850106165c49340d181b62f442948bc516ea03c401281010a761f6c4558923033a01ac28985b70a3e03440b1cbbd118103460688529178a036c0808bd10fb622ac491819d0a762dd407884c7098a0d4c0b1829109da22f20b1c0db17a214a45e28b7501e213b445d40d197a214a45e28b7501b614ec0788025020222ac491819d00d614442e4853f098e131406980d102c624e2068cbd10a522f145ba8bcf01b614ec078802502021f6c4558923033a01ac28985b70a3e131c262835301a20a4446f80e711532ed445440d181a203c445d838b126122ae29480db010a020c2cb89188fb7036c08681128a77021404184c7098a14ec5a88939129e2f9229dc59712720b7449b416391c60a440738941115610dc457817d02c5148e26384c5169d146e06d8529010a020c2cb893911ba0e7c49b4113898e1314493892f05220d4c4944101973e0d4c48340db96c2044c2948bc5098e131426481010a361fe406d811111fa24cc4928521886e24a206dc4c711fe040426284c90a361fe45c68523022609545e88529178a2dd407880250912120c5ea892300d6115406d87f717d20ff421380ad0fb609fc45f451b82022e340788025129a1484088851b116d14865c6852302262f442948bc516ea03c401289230a7601ac0ce8521015a22c24a6c8ff171a148c08980d1129a04442908bd891ff2e3408982550a522f142638483098a122c08a8103020a2f3447e8933124a22dc1998317125210dc1a98876820304045c6852302262f442948bc516ea03c40128bcb01b601ac47f8bd584aa131c24184c509160ccc5f3892281b72e345e88529178a2dd407885110b92149c06d80ad11692f2e5c6852302262f442948bc516ea03c401280d7179601ac29088ff822216ce47e819d126514862948bc501e2021403b8025098e1314491819d1162241c18b83531262240c29082c90b66089c118856d04ae09e447f4bcb81e2131c28985b70a3e14ec1c0811111732f545eb89308a77144c2db851f01e200945de8b8d0a4614a4042808300fa01dc26384c511820d4c45e82c90a7608c445c4b8d8a46044c5e88529178a2dd40788025015e04345ea88fd1266067403585110b9215d44928b8d125124965e88529178a2dd429180f1004a044c49988fd033a01ac042808300fa01dc26384c5059214ec11889248203044c12a8bd10a522f145ba84c70906131424580d3019e2fa408a8101020604145e688b7066623f44998317033a21dc21b8bca97d325340888113129a248c08682550a522f142638483098a122c1998bd917cf06744588907062e116443b4bd9929a0434294852317a22f145ba80f1004a01ac28985b70a3e22d44988317123d25365e788db01ce2ed44524931804a02ca466c3171179230e21b82ba8a77144c2db856b044e006c01282790a760962291c11305d2248a089c11305ce0b6c4a281111255044e5e888cd010a1314041846507aa14a429180f1022624c44a3810d022209fc4618be91299044e04284c5010611941ea80f1004a0a140898bcd17b2236c08088b7015a2f9a5ecc10311b12f36467892f0206238a089c285010a1314041846507aa03c401284c7179a0e040888bd5015a044c12c856d0b6614845ec4113800a044a5e6c91f050a0214262808308ca0f540788bcd021a22d45f4c0ad17d12fae27f857a97d300945f3c31701662c6412d4597898a165a2a5c2e5098e13142a582eb05d204145c54be58522)) (q (ReplayFast.packedGroup 6 0x5440cb806b0a2a05e208fc0d7023e056c0de8b89037f066c47541bd823e002c04384c901b2083410782f101ae242c48d818b808a009403585130b6e15ac28885c90aea09fc06a822d0a360aec12b83d5061e06f40ae853a823f1324043800b01b20834107807b01ae01142628b6b023d05e6262808700f61324005820d041e047c0bb817d05e2009403585130b6e15ac0bc81bd16aa0f540a8851b11e505e60438bc8823f009447c88e9032e05440df40d9810e01ec26284c901b22dac47e40d984fe035c022802516be0ae206bc00b023e068c06b82d702f20ca406c8b5103150ca60bc82d705ce062e26383951289058e17a893681af035c48e410185ee251206bc11f034600c406a80450016131c26484f301ae03e40c58b67015212c445b808907320ca402580510ca2249c4528929019a1f6a06bc4f3023e2f1400584c70ade073c06b810109da248c1ca8045004a241c0b1819d1701040606b856f023e073c5b384f3178a14e44918597073e237206bc4f30202035c48f41018ade146412a811f0016068c26481cf041a13cc06a84c7090613142458381066614ec08081c70d9a0574321456f89e6002c263856f072a24ba2b7c4f3023e068c018800b09aa0e7c46d80a90112152e025805105a113ce08f8bc5122e2d9c0c581cf09e614cc29c892282c700940b14539808a009447d819d00d6144c2db851f177a22d2299c2f5123113ce48b811f039e2d9c0c58bc5008a0094263827f0a66248c279891f05de14640ce806b0a2616dc2b5851f17ae02de12b800d045a02dc45e45198a32047a279c27f04aa035402280250906122c1c085390666067403585130b6e15ac5be84c7098a13ca299c2f7123e122c48b811f039e120c12a82f706662d9c0c58bc501aa011401284c7098a14e4299806b0a76057c1c388768a77131c26483870fd914ce1788917023e073c5b3818b004a144c2db851f0a6622f40568b6e8a6714442e4857501aa01142994539873e235a299c22d056913ce43b845504b512c607d892e87bb144c2db856b0a3624a208fc00b0906076c08f82d702f212c444f856f07b912c64918b5105d22de20bcc2d705b612c429d411f923a047c0bc800b096213ca290c49115dd13ce0a3839f123d051e5b388d8823f05e45b3811f01e6236208fc147124623b40058179034a1324106820f16ce0114012819f00d6143c2e388d90a66228c08f4147923a05e45b382f709e60bd40a3891889e703ec07988e2828f23b417b891f02f20bc403d84c9034a002c1068045028e066c290891b045a13cc28d4521898a13241ed8469038e05dc48444f381aa01142794147804a01ac28985b70ad614e42a58521001e051a2a5c45316ce0f6c1cf88e482f305e449543dd85ae131c262889f05222514171893e82f305e42a582d705b60b7c16c83dd0a45152e47781790016131c1ca80d5008a0bcc17b82ef124e248c49483df045a13cc28d45418ad217242ba4535809e0684044417982f214d4493453b898e131416e82d9171507260e480888a6b1314263829109aa2ed41684179808a009412a82db04fe14d444f8bdb125e03ec03585130b6e15ac1c3825504ae096c113822d02f224d44a1453584fe0b6c0228025125e23bc07d853512462f6c1ef806b0a2616dc2b5838704b514d616d80d5008a0bc4494822d09e6146c1ed8b9889e715a42e4857505690016012800481ab14ec06a40d7898e035a276c597123112c62638394828b002c01284d3098a13240d9820d08ca083c23a83d508120fa448a88f102a205121eec00b0af2227a002c037000a095a164c4d3098a22a20c5c0cb01e622b40e788da82f3131c262816580a20b2206ac0d5098e13b406bc00b0729035627682f31232247427682f709a611cc27682ef123603540c584ed05ee248c0bc819d04fe0bcc16b808701020e04022802509a61314264822d086e1f8406b880307ae0f74237842b085a1ffc0a788070926049c5a081650bb215042ed85b70b7215ac258833d04ad035e26484c504fe1f842448483084e0ff206ac18b09da0bbc043800b0992034c06b80d5125208345b381cf041e237c29a88bc81ab0b5c02284ed05ee248c0bc819d004a035403585130b6e15ac13f84c7045a16ca0c5c4ed02f20bbc0c5891b09da0bdc24182f30912101c49184c5099210dc40183df11d9062e27682f7124605e40ce82d7008a009406a806b0a2616dc29c88ed02520f7c0a3417989da0bdc26984730a3213b417b892305de0b5c043807b008a002c01288a1117205e40c588fd11d22d9c0cf854b174213ca45cc4d500a60b42450c4c50992240c4948177038e08320bcc17911411f6e00f822d00aa142c2db856b0fb5227e2448483098a227a457c4d3098a0b7c29188a9836222a22cbc1b10b2d22ae01283d516b605440aa8914915311941f58474914f177426d489f834e119423484028fb70094263827f0b672f5c12b4579898e0bcc1ca454b87be146c482453f89a613140d6846507d211d20c5c1a1031514ee0498095012e24ac4888b6711c114a600f80568a4f054427a451b85b20094116851a8a43009428dc27f04b113d658f8b5689db0e1448f42b980d6143c2e381138af20be2080cb65164d03c6264804f098a06b40bd801b098e0bc416440d98b2e24da005c0d90206002c06dc0971255) (ReplayFast.packedGroup 6 0x166444d86c90092011c1d183810fb616ec28f85810b560c3423e87e1099a10fc36c887786fe0b0c13747e1808a010c3f047db8fb61aa22ccc89b0d920bec181830d0d6e16041c3859907451b3636686a886b30e141ac46cd90ee1b3244dc0450092172c17f858f1133160c1864877873e200e1a087ed893212d427cc49909f216e23f0c0ef0c0d1f6e1a08789893212d2366c34109321b342dd84b48d9b0114021851f01d6181a2cdc5990b3616042de830d08f212d22e8c3b5076600720e4c37b0ba107060e081c88b970dd42e546439766084a2edc16d06d117660fe86450baf05b40f645d5825a05d22e6c049008e17322e9c5bd0b591746022804303f603b608e80ec8b9f16f425a45cd875610fa2e5c2ff06b5172602580a10111171e1bf82708b7f08bc14c81968b6f14242b445b584b2017401c45b3804202540ab828f0071023e1db826880cf023c01180668b5f017401b45a993460f7c4cc438d871a0c0c13745a7820e037a1b0c36101c1086e0d281cd043613622d2c0ff01bd015e048802300ad167e088839682ef0efc0bb43f387e60fdc247459d847608e42474597853609aa2c9c2dd0a3515f600f857c821b00bc08680888afb039c02a4579840602222b2c1110ac915d611482568ae71174044456f960a094a2b5c1d1091d15960d98b068ac30ec416b455f80e601c41064555812a0a4c29b455384520962258c5150961152658882b68a8b0f44129453f815a03cc2858b7f016114ee11782528a7312c428a82128a6f0b7c17c44c389c6130a033c04300cd14ce0198b1489d300ac2744531881225ba297c4c912e101ae016806a8a5b03d4498414181ea0502294c0430a510f2614989748073009401c4035804a00d201bc025006d00ee012803a878f124c1e342b789260f2202bc04300ad0966015825884bb012415b42578056095a12dc02b04b9050e015825a805300a40a140b3804e02ca05ac027016902c601380b0856b012415a40558086015202cc04300b10c3624a830c8967124425944b7892212da185c49506150f2e24983ca8787124c1e143c589260f12293c5bf0b4911262e784488a47173c2a2451f8b9e14b228dc5c717b914662e385728a2b15842af45138ac2154a288c5610a61143e2cf859c89eb167c2c944f38b3e14ba277c5b50b5d13b62da85a689d7176c2d444d38aaa15f2008c5c9002113462e485648963175c268444b8baa1342224c5cd09a1111e2e584d0888b174c26843dd8ba21342008c4eb00210dbe056802716d90db60278b2486d7138c5954369898a111a0a7c031029d05ee027817a82e7013c0b94175809e05d21b3c04f15f507be26481ee8653131c1b442d7898a112a15dc4c706d509c6263836c84df131c1b3426b806609aa136c4c5089109a6262844483db13240f640e1809a038206fc04d01bd038e02680e2837f131c1b741bd806609b20dcc03304dd065e0198268831708dc586400b801622720bcc00b113505de1de801c82c716d42a44147868e129425d414582fa2e42094c03304e1047e1ca839706060db2080c4d7043d03ee06c848301b702fc0ed40d98016226206bc12b02790356132832e816f06b4232403f805a00fa035c427007d019e29b80568017002c5b0405d8ace13ea005c00b012a025c488805d0016024c0a3405d81b6002e06c80d700ba002c05b806b098a0b5c03380d5008a131c2648911059223d40a884ef0eaa05743c4406b80d6244206cc00b00ba131c262894905d20b9449b8291127d002e06b800b170501ae48281ab01b1002e05b806b00ba035c07d81950016011447a81cf059222fc0b18101015a03e45f1400b80d603ec0ca800b016e13240d9820d041e009429340fb816e06cc035805d01b3002c264820d041e00942628905009e2ec45ac817b11ea05f40938151032e06e205bc05d125501ae06b890a80bb035c26384c500ba0b5c03482db05be0b6429188af028a01ac148892880d70b6c493405d81ae134c23980b701ae01740358533059101ae06b80d900d605145c481970a7e23c2035c045004a0bdc17a88f1127205440cb80fb173a01ac28a890081b3243c17a853f0b2e05140df88f880bb02dc06b805d023e0b2202ec0b70016131c08f805d01f212c44938b1b116d017605b80d9023e035c0228025098a249c477853f02a2065c47e81291156119403c807316a605f40bf805d1149047e17a8926816f035c2698473016e09fc06b80d5098e134c2628453023e06cc2328475084e107c21284091096213c2498aee823f035c05b82c90016131c08f83950961047e13f80d7008a009408f8b5f00d6143c2e384fb01b223bc0a8803a823f036408f819711dd047e05b8045004a131403588fd01e206b45c283dc81b3035c48640b781ae134c239811f05ee02dc25881cf16f502de17882f7023e2f14043827f04aa035c06a800b004a131c24184c50992122c06c820d041e073c1998177016e06540bc887702be1fb205bc27f01ae0114012806b0a2616dc2b5851f016e05e448f818b119905e64898317116505de12a8907120622c41168b21062e14942b88256823f035c2698473010e035c005802509920bdc08f806501f612c447b8913041a0544107817709ea241a0bbc08700f61314264817b02ee049c0be81b8823f0bdc06b8045004a036408f88f71226))) (q (q (ReplayFast.packedGroup 6 0xf125b7c5bb0b1a2b8a3c6c41d08221e325b6c4a107162bf25b5c38710e52d9e24c85ce96cb16b429383c28d37005434d4663802a198a5b0c455110d2d7e182801c96b72f0c25a4b59817625ea54dca9b0bbd248e128892296af07645aac10701c124be497816490b7082c0ec4837870a0e1c42d4345867a0d1441b4b5385fe0d52141c283052d2d461c28998969f027415c48cd919a259a598c2f1162912c625882148bb30eb422a8440801f2ea42ec800e80ff01fc00e492b92561222592c4ef0bc21372586c42b04a20ab257dc1c71629236622488d58b762eb233dc0270cf5234e19f834110a9228619f834110b117d600a85f48d0f005434341a989262282098c131035205ea468c33f06820cdc42448cb81fe0492450c44d07562282464c49907b9001604b800486670c0c19941a5834a236245fc105072d0d661b983588c0f0b6458645cd89ce1732294c44d117d12261bc86068907023429440f1808a1314263804911a60a44468804711962f1446480f111aa12242418b2487bf0f9457d436182160d821b3c1a906cd000e1ef800296570bdc0d68088964b0f7c20380ea96430bcc18f85be963f07ac111497b86920caa014c40f08a21912001c003005125e617b8111072914c625684ab03790f2625583af07f90a0e1418530852f0a0c4bc83c912f50a0e141829696370eec00e4b1589ce11ca586c22b05690db6098836c960f0ef4160826895f71214244848d02662bbe0d1814e95d70d0419e869e95b30dd417f830a958f136c57584b4957f0d8c0704ab986a20ad2557c2130ab62a6e2de8bac94972abc54d8437149502ce07e831701652a161bf82d09427127425a4a11862e054431349a396ca1362141c28304fe0a1456c499989f22eb2487c375121d0a5e14b8293052a2b1a14bcabf052e2b0a003c56d17262c5c5cb8007016525361d5844d078900564a68014929f1234242832e880b183c08e8680802b00b400a896488031014242840084f309e4543494d802a09cc4a78279050a2a1c4a68aa2929f00cc547401584e600cc0168015129e258c14a89430a8a2a524bec49909b525d6161826892e311e426f494f84fe09f4016896b04ea09fc016894f12c125be11682b4929f09cc4a648e581f223924a6c0150a8916d64a189628023004401b400f86f20e92001c00f000616d24a2c37315f9250e13f828b1509249e2538926928309fc13e897c927f0bf4185493d898e2cc249cc031005e129c0ed45018a2a1792274c3af08050016280856d04fe0012014c4e9005124de114827704ad24d6589826a926701d40398464926303e405680b2925f0c1411fc23f091d0e361bf82bd071924b604f803e8c87190c25b492b8b06156a34ac4ad091d0f0e1d583c2866702ec2568919060609bc34a83328b630de42d84923875e248a1aac373070a0d52126c24d0039061e22881f9036e061a494c4a3124f139425e492580a2013c24282d69247108c1e9491f86fe0aea48ec0d313b5226e44d83a4923711242dd84b692330d24196459b8b360e9248ac9150c5a102c31749158826106436a43dd8b9e0f72489c07b00ee014402688ff072e0aea488c3ab0789243e17f830c87c30f84247490d89c622d2485c44509da0f0a484c4ef0875241e025804f038e0642482c0d302ba276a481c393044924061c2835691ff014402688fd860609c247cc01f006e2efc29444f789ee0c3244cc89907b923de0d48131029d23d605488f30956068c0e68219017a0762479c1a311cd23c623b847d063123be22788eb88aa11242ee88da826b04d424748e9891e04d40f848e78256053a2cbc22f0b2d2396056851691c70dfc0a348e182ae28ea46fc8df07360e8450948df95720e7c50848db893e137246cc0a911af040c04448cf8152041404448cd95120a2c54f48c585ea06e2461c1a1031205ce096817291832bdc25948bb805e22ea45fc3ab056d16be2d78256917b2eac1ab48bb80660caa44fcbeb05f1226e287844a8fc3013c0d580888023004427e46db87721b66255848e838b071402d81908da701d401f46c9863e1ade17981b88d2b0bb434a467b81ea2e0405a465783fe07b2322c3a90789181e17e83370619179e26785b185fa16c22ecc50f0bc516c619b8ba9061a160c2ef4599894e10a4122c4e30979051e181832881d7010c02285990db6181c44f82450b6214440a381fb03fa19ec32284e501d604542e6c1c7044909160a384cd0b99051e0a384f30cad051e2f185990db6179c12286b709c609142cc86db028e176235bc599085a1b6a32bc89f0fc1179e2cc86db069617665d486b68b9b181c0fe85d90c8a1b642e6813b0da5176630385e7008207ec0fe81f70cf6191432b85d902da080c0f88137003a03841de82c705ad1aa60f981e48d2b08dc13542458d521a542cc86db048a0de419f889b0d92131c45b48b989c622ba45bc4e309b122d625284be848b011402482450b9622d2122c245116b0dfc36442458b1e160c19f837109ae166436d82ff0616090c12286d308520f4c24284ba91670e141b983a4916311342e648af898a1362456c45309b922ae21583d2915302ec2568332914b12b40ec48a3870e0cf41d248a1888a13bc21f45998b32227e1bc86a8913b12b405d81d88fb705b40f846cd876209a22ccc6a90682166c36686a90682) (ReplayFast.packedGroup 6 0x14402782d6823f12ac2048245023e254c368838512d1047e4af807900ee01440268409023e06fc243848d0806308c317820c823f131c03d807700a2013408f495380f601dc1ca411f86fe047a317c90701ad05e631781790812128c122462f8c5e1b5436b840f0c6905e60bc807b00ee0144026895312db047c1bf839492a701344a9805112e625b41c386d10d860c0c0df46d588121ae625382448c5f01ec03b84090dba18bc26084a5072e1ae41c389728c5f18bc36a841b069a1a5a5e6c3070b8e319c13743c3979a0f0a63fc3790e651cb61bd83790e592f461bd8bd0963f2c7c0c84c7d8992131c3fc4c7b809e01442b04c07980e2b721efc8f707be0da263cc1fd06f6112202ec05d18a5158e2b3856292170ea4485452d812e14b2588c44d162131de57586be91a7234c41d4c75876e0da2639c16d02e204f21afc23d06be0592614c1f5185105a60b481f0834f0bdc0d34c1f8216307a59dc4ad16752ca61c2897c8637128418d84de927f24fc17e8b28984f0edc61344db88b6023a001c2e9000500e6046803888f30e14574858b08f2136a638c49506fa1122637c157007525b64b9835312d931b61a880e098d708b4170825898d3007c01b4c678216037a632c8690682224a176c2ed046e04a2631c2c30b8d318605d80c898bf0b6417c4bf5894a2fd25b3c33d16cd13de17e833909ed30b661688a498bb07ec1094c5b96fa11741344c5988a62bea62bc1f7089131561d584ed0789088e0e384e7044524262498908988b0ce46228788926f0b9c49b4c5385c208b412b4c5187620da22edc3b70bb5313e2808adc989b0acc134468b802a1a2a625c031005e07522e0c0d30b810c6617e8318979f0de41a08bce989300c4017848503b5311e18b8000961b00cc0168b0c988b16ec2c0893e9887114c2904c4189562d8a61fc30f15d60cdc3564c0b87f22b1a002c2db00092fce2268c0a977b11345f945af86f22ef21e1c44d078513c601384f0800f009c003452d8516008401b4001800a09fc58b852d001a00042d748e5808a239261ec493089130ee1dc8196834f069c4674c39823a0dec1d24b9f973e11ba169c04b00a20b4a61bc04d00a209c2407c80d08aa203a03fc07900fd30d6256832e986712140ec4c3182220832617c4ab080530461c28c1097d312b45f44c2d82562a6a615c3410d0d30a60ae8182984f116c1b44c2588f6137a611c04d009e07c2610c93308e130560288c14983f04440f74695898e1a520a3c381028d307603680790399306e1d9824f07a51a5618186949833021c03a81cc982f04240724c15846200720d5c1ab02f52fae5f5869491a307e44684a5d92ce29740a88a3697c301c45f048a581762a6c4528c13835e053a576c1b308c90cae19a832b0675246e248891a95bb07cc1094acb857e0b324b1c5b10ecd2506565894115b909f613e829512c5232624888c8821f043c064461f802a187a563c1b1029d282624c8aec939312645634141947225a452f89c902822822608c38710f129864b58a6102a228ea5a1c3810af12a6e2568b4292bb040c106415382a628ac0aa895c82a7054c0ab89568af32a6c4be4201840215e25f2c2ff06ea2f92607c5d503d9303611781bc98170eac21c4c0989560ffa5f2cbe5088d301e28084dc980b0bfc1808862977f07e45df4c038682217619e885c9803139c593822497ff12a42478b1b87722c6a5ebcbd7003913e61c584f88b13006c09e431b8b120c6a1abc48106ad2ff61d5844d17f92d9e5d48b670bbd1ede19e83410f6d2446226891097fb106457c4bfb860a1b6a5fcc451089a1f4a27bc4f7096d2d965b28bf297ab11343e54af788a211343de491195c22bdc4884b5d97aa075a45ec4a106020e2c45e84de884b2fcc5ae84e086d7138c2538424868f12941a3836a88f311e45784bf784860b4a5fac34709812c965928bf3875610ea474c4c911d22f4a5cec4a117392c4658883c2921311141d5890897e30bbc1c84bef80360c225bbc49316ed2fb603a839695db2bb425a4beb860a2bfa12fc30504be09025f4c305091d2f9e27c84b690070e144014be58b160d5a5f1c49f1089229e22488a6834304b40d04b7b84ca2dea480c2ff120123460db8210868b0af4166433b91a20d14431833b107d0f7624883dc97c301d41c841a1834205d25c3c027170d2f7e22a88da97bb100c1ff8bdb85ea065a10bc559042d003e19b800e97b31d1c228870082b306dc0ac4b6b870a2daa1d6c3ad11252f5e25583bb091d0dce1b9837b0e852f561b681ec97a707c40f781ab02e92f461b98714979f285c25a4bcd95ee2b825e5c37b0e392f261d7841f07a52f1e226844f0df92ec62268bb0967b13cc59e4209841207b25e1c3850bbe2d025dfc1b716012ef61b9837b0e55230622688c107852dbe5b78ae09763113c3d44bab85e211ba5d3c38709b52e961d48ba189362e925cfcbc708e92e761c38afc973712ac0ed4b99814611c2212c42509792e362568919817624625c5c42708e92e26213846e847f08f411f4b8589c610a4237442d897a1094216885095eb07fc0f7453995ea061210ac11d0a7103b62888515023a07ec0f880cb01da085402981b503212e06213840096fb0bc4239400f870e003a5bdc4a907f9226e1c3889a96f307b408480e096ef0eac2268b759622)) (q (ReplayFast.packedGroup 6 0x6be45e81af16d1145e1728516988f16044874c2586f608525dbcc25176d30a608e8c5c980f047456e48db95d2236a5fac11d180d293e52787888fdb0e043f640d58952035230ec2e70c39154e04d855297e303d405a4ba789422e9a5e6c2bf179923862278c28812b0254637415182a223824b7c2e112dd18be16d862e924f12a44934be5831a2cda49bc08d18d100e600f803886230c4449b4be3898a31f2083c10701c92f5e0168b38964b11345924425889a1092216c4e308592ede0f981e295970dfc5654b65889a2d921a2c37f068924061ba89008f1b105c3c64841870e210246bc36311ad0d76085835c96170d8c5854bb3835a110c2ea4b69890e076a2dac5b5151d1dee3bd841910d5285e50b8a1296c312741a08379096a2c662dd85810875226624a889894c712845dc850109bd236624888d8949f2ecc56e48b989ce22e24cbca4f132e05fc5314035811a007c01a84fb16e203f418b80b49613113422887ac9603124c24a883a94c30edc1dd817a947f09444554a2983b2076c0d7813285f30b6c17c48ad874e11dc4568368916b0d2c45a4a27867a284a4fbc17705ad22be27388ae80030b6c0004357968217742a8858d06ae078a382c7050de607cc378470583f207d438249ef8b3a065a4c5c2d506fe05941674973816e2bb40f6496d8db62f5a07fc0ff01c1256e1838afe81ab0d2406a4959877e1b4a484c44d1211254e5b0888890b702e442d45db88b6176a2b9c4e7038e11d222fc45f0ae524d626b82d4924f0ee413383fc89d309942744919875e2faa48ac21f044223d40eb490583f607cc384472186fa1c8247cc4ab03b1235e0858bf0917b121c0ec48b9838e087a373c16d05ad1b561df81710da70b0c16b46c786f631fa34bc4d7059906ce0d988d68c63026431845938136164a342c2cf05220dfc16a46798126311a330c33d0682204a32cc22f032d0d761ae80e08cab23cc31ac41f01ad04ce099814e8c6306645cb455385b603d413d83150aa60024235455384f603d418a800684af0b6c13a8552800f001c12b462f84ea15d209ac13502f518b61f8814e8c5714942b881428c432c6405a461d862e050a30cc2d90456097212cc22d04b102ae01e80aa87cf0a841f886d304d5029e01680a701110d7e582801c833f0bbc1af4003813a067c0a8827f00050f861f383e08c2b0c8c18e848e8c131e8c1a087ae8bd703d418a80b489b30d043b344bb910610643c044b1976e0be2235c517000e00360068256821307c408481ec82a7054c530443586f20dec3734411872a244c04441e189c6131426c81e109760dfc58440e981d2061a1ecc4a117c5091625384bc841b07e40fd86f483c307341bf88b8839b0d2c1c740cd841a073421a80cd083a07840e68245027612c2122c1290d2d08360e68c2307820914027804d041a0f642f589050c3108360e68c2303c2033420e8411041a1852208c1cd18f604a434c420d819a10740ae81cd048a013c02689db01a6182423541e1819a104c0e68411025218820e6c1cd002e04f20e6c1cd0096013c0c881b5080608340668419009e07846138631089a308c30c81f309222c02106c2450c3a308c32a86050806034c106461d802e249a106c07900ee083444e88bd0d65185632589230cb1182649185f68963248c31e4245819a091425845fb86820cf435044b189621b1c094868f083a18aa258c0cd083218aa235c0cd0bd6104c304443b85fa0ce41864435827618520e6c0cd120e0732201c37b06f217ea1ecc63118f618b20f0c9150199073633c84190c3904a6028804b04a20b3a066c0cd00f601dc028804d039a13144b6807b0032005c0f081bf090a0edc49a891902510786028804f091a0b5a0e6c1cd03c209161bf891283c31b7c03d80770da20e543588385092a0144026861303c2308c33080d303ee27bc21a8be483c3184c027804d13ba034c4a941cd819a01ec00c80170812073449a8bf502510736066807b0032102425181cd032e0d2c26041cd869a128c20484c082bf012c0278190819b1b54066415780f2047e03b8244819b254c309863502be1b7c08f815702aa01e400b840903ee03340a783d90792114c0e689070c8e113c0ae8c290a86153c275843b08fe07820e6c13b00f201b402781cd0c8e057451f43d98c6a057c36f811f02ae1b5c249844d02f218bc342417986f607dc0b0c11d0961057e0278c7b0dae103c61386dc819b184c066811e819f023447c40cd804a01440258041009e0134519898513b228c4512808d003e033406782e1045a057c0b08b68823f01ec03c804f002e047c63d8179029e308c36a86df0dba198409d864702ba119420183d907ae289a201ca5107b628a20bcc11f08120f241d78c2f02f204ec63d804f0b32308c36f86610c8e05744ad4179881211ac4ac84ab08ea139c342840302f111ae63d840912b21b7c025804f009a11ac4b984030d0a2bd448382190cc2191c0ae861313b6262c07389f692e701e4036813b039a23d411049539846198208fc11f0812254c4acc4a700da00fc1a684c092a7047c36b80170c6a103c36e84ab02f2100c3428927920e04f2201c07900ee083c122cc23041905e605f81d8823f047c0bc86d50db905e6611811f02f210241ed8245081e1ae431a424580f201dc00b86d7124e08340a78958837f) (ReplayFast.packedGroup 6 0x1b401e8335017e0cbc03a807118fe018450a839d072e2b02030c061017e2712030c03d000e24b40958393007e01cc47384ab005a01b429f83e500b2009c63f80611432237450682870916275429e848e80c30e8401ec03d018e2a4201ec007007e01cc473802d00da14fc49683930956016401e80c7153d01661e880d7032215ba01ec007125a00f40638990807b001c01f807311ce0f5401180c71511008e12b80230ad20f0428480d702fa015a011c02304ea08a412b85630491009e003839300b2009c01e8199018e2b2201ec0c714d5009e003839300b200f401f807311ce00b4036853f07ca018403a807118fe24b403b812b066a02bc197803d02fa2f1403480650a7e0f9425583d5191626dc4cf80e10732019c5628ab5050e009a033c19900ce27845338a6514da0a1c1a9884080ef01640038393017e273c0cc89be80c300b40958007007e01cc47384ab00da267c038836700c201ae07081ee80c3001c01f812b1696035c03988e709560db403b86cc80b300b4003803f00e6239c036812b0a7e01645e283e500bf12ac496848f191e01dc11982ce80b3001c01f807311ce0e4c63a805900be06740cc80c71489017e02f8195018e295a02fc0c714ed0166003803f00e6239c1f2812b09560f5403a806d072600b402c805f017e26f40ca89c080bf001c1c9819d033226ec0e78a4080b301a40328315016a14942b8825b0286089c116827b133e0594568819d14a5001e03580070326109c473403d807a29bc0ce8a42807b06540cc8a50804f009c056836f00c2147455a89a10a12015a013c9ed13d2068c4c0400780d604ac00384271825002607e83170c421872003c03d015e001c47c88f6800f01ac213806b054200f401380fd018e030c02c827302562bbc0a78ac7010606bc00482dd00be0c5c00380b5013a026c29289fd062227e202fc05f013a0aa202fc2dd01fa03441cf89d480132a9452d8a8f05d603f418b8007016a017c04c852516fe28742b8815e800f11ac0048006835f07b406f40d1808a2e1a03bc051091e08f4647402780d60a8406380c3007a0164095802d00ee15d401380d1158e2a92068c27302560fac4a48adb158a28845398ab7136e0c5407a809904522b441708006804f01dc2ba806b0542031c061803d015e0164095802d01a223dc0a78c13158e01e404181af04b22aac1208027054a0d8c511855315990a960f680e4804f027405789ab054a009c16d8a96804f009c2788b97015a2dfc4f685eb13ad0a96023804513bd09060578c33005a090400e40d1815e09cc09583d507de0f941f58b83091e26dc29e82a5135a096404e80d115aa2af42a98a1a84b3096453b40d18092009c06884f10ae202b463589ec8aeb01ac21388f280ef01ac21380768a7b0134579899f01c1122e16f8027008a03e40568b4f09e20aa604d89fa80cf019c559407780d60a8406380c3007a02bc139812b15de23dc0a78c130106021c45e81ed01be26ac1cb82a900ee2b045388ad7143e27c417483150132239203bc027169e01da154c047008a27720afc02705d20c542ba8631141d01de5368a750aa627fa035c06b018e0164095802d02be01dc154415f82560164063802d02be0aa600e82610551057e061892301ae1734611815f0a7a26c2188c57106210b9643f85b110d9019e0138a6913362aec50a819905ca03d4033432f895a0cbc4a7848b07f516de249849510d9047e114811e87f72fa400e425984b228020d1c3150b6d00f605f803c823f00ac1748b948163012c02882ce807b031c01e406b825602c201ec03d00b204ac01682a9181611c447981a317920fec13080d703b2007457d811e807b04ac01e8c13017e270a01ec03d00d5274e0fd8b76936f0144315801c933f131c49d848e928f2d7c06a493b860e0072315c23d0db506465e2819081632bbc563847080c30184058453f895604ac1fe83b90039016609582a700b203340168bae854b0b6c16f82d9157909662a98a6e80c30c54315405993a626dc152829d04e604ac0168c1500b2132426389471276245c60b82db18260f540304059805a04ac60a89d3136e0a9414e827319260d7c026807911ce0f5402c8ac3159e0b84030405980b2010402689d3136e0a9414e809b192a2a5202cc07911ce0f54025804d13a626dc152829d04e601a4030805902fa325a030c0610ada2c5c2f5836f13e501860a18259062a2b4a02cc061133e27ac073853f00b1325e03c88e71246035a64ac0f505b6154c27880ad13e5324e016812b0956053c03c8baf849600724e9c0bf139526de0618a0a936323cc05f88f8935726ac07c80f513a526ae4d580f3136126b65d789b701e626b25d7c0f901ea275a1f3c491175d0a8615083e707e2006c01f8073029d16de31785b700ad2cae0278b2a8203040411281230365324664886ef08161bb2648c40f08321d2a647c02d00390cb6181832c969f0b7c5a74c8d84962b2a645c12b0062013c1af4c89808e06545cb454192de15046294c8796e60b425fccbf90f9e113c44a4c8593de101a641c49f070a137a588c4931621311e62385ba99030d044874c7f814a00fa63ec49b082612ca1abc38506ad178e2ca84f50a26178c5db4c6f8a022d020b3c16704d931a622688d8917b12b445e4c6780660ac4331435781a60ddc1ab48bd865e)))) (q (q (q (ReplayFast.packedGroup 6 0x14f4209882d0e8a14cc3fe453d8eae1bac3b0853398de301a26cc12502ca14d451385c50a2a1364209882d0e8a301c3fe44d98eae298c3b041258816106409287590ec612ec527432d87020e1419687850826221a0b2c165070e14d20b2c38702c912ee205841906821de2235c82d08261d821fec70509b207dc0fe8796824b12bc2058419192204743b1405980b207fc25d405988d6098461684bb040a081c02c845d081215cc24c845309ce0ff426e85dd0bbe148c29a840908ea06d409285328a6b1dfc209887a8a671dec3f388e10f7512ee27388b9077112d6205841908a21d42235c40909ce11ba1fec40b083205942d887788773088406b8353817a07520b2c4af081612ea019c78d00661e341a9876c80b3139c066816500b2022219cc07117d9098619c83b9096a098419c83b9096a11ac25580cd081209dc1ff426184c211ac0a584ab081214cc1fe42618296098429e44b58682126c20c885c89370cf43ba4417906e25f21dcc4ab0812099405d849a8417037410581ee867312d41dc8453067228221dcc4b50772131c1c78416877312ac2048535029614f41dc859d07f914f6066801c8a6b12ac066840908020ffc2ce83bb0039105e257834f0672131c20b894a8a670334292c3b9003909c61cb810b04e1105e011841716d514761bf850985d609ba278c40107fe0bcc61d43438ade0b3219cc34309e210644218339107513c63b483390ecd13660fd8704896b12d42358409124e033454d814b003912d6257834311a6106426c4343883a105c1a1877682230444044449b869203545ac894f06060ff44bc889c863707fc5ab8af4860306dc5dc40af87160c040ed80af0635122e0a58c2e88d7114c504445f85d6096220dc207011110461c3833d139110360fd8c70860b0c1412d4405858e1b9a1fdc20103d90fd6273893c86af07dc1ab43ef889a31521ccc38512890e4e229837787020192030c0610e3e0df41bb883886db16742994367839611ca1afc37b07cd0d4e2098850868f05745de4331891a3212009c01316550cbe009832e8623004c4cf42eb802624ea174c01307f50b2600989468203004c08042ad80262ce2154c01313ed0a9600989188543004c4ad428780262d7a13bc0131635096e0098bfe84b3004c4b642578026117a126c01306bd06ce00981b28493004c2e84241802610420d3c013034d08ce0098c14844f004c5f5420180260802106c013180107ae009824c8383004c29a41af8026233a0d2c0130fc1068e00981a4832b004c0e04191802617220bbc0130ac905960098b2682bf004c198414380262bfa044c01301110076009801c824b127419c85ce81fb083438781fd0f41026606f82ba80c30dd439040338832102c3b7403180260b0c1d882d702e22c8c127801c805f004c63182c303d627da016c01302ed00460108093002100560a58c08802724e40188b0d002a00b400981c7027900b60168033006204941588099005e188c1a0806101f904960188125054602d400a4125866a02640188033005a0ab41a480fd881200bc3118627093a2b842dd80d18b02122205ac4e708e9026601786328063187c017c0990d3602640178c3f144e1a1c2dd837905fa1604186402f81321a2c04c8033006200bc6158b690fda22a204cc0b509ae005404c83350692312c6248c41018a07fc11280fd118603441c385b117ce104c35340d18d6a104c5a4845308aa0da435d409981a2018404c40fd8d5a16c435f40d1805a00bc0648015006200b452e821914fd02d64d184e7002902764aa8969073e259204ccc3f18ed0186018802f16d20182040c1f718e101f626b847280ef0cf450b406f8b8a14546144061806600bc1a48c34802b01dc0308099002a1a7c575849d144e170c28785f9023a027461c4015802a01f403781250101026603b89390d5901de49c806100ee00543078b03080a07ec040821312561afa03bc061002a0de41a08099022a047404080770bf902661a0801501322d8c24b8bcf013b00cc5818a05005e26bc18b8061006600c4017802d160617f44d78a0513ea25540fd8a1116b502661a08379006600bc4bd83810b350206017802d0692032200ac93900c21a6c61585f5023a005203bcb191425005600a8c4900ee13340fc863b188204ec3498ba50d2101de00a80330062084c321855b081216f461784b509361a4a033c37d188901964ba848d10ed018633189390d022d9c33583490cc60d1c3408499010201f4019802f005a319c15588bb129e1024215824307020e5433a85791182114c4ba867c80bf05c40f840598246089201ec03d00b2224c20d885680b310542078854807b1dcc3c7840d0f25009e5568a9505ce2a545058aa3139619e44b5400986762aa2003c12b000e00fc03988e7001212ac036802d017e23e400e8b4b0b39008e1c288408013001c01f812b072601d400482c900da01cc47383f500bd00260958007007e01cc47384ab07aa01d4038806d072631fc496802d0a7e0f940138059007a0cd405f832f00c20194004802313660e7c4e6899f0731008e01183a112fd002613d855300120cd41cb89830046237a032c06d066a0cbc1ea807500e201944da8a0f04ee00241cb8a1e80cb01b419a832f011601d4038839d072e274456f89a7062a0ba4021867a80c300b40958007007e) (ReplayFast.packedGroup 6 0xcdc3be41eb849207aa2a4c733066e1cea29ac897081e1e52211c4230e3a07dc3ec44e582da174225cc87106fa1d3225ac37b0e9111be5c7894c88bb124c2a4443991060cdc43744378fa62c443e7442383f607cc38640039352263c4a889a5133a000c4c4440184ae0da21fbc3f7037d0b1e00e82c705510fe623b82d687ef123461b43e3868212d21a9c45b076e2dea0bac35302ea1eba1d6cbd30106038203ec07d059905d61a983ac8107020c0ba8108875b07ec38143578b9215e21a9c1fd03f21c72182c38711050b5e2498b74858b0e1c44242ad8b6e0dfc489801c850717ec35883370d8509fe5f983ad087108761a9821c843f0b0416b409d800e2a6a005c09d01b2002c597800b043e04dc09d89070ae6070c217421f801630b400584ad09ce245449e81ff040e0934152841f00f6033410f846f072a2a6c05d845307f20cac4a0827f070a1b4213fc0cd1691093606b8a9a84430f44217421f8d3a192c2fb83570d1d0866611815e84030f8c30a41cb898a070e182801c82ab05544ab41c1969a23cc10f41a5976a2e8a086c38f0219048e54f8a9104ea2a22064cc2718a210ba005c0c90016070409181210ae6069412b801718f604f20e0c0c909ce002c2e682250442072c0d2845d03860704028820704ad070e02782011185070616b8561077e04f20d2c0fb009e173c59b40c9801603242738219024604840e0821f038610bc63d83cf04ae0da462d81a48387116c58a41c1838e11a407d804f025a2cdc0e081c30039086627385cd044a088423480fb009e04b44618b37003a08040e1c2c50d99032621484e70192048c09080c5097e1214492825706d231cc4618b14819310a406485cd08d206ce59b80fa82ab28c413f8a34821b008c55340fb86d209b4028802c81931394112400b80160276273861e801706cc273800b017a15cc04e821f11ea075204ec1b3013a002a05ac0cd0b9e00ca04ec2190169002e0d984e7044a088404e84c3019203ec19d81d10986002c55480330272093207dc1c3039607440e7833b0016055423080fb021a0a0c30e41558802005431140fb97b60fdc07d859c813b03042738221044a072c0d9834f125223cc15685b50c3a11bc4628177004e02740aa8a3113ea26e451c8a35062e0002156c4e7036624a413e88c508dd06ce273861f09720ab41a7833b09ce087c2118a5d0366189c46685b48367139c1128123043e04ec0d9842f08c22bea211c12b1826107c1f58afb02790ab629a81c70386175421184690972139c31980c1017a08840e882ad031603ec4f782f3067617f45538437073e281a156c633018202f4273822103a214d425c81c70c4e108c5da84690676187400582ad091a101c217860f02850ab6587848f055a0ecc09e4633897218cc10c80c5067629fa319c4b9069e032229ac1c70c4e18cc0c585348cab0cec4664633838e09e4313c3d10c6512e627384b9167d00d601a8aa68367241c0d98afa897310a425c8627018a173231dc83d09ee2162319c58904a5189e06b81a18182076a0c4c1890341188e2ce8b1313dd188611982310272094a30fcc7f1205187634485b10d19183e11e82ce8b6b258c3b4428f851e16d414a828912c116d64b5828b151909f613e861c84f316d4307827912c910de5528a99086e292230ec96b154609fc54a460f928609d44b045fd908e16c441e45e785fa179c44c428f954625941478a868bf3291c53e8a81086e0fac54145f580b231a22b8c3790ae117ae02c88d880df01bc25945df831a0b3a2e8cb7903e1173e60d8142849f093c56545c983f607e437b403d889e31e2019c0330079108e0e386548003024c000428588460a1200ac3bb002916de1bf8bcc8b2712442db40ed86f603b20ccc199169d03de07b85928b370d0419e87288af31e8c0fe8710890f121c3d681fd0e35121e0fc81fb0e010cc624383308aeb131c47f830304b515c61bd87308ad315a438581fd0f3915a60fa81f70df915962b2870b03f61f5a2b2c1f303ee1c5a2b1c3810249154e08e82128a7f0de41bd872e841b0d0419e886081bb037460f82ba8157048c0e580aa83d707ac455416582ca083438b420384061b8c0fc86e08a7b14f437f81f90e3114f60fd81fd0f5514d65da82ce8a672d8438944e996122ec441744dd978e2f6226ccaf70f76113c4354285895213a213ec27d12ca0a14547420d83fa1ea2101c1fd03f61d3a100c2030402048c10644bb8296075a24dc341093502e610380b903a912d619e87e488c712ac231814d07fd11ae5b983d3976a3082126c0cd0812092412683d2865b262c5d582ce80b30164196824f019a050a209c1db169a0762196c05908120f4c066824884c30e1c61c416583f207ec37e41258196238a03bcc070e7101661308059024a11ac0b28413093200cc3a2837b023a01dc25680bb06920cb45e7886882cb0984092805908d6126401986eb06f6047403b84ad01760d241968bcf0eed01de0b280770a6904961308059081610643b18125095e324420c840b06f607ec25d84b5089a1e440b680ed0b8a136225dc4bb11910496092845304c212bc26e853308263194504453389ba126402c812508a61d5c3b08bf50dd5137624c812508a6098426e85df0b7a136625d8788824b102423881b504c200cc02c812509b212b405d8349065a)) (q (ReplayFast.packedGroup 6 0x13fc2698a350ace18bc18780a113ea028c51582db0056080404588ed18be28cc46b89d9008a03cc3188c89147a067c512422d813e255c51880a3145628d40458a3b0b661a44282419181520c7c19c80a9946a01d4038807311da28e416e839f073627d451b80a5032202a44ab8985145608b45188039053e097413a81b906620fb212ec29f06460c741b64039840228d4045889f007108b651c822d146601c40398075146a0e7c4fa8191130a010c0528957004a02a4515820104ba05f40bf8a25176628f41c4819884bb01c40398075146a0e7c4fa8191130a02944ab82dd0402022c2588482845b28d41cf89f5015228ac038807300ea06444c280a512ae0b74100822d04ba120c28585071726146462983830569097651a8201011601cc0be817f144a1754218825d02271464089415184021a6a01cc1510071080651a8201146e0a4c4ab821d814a085e1d089f481cf039c5194201946a085c1008a3b052a0a244ab8a2f014a2c844fa839f1471080610b807511da08745178597040216fa10ec21d147228d41458957014a0e7c4fa421d946a085c5908a2f04370a2c0638956842f031c0aa419f8886067c1f0893281cf039c55f89d8840f033c0be817f176628920e0c0c11371045602c899881db16bc2638371116e1b1c02c8bad093216e457480ed0b5e131c1b888b70d8e126408a85710382115429f85af098e0dc445b86c7080610d45fe872d083e173a0e0c5af098e0dc445b86050d8d04562d784c706e222dc363852100c903b61c084de81bf16dc0af403181be04ec01840df9126037c419874b10de12540fd80ed112e113461240ed806221bc3a581c1100a037c41986dd02da00bc44780ed0fb6165408a40318fa2081c44980df0f261d2c0e0880510660fac44b83b10062047451f888f1776215c1c2855d0a1e30e419f886e840f037c419874b0926114410b41c18e96037c419811d02b230b444141b3870a2d4c30f88a6822b032c48040df8d3a20143a581f701be0704449849306f604543e88b37027a06cc228895908a6111c44780d308f1045636e886f07ea183c2e6888f0872045434641c181be03961d88a3f0015037e06f84e70382161206fc207043a225c3a5869d100a037c3e8815d05e20d9c58a88fb04360dfc44780e512390bc640288970fa205743a586dd12662bb40bb82f1190e1a7c1bf888f01ca0e144ee40df840e1b74102874b0d3a20140e28afb011205dc178869f01be279430783048d3f032c069891f111d087634e8131826204b40c481ab04391a7634981ff0cae23dc0c4821c842f1e4c0db81f9023a085a1f5c7d11066113c3a583eb0ab2103443743eb8f261f44468883283630fac0d888e68d3713fc49b46938cae308c6398561001516865428b1c85cf0d2c173452188a61812251c60508a62c1c0af438b871604fa210c4a3084105666278ba8827f04fc42281590a42114c20984550d26211a290c769027e21140ac8843081e148420988488ab7115422685a082b304ec3d8800b10121da409f884511a2156c2cc85bd18fa212209fc13f08a60dac3028848827f05641b588490d26016420f813e82b3211c0ac836b0ed2212424c8bfd083e210a0acc84706d6212402c8bad0b76168c09f894d108504fe255800b10121da41d7813b07fe1ec409f81588d271da4424884308322eb42dc8ae916820e0403280228a930e1c531419d8b36152208fc047033a047a170c02b00920b845cb450d8a1a1a4626980b2898304743d444a58992308c12c43e9867a2dba10bcc79042d0d561d88a3e81a32e9c06885dc85f316ec2dc858d15d20d52173c4a5098109d61f488c4816709d417c400d96e2159c18b82e7001a02ca302c0590a4112f606686b30d4a1b5c27b860506fa1a92133c60f113a2a6c0a6814b1862007413388a8876704e41d982268843108425e468f86fa24fa2fec1b9118a17f21d9c3b300391a364598b33121d1a2e22a844f114d1a261d889748d0f0e144254405877a101427245858b0a0752307c00b01aa30b22f1c3850726034c2f1431b83fe183c255831a8827129c271836b097e0d36060841285932cb41a6800a81330dfc04c401390ee25d43698c630672042c00940d581760354164814b16d11a0612585df843e0b042ef445f898e117a154c18d0551023e262862b011d19f6262862b09b519ee27b86bc8cf3095c57d46758582007212fc2c104960ef412f42d788a20b5a1c9c0d3120109065a4839317cd059e161837f12260c0c1c688fd10ee042c168805b0482095c0b345d7876e175c2db86d302d600722ebc37f122600ba246c45317110d56594861f06a900be16186e70bae1234017466b92ea21dc2298b428cc705b4456426388c2098c5c0464598e617422d0c64511b616822b9c4270ae5192e08e8aae8c67311c25b403198f600c21a9c42706a50d9e2738366843f0ef410f4011804a004228ec06d0a390fe60ff88b887cf0fe41f342bb809a014415d45098466142230fc453189918760438b448c1f195c57a88f70c1d185626b826e8c1f2d540ea43fb82de0fea2fecc1908e5052654d889d18c205244ae45f78f6e29720a4c07902920072158c0c3056117260fd8c24866f1fac19b87f28a6b14d444a45b58f7e0cdc3e24579910a0cdc4384561827207aa24dc749023a20c2124c49b0f06) (ReplayFast.packedGroup 6 0xdc02582490406246a026c7b7096e16ec2d1804d02ca1bf43d484c10c8501364a683c70e021f0c3de8477070e1a3a025c03701da2efc46c86610932121c1e18164806f137426c844f08a2019c43e401182ea2fe421b8037177e004201dc37f1226173a01cc37f07ee25641634037906a20c45e58b10805700ec01b837f12262a1402d80dd0056012c01c8361000a065426388b702be04ec0f6857502ee11c4646842e809700dc542818f00560bdc01b837f068a244c01c8361098e22dc23883d1098e057c64686db085d00ee01b818d150900e62e3816905d500de15f802b06c601444bb801c80570dfc15d802b06fe09bc18382bb02bd00ae15f815e804b12841c3849515f9008e17f82f880430bac335401f841a15e2008cc250ddd003604e80d907660034000809d061e0134027804100960144066899512d6293454e89e7011a066c05d801113962ac407c80ad0a2d004663d807b00f200341428464801b0c3c139800d07aa0994008804d00a2033454e8a9513ce31ac2b68b171262272c0e78a80802300341d7809d01b2089a006c09d11ce01e406c83b2800b09c41c74001946a000451b83a113ea02f40088a2f000228dc0068273137200140258051019a26145198a3b054e0a6c4ab805d146100164dc8a35000228dc0108a39002228bc0068273003e28c418a8025054e255c02a800506a22c5c49889d906c6008a012c9b9000228dc00f800d146a0e8415889f4803f003451a8011145e000451b83a113ea00940108a3905e6007c18788be804b09cc034806305be0b6c16c8071147a28c45198a2b05360a7451d815312ae0254281854d040e06ec0a2898480471504519401f804228e40828011145e28d4006801f045e0a6c14e82f31476255c06680970112064c47289d90b4a232c1fd801c8043000451b839b146900460008a37146a00441cd8a38802300444fa80c3000200444fa80bd137228d44ab852d09f62dc428c803913b224c418780a8802328d40158001946a00341a480c5018e03044fa8957137200045188299053e28bc51d852d09f614641cf8a39004200444ec402185e6235c0858a3300da0e42008c52d09f6033451880f5004a026c00f8045002203dc28d8a3905be00da008c01f032628b41cf8a3905e60442000c0c513ea03044dc80f5018e255c0128a35013600341a4827305b6000418b8a3900220a8c51d80cd0042276402280230a1600ec5158bb50afa261201dc01f0c6200de51e81771459008e0118956804328ec4ab800d04e6235c0858a330042008e27f8937007626145da81528043033400f857b05c2064c04482f70a6e28f2008c0c1137203144fa8a35018e255c0008317147200341a48a2f0a5a13ec5b8836f13b20d7446b82cc801b028405180a1013e28bc05980a1018226e4067834b027e027c517830f001a08a4045400d81420c3c0638957013e28bc0108093006e13f426884fb0a320cd4076824705fa0c342bf8587001a28c40c58a3300222764073802305c62ae2073ca31061e0cd44768a3906321b241b0849707e60fb4278401196e20dba006c0a1018e255c04f8a2f0042024c01b84fb0a32033c0068a39039a0d441bf896f122628cc46b82bf13b2007402280ad024e0042067c0a1013e28bc1a780c5061e031c06089f512ae26e40498021019e00dc27d8b7117e1033e050809f145e02ce10d8a348143028451b8a9b0675028604f8a2f003e02844868a35007e02a61c7835112ae14b427d85190c0e28cc17788bf021e0e5a050ca39121a28dc04f8a2f01420e744fa40a1818602f44ab89b9051a0c4c09f409f8142027c51b80a9146228d413d813f062a26e405e82168143027c06289f5018226e4063895701260d3c0548a31146a055416d8001062e28e40508253046207345198351022625ba050c34f08522e140f084e305ee10845cf409f813e031c4ab80a11469028e06289f48143027c18780a9146202844fa800103810286062809f861e02a45188a370142255c0598b17146a0e844fa801f0146027a059c005146902a605980a90a7502ce117807b1536065a054c22f0285028e00588ca8143007c01f4055800a015458b89f5126203fc4ec409f93b202f449889b8811728c4115818b1465017618a805d126d01c616f82dd147a069c51c406d86a2181a02ac315000100e607f835106c6181c519402b874228da00fc01f146e00ac4c280a100aa27d2015c039145e01b403a80a900e601c44fa81af145600ac4ab801f146e080451a8937019e13ec282817d02fe14642698a250aaa175451e843108861864519403980da01d4054807300e227d40d78a2b0056255c00f8a37040228d449b80cf0a0a05f40bf84d3144a155459b85d5147a0f44221803905b228ca038c01f146e01561d08a348057007c51b821d1469007e063802b130a28d40c88a3105b602a4100807500e201cc0368957003e27d40d78a2b0072022c5178055146622fc1ca830f06a21502045c9f500ea28d404580b30af62e4c45f830f0c5d015611882a30a89007e4c28957003e28d40a8819f0a1615dc5f08351011601c402a896f01cd00ae0c880a90402027c0518957145600ac517822d012a28ec151805b0c4d08b651a819114620b6c100808b113d067e1878321000226e2015c09f12ae28c4100808b004208b401b84fb0a0a))) (q (q (ReplayFast.packedGroup 6 0x2b41bd861b06d61664075806d0ced0346067811d019e0724279855d18ba033e05185f3019217bc2f481b703f2010c02388d10ab2148c0c040c9819e011402480c90bfe0d642c8859509de144c06880cf0276180c32288b10c15032606780a3008a012406481f703f6192433783590b2213bc06e84e50cfd037605188b1027619da064c37b019e028c02280490086032433783590b2a144407740d18146011402385f10d5217ca067c0ad01520dfc45b40c9823a2cf40e440ad81461a0c30881c90a56162c06480ad0d9d032630880a30d060724295854f0192000c32f40c981461a0c059c045008e1aa2057c0430092011c4c6808705ee0bcc53080eb0b52053c4c340ad808a01241ac40a9968e03c2053c043008e07f40c240a3809201141fa82c90d9e1abc2e5858f0b06010430784890d81016e02d80a1882600c202dc03b0146016c09c88a50146171428a80a1014e1bfc46886ec814f028c2e1850f0142029c05681b701521f02056c78101530cf413040a78b8a145434e80a30a7a084405040a38276016401d80a30b76168c611815f080a30b443d894d1101016e01d80a70b8a14542dd80a1185a1f043c0873900b621ea053c0a30076028427c80030b8a14543e488d10f0d028e01d8003014613e444340a3800600ec050805909ca028c22680a709f21cfa053c49903f60d7a051c4f91119028634e8c2d104216c440c409f966e195a03bc5c50a2a16e45748ba900ed026e05180a10136027c0fc85330e21028e0be83c1166e195c02c80a101da026c22884990076236457c85bb03ea11f42c083e3061a1c1a050c17d0782093204fc05901da114446c409b83fa114402c837b07cd016e02d8bba812f081420d409587b62a42046c0d9169600fa045c0510ce902263b2811d0ddd01c63b285c90ddd01be0668a8080db0ea420782d680d30f442b74067885e116c06440658496057a008c01100b2083401d859b0b7607f42d187b7129a04ec601401181da0164008813b041a31a4601401181da016410680110f6d018e1c5884e80bb230c639818880b707e4228852301d230f202ac05909650016161800510ed013624e83e8809706fc20040398776122a01bc4d7020100d601b8039006a012c3b34035885200d2025c00b0eb61b9401a8027089a1dc4271893d0ed619142f1875280731d9c3728039006a0b9c007813e8073002c08e875a806f002c3ad86e5006a138c08e8b3f0dca0dec005875b03f600d419a8037027e226c2498599004d00de1a5803580161dcc24c875b0dca04743b38341179e293c1c2875300061daa015c7e30e4e204408e8158804f00ac01c8027022a2152013c0270f661db40db84a709c600d43ee8003109600e40fc8037160220ec1b588b5048a10b425f83d9027e0e3c345833501a2297c42980af08a60f7a01dc059175900e601a80390fb900de41d80350fba0dd401b403980061a1a013c413006a1f740138854806f000c42540358016202c0f9841310aa0164557811d0e4500ae005880a804f01641fc880b093201bc391401f87561172008c44f11b1000e001802b127a1a5c161806d005624f4273837f1226000c34b82c3057e007400882d517822e44463805300ba0af407684e3098e09641948973019611c42048333028604ac58782ed181e10bc24b81d10282007c1558335004e05d45bb82e4804f12dc48885bb02ca009c48d401f81da121c00f82c5096e0f742dd802789ba147c077401182de0822001c0350056000c59b8038800700dc09780370006013412a802b06fe122c0088a8507a6321a008c243009a000c01a820b005624f4273805d057a0acc12a80ed06fe244c27184c712e611c400880590a5e2cdc1b281ed041215ac0d180a7004d00462c9817517f200c4223801109d614d41eb827e806f0dfc489801d0466142411a837f0056321c34a8338806b000c01d40118b262fe4223890b15d22f7c44a400380560dfc0018c8700ea03740268255002201a41cb83030d2a0f340328252802324f4273802b06fe000c271805b04de0bec181840901da090c1e885930022126425985bb0b46160401a84490796059201ac0ed09b200dc3db830a800724f4233846d08120134121802b06fe244c27384e305860b2c031805d0a1214bc0968621025e04ac1e8836503da0a8c2c980ed098e004434a856b0006012c2fb400384aa09240018967006a271a026c37f1226019c284804d025e1a52026c06700b6015449e802b09ce138c2048243009901b61b2852e809b0f44026406780aa00ac0338069927a0dfc015805d190e0ce418184e3049e092c252842e80cf0dfc02e84c7190e0ce41818913003a096c1bf8c8700ea165c18184c70d2a12b41da834300cb0a8c59d406380560a9c313405d80c6017202ac02b00aa01741bf8913098e019400d823505d101961bf8913003a1b541bf802b00aa01740318575071a25cc6438b990b41018e18182c3057e2c2c25688e880bb0ce45b98a8505860af415f8b0b0b3e07ba02ac37f12260154095850880ab016c54d805480b70dfc48982c30072019406e81710a3a095a02ac93d09c600ec2c980ed0056139c02a805902ea2fe422384450b0e13b45fc859301da090c02d878f0f9e2efc418405b8a520adc00f8885058a23c202ac93d048600ac27384e3009b164c0768011009a) (ReplayFast.packedGroup 6 0x6425583e506220184209867d009e0144013813b0759014609f805100c62164250846e809f002c0278033029a30c4255800701b208fc0008009081206c4095801907ca0c440308413035618d409d802700a2018c525885880a304fc24e8011122220f4319884c809f12ac0198001001210240d8812b00320f9418884ab03b20024019800701b201a40a683f107aa06c40308001011e02f4027885b00d5013e06c81070122257c5018a4713c62a0c53d8a7901e6024c08f40198016013c00c805102ae01fc63a85f90d31018601984130012002c030813b085e04dc00383e501b20ba40ab889c80c300cc0008061113a04ac5a6808d0385018601a800b02ae199c31e8c1d036e2962019ca9b0065011e3d086f5180e1e62019c001001600cc07e813f082600241a7833b01da0434023813900060ab2023c409004e2cdc5bb80670c7500ce20980090812000401a800b0276009c217813709562e6c0eb8157011a007422f82770b3a19f45fd8407017e0304234806114ba0044408872713a62162004c033185a01ec261800900f6130c05a403380f6130c2558033019a09dc02385cf01ae162454d8bdc808f000402c8727107e0df4005881103f6033409b813b02be117c013867d109e216417f844d11320cec14380a304cd00ce03d84c3001624840238aa900660cec5fd81488067308c019833a80f71ae4005807b0342001c06c812b011203040ec81570a4a0ba41a74089869a01ee25384ad069d01be407845517760474392403f800200d4005805b0fbe203418087b480672a6c616812b03850006000807b04f2001c01984a701b500ce01f800715360ce4000807b017e031c195812280030004044807b017e0364060856f094e12ac2178033052d000604480bf011202ec03d800b01b202740378b05094e074c00080c104420a5c02c803106760252037c00b00dd02762558b0500df050c1e8815700dd01fe03f814e811301ec005809d094e12ac04480a50abe00fc110827c814b075404e84ab094e01ec110800704f9022604e84a70956088402d807b0016029463f8047018e016420a80890501029603d827c813b002c0ec81db02ae02742648b050256007204ec1d90016055c2af803f01b215bc582814280f7002c03d822f0a62027405281d902ae0072052c09d00f6029c117853101760364311409d80f60274052822f0a62002c05d8659181a187425d40a7814a08bc298800b007e001c2af81d6813b08bc04e80a5045e14c4005861d03b102961178c230286094a04ec26b032e052c54d407b80f608ec00c801b046e027448b82e9047209640dc8075007e23142ce84a700160a3c217813b183201f204ec07b047608e411b80190036002c046859d05d2096425386b7118a06e403a861d007e0a3c217813b0d9a0eb430a85fc80f701ec01f8075013a065a03dc0d9051e029403d83ed07e22da419380c10ca901ee052842f037a09ac03d83b2814b14c4271836b167e06f4192831d1451028e26485d1025a070a048c13517de05ea02ec1611055015e04d8bd480ab1ee404d88648093110c1674047807e029455180c714160e8455440459516264c5498aa100ae024428640438a02320a020c573001500be1bd811707120e92010c0a301ba154402a80410086011c010864d005e0112010c0b300410116023858d008a01241ac86a2808f010c2c68551008a01242e5805d014e01540108041008a011c09b86a90c9e05b410f801c814f015402082c3005e04dc1758c6310ee042c0b3833900260e5c12b80af17ca09b202ec13b0087163402a8045009201741d880a90b96010c32086890da606b4001817280870124022858d0b96154429180210086011c0fc8181036e029a054c5230042010c023863f03f206040db862480bb148c010804301a2017431f81870c490176068858d0aa2148c01080450092010c2e5805d030e029e0108045008e18a400186a90c2d017602480450b1a172c2a88021008e190435480030c6d015602a80a3014e017202ac05500bb01140238021014600ec2dd85510d52196c2c6804900060d643654055814601542d685bd0075015605180c901d601040228049008e038c1d3847708fa11fc02a85bb0aa21634067805d015203b4229835b0db210f422782a102761902067c021008a01240238ae5019d038e05180c901d60124023844108a6017406880dd8b7600ea068c021008a012402385510b1a1aa4067c6530006033a02ec4ab00820ebc20f846307fe00541e4831100ba062423840c98092011c2ec405d814601640248047052218b452a4021804200ec0514021804203241fa85bb0b1a15442d1805c819f0d64362405d89ce033c32b8af5166e01745f280ff163d033e0678045008e04c407189da819f011402480cf06b2193a067c8af06e2028c0228049008e01640f281e9099a11fc24083c506b61b12064c00b027201040f540ad8c560072053c03b0ba622c2010c5f30c36028c02080450092029c33b813b027218e40fe837b015a113c33f83b1147e1994573841d0b7616341ac80210cdd02b605184910086011c29c40a7814e028c01d85bb0a3e011402184cd099603ba053c0a3007616ec2d588b10cfe154429185a30c3610640228047174a0f1405380eb08fe18e42ed864903ee079a051c0cf01460324068863903fa)) (q (ReplayFast.packedGroup 6 0xec2dd858102fa0b3c342823d004e00441c7890f008a0e0c43040138312063416a8935059e13542398b7d0c5602da002c019000a02c42ef815e800b001c00c800506a6019400b88a4800b001c125801900a2004c001837f07ea00cc48985d7000901462fd815e8027001c00c824b048600ec2dd8581007a2b6400982b30b722ba40288453082d0146121803b0b76168c02c8269074e0f1a009c03d007616ec2c68ae30d42057a002c37f098a0bac6318877002600142d38b35090a021c09981dc806705ac4ac401d807616e457480590c0a2d045a8845300b9006604d83c1166e006429080fa803301443de8019007616ec2c083f5190200f200cc033003a00ec2e2809b0a2a006437885530f2d006600382730076171428a85b915d2026c02c801d00be1bcc2f68bb9155e18145a08ba9023200641ce86f906922a7a02fc03b0b8a14542dd858d01360164257849106f6315c6038b09002a18241c98241007900ce1e08b37005500761e08059007616ec2d183fd0b12308c4a6801d0066121a02ec3770079006e00d88310dae183c172401b841e017c00d87cf00ba200459b85d08037083c003849b0dae057c00d886d001e21fc06a88a480bf000c107880100be21fc24d815880bf200402f87cf041e017202fc8010e92301c2ac805f081a21b202fc20f10021d24603855715d215642a881fb06fe059c44a806708f6017c26f85630d51019e57281e30866032c0a384e080c715642ab858d15d225c4578406187ea00f202fc895106212d40f98749180e2fd42ac84330b26112202ec8310f1e06dc2c9805d02f21d2202ec8310f1e23442ab8ae90ab215440db854910fe05f45fc805d007a320c0188353000d01761818c6310ee032c1c08bb680b7104c011c825000e1d7c01187a500b6207c09c866d03d5016e02c805b11a9008e24c813b103e01645d68023104600444884023800e19b40af8015077a3234011405b8b4600a401085a300b62534411836b104a19b404d87a50cfa057a02dc41908262092011c0230079015e1bf803c809b18cc01ec413007a0dcc02b882b00aa222c249878b000e013402d87cd08a201b4222803102c601740ad85d10ff60574613889080bb060c0da84e71715016e01e8057007e20aa02bc03d0f16015c3e681b700aa222c228820f09261d0c026837300b9015e01e80551116124c3a186d1000e04742e4844d1122219c007887904be057a02ac13b009f001c025c42b147e248c1288c1b076211ac49a832c807b001c01e842b0252173a01ec03b0b8a1454027803d0096015404d86fb0f36301c3d340558f0a1fd43e38301104d012e01d85bb0b02001c027804d01ae139c0d28b37027a005c097860f017202ac0768055009617ac21d805710e5013e09d803d0076171428a804f0fea1cf4603803f104d013e0278059009a03b446c844d009a016c30084a30e81016e02c864a809f001c02c813b009a03b446c844d007e20a4338815f043e0b041258be5059d00f601e83c10c8a00f418d8059009a013c02d864b0e81016e01e8051807616ec2d180591299013e026882917a217d201ec491009a014402c804f0e7a22245d685bb007a1f1c02d80410c96209a02dc04f00a2254c302404f809e014600383550c89013602f81fb0826016c026831b1055013602f81fb03fa016c0ef80510c8a0c6c026882880bf016c02f831b0e29017e0fc86fb08261d0c028873d007616e457486e90832016c0ef84cd00be01343a0405f8932198c57c405b920a01840fb87d500b60b243fd405b80c207dc3aa80510fea194402f805b099a126420c804d026e2be45d287f917c60e9c3fb80ad0a4209a2030c05f120a014426784cd0c021ba438a873d05921d0c20c803b0b7604dc2d18ba5129a1cfc3a081cb0e6a13dc395405180a204ec02fc05b0df607dc3cd405b83ea07f4384405180b604ec37d80510e8207e4072871480b704ec02881fd03f61f2c34987a680a310c4027c13b02720eb2026c03b0b76168c02c894d009a1fd439e81fb0636209a026c431027604e41d6879a808f00fc2098157019a01e4003804711ce109c5404047819a132c2668a9b097a2ddc355867b0dbd00fe4838041026e007401f80070d3a04c412581c51172173404b80c315f60bd406282aa807f241c09b801d0d02001a01acc590c0900ce1df817100be1b4c5bc402b83e2042400180e0804f0d2459d40218042208402d802700ee1fc2013c03b01410086164803110be0d043c485bb0b02243c1fa8874802b104c40e80150042009c1d88a3f000d009e00a87a308262074076881b089e0d5c2f54015802a04ec40b4015802a20641d48027103611342098ba11039009e01384131039009e00a88190752102c01d85bb0b72168c57483c704862c8c64188148043205c3d18451002a2e9440c401586d600540108816802b20740038427004e005401d85bb0b4612ac3ae84190cd2253440d84db076e0d4c15983111026013440a40278eba106462140219246001a000c2730001006601081988013008415c4007806604ac00481b10002018409f8413081200d40058007085e23cc5a6814f11ee04ec1e7807303da0da40158b73175a171428a8047007e01bc4cb4007800200242048033036204ac00c800701b2018425583e5091e0c4418480010012102401981b10256) (q (ReplayFast.packedGroup 6 0x1ac006859300122e740ff81f50069003e001800501da005c016802b004e003400481ff00d207d444c807900c1003601c8002800f00b40378283005601ca002c00300160014215800c800b000c00b824c80070014001813b0b26001c03380ed010200bc0168214800f001c00780050276164c001802d01da020422485dd002601dc5b68021190603540184013800a000c09d8593001e020401680ed0032111c2c58392801f001409d8593000200b400c80050006020400a849501da00b422284ed007a004c26d8243001e00c200ac005002a090c02b82d3059a010c0af4015800a000c04080ed005a007a007c3a9056d0016007807f005a03b400a8045092a11242ac80050076006c56e4005800a00940134015805a005400e849500e1005600780ed005a2efc0278592801f01fc0168041002a1254011800101da112c27a8029179200c424f88ef001e0ec40d980128053094400340238046010403f802d0066019c01f800f0052057402980ed00da011c48480070062135c2464047801e06a400f82b317ed00fe00a84950046010403f802d01da01b401884db076e011c01e403780da00c2019c07f006500a61d58041004600b4019806702ba06142a385430a4e13ac0148529087e0d1c0188243000e0acc2298697171100ce00a802d000a009402d402d800e00cc02a800108a2011401685b1004d00ce00b800300aa0004226800f026e022c26d80330a960aa4168402d80aa0004228802d002e00fc307402d80aa0004228804b008201540008451007e12b4226800f098a012401b802d091d012602a800108a20014024404b80aa0004226800f06a6097c00180330a96057a024c0450076178c02f4039802e012c005401380ae00f41664005802600141d88c230992089a002c0050027003c2648c23009a0a9400083ab00f62fec254801300fe03b401c8b7704861024024803717ae001c1328349055d01262978049010631b2026c01300fe308c018804d0ac2001a026c00f01da164c03d88ea803f007c007404992ee04b40848c6c807303b422e40338092015c0268031093e0dc4040806d00ae012424984d700a201dc019805f0732320c22685e5001e14545dc8007036a057c125821f031a00e2028c0570092034c0288015070a018c60340518726178c2c78583091230b402d404d80ca008c2f1801c8093015c033802f006a04743468c2d010d011e223858b03662d4c24f82b309b600c201ec2c30079010e15f803c806f0c0c01e402b86f2179a012c3790049006e02f811d0081000e015816d0312000c0034019802a172400c400382da056c09d8003007a003c000801b081211c422983850849006e001800f0992156c018842708ea11c426b845308c22d942128b25048601f424b892f0599005e00581c709ce005c007801b006e010c08182248087005c007801b006e04841114039809211ca01bc9070cf1006e00b800f115e241c0e384e708e601d401b40178276000427381c708ea10242b9847307de178400b808516620bdc00d803d190600c200dc0030131005e2b981c709ce11cc2188aed1171003e00b800f009e01ea007c00f007a013400180de802f005c028400f80a2003c00bc01700b212542e4805c801f133400b805900ba047400780310086084a007c05100ba005c02c811d009a003c3468047066a228405d8265084e00e419740018002006a044c0010b6901c6000807080630004018408780020cda040c001084501fe000817480fb0004608407b80022fe203cc001180901de000861280e70004361406f80021ac2035c00110c501a600087f280cf00043ec406580021bba02fc0010e050176000874c80b3000441a4051800221c2026c0010dbd011e0008884808b00043df404180021eba01fc0010c8d00ee000879e806b00043f5403380021c72017c0010e19009e00087c4804700043b2402180021cea00ec0010ef900660008732802f00fc000801717f212e443887d30026201c0fa86df0c1e009444240178002002c36f8560802707fc5ae84ab0d3900462b0858880030074000400989ce0ee2002c0030c89000602a8001049a0004076800500220164004891b0ad2027c0b2400989ba136401d85c50a2a004402c8005002613a40048003180e0062009c3f500990026401803c80030014000886b000200143a38059175a171428a80090ffe301c01a882e8013200c00b40018026009c02c860516ce11540048011004201040004009806600f41818059175a16e45748b4107022e340034001975a171428a85c30a1e001425780010fde301c0114001805e0dec00283870822228c61c83a308b2115c08d867300020022019c05916a1009e02c8bad0b7a001401380330e16000c5e1803c806713345d685b915d216ec2a88005175218145a0873708662d440f28381024a00f2013c00500b2004c01388d9006a1592013c0050e59004e02c801280331ffc227879c802f000c01e401380062d4401e4005800a006401d85bb0b4601641e0894d0026057c10c860d0d56197402380808027016401d85bb0b4600644a68005000e092c09b803b0b722ba42dd8581191a00f400985d1002e2ed401382cd00fa135c2298475084e2294008890f082d009e01e803b0b7616342c08291047a009c008890f0fd21cc42e08860802f001c646803d0496) (ReplayFast.packedGroup 1 0x209800501da000c00584e7002e001c008800d011209240a181a5033a000406b8009015607f404b8263006d003600280ed0006005c016800f008a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18910 : (runProg 6 (evenMask 217) (s18910,get4 s18910 0) p18910).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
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
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h31 h48 h63 h64 h76 h84 h90 h91 h94 h102 h104 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u91 (R u90 (R u76 Z1423 76) 90) 91)
  have u38 := (R u102 Z1924 102)
  have u112 := (R u48 Z2454 48)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u82 := (R (R (R (R u90 (R Z1336 u89 89) 90) u92 92) u94 94) u122 122)
  have u74 := (R (R (R (R u90 (R Z1337 u89 89) 90) u92 92) u94 94) u122 122)
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u10 := (R u74 Z440 74)
  have u73 := (R u90 (R u76 (R u74 Z469 74) 76) 90)
  have u78 := (R u90 (R u76 (R u74 Z478 74) 76) 90)
  have u106 := (R u90 (R u76 (R u74 Z482 74) 76) 90)
  have u18 := (R u82 Z864 82)
  have good : Claims4 f s18910 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5575,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1581,Z7443,Z1581,Z1581⟩,Z2662,(R Z4092 u78 78)⟩,⟨⟨(R u71 Z329 71),Z5807,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1826,(R (R (R Z7739 u28 28) u31 31) u92 92),Z1826,Z1826⟩,(R u57 Z2947 57),Z4462⟩,⟨⟨(R u71 Z736 71),Z6468,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u57 Z2095 57),Z3355,(R Z4933 u78 78)⟩,⟨⟨(R Z1097 u18 18),Z6931,(R Z1097 u18 18),(R Z1097 u18 18)⟩,Z2401,Z3708,(R Z5160 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5620,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1655 u92 92) u94 94),(R Z7482 u104 104),(R (R Z1655 u92 92) u94 94),(R (R Z1655 u92 92) u94 94)⟩,Z2694,(R Z4144 u84 84)⟩,⟨⟨(R u71 Z362 71),Z6056,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1854,(R (R (R Z7760 u28 28) u92 92) u104 104),Z1854,Z1854⟩,(R u63 (R u57 Z3030 57) 63),(R Z4556 u106 106)⟩,⟨⟨(R u76 Z790 76),(R (R Z6564 u28 28) u92 92),(R u76 Z790 76),(R u76 Z790 76)⟩,Z2222,Z3427,(R Z4994 u78 78)⟩,⟨⟨(R u71 Z1158 71),Z7021,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u48 Z2472 48),Z3775,Z5235⟩⟩,⟨⟨⟨Z194,Z5672,Z194,Z194⟩,⟨Z1706,(R Z7634 u31 31),Z1706,Z1706⟩,(R Z2745 u61 61),Z4223⟩,⟨⟨(R u76 (R u74 Z576 74) 76),Z6224,(R u76 (R u74 Z576 74) 76),(R u76 (R u74 Z576 74) 76)⟩,⟨(R u102 Z1903 102),(R Z7824 u104 104),(R u102 Z1903 102),(R u102 Z1903 102)⟩,(R (R Z3121 u92 92) u122 122),Z4615⟩,⟨⟨(R Z938 u27 27),Z6664,(R Z938 u27 27),(R Z938 u27 27)⟩,(R u48 Z2254 48),Z3521,(R Z5032 u78 78)⟩,⟨⟨(R u120 Z1212 120),Z7247,(R u120 Z1212 120),(R u120 Z1212 120)⟩,Z2560,Z3862,Z5280⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z5757 u106 106),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1794,(R (R Z7695 u28 28) u92 92),Z1794,Z1794⟩,(R u120 Z2857 120),Z4416⟩,⟨⟨(R (R Z647 u73 73) u78 78),(R Z6332 u104 104),(R (R Z647 u73 73) u78 78),(R (R Z647 u73 73) u78 78)⟩,(R u7 Z1990 7),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R Z4904 u78 78) u84 84)⟩,⟨⟨Z1041,(R (R Z6840 u28 28) u92 92),Z1041,Z1041⟩,Z2334,Z3620,(R Z5121 u84 84)⟩,⟨⟨(R (R Z1469 u31 31) u61 61),Z7346,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,Z2640,Z3884,Z5528⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5589,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u91 Z1590 91),(R (R Z7450 u28 28) u92 92),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2666,(R Z4104 u78 78)⟩,⟨⟨(R u71 Z333 71),Z5824,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1830,(R (R Z7744 u28 28) u92 92),Z1830,Z1830⟩,(R u121 Z2958 121),(R Z4476 u106 106)⟩,⟨⟨(R u71 Z745 71),Z6488,(R u71 Z745 71),(R u71 Z745 71)⟩,(R (R Z2131 u73 73) u106 106),Z3373,(R Z4971 u78 78)⟩,⟨⟨(R u82 Z1103 82),Z6967,(R u82 Z1103 82),(R u82 Z1103 82)⟩,(R u63 (R u48 Z2411 48) 63),Z3722,(R Z5168 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5628,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u1 Z1663 1),Z7577,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u120 Z2703 120),(R Z4159 u84 84)⟩,⟨⟨(R u71 Z368 71),Z6080,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1865 u104 104),(R (R Z7764 u28 28) u92 92),(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R u121 Z3058 121),(R Z4571 u106 106)⟩,⟨⟨(R u1 Z823 1),(R Z6580 u31 31),(R u1 Z823 1),(R u1 Z823 1)⟩,Z2233,Z3445,(R (R Z5012 u78 78) u106 106)⟩,⟨⟨(R u71 Z1167 71),Z7033,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u57 Z2509 57),Z3801,Z5241⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5678,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1735 u38 38),(R (R (R Z7647 u28 28) u92 92) u104 104),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R Z2769 u118 118),Z4371⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z6244,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨Z1923,Z7829,Z1923,Z1923⟩,(R u126 (R u121 Z3157 121) 126),Z4631⟩,⟨⟨(R u91 Z954 91),(R Z6688 u104 104),(R u91 Z954 91),(R u91 Z954 91)⟩,(R u76 Z2277 76),Z3531,(R Z5045 u78 78)⟩,⟨⟨(R u120 Z1224 120),(R (R Z7254 u28 28) u92 92),(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R Z2585 u18 18),Z3868,Z5287⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z5774 u106 106),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1813,(R Z7713 u104 104),Z1813,Z1813⟩,(R u120 Z2911 120),(R Z4432 u106 106)⟩,⟨⟨Z667,Z6404,Z667,Z667⟩,(R u7 Z1996 7),Z3318,(R (R Z4913 u78 78) u84 84)⟩,⟨⟨Z1054,(R (R Z6845 u28 28) u92 92),Z1054,Z1054⟩,Z2344,Z3644,(R Z5129 u84 84)⟩,⟨⟨(R (R Z1473 u31 31) u61 61),Z7376,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,Z2645,(R (R Z4051 u78 78) u84 84),(R Z5547 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5596,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),Z7464,(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,Z2674,(R Z4115 u78 78)⟩,⟨⟨(R u7 Z338 7),Z5833,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1835,(R (R Z7750 u28 28) u92 92),Z1835,Z1835⟩,(R u62 (R u57 Z2966 57) 62),Z4490⟩,⟨⟨(R u71 Z751 71),(R Z6516 u104 104),(R u71 Z751 71),(R u71 Z751 71)⟩,Z2194,Z3384,(R (R Z4981 u78 78) u106 106)⟩,⟨⟨(R (R Z1126 u94 94) u118 118),(R (R Z6997 u28 28) u92 92),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,(R Z2449 u112 112),Z3738,(R Z5183 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5641,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z1692 65),(R (R Z7590 u28 28) u92 92),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2719,(R Z4176 u84 84)⟩,⟨⟨(R (R Z514 u12 12) u27 27),Z6188,(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R Z1869 u104 104),(R (R Z7768 u28 28) u92 92),(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R Z3092 u64 64),(R Z4584 u106 106)⟩,⟨⟨(R u65 Z849 65),(R Z6596 u31 31),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2240,Z3458,(R (R Z5017 u78 78) u106 106)⟩,⟨⟨(R u71 Z1174 71),(R Z7193 u31 31),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u121 Z2538 121),Z3809,Z5249⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5693,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u102 Z1750 102),Z7672,(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R u62 Z2790 62),Z4392⟩,⟨⟨Z606,Z6268,Z606,Z606⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),(R Z7836 u104 104),(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64),Z4644⟩,⟨⟨Z976,Z6727,Z976,Z976⟩,Z2295,Z3591,(R Z5068 u84 84)⟩,⟨⟨(R u91 Z1386 91),(R Z7284 u104 104),(R u91 Z1386 91),(R u91 Z1386 91)⟩,(R u82 Z2602 82),Z3876,Z5305⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z5784 u106 106),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1817,(R Z7724 u104 104),Z1817,Z1817⟩,(R u120 (R (R Z2927 u104 104) u118 118) 120),Z4440⟩,⟨⟨Z705,Z6424,Z705,Z705⟩,(R u71 Z2019 71),Z3324,(R Z4923 u78 78)⟩,⟨⟨Z1067,Z6865,Z1067,Z1067⟩,Z2348,Z3651,(R Z5134 u84 84)⟩,⟨⟨(R (R Z1498 u89 89) u94 94),(R Z7389 u104 104),(R (R Z1498 u89 89) u94 94),(R (R Z1498 u89 89) u94 94)⟩,Z2649,(R Z4067 u78 78),Z5554⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5612 u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1640,Z7473,Z1640,Z1640⟩,Z2681,(R Z4136 u84 84)⟩,⟨⟨(R u7 Z342 7),(R (R Z5992 u28 28) u92 92),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1846,(R (R (R Z7754 u28 28) u92 92) u104 104),Z1846,Z1846⟩,(R u63 (R u57 Z3019 57) 63),Z4500⟩,⟨⟨(R u48 Z768 48),(R (R Z6544 u28 28) u92 92),(R u48 Z768 48),(R u48 Z768 48)⟩,Z2210,Z3390,(R Z4986 u78 78)⟩,⟨⟨(R u7 Z1139 7),Z7016,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R Z2453 u127 127),Z3759,Z5223⟩⟩,⟨⟨⟨Z164,(R Z5664 u106 106),Z164,Z164⟩,⟨(R u65 Z1700 65),(R (R Z7594 u28 28) u92 92),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2740 u61 61),Z4203⟩,⟨⟨(R u91 (R u76 Z525 76) 91),Z6204,(R u91 (R u76 Z525 76) 91),(R u91 (R u76 Z525 76) 91)⟩,⟨(R Z1895 u38 38),Z7812,(R Z1895 u38 38),(R Z1895 u38 38)⟩,Z3105,Z4604⟩,⟨⟨(R u90 (R u82 Z899 82) 90),Z6644,(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,Z2245,Z3501,(R Z5024 u78 78)⟩,⟨⟨Z1203,(R (R Z7217 u28 28) u92 92),Z1203,Z1203⟩,(R u121 Z2547 121),Z3858,(R Z5269 u106 106)⟩⟩,⟨⟨⟨(R Z271 u38 38),Z5703,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1788,(R (R (R Z7688 u28 28) u31 31) u92 92),Z1788,Z1788⟩,(R u63 Z2840 63),Z4404⟩,⟨⟨Z620,(R (R Z6312 u28 28) u92 92),Z620,Z620⟩,⟨(R u7 Z1981 7),(R Z7844 u104 104),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126),Z4695⟩,⟨⟨(R (R Z992 u18 18) u28 28),(R Z6809 u31 31),(R (R Z992 u18 18) u28 28),(R (R Z992 u18 18) u28 28)⟩,(R Z2319 u61 61),Z3615,(R Z5110 u84 84)⟩,⟨⟨(R (R u91 (R Z1390 u89 89) 91) u92 92),(R (R Z7322 u28 28) u92 92),(R (R u91 (R Z1390 u89 89) 91) u92 92),(R (R u91 (R Z1390 u89 89) 91) u92 92)⟩,Z2620,Z3880,Z5519⟩⟩,⟨⟨⟨(R u71 Z325 71),Z5794,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1822,(R (R (R Z7733 u28 28) u31 31) u92 92),Z1822,Z1822⟩,(R u57 Z2940 57),Z4448⟩,⟨⟨(R u7 Z716 7),Z6452,(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R Z2053 u38 38) u56 56),Z3341,(R Z4928 u78 78)⟩,⟨⟨Z1074,(R Z6876 u104 104),Z1074,Z1074⟩,(R u62 (R u48 Z2360 48) 62),Z3689,(R (R Z5152 u84 84) u106 106)⟩,⟨⟨(R u62 Z1515 62),Z7436,(R u62 Z1515 62),(R u62 Z1515 62)⟩,Z2658,(R (R Z4082 u78 78) u106 106),Z5562⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5577,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1582,(R (R (R Z7444 u28 28) u31 31) u92 92),Z1582,Z1582⟩,Z2663,(R Z4099 u78 78)⟩,⟨⟨(R u71 Z330 71),Z5809,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1827,(R (R (R Z7740 u28 28) u31 31) u92 92),Z1827,Z1827⟩,(R u121 Z2954 121),Z4463⟩,⟨⟨(R u71 Z739 71),Z6472,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u121 Z2121 121),Z3357,(R Z4935 u78 78)⟩,⟨⟨(R Z1098 u18 18),Z6943,(R Z1098 u18 18),(R Z1098 u18 18)⟩,(R u48 Z2402 48),Z3710,(R Z5163 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5621,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1656 u94 94),Z7487,(R Z1656 u94 94),(R Z1656 u94 94)⟩,Z2695,(R (R Z4150 u84 84) u106 106)⟩,⟨⟨(R u71 Z363 71),(R (R Z6064 u28 28) u92 92),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1858,(R (R (R Z7761 u28 28) u92 92) u104 104),Z1858,Z1858⟩,(R u121 Z3046 121),(R Z4559 u106 106)⟩,⟨⟨(R u76 Z801 76),(R (R Z6568 u28 28) u92 92),(R u76 Z801 76),(R u76 Z801 76)⟩,Z2223,Z3428,(R Z4996 u78 78)⟩,⟨⟨(R u71 Z1161 71),Z7026,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R (R u48 Z2475 48) u64 64),Z3776,(R Z5237 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5674,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1712,Z7636,Z1712,Z1712⟩,Z2761,Z4224⟩,⟨⟨(R u76 (R u74 Z583 74) 76),Z6228,(R u76 (R u74 Z583 74) 76),(R u76 (R u74 Z583 74) 76)⟩,⟨(R u102 Z1905 102),(R Z7825 u104 104),(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R (R Z3123 u92 92) u122 122),Z4616⟩,⟨⟨Z940,Z6672,Z940,Z940⟩,Z2256,Z3527,(R Z5034 u78 78)⟩,⟨⟨(R u120 Z1217 120),(R (R (R Z7248 u28 28) u31 31) u92 92),(R u120 Z1217 120),(R u120 Z1217 120)⟩,Z2581,Z3863,Z5281⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z5759 u106 106),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1797,(R (R Z7696 u28 28) u92 92),Z1797,Z1797⟩,(R u120 Z2858 120),Z4422⟩,⟨⟨(R (R Z650 u73 73) u78 78),Z6340,(R (R Z650 u73 73) u78 78),(R (R Z650 u73 73) u78 78)⟩,(R u7 Z1992 7),(R u126 (R u120 Z3301 120) 126),(R (R Z4908 u78 78) u84 84)⟩,⟨⟨Z1047,(R (R Z6841 u28 28) u92 92),Z1047,Z1047⟩,Z2336,Z3632,(R Z5122 u84 84)⟩,⟨⟨(R (R Z1470 u31 31) u61 61),(R (R (R Z7353 u28 28) u31 31) u92 92),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,Z2642,Z3885,Z5530⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5592,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z1591 91),(R (R Z7451 u28 28) u92 92),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2668,(R Z4107 u78 78)⟩,⟨⟨Z334,Z5826,Z334,Z334⟩,⟨Z1831,(R (R Z7745 u28 28) u92 92),Z1831,Z1831⟩,(R u121 Z2959 121),Z4478⟩,⟨⟨(R u71 Z746 71),(R (R Z6496 u28 28) u92 92),(R u71 Z746 71),(R u71 Z746 71)⟩,Z2157,Z3375,(R Z4973 u78 78)⟩,⟨⟨Z1105,(R (R Z6972 u28 28) u92 92),Z1105,Z1105⟩,(R u63 Z2413 63),Z3733,(R Z5170 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5630,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u1 Z1666 1),(R (R Z7578 u28 28) u92 92),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u120 Z2704 120),(R Z4160 u84 84)⟩,⟨⟨(R Z386 u104 104),Z6092,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R Z1866 u104 104),(R (R Z7765 u28 28) u92 92),(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R u121 (R u91 Z3059 91) 121),(R Z4576 u106 106)⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R (R Z6584 u31 31) u104 104),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,Z2237,Z3451,(R (R Z5013 u78 78) u106 106)⟩,⟨⟨(R u71 Z1169 71),(R Z7179 u31 31),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u57 Z2512 57),Z3803,Z5242⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5681,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u102 Z1739 102),(R (R Z7649 u28 28) u92 92),(R u102 Z1739 102),(R u102 Z1739 102)⟩,(R Z2770 u118 118),Z4376⟩,⟨⟨Z599,Z6248,Z599,Z599⟩,⟨(R u102 Z1957 102),Z7830,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u62 Z3191 62),Z4635⟩,⟨⟨(R u91 Z958 91),Z6692,(R u91 Z958 91),(R u91 Z958 91)⟩,(R u76 Z2278 76),Z3545,(R Z5049 u78 78)⟩,⟨⟨(R u120 Z1228 120),(R (R Z7255 u28 28) u92 92),(R u120 Z1228 120),(R u120 Z1228 120)⟩,(R Z2586 u18 18),Z3873,Z5288⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z5775 u106 106),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1814,Z7714,Z1814,Z1814⟩,(R u120 Z2913 120),Z4434⟩,⟨⟨(R Z674 u10 10),Z6408,(R Z674 u10 10),(R Z674 u10 10)⟩,(R u7 Z1997 7),Z3319,(R (R Z4915 u78 78) u84 84)⟩,⟨⟨Z1056,(R (R Z6846 u28 28) u92 92),Z1056,Z1056⟩,Z2345,Z3645,(R Z5130 u84 84)⟩,⟨⟨Z1487,Z7381,Z1487,Z1487⟩,Z2646,(R (R Z4052 u78 78) u84 84),(R Z5549 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5608 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),Z7465,(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,Z2675,(R Z4116 u78 78)⟩,⟨⟨(R u7 Z339 7),Z5855,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1836,(R (R Z7751 u28 28) u92 92),Z1836,Z1836⟩,(R u62 (R u57 Z2970 57) 62),Z4494⟩,⟨⟨Z754,Z6524,Z754,Z754⟩,Z2196,Z3385,(R Z4982 u78 78)⟩,⟨⟨Z1129,(R (R Z6998 u28 28) u92 92),Z1129,Z1129⟩,(R (R Z2450 u112 112) u127 127),Z3739,(R Z5185 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5645,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z1694 65),(R (R Z7591 u28 28) u92 92),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2723,(R Z4182 u84 84)⟩,⟨⟨(R Z515 u12 12),Z6192,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1871,(R Z7798 u104 104),Z1871,Z1871⟩,(R (R Z3093 u28 28) u64 64),Z4600⟩,⟨⟨(R u65 Z853 65),(R Z6600 u31 31),(R u65 Z853 65),(R u65 Z853 65)⟩,Z2241,Z3469,(R (R Z5019 u78 78) u106 106)⟩,⟨⟨(R u71 Z1175 71),Z7194,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u121 Z2541 121),Z3823,Z5252⟩⟩,⟨⟨⟨Z247,Z5694,Z247,Z247⟩,⟨(R (R Z1762 u66 66) u106 106),(R Z7673 u104 104),(R (R Z1762 u66 66) u106 106),(R (R Z1762 u66 66) u106 106)⟩,Z2825,Z4399⟩,⟨⟨Z609,Z6272,Z609,Z609⟩,⟨(R (R u102 Z1975 102) u118 118),Z7838,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,(R u126 Z3195 126),Z4675⟩,⟨⟨Z977,Z6772,Z977,Z977⟩,Z2310,Z3596,(R Z5103 u84 84)⟩,⟨⟨(R u91 Z1387 91),(R Z7298 u31 31),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R (R Z2607 u118 118) u122 122),Z3877,Z5308⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5790,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1818,(R Z7726 u104 104),Z1818,Z1818⟩,(R u120 (R (R Z2928 u104 104) u118 118) 120),Z4445⟩,⟨⟨(R u7 Z707 7),Z6428,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u71 Z2021 71),Z3326,(R Z4924 u78 78)⟩,⟨⟨Z1070,Z6866,Z1070,Z1070⟩,(R u62 (R u48 Z2351 48) 62),Z3661,(R Z5136 u84 84)⟩,⟨⟨(R u62 Z1504 62),Z7393,(R u62 Z1504 62),(R u62 Z1504 62)⟩,Z2651,(R Z4071 u78 78),Z5557⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5613 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1641,Z7478,Z1641,Z1641⟩,Z2682,(R Z4139 u84 84)⟩,⟨⟨(R u7 Z343 7),Z6004,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1847,(R (R Z7756 u28 28) u92 92),Z1847,Z1847⟩,(R u57 Z3020 57),Z4506⟩,⟨⟨(R u48 Z773 48),(R (R Z6548 u28 28) u92 92),(R u48 Z773 48),(R u48 Z773 48)⟩,Z2212,Z3422,(R Z4987 u78 78)⟩,⟨⟨(R u7 Z1141 7),(R Z7017 u104 104),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u48 Z2459 48),Z3760,Z5227⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z5666 u106 106),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u65 Z1701 65),(R (R Z7595 u28 28) u92 92),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2741 u61 61),Z4206⟩,⟨⟨(R u91 (R u76 Z529 76) 91),Z6208,(R u91 (R u76 Z529 76) 91),(R u91 (R u76 Z529 76) 91)⟩,⟨Z1897,(R Z7818 u104 104),Z1897,Z1897⟩,(R Z3118 u122 122),Z4606⟩,⟨⟨(R u90 (R u82 Z908 82) 90),Z6648,(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,(R u48 Z2247 48),Z3505,(R Z5027 u78 78)⟩,⟨⟨(R Z1205 u56 56),Z7227,(R Z1205 u56 56),(R Z1205 u56 56)⟩,(R u121 Z2548 121),Z3859,(R Z5271 u106 106)⟩⟩,⟨⟨⟨(R u102 Z289 102),(R Z5753 u106 106),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1790,(R (R (R Z7692 u28 28) u92 92) u104 104),Z1790,Z1790⟩,(R u120 Z2852 120),Z4407⟩,⟨⟨Z621,(R Z6316 u31 31),Z621,Z621⟩,⟨(R u7 Z1984 7),(R Z7845 u104 104),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),Z4703⟩,⟨⟨Z1023,(R (R Z6819 u28 28) u92 92),Z1023,Z1023⟩,(R Z2320 u61 61),Z3616,(R Z5115 u84 84)⟩,⟨⟨(R (R u91 (R Z1391 u89 89) 91) u92 92),(R (R Z7333 u28 28) u92 92),(R (R u91 (R Z1391 u89 89) 91) u92 92),(R (R u91 (R Z1391 u89 89) 91) u92 92)⟩,Z2623,Z3881,Z5524⟩⟩,⟨⟨⟨(R u71 Z326 71),Z5802,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1823,(R (R (R Z7734 u28 28) u31 31) u92 92),Z1823,Z1823⟩,(R u57 Z2941 57),Z4451⟩,⟨⟨(R u7 Z720 7),(R (R Z6456 u28 28) u92 92),(R u7 Z720 7),(R u7 Z720 7)⟩,Z2083,Z3351,(R Z4929 u78 78)⟩,⟨⟨Z1075,Z6879,Z1075,Z1075⟩,(R u62 (R u48 Z2364 48) 62),Z3691,(R (R Z5153 u84 84) u106 106)⟩,⟨⟨(R u62 Z1516 62),Z7437,(R u62 Z1516 62),(R u62 Z1516 62)⟩,Z2659,(R (R Z4084 u78 78) u106 106),Z5564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5579,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z1584 91),(R (R Z7446 u28 28) u92 92),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2664,(R Z4100 u78 78)⟩,⟨⟨(R u71 Z331 71),Z5812,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1828,(R (R Z7741 u28 28) u92 92),Z1828,Z1828⟩,(R u121 Z2955 121),Z4464⟩,⟨⟨(R u71 Z740 71),(R Z6476 u104 104),(R u71 Z740 71),(R u71 Z740 71)⟩,(R u121 Z2123 121),Z3359,(R Z4966 u78 78)⟩,⟨⟨(R Z1101 u18 18),(R (R Z6961 u28 28) u92 92),(R Z1101 u18 18),(R Z1101 u18 18)⟩,(R u63 (R u48 Z2404 48) 63),Z3713,(R Z5166 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5623,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1658 u92 92) u94 94),(R (R Z7568 u28 28) u92 92),(R (R Z1658 u92 92) u94 94),(R (R Z1658 u92 92) u94 94)⟩,(R u120 Z2697 120),(R (R Z4151 u84 84) u106 106)⟩,⟨⟨(R u71 Z365 71),(R Z6068 u31 31),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1859,(R (R (R Z7762 u28 28) u92 92) u104 104),Z1859,Z1859⟩,(R u121 Z3047 121),(R Z4568 u106 106)⟩,⟨⟨(R (R Z808 u78 78) u112 112),(R Z6572 u31 31),(R (R Z808 u78 78) u112 112),(R (R Z808 u78 78) u112 112)⟩,Z2224,Z3430,(R Z4998 u78 78)⟩,⟨⟨(R u71 Z1163 71),(R Z7027 u104 104),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R u48 Z2477 48) u64 64),Z3778,Z5238⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5675,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1726,Z7639,Z1726,Z1726⟩,(R Z2766 u118 118),Z4235⟩,⟨⟨(R u76 (R u74 Z585 74) 76),Z6232,(R u76 (R u74 Z585 74) 76),(R u76 (R u74 Z585 74) 76)⟩,⟨Z1909,(R Z7826 u104 104),Z1909,Z1909⟩,(R u126 (R u121 Z3155 121) 126),Z4627⟩,⟨⟨(R Z942 u27 27),(R Z6680 u104 104),(R Z942 u27 27),(R Z942 u27 27)⟩,(R u48 Z2259 48),Z3528,(R Z5042 u78 78)⟩,⟨⟨Z1222,(R (R Z7250 u28 28) u92 92),Z1222,Z1222⟩,(R Z2582 u18 18),Z3864,Z5283⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z5762 u106 106),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1799,Z7705,Z1799,Z1799⟩,(R Z2877 u127 127),Z4423⟩,⟨⟨(R Z651 u73 73),Z6344,(R Z651 u73 73),(R Z651 u73 73)⟩,(R u7 Z1993 7),(R u126 Z3303 126),(R (R Z4909 u78 78) u84 84)⟩,⟨⟨Z1049,(R (R (R Z6843 u28 28) u92 92) u104 104),Z1049,Z1049⟩,Z2339,Z3633,(R Z5125 u84 84)⟩,⟨⟨(R (R Z1471 u31 31) u61 61),(R (R Z7359 u28 28) u92 92),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,Z2643,Z3886,(R Z5542 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5593,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1603 u127 127),Z7461,(R Z1603 u127 127),(R Z1603 u127 127)⟩,Z2669,(R Z4108 u78 78)⟩,⟨⟨(R u7 Z335 7),Z5828,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1833,(R (R Z7746 u28 28) u92 92),Z1833,Z1833⟩,(R u121 Z2961 121),Z4480⟩,⟨⟨(R u71 Z748 71),(R Z6500 u31 31),(R u71 Z748 71),(R u71 Z748 71)⟩,(R Z2159 u10 10),Z3380,(R Z4977 u78 78)⟩,⟨⟨(R u82 Z1108 82),Z6976,(R u82 Z1108 82),(R u82 Z1108 82)⟩,Z2438,Z3735,(R Z5178 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5638,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u1 Z1672 1),(R (R (R Z7588 u28 28) u31 31) u92 92),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u120 Z2709 120),(R Z4168 u84 84)⟩,⟨⟨(R u1 Z398 1),Z6172,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1867 u104 104),(R (R Z7766 u28 28) u92 92),(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R u121 (R u91 Z3060 91) 121),(R Z4582 u106 106)⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R Z6588 u31 31),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,Z2238,Z3452,(R (R Z5015 u78 78) u106 106)⟩,⟨⟨(R u71 Z1171 71),Z7187,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u57 Z2518 57),Z3805,Z5243⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5683,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1741,(R (R Z7650 u28 28) u92 92),Z1741,Z1741⟩,(R u62 Z2777 62),(R Z4383 u106 106)⟩,⟨⟨Z602,(R (R Z6256 u28 28) u92 92),Z602,Z602⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),Z7831,(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,(R u62 Z3192 62),Z4636⟩,⟨⟨(R u91 Z961 91),Z6704,(R u91 Z961 91),(R u91 Z961 91)⟩,(R u76 Z2288 76),Z3550,(R Z5052 u78 78)⟩,⟨⟨(R Z1229 u84 84),Z7269,(R Z1229 u84 84),(R Z1229 u84 84)⟩,Z2589,Z3874,Z5290⟩⟩,⟨⟨⟨(R u71 Z318 71),(R Z5777 u106 106),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1815,Z7715,Z1815,Z1815⟩,(R u120 Z2922 120),Z4436⟩,⟨⟨Z676,(R (R Z6412 u28 28) u92 92),Z676,Z676⟩,(R u71 Z2016 71),Z3320,(R (R Z4916 u78 78) u84 84)⟩,⟨⟨Z1058,Z6863,Z1058,Z1058⟩,Z2346,Z3647,(R Z5132 u84 84)⟩,⟨⟨(R (R Z1495 u89 89) u94 94),Z7382,(R (R Z1495 u89 89) u94 94),(R (R Z1495 u89 89) u94 94)⟩,Z2647,(R Z4053 u78 78),Z5551⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5609 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1630 u31 31) u64 64),(R Z7469 u104 104),(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩,Z2676,(R Z4124 u84 84)⟩,⟨⟨(R u7 Z340 7),Z5858,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1837,(R (R Z7752 u28 28) u92 92),Z1837,Z1837⟩,(R u62 (R u57 Z2971 57) 62),Z4495⟩,⟨⟨Z758,Z6528,Z758,Z758⟩,Z2198,Z3386,(R Z4983 u78 78)⟩,⟨⟨(R u7 Z1132 7),(R (R Z6999 u28 28) u92 92),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R Z2451 u112 112) u127 127),Z3741,(R Z5188 u84 84)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5648,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u65 Z1695 65),(R (R (R Z7592 u28 28) u92 92) u104 104),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2729,(R Z4184 u84 84)⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R (R Z6196 u28 28) u92 92),(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨(R Z1893 u38 38),Z7802,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R (R Z3094 u28 28) u64 64),Z4602⟩,⟨⟨(R u65 Z856 65),Z6632,(R u65 Z856 65),(R u65 Z856 65)⟩,Z2242,Z3471,(R Z5021 u78 78)⟩,⟨⟨Z1182,(R Z7197 u104 104),Z1182,Z1182⟩,(R u121 Z2542 121),Z3830,Z5253⟩⟩,⟨⟨⟨(R Z269 u38 38),Z5696,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1765,Z7676,Z1765,Z1765⟩,(R u63 Z2836 63),Z4400⟩,⟨⟨Z615,Z6292,Z615,Z615⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),Z7839,(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,(R u126 Z3198 126),Z4676⟩,⟨⟨Z980,(R (R Z6783 u28 28) u92 92),Z980,Z980⟩,(R Z2316 u61 61),Z3613,(R Z5107 u84 84)⟩,⟨⟨(R (R u91 (R Z1388 u89 89) 91) u92 92),Z7300,(R (R u91 (R Z1388 u89 89) 91) u92 92),(R (R u91 (R Z1388 u89 89) 91) u92 92)⟩,Z2613,Z3878,Z5513⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5791,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1819,Z7727,Z1819,Z1819⟩,(R u120 (R (R Z2930 u104 104) u118 118) 120),Z4446⟩,⟨⟨(R u7 Z710 7),(R Z6432 u104 104),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u71 Z2022 71),Z3328,(R Z4925 u78 78)⟩,⟨⟨Z1072,Z6867,Z1072,Z1072⟩,(R u62 Z2354 62),Z3663,(R (R Z5148 u84 84) u106 106)⟩,⟨⟨(R u62 Z1509 62),(R (R Z7413 u28 28) u92 92),(R u62 Z1509 62),(R u62 Z1509 62)⟩,Z2652,(R Z4074 u78 78),Z5560⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),(R Z5615 u106 106),(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨(R (R Z1653 u92 92) u94 94),(R Z7479 u104 104),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,Z2686,(R Z4140 u84 84)⟩,⟨⟨(R u7 Z344 7),Z6016,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1848,(R (R Z7757 u28 28) u92 92),Z1848,Z1848⟩,(R u57 Z3021 57),Z4508⟩,⟨⟨(R u48 Z774 48),(R (R (R Z6552 u28 28) u92 92) u104 104),(R u48 Z774 48),(R u48 Z774 48)⟩,Z2217,Z3424,(R Z4989 u78 78)⟩,⟨⟨(R u7 Z1145 7),Z7018,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u48 Z2461 48),Z3762,Z5229⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z5668 u106 106),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u65 Z1703 65),(R (R Z7596 u28 28) u92 92),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2743 u61 61),Z4208⟩,⟨⟨(R u76 (R u74 Z573 74) 76),Z6212,(R u76 (R u74 Z573 74) 76),(R u76 (R u74 Z573 74) 76)⟩,⟨(R u102 Z1899 102),Z7822,(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R (R Z3119 u92 92) u122 122),Z4608⟩,⟨⟨(R (R u82 (R Z913 u66 66) 82) u84 84),Z6652,(R (R u82 (R Z913 u66 66) 82) u84 84),(R (R u82 (R Z913 u66 66) 82) u84 84)⟩,(R u48 Z2248 48),Z3512,(R Z5030 u78 78)⟩,⟨⟨(R Z1206 u56 56),Z7237,(R Z1206 u56 56),(R Z1206 u56 56)⟩,(R u121 Z2550 121),Z3860,(R Z5273 u106 106)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u78 78),(R Z5755 u106 106),(R (R Z294 u66 66) u78 78),(R (R Z294 u66 66) u78 78)⟩,⟨Z1791,(R (R Z7693 u28 28) u92 92),Z1791,Z1791⟩,(R u120 Z2854 120),Z4408⟩,⟨⟨Z641,Z6324,Z641,Z641⟩,⟨(R u7 Z1986 7),(R Z7846 u104 104),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),Z4704⟩,⟨⟨Z1032,(R (R Z6829 u28 28) u92 92),Z1032,Z1032⟩,Z2325,Z3618,(R (R Z5117 u84 84) u106 106)⟩,⟨⟨(R u91 (R Z1393 u89 89) 91),Z7340,(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,Z2630,Z3882,Z5526⟩⟩,⟨⟨⟨(R u71 Z327 71),Z5803,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1824,(R (R (R Z7735 u28 28) u31 31) u92 92),Z1824,Z1824⟩,(R u57 Z2945 57),Z4454⟩,⟨⟨(R u7 Z723 7),(R Z6460 u31 31),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u57 Z2086 57),Z3352,(R Z4931 u78 78)⟩,⟨⟨Z1076,Z6881,Z1076,Z1076⟩,(R u62 Z2367 62),Z3696,(R (R Z5155 u84 84) u106 106)⟩,⟨⟨(R u62 Z1520 62),Z7440,(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2660,(R Z4086 u78 78),Z5572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5582,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u91 Z1585 91),(R (R Z7449 u28 28) u92 92),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2665,(R Z4103 u78 78)⟩,⟨⟨(R u71 Z332 71),Z5823,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1829,(R (R (R Z7743 u28 28) u92 92) u104 104),Z1829,Z1829⟩,(R u121 Z2956 121),(R Z4474 u106 106)⟩,⟨⟨(R u71 Z742 71),Z6484,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u121 Z2126 121),Z3372,(R (R Z4969 u78 78) u106 106)⟩,⟨⟨(R Z1102 u18 18),Z6965,(R Z1102 u18 18),(R Z1102 u18 18)⟩,(R u63 (R u48 Z2407 48) 63),Z3716,(R Z5167 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5626,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1659,Z7571,Z1659,Z1659⟩,(R u120 Z2698 120),(R Z4154 u84 84)⟩,⟨⟨(R u71 Z366 71),Z6076,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1860,(R (R Z7763 u28 28) u92 92),Z1860,Z1860⟩,(R u121 (R u91 Z3048 91) 121),(R Z4570 u106 106)⟩,⟨⟨Z811,(R Z6576 u31 31),Z811,Z811⟩,Z2230,Z3443,(R Z5000 u78 78)⟩,⟨⟨(R u71 Z1165 71),(R Z7028 u104 104),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2507,Z3780,Z5239⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5676,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1734 u38 38),(R (R (R Z7643 u28 28) u31 31) u92 92),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R Z2767 u118 118),Z4248⟩,⟨⟨(R u76 (R u74 Z587 74) 76),Z6236,(R u76 (R u74 Z587 74) 76),(R u76 (R u74 Z587 74) 76)⟩,⟨Z1914,Z7828,Z1914,Z1914⟩,(R u126 (R u121 Z3156 121) 126),Z4628⟩,⟨⟨(R Z943 u27 27),(R Z6684 u104 104),(R Z943 u27 27),(R Z943 u27 27)⟩,Z2276,Z3530,(R Z5043 u78 78)⟩,⟨⟨(R u120 Z1223 120),(R (R Z7253 u28 28) u92 92),(R u120 Z1223 120),(R u120 Z1223 120)⟩,(R Z2584 u18 18),Z3866,Z5286⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z5766 u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1805,Z7712,Z1805,Z1805⟩,(R u120 Z2909 120),Z4424⟩,⟨⟨Z654,Z6348,Z654,Z654⟩,(R u7 Z1995 7),(R u126 (R u120 Z3305 120) 126),(R (R (R Z4911 u78 78) u84 84) u106 106)⟩,⟨⟨Z1053,(R (R Z6844 u28 28) u92 92),Z1053,Z1053⟩,Z2342,Z3642,(R (R Z5128 u84 84) u106 106)⟩,⟨⟨(R Z1472 u61 61),(R (R Z7360 u28 28) u92 92),(R Z1472 u61 61),(R Z1472 u61 61)⟩,Z2644,Z3955,(R Z5545 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5594,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1606,(R Z7463 u104 104),Z1606,Z1606⟩,Z2670,(R Z4114 u78 78)⟩,⟨⟨(R u7 Z337 7),Z5830,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1834,(R (R (R Z7749 u28 28) u92 92) u104 104),Z1834,Z1834⟩,(R (R u121 (R Z2964 u89 89) 121) u122 122),Z4484⟩,⟨⟨(R u71 Z749 71),Z6508,(R u71 Z749 71),(R u71 Z749 71)⟩,Z2189,Z3382,(R Z4979 u78 78)⟩,⟨⟨(R u82 Z1114 82),Z6988,(R u82 Z1114 82),(R u82 Z1114 82)⟩,(R (R Z2448 u112 112) u127 127),Z3737,(R Z5181 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5639,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z1689 65),(R (R Z7589 u28 28) u92 92),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2716 u84 84),(R Z4172 u84 84)⟩,⟨⟨Z493,Z6176,Z493,Z493⟩,⟨Z1868,(R (R Z7767 u28 28) u92 92),Z1868,Z1868⟩,Z3071,(R Z4583 u106 106)⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R Z6592 u31 31),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,Z2239,Z3456,(R (R Z5016 u78 78) u106 106)⟩,⟨⟨(R u71 Z1172 71),(R (R Z7192 u28 28) u92 92),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u121 Z2535 121),Z3806,Z5245⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5685,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u102 Z1744 102),(R (R Z7651 u28 28) u92 92),(R u102 Z1744 102),(R u102 Z1744 102)⟩,(R u62 Z2781 62),Z4391⟩,⟨⟨Z605,(R Z6260 u31 31),Z605,Z605⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),(R Z7835 u104 104),(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,(R u62 Z3193 62),Z4643⟩,⟨⟨(R Z966 u84 84),Z6708,(R Z966 u84 84),(R Z966 u84 84)⟩,(R (R Z2289 u106 106) u112 112),Z3589,(R Z5060 u84 84)⟩,⟨⟨(R u91 Z1384 91),Z7277,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u82 Z2590 82),Z3875,Z5301⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z5781 u106 106),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1816,Z7717,Z1816,Z1816⟩,(R u120 (R (R Z2925 u104 104) u118 118) 120),Z4439⟩,⟨⟨(R Z677 u10 10),(R Z6416 u31 31),(R Z677 u10 10),(R Z677 u10 10)⟩,(R u71 Z2018 71),Z3322,(R (R Z4919 u78 78) u84 84)⟩,⟨⟨Z1060,(R Z6864 u104 104),Z1060,Z1060⟩,Z2347,Z3649,(R Z5133 u84 84)⟩,⟨⟨(R (R Z1496 u89 89) u94 94),Z7385,(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,Z2648,(R Z4055 u78 78),Z5553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5611 u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1632 u28 28) u64 64),Z7470,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,Z2680,(R Z4135 u84 84)⟩,⟨⟨(R u7 Z341 7),Z5864,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1838,(R (R Z7753 u28 28) u92 92),Z1838,Z1838⟩,Z3018,Z4496⟩,⟨⟨(R u48 Z762 48),(R (R (R Z6536 u28 28) u31 31) u92 92),(R u48 Z762 48),(R u48 Z762 48)⟩,Z2207,Z3388,(R Z4985 u78 78)⟩,⟨⟨(R u7 Z1135 7),(R (R Z7000 u28 28) u92 92),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R Z2452 u112 112) u127 127),Z3756,Z5222⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5663 u106 106),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u65 Z1698 65),(R (R Z7593 u28 28) u92 92),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2735,Z4199⟩,⟨⟨(R Z519 u27 27),(R Z6200 u31 31),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R Z1894 u38 38),(R Z7811 u104 104),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R (R Z3097 u28 28) u64 64),Z4603⟩,⟨⟨(R u90 (R u82 Z895 82) 90),(R Z6636 u104 104),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,(R u48 Z2243 48),Z3498,(R Z5023 u78 78)⟩,⟨⟨Z1193,Z7201,Z1193,Z1193⟩,(R u121 Z2544 121),Z3854,(R Z5268 u106 106)⟩⟩,⟨⟨⟨(R Z270 u38 38),Z5700,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1787,Z7684,Z1787,Z1787⟩,(R u63 Z2839 63),Z4403⟩,⟨⟨Z618,Z6304,Z618,Z618⟩,⟨Z1977,(R Z7843 u104 104),Z1977,Z1977⟩,(R u126 Z3202 126),Z4688⟩,⟨⟨Z989,(R (R Z6808 u28 28) u92 92),Z989,Z989⟩,(R Z2318 u61 61),Z3614,(R Z5109 u84 84)⟩,⟨⟨(R (R u91 (R Z1389 u89 89) 91) u92 92),Z7306,(R (R u91 (R Z1389 u89 89) 91) u92 92),(R (R u91 (R Z1389 u89 89) 91) u92 92)⟩,Z2619,Z3879,Z5515⟩⟩,⟨⟨⟨(R u71 Z324 71),Z5792,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1820,Z7729,Z1820,Z1820⟩,(R u57 Z2939 57),Z4447⟩,⟨⟨(R u7 Z714 7),Z6440,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u71 Z2023 71),Z3337,(R (R Z4927 u78 78) u106 106)⟩,⟨⟨Z1073,(R Z6874 u104 104),Z1073,Z1073⟩,(R u62 Z2358 62),Z3665,(R (R Z5151 u84 84) u106 106)⟩,⟨⟨(R u62 Z1510 62),(R (R Z7424 u28 28) u92 92),(R u62 Z1510 62),(R u62 Z1510 62)⟩,Z2656,(R Z4076 u78 78),Z5561⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5619,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1654 u92 92) u94 94),(R Z7480 u104 104),(R (R Z1654 u92 92) u94 94),(R (R Z1654 u92 92) u94 94)⟩,(R u120 Z2693 120),(R Z4142 u84 84)⟩,⟨⟨(R u71 Z361 71),Z6036,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1852,(R (R (R Z7759 u28 28) u92 92) u104 104),Z1852,Z1852⟩,(R u63 (R u57 Z3029 57) 63),(R Z4554 u106 106)⟩,⟨⟨(R Z779 u12 12),(R (R Z6560 u28 28) u92 92),(R Z779 u12 12),(R Z779 u12 12)⟩,Z2220,Z3425,(R (R Z4992 u78 78) u106 106)⟩,⟨⟨(R u7 Z1148 7),Z7020,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u48 Z2463 48),Z3763,Z5233⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),(R Z5670 u106 106),(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨(R u65 Z1704 65),(R (R Z7633 u28 28) u92 92),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2744 u61 61),(R Z4215 u106 106)⟩,⟨⟨(R u76 (R u74 Z574 74) 76),(R Z6216 u104 104),(R u76 (R u74 Z574 74) 76),(R u76 (R u74 Z574 74) 76)⟩,⟨(R u102 Z1902 102),(R Z7823 u104 104),(R u102 Z1902 102),(R u102 Z1902 102)⟩,(R (R Z3120 u92 92) u122 122),Z4614⟩,⟨⟨Z917,(R Z6656 u104 104),Z917,Z917⟩,(R u48 Z2253 48),Z3519,(R Z5031 u78 78)⟩,⟨⟨(R Z1207 u56 56),Z7241,(R Z1207 u56 56),(R Z1207 u56 56)⟩,(R u121 Z2551 121),Z3861,(R Z5275 u106 106)⟩⟩,⟨⟨⟨(R u7 Z302 7),(R Z5756 u106 106),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1793,(R (R Z7694 u28 28) u92 92),Z1793,Z1793⟩,(R u120 Z2855 120),Z4415⟩,⟨⟨(R (R Z646 u73 73) u78 78),Z6328,(R (R Z646 u73 73) u78 78),(R (R Z646 u73 73) u78 78)⟩,⟨(R u7 Z1987 7),(R Z7847 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),Z4716⟩,⟨⟨Z1038,(R (R (R Z6839 u28 28) u31 31) u92 92),Z1038,Z1038⟩,Z2332,Z3619,(R Z5118 u84 84)⟩,⟨⟨Z1447,Z7342,Z1447,Z1447⟩,Z2632,Z3883,Z5527⟩⟩,⟨⟨⟨(R u71 Z328 71),Z5805,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1825,(R (R (R Z7737 u28 28) u31 31) u92 92),Z1825,Z1825⟩,(R u57 Z2946 57),Z4455⟩,⟨⟨(R u71 Z733 71),Z6464,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u57 Z2089 57),Z3353,(R Z4932 u78 78)⟩,⟨⟨Z1079,Z6902,Z1079,Z1079⟩,(R u126 (R u102 Z2382 102) 126),Z3707,(R Z5159 u84 84)⟩,⟨⟨(R u91 Z1580 91),Z7441,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2661,(R Z4091 u78 78),Z5573⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18910 ok18910)
