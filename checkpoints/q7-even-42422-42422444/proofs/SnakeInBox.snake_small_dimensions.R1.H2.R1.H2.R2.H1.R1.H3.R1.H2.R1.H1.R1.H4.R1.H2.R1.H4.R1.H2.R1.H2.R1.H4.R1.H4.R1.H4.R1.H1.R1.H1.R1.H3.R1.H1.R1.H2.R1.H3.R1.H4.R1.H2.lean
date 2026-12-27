import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s34041 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375461) (lf 972886383511928902) (lf 90117)) (node (lf 6375596055) (lf 8412580072309605793816) (lf 6375596055) (lf 6375596055)) (node (lf 140200551833775) (lf 1144046260170129480) (lf 140200551833775) (lf 140200551833775)) (node (lf 15906676933) (lf 7305649320498383061004) (lf 15906676933) (lf 15906676933))) (node (node (lf 7379382255801213173892) (lf 1026906483658555403) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15369281669) (lf 1053954473460334620) (lf 15369281669) (lf 15369281669)) (node (lf 1646665) (lf 1117024664687673456) (lf 1646665) (lf 1646665)) (node (lf 140203907735759) (lf 6494019607249497178132) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 11879587985) (lf 119859652853771) (lf 11879587985) (lf 11879587985)) (node (lf 97318390243469) (lf 1144040760732860460) (lf 97318390243469) (lf 97318390243469)) (node (lf 1062962225558880396) (lf 7969624018563054534664) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 140204310388927) (lf 828750302701420570) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10330573015638421454868) (lf 17047437323) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 101167217918116) (lf 1080983769551077430) (lf 101167217918116) (lf 101167217918116)) (node (lf 1777753) (lf 7231916385199915925512) (lf 1777753) (lf 1777753)) (node (lf 3490077) (lf 7674737337554715590692) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1138823) (lf 3252619) (lf 7674737355146901635140) (lf 1138823)) (node (lf 18143888220177) (lf 119856968679448) (lf 18143888220177) (lf 18143888220177)) (node (lf 869299194036617376) (lf 1144046260438564940) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 135805726941351) (lf 7969786150348663422988) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 112709673787525) (lf 119858311290924) (lf 112709673787525) (lf 112709673787525)) (node (lf 12282355879) (lf 9150620974244193681436) (lf 12282355879) (lf 12282355879)) (node (lf 13490512069) (lf 93467883945996) (lf 13490512069) (lf 13490512069)) (node (lf 62129856716849) (lf 7969885233938512265236) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7748434236364146507923) (lf 119860189790219) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819243183) (lf 1144019870548492340) (lf 12819243183) (lf 12819243183)) (node (lf 16040730831) (lf 6051207670890045292552) (lf 16040730831) (lf 16040730831)) (node (lf 17248952513) (lf 7674755346455666966554) (lf 17248952513) (lf 17248952513))) (node (node (lf 119307280490633) (lf 1117019160485757030) (lf 119307280490633) (lf 119307280490633)) (node (lf 9076653869361651925158) (lf 1144024269400375360) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122060489244874) (lf 7969849198544423469064) (lf 122060489244874) (lf 122060489244874)) (node (lf 3244331) (lf 7453376409769309945894) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2483134469) (lf 112159246352395) (lf 8781623065464292442182) (lf 2483134469)) (node (lf 12953329817) (lf 1053968766843273240) (lf 12953329817) (lf 12953329817)) (node (lf 14161633475) (lf 1117024657037197398) (lf 14161633475) (lf 14161633475)) (node (lf 131407546245347) (lf 8781623033578455236620) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 1187979) (lf 98965106901044) (lf 1187979) (lf 1187979)) (node (lf 1515685) (lf 7527091331768779194412) (lf 1515685) (lf 1515685)) (node (lf 129206375243971) (lf 107762877497376) (lf 129206375243971) (lf 129206375243971)) (node (lf 9445818464107209818288) (lf 7969732112650693017622) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12147957909) (lf 1026932871938015243) (lf 12147957909) (lf 12147957909)) (node (lf 11879702701) (lf 1080983769416859700) (lf 11879702701) (lf 11879702701)) (node (lf 14027448521) (lf 6125039683181291503624) (lf 14027448521) (lf 14027448521)) (node (lf 3227913) (lf 8191147090228696973344) (lf 3227913) (lf 3227913))) (node (node (lf 14698127515) (lf 702645110525100056) (lf 14698127515) (lf 14698127515)) (node (lf 136902151184565) (lf 139652608032832) (lf 136902151184565) (lf 136902151184565)) (node (lf 14967054545) (lf 8781587002582412951560) (lf 14967054545) (lf 14967054545)) (node (lf 3424567) (lf 7969885246033140170794) (lf 3424567) (lf 3424567)))) (node (node (node (lf 73735) (lf 119856968171531) (lf 73735) (lf 73735)) (node (lf 55528894275619) (lf 7527082315773431414812) (lf 55528894275619) (lf 55528894275619)) (node (lf 13758931077) (lf 139654084640880) (lf 13758931077) (lf 13758931077)) (node (lf 15906726093) (lf 828750302298767380) (lf 15906726093) (lf 15906726093))) (node (node (lf 1140957193) (lf 139650057461812) (lf 1140957193) (lf 1140957193)) (node (lf 129204361715875) (lf 981896880496148524) (lf 129204361715875) (lf 129204361715875)) (node (lf 1495239061920104460) (lf 114362363281476) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 25233924184) (lf 1071957876451164182) (lf 25233924184) (lf 25233924184))) (node (node (lf 6715326495144419672198) (lf 125358956118023) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1482931) (lf 7379562420672666271798) (lf 1482931) (lf 1482931)) (node (lf 14564352149) (lf 7969732104954111623176) (lf 14564352149) (lf 14564352149)) (node (lf 3293461) (lf 8191327234213792120864) (lf 3293461) (lf 3293461))) (node (node (lf 88521223397517) (lf 7379508360984463310872) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738356211759) (lf 1117002666804428872) (lf 35738356211759) (lf 35738356211759)) (node (lf 15772459235) (lf 7231799293808627335180) (lf 15772459235) (lf 15772459235)) (node (lf 3457353) (lf 8191246178216592326704) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 155659) (lf 3506533) (lf 972891881070067792) (lf 155659)) (node (lf 12819112095) (lf 7527172385566955733016) (lf 12819112095) (lf 12819112095)) (node (lf 35738356162593) (lf 139651667640396) (lf 35738356162593) (lf 35738356162593)) (node (lf 1892455) (lf 7969741114352389636108) (lf 1892455) (lf 1892455))) (node (node (lf 352267) (lf 139648446816284) (lf 352267) (lf 352267)) (node (lf 125906229436549) (lf 1116978477548617756) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933703852103) (lf 81372987424776) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407411994799) (lf 7674638249566820237332) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1543675923) (lf 1035933476472012864) (lf 1543675923) (lf 1543675923)) (node (lf 1062946280693907620) (lf 1144050656337657900) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5436465223) (lf 6051198663690790535176) (lf 5436465223) (lf 5436465223)) (node (lf 1153061708850118846) (lf 7305658335394219212826) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 88520954929301) (lf 128658162376804) (lf 88520954929301) (lf 88520954929301)) (node (lf 1499191) (lf 8855464076158700388406) (lf 1499191) (lf 1499191)) (node (lf 66526426767385) (lf 7969786148149640167432) (lf 66526426767385) (lf 66526426767385)) (node (lf 3244321) (lf 8191327236412815376420) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1204363) (lf 3449251) (lf 7969903274725300846660) (lf 1204363)) (node (lf 10625473221738958618640) (lf 1116976278525362200) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1153027619828400288) (lf 15705260118) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1892581) (lf 936849886958714892) (lf 1892581) (lf 1892581))) (node (node (lf 95118293049477) (lf 128654403534859) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879637157) (lf 139653681479708) (lf 11879637157) (lf 11879637157)) (node (lf 114912455598217) (lf 111060070252556) (lf 114912455598217) (lf 114912455598217)) (node (lf 16175194349) (lf 8191327227616722354196) (lf 16175194349) (lf 16175194349))) (node (node (lf 15944596496389) (lf 1035937874518523976) (lf 15944596496389) (lf 15944596496389)) (node (lf 16040452267) (lf 8855337974269622157364) (lf 16040452267) (lf 16040452267)) (node (lf 14966972615) (lf 7231799291609604079624) (lf 14966972615) (lf 14966972615)) (node (lf 3195139) (lf 7674584212968361459744) (lf 3195139) (lf 3195139))) (node (node (lf 6789122479188201341064) (lf 139653412601867) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9076653868811560468630) (lf 1144026468423663680) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826911) (lf 7969876220142187741192) (lf 1826911) (lf 1826911)) (node (lf 3457325) (lf 7969930279830390702118) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630814725) (lf 15704580107) (lf 8191327260602071187536) (lf 4630814725)) (node (lf 2617548835) (lf 1117021360649863192) (lf 2617548835) (lf 2617548835)) (node (lf 55530236715075) (lf 128658163056740) (lf 55530236715075) (lf 55530236715075)) (node (lf 130307900137643) (lf 6493929535256949604372) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1695889) (lf 119858848161844) (lf 1695889) (lf 1695889)) (node (lf 1515657) (lf 9150404810258172526636) (lf 1515657) (lf 1515657)) (node (lf 129207314768067) (lf 111061680865316) (lf 129207314768067) (lf 129207314768067)) (node (lf 1859795) (lf 7969741119849947774998) (lf 1859795) (lf 1859795))) (node (node (lf 12147925125) (lf 1080976069815566412) (lf 12147925125) (lf 12147925125)) (node (lf 132504104607919) (lf 1053967669210677300) (lf 132504104607919) (lf 132504104607919)) (node (lf 14027432081) (lf 7305631303900850290696) (lf 14027432081) (lf 14027432081)) (node (lf 3195149) (lf 936849888300892192) (lf 3195149) (lf 3195149))) (node (node (lf 8043492070650799079562) (lf 9150287705672744402968) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16711688377) (lf 1053968769527627840) (lf 16711688377) (lf 16711688377)) (node (lf 14966988961) (lf 5903624713299868942348) (lf 14966988961) (lf 14966988961)) (node (lf 3408193) (lf 909828291610361904) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1122439) (lf 128653062103064) (lf 1122439) (lf 1122439)) (node (lf 10773348923200854310916) (lf 981884784794320924) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 47833655337027) (lf 1144040764490956900) (lf 47833655337027) (lf 47833655337027)) (node (lf 16175177901) (lf 7969714097152671875092) (lf 16175177901) (lf 16175177901))) (node (node (lf 2214731785) (lf 100064618528822) (lf 2214731785) (lf 2214731785)) (node (lf 1417261) (lf 1116987273641639980) (lf 1417261) (lf 1417261)) (node (lf 130306155323595) (lf 5534653800828964536328) (lf 130306155323595) (lf 130306155323595)) (node (lf 16712130745) (lf 7453367393773962166294) (lf 16712130745) (lf 16712130745))) (node (node (lf 819742003734659206) (lf 126458468032614) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12282388643) (lf 9150449851752004452406) (lf 12282388643) (lf 12282388643)) (node (lf 14497235092) (lf 7231871349203642138632) (lf 14497235092) (lf 14497235092)) (node (lf 3277079) (lf 7453250307880231714852) (lf 3277079) (lf 3277079))) (node (node (lf 87971467575444) (lf 8412526029114077249560) (lf 87971467575444) (lf 87971467575444)) (node (lf 12953575599) (lf 128657491820616) (lf 12953575599) (lf 12953575599)) (node (lf 15504007363) (lf 7969669056758351577100) (lf 15504007363) (lf 15504007363)) (node (lf 3440973) (lf 8781623053369664536624) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 548883) (lf 3285391) (lf 1071978769453793374) (lf 548883)) (node (lf 14966579355) (lf 9150485864056349065240) (lf 14966579355) (lf 14966579355)) (node (lf 175926222913568) (lf 139652608131148) (lf 175926222913568) (lf 175926222913568)) (node (lf 16040911075) (lf 7305676342096147333132) (lf 16040911075) (lf 16040911075))) (node (node (lf 1400971) (lf 819749699241558060) (lf 1400971) (lf 1400971)) (node (lf 56628540203047) (lf 128657491460124) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535120437257) (lf 108860778528776) (lf 44535120437257) (lf 44535120437257)) (node (lf 140203773452463) (lf 972878684514615316) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10403094675) (lf 1080969472745799744) (lf 10403094675) (lf 10403094675)) (node (lf 3288719403) (lf 8855256909476329340980) (lf 3288719403) (lf 3288719403)) (node (lf 6375989323) (lf 7231790284410349322248) (lf 6375989323) (lf 6375989323)) (node (lf 17249067257) (lf 7453277323980437848090) (lf 17249067257) (lf 17249067257))) (node (node (lf 88520954929289) (lf 1117018060974129252) (lf 88520954929289) (lf 88520954929289)) (node (lf 170428463505430) (lf 1117021362663129142) (lf 170428463505430) (lf 170428463505430)) (node (lf 14564270233) (lf 891813890416492552) (lf 14564270233) (lf 14564270233)) (node (lf 3309861) (lf 891813892429758502) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597587) (lf 3187075) (lf 7674755370644922777670) (lf 1597587)) (node (lf 12953329823) (lf 128657491427352) (lf 12953329823) (lf 12953329823)) (node (lf 5033746499) (lf 128658162090070) (lf 5033746499) (lf 5033746499)) (node (lf 1892553) (lf 7674728317161321299980) (lf 1892553) (lf 1892553))) (node (node (lf 6346382602072256233604) (lf 1116987273641295883) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12416589991) (lf 7379508371979579588652) (lf 12416589991) (lf 12416589991)) (node (lf 14027399305) (lf 12349243412) (lf 14027399305) (lf 14027399305)) (node (lf 16175194289) (lf 7231844335302459260950) (lf 16175194289) (lf 16175194289))) (node (node (lf 86321931657363) (lf 1080973870792310856) (lf 86321931657363) (lf 86321931657363)) (node (lf 1450033) (lf 1053954475070947380) (lf 1450033) (lf 1450033)) (node (lf 44535523156041) (lf 7969669054559328321544) (lf 44535523156041) (lf 44535523156041)) (node (lf 3318163) (lf 7305658338692754096160) (lf 3318163) (lf 3318163))) (node (node (lf 7969822190145161576584) (lf 136355146301451) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12953526455) (lf 1080969471202082880) (lf 12953526455) (lf 12953526455)) (node (lf 14967070927) (lf 7674737322161552801800) (lf 14967070927) (lf 14967070927)) (node (lf 3309873) (lf 7305703380186586021930) (lf 3309873) (lf 3309873)))) (node (node (node (lf 10000375941) (lf 810731504870522904) (lf 10000375941) (lf 10000375941)) (node (lf 12013838499) (lf 1144050654995480600) (lf 12013838499) (lf 12013838499)) (node (lf 13490495683) (lf 128658297274470) (lf 13490495683) (lf 13490495683)) (node (lf 129207851638955) (lf 7674521155976508391444) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1302663) (lf 128654940471307) (lf 1302663) (lf 1302663)) (node (lf 10994466657705893576714) (lf 981890283426283564) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8634058123378647646346) (lf 111062083518506) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 17114800375) (lf 7305703369191469744150) (lf 17114800375) (lf 17114800375))) (node (node (lf 47830836387863) (lf 125353386082390) (lf 47830836387863) (lf 47830836387863)) (node (lf 106114751766673) (lf 8855473082258443518004) (lf 106114751766673) (lf 106114751766673)) (node (lf 16174948497) (lf 8191075019440519381000) (lf 16174948497) (lf 16174948497)) (node (lf 3162383) (lf 7969876233336327274528) (lf 3162383) (lf 3162383))) (node (node (lf 15944730714125) (lf 774702704563159064) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819194011) (lf 139653681774656) (lf 12819194011) (lf 12819194011)) (node (lf 17248755873) (lf 7231790286609372577804) (lf 17248755873) (lf 17248755873)) (node (lf 3547567) (lf 7969849220534656024624) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1122313) (lf 139648178380824) (lf 1122313) (lf 1122313)) (node (lf 15369281699) (lf 864776896133988380) (lf 15369281699) (lf 15369281699)) (node (lf 56630687899719) (lf 1144046262049177700) (lf 56630687899719) (lf 56630687899719)) (node (lf 8855504637150434525356) (lf 6493992585651732906004) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 5436088337) (lf 128655075401782) (lf 5436088337) (lf 5436088337)) (node (lf 26941055082509) (lf 128657491591212) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886871693) (lf 6124949611188743929864) (lf 130305886871693) (lf 130305886871693)) (node (lf 2105581) (lf 7453376400973216923670) (lf 2105581) (lf 2105581))) (node (node (lf 48929945346069) (lf 131956026171504) (lf 48929945346069) (lf 48929945346069)) (node (lf 1482805) (lf 1144024268729286710) (lf 1482805) (lf 1482805)) (node (lf 52232775721031) (lf 8191102041038283653128) (lf 52232775721031) (lf 52232775721031)) (node (lf 3490073) (lf 7969786163542802956324) (lf 3490073) (lf 3490073))) (node (node (lf 2214846491) (lf 1144013271599579160) (lf 2214846491) (lf 2214846491)) (node (lf 140200686117047) (lf 1053967670552854600) (lf 140200686117047) (lf 140200686117047)) (node (lf 8634112179769926238370) (lf 7453178237092054122508) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3178833) (lf 972881985465417790) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1138821) (lf 3441009) (lf 7969885257028256448574) (lf 1138821)) (node (lf 1318945) (lf 8412634115505134338072) (lf 1318945) (lf 1318945)) (node (lf 141300197744817) (lf 1144040762880344140) (lf 141300197744817) (lf 141300197744817)) (node (lf 16577781959) (lf 8781415867995595816972) (lf 16577781959) (lf 16577781959))) (node (node (lf 80999653353768227677749252) (lf 918828891043889196) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 10847144912193109417990) (lf 1053967667600064540) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12101424440460528091144) (lf 81373255860236) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 9372026984762365821102) (lf 7674728321559367811092) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 12013723795) (lf 918844284206678088) (lf 12013723795) (lf 12013723795)) (node (lf 4228243495) (lf 981890283963154484) (lf 4228243495) (lf 4228243495)) (node (lf 7449862223) (lf 8191020976244990836744) (lf 7449862223) (lf 7449862223)) (node (lf 17249018097) (lf 7305793443383040573466) (lf 17249018097) (lf 17249018097))) (node (node (lf 119309428007063) (lf 139653278367755) (lf 119309428007063) (lf 119309428007063)) (node (lf 135802505339063) (lf 900825484362317888) (lf 135802505339063) (lf 135802505339063)) (node (lf 16711884953) (lf 999900281473581064) (lf 16711884953) (lf 16711884953)) (node (lf 3309863) (lf 7305793449980110340134) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1409359877) (lf 83571943604235) (lf 7969930297422576746566) (lf 1409359877)) (node (lf 106113677893777) (lf 8486529178191163850776) (lf 106113677893777) (lf 106113677893777)) (node (lf 15235326147) (lf 139653412601942) (lf 15235326147) (lf 15235326147)) (node (lf 2040049) (lf 7969885229540465754124) (lf 2040049) (lf 2040049))) (node (node (lf 7527046286980775231620) (lf 864790088797028363) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1368201) (lf 8855247897879028072492) (lf 1368201) (lf 1368201)) (node (lf 113813212455107) (lf 114359276273686) (lf 113813212455107) (lf 113813212455107)) (node (lf 132507057660081) (lf 6272631657866327261206) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12147925139) (lf 139651399606344) (lf 12147925139) (lf 12147925139)) (node (lf 62126769446929) (lf 1080962874132316212) (lf 62126769446929) (lf 62126769446929)) (node (lf 12396576851988690042896) (lf 828747002958528520) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3514795) (lf 7231916398394055458848) (lf 3514795) (lf 3514795))) (node (node (lf 1270031589404983306) (lf 139654083960944) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 16711622839) (lf 1035947773948379200) (lf 16711622839) (lf 16711622839)) (node (lf 17114587295) (lf 7969903241739952013320) (lf 17114587295) (lf 17114587295)) (node (lf 3473717) (lf 7674728333653995716650) (lf 3473717) (lf 3473717)))) (node (node (node (lf 13221666949) (lf 900803497418096664) (lf 13221666949) (lf 13221666949)) (node (lf 15235113123) (lf 1053936881274028060) (lf 15235113123) (lf 15235113123)) (node (lf 13758963909) (lf 131957100593264) (lf 13758963909) (lf 13758963909)) (node (lf 1062978719843958954) (lf 7305604288900155785236) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1695903) (lf 1116991672695062580) (lf 1695903) (lf 1695903)) (node (lf 11611234467) (lf 1053952275510788140) (lf 11611234467) (lf 11611234467)) (node (lf 44535388921869) (lf 13960151120) (lf 44535388921869) (lf 44535388921869)) (node (lf 17114783927) (lf 891813891356016662) (lf 17114783927) (lf 17114783927))) (node (node (lf 84022336846697872777953286) (lf 131950455947350) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16174686353) (lf 1117021362528911412) (lf 16174686353) (lf 16174686353)) (node (lf 1728659) (lf 828752500516749320) (lf 1728659) (lf 1728659)) (node (lf 3293455) (lf 7969885240535582031904) (lf 3293455) (lf 3293455))) (node (node (lf 1279039888305635340) (lf 8855211858086892765208) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12752076954) (lf 1144026468960534600) (lf 12752076954) (lf 12752076954)) (node (lf 140752388292768) (lf 6051207673089068548108) (lf 140752388292768) (lf 140752388292768)) (node (lf 3227975) (lf 8191237171017337569328) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9740205138888510980100) (lf 819740903148535836) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11611185285) (lf 9150485866255372320796) (lf 11611185285) (lf 11611185285)) (node (lf 8486430125394151096454) (lf 139653682085990) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13503521126143398363182) (lf 7231871355800711905300) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 11879456909) (lf 918839886160166976) (lf 11879456909) (lf 11879456909)) (node (lf 97318390292645) (lf 1053967668673806380) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886822541) (lf 7231754255613330292744) (lf 130305886822541) (lf 130305886822541)) (node (lf 141304358887647) (lf 7674755344256643710998) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 18143619751945) (lf 136354072682616) (lf 18143619751945) (lf 18143619751945)) (node (lf 169328347742228) (lf 128655074967606) (lf 169328347742228) (lf 169328347742228)) (node (lf 1540282755513507910) (lf 7305676339897124077576) (lf 1540282755513507910) (lf 1540282755513507910)) (node (lf 3293467) (lf 7305766427282834440228) (lf 3293467) (lf 3293467))) (node (node (lf 2080595991) (lf 1144014371111223320) (lf 2080595991) (lf 2080595991)) (node (lf 12819292319) (lf 1080992566852059208) (lf 12819292319) (lf 12819292319)) (node (lf 195719848296484) (lf 7674566187574735667212) (lf 195719848296484) (lf 195719848296484)) (node (lf 3162463) (lf 972885284000301124) (lf 3162463) (lf 3162463)))))) (node (node (node (node (node (lf 155653) (lf 3391845) (lf 999907981276201030) (lf 155653)) (node (lf 6375858207) (lf 1053947876122034200) (lf 6375858207) (lf 6375858207)) (node (lf 140200551833759) (lf 1144050658216706120) (lf 140200551833759) (lf 140200551833759)) (node (lf 15906676901) (lf 7969732107153134878732) (lf 15906676901) (lf 15906676901))) (node (node (lf 1138699) (lf 128653330538524) (lf 1138699) (lf 1138699)) (node (lf 99517413499013) (lf 1144026466007744540) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120453701) (lf 139654084771952) (lf 44535120453701) (lf 44535120453701)) (node (lf 140203907735727) (lf 7231916391796985692180) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14027071633) (lf 1026926277217255488) (lf 14027071633) (lf 14027071633)) (node (lf 130304007577741) (lf 1117021361992040492) (lf 130304007577741) (lf 130304007577741)) (node (lf 1062963875027648652) (lf 8190984947447971807240) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 140204310257855) (lf 7305631313796454940698) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10330573011789929414664) (lf 17047437451) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 101167217918100) (lf 1117012566570106934) (lf 101167217918100) (lf 101167217918100)) (node (lf 66526426882121) (lf 7305703361494888349704) (lf 66526426882121) (lf 66526426882121)) (node (lf 3522845) (lf 7969885242734605287460) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1204359) (lf 3375481) (lf 7969885260326791331908) (lf 1204359)) (node (lf 35736342732825) (lf 1026904284635775000) (lf 35736342732825) (lf 35736342732825)) (node (lf 1153027620231119024) (lf 1144050658485141580) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 9076870067985174806694) (lf 882806691430170636) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 95118293082253) (lf 1026915282100977708) (lf 95118293082253) (lf 95118293082253)) (node (lf 15503581351) (lf 1144040759659118620) (lf 15503581351) (lf 15503581351)) (node (lf 119311039013063) (lf 96766418878476) (lf 119311039013063) (lf 119311039013063)) (node (lf 202317723713616) (lf 8191246162823429537812) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1220629) (lf 119860190339144) (lf 1220629) (lf 1220629)) (node (lf 16040468655) (lf 900818887292551220) (lf 16040468655) (lf 16040468655)) (node (lf 13893198023) (lf 6124994647185017716744) (lf 13893198023) (lf 13893198023)) (node (lf 2105537) (lf 8781559990880253329434) (lf 2105537) (lf 2105537))) (node (node (lf 119309428007061) (lf 1117019159478976523) (lf 119309428007061) (lf 119309428007061)) (node (lf 9076653869361651925142) (lf 918839882871832640) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122060489244826) (lf 7305793433487435923464) (lf 122060489244826) (lf 122060489244826)) (node (lf 3309867) (lf 7674737338654227218470) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630618117) (lf 9060401163) (lf 7969930299621600002122) (lf 4630618117)) (node (lf 12953329809) (lf 9150620972045170425880) (lf 12953329809) (lf 12953329809)) (node (lf 15235375299) (lf 139654083772502) (lf 15235375299) (lf 15235375299)) (node (lf 131407546245323) (lf 5903633724897170210836) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1187975) (lf 119858847449095) (lf 1187975) (lf 1187975)) (node (lf 1351817) (lf 981884785868062764) (lf 1351817) (lf 1351817)) (node (lf 129207314784459) (lf 108862389141536) (lf 129207314784459) (lf 129207314784459)) (node (lf 2023651) (lf 828753600967917590) (lf 2023651) (lf 2023651))) (node (node (lf 99516339626117) (lf 1035940073541779532) (lf 99516339626117) (lf 99516339626117)) (node (lf 106114751783085) (lf 1117012566435889204) (lf 106114751783085) (lf 106114751783085)) (node (lf 16174948559) (lf 6493974564656153624584) (lf 16174948559) (lf 16174948559)) (node (lf 3260681) (lf 882806692772347936) (lf 3260681) (lf 3260681))) (node (node (lf 10671579283) (lf 981870490874511384) (lf 10671579283) (lf 10671579283)) (node (lf 12416622745) (lf 1053967670015983680) (lf 12416622745) (lf 12416622745)) (node (lf 17248805081) (lf 8191327221019652587528) (lf 17248805081) (lf 17248805081)) (node (lf 3522871) (lf 7674755355251759988778) (lf 3522871) (lf 3522871)))) (node (node (node (lf 188423) (lf 1026904286984699928) (lf 188423) (lf 188423)) (node (lf 55528894341157) (lf 981883685282676764) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907840311429) (lf 139654621511800) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906726061) (lf 7231844334202947633172) (lf 15906726061) (lf 15906726061))) (node (node (lf 2214731789) (lf 864791193073483830) (lf 2214731789) (lf 2214731789)) (node (lf 15772016811) (lf 1144026467081486380) (lf 15772016811) (lf 15772016811)) (node (lf 1495237412451287052) (lf 122058944790596) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 3080313) (lf 7305766419586253045782) (lf 3080313) (lf 3080313))) (node (node (lf 711652314142883974) (lf 125358956404836) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12148170915) (lf 981890284097372214) (lf 12148170915) (lf 12148170915)) (node (lf 14161584277) (lf 6272640657369000624136) (lf 14161584277) (lf 14161584277)) (node (lf 3162391) (lf 7305658340891777351716) (lf 3162391) (lf 3162391))) (node (node (lf 86322065875085) (lf 7527082313574408159256) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738356211743) (lf 139651399204936) (lf 35738356211743) (lf 35738356211743)) (node (lf 15369789635) (lf 7305586270103599759372) (lf 15369789635) (lf 15369789635)) (node (lf 3490121) (lf 7969930285327948841008) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 286731) (lf 3539301) (lf 999913478834339920) (lf 286731)) (node (lf 14966595743) (lf 981894680130682904) (lf 14966595743) (lf 14966595743)) (node (lf 175926223028272) (lf 1026940575498928204) (lf 175926223028272) (lf 175926223028272)) (node (lf 61029808136231) (lf 6494019602851450667020) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 614411) (lf 139648445939723) (lf 614411) (lf 614411)) (node (lf 8412526040113556504708) (lf 139648446414876) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120453641) (lf 90169080578056) (lf 44535120453641) (lf 44535120453641)) (node (lf 140203773485263) (lf 882806691967041556) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1812111379) (lf 128655745875975) (lf 1812111379) (lf 1812111379)) (node (lf 1062946280693907596) (lf 981884786404933684) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6376005711) (lf 6124985639985762959368) (lf 6376005711) (lf 6376005711)) (node (lf 1153061708849987774) (lf 7453232287984164061210) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 84122774184073) (lf 128658162089995) (lf 84122774184073) (lf 84122774184073)) (node (lf 34638307581975) (lf 1144039661892304950) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777865) (lf 8191147077034557440008) (lf 1777865) (lf 1777865)) (node (lf 3277089) (lf 7305703377987562766374) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1335435) (lf 3473785) (lf 7969930296323065118788) (lf 1335435)) (node (lf 10625612834976808763408) (lf 139648177979416) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 1597507) (lf 131956025983062) (lf 1597507) (lf 1597507)) (node (lf 1974503) (lf 972878683977744396) (lf 1974503) (lf 1974503))) (node (node (lf 112710479093893) (lf 1080958476085461003) (lf 112710479093893) (lf 112710479093893)) (node (lf 12416508069) (lf 9150666010240467468316) (lf 12416508069) (lf 12416508069)) (node (lf 14564270277) (lf 114358605185036) (lf 14564270277) (lf 14564270277)) (node (lf 132507192107217) (lf 7305604289999667413014) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 29139004497941) (lf 1035937872303685643) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819226791) (lf 1144024268595068980) (lf 12819226791) (lf 12819226791)) (node (lf 16040714439) (lf 7305586267904576503816) (lf 16040714439) (lf 16040714439)) (node (lf 3227907) (lf 7969732118148251156512) (lf 3227907) (lf 3227907))) (node (node (lf 7969714099905612644488) (lf 131957099724811) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 106115288719541) (lf 119859653034048) (lf 106115288719541) (lf 106115288719541)) (node (lf 1576312102153994270) (lf 8191237149027105013768) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3506477) (lf 8191291208715307974694) (lf 3506477) (lf 3506477)))) (node (node (node (lf 9463472261) (lf 17046757387) (lf 8781623070961850581072) (lf 9463472261)) (node (lf 2886000675) (lf 139653681446936) (lf 2886000675) (lf 2886000675)) (node (lf 55530505183301) (lf 1080989269525135460) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407411962059) (lf 828744804740546580) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1302667) (lf 1026919680147488820) (lf 1302667) (lf 1302667)) (node (lf 828759099600830600) (lf 1144014372453400620) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8043708269824413548682) (lf 118758262374436) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1859763) (lf 6494019608349008805910) (lf 1859763) (lf 1859763))) (node (node (lf 6641530511650192507012) (lf 1080976070084001868) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12953460909) (lf 8855464075059188760628) (lf 12953460909) (lf 12953460909)) (node (lf 132505178579089) (lf 7453205256490795139080) (lf 132505178579089) (lf 132505178579089)) (node (lf 3244301) (lf 972878685319921696) (lf 3244301) (lf 3244301))) (node (node (lf 1286173) (lf 6641602569237720039448) (lf 1286173) (lf 1286173)) (node (lf 16711622809) (lf 9150620994035402981440) (lf 16711622809) (lf 16711622809)) (node (lf 17248805025) (lf 6124985642184786214924) (lf 17248805025) (lf 17248805025)) (node (lf 3440961) (lf 936849889374634032) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1237127) (lf 1080947482513244184) (lf 1237127) (lf 1237127)) (node (lf 10773348927598900822020) (lf 8412535038512355262492) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 56629748359235) (lf 1080992568731107428) (lf 56629748359235) (lf 56629748359235)) (node (lf 15906676941) (lf 8191075026037589147668) (lf 15906676941) (lf 15906676941))) (node (node (lf 3288473609) (lf 119858982346806) (lf 3288473609) (lf 3288473609)) (node (lf 26941055131685) (lf 139649520156716) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724082829) (lf 5682227753418909384712) (lf 114912724082829) (lf 114912724082829)) (node (lf 17249018041) (lf 7674728322658879438870) (lf 17249018041) (lf 17249018041))) (node (node (lf 1253401) (lf 126458467762187) (lf 1253401) (lf 1253401)) (node (lf 12282388627) (lf 981894682143948854) (lf 12282388627) (lf 12282388627)) (node (lf 118761350267028) (lf 7305658325498614562824) (lf 118761350267028) (lf 118761350267028)) (node (lf 3293463) (lf 7969759141945038684196) (lf 3293463) (lf 3293463))) (node (node (lf 87971467575436) (lf 1053941279052169240) (lf 87971467575436) (lf 87971467575436)) (node (lf 12953575583) (lf 1080983770759037000) (lf 12953575583) (lf 12953575583)) (node (lf 15504007331) (lf 6272586616372495335436) (lf 15504007331) (lf 15504007331)) (node (lf 3457357) (lf 882809992917844030) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 548899) (lf 3309935) (lf 7305793463174249873470) (lf 548899)) (node (lf 12819095703) (lf 1144024266716020760) (lf 12819095703) (lf 12819095703)) (node (lf 106115691389089) (lf 1053967670821290060) (lf 106115691389089) (lf 106115691389089)) (node (lf 15504007367) (lf 7453250294686092181516) (lf 15504007367) (lf 15504007367))) (node (node (lf 1663115) (lf 864785690750451723) (lf 1663115) (lf 1663115)) (node (lf 10846928735012479320070) (lf 1080983767806246940) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933166948361) (lf 111059801817096) (lf 48933166948361) (lf 48933166948361)) (node (lf 9372026984762366017742) (lf 7305766418486741418004) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 12013707411) (lf 1116998269764829248) (lf 12013707411) (lf 12013707411)) (node (lf 3288719399) (lf 1144014372990271540) (lf 3288719399) (lf 3288719399)) (node (lf 7449731147) (lf 7305577260705321746440) (lf 7449731147) (lf 7449731147)) (node (lf 17249067249) (lf 891813891624452122) (lf 17249067249) (lf 17249067249))) (node (node (lf 119307817394327) (lf 1117018059967332363) (lf 119307817394327) (lf 119307817394327)) (node (lf 170427993604118) (lf 139653681692726) (lf 170427993604118) (lf 170427993604118)) (node (lf 16711884953) (lf 909828288926007304) (lf 16711884953) (lf 16711884953)) (node (lf 3162407) (lf 936849888703545382) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597603) (lf 3219847) (lf 7969903275824812474438) (lf 1597603)) (node (lf 88521223381137) (lf 1080983767537811480) (lf 88521223381137) (lf 88521223381137)) (node (lf 13356277955) (lf 1080989262411497558) (lf 13356277955) (lf 13356277955)) (node (lf 1974501) (lf 7969876222341210996748) (lf 1974501) (lf 1974501))) (node (node (lf 7526974222789667537028) (lf 139649520558124) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879637129) (lf 981883686356418604) (lf 11879637129) (lf 11879637129)) (node (lf 7969930299079227113608) (lf 114359142055956) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132507191877809) (lf 7305631311597431685142) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 99516071190675) (lf 1080973869248479243) (lf 99516071190675) (lf 99516071190675)) (node (lf 62126769446959) (lf 1144026467618357300) (lf 62126769446959) (lf 62126769446959)) (node (lf 62127843434569) (lf 8191029983444245594120) (lf 62127843434569) (lf 62127843434569)) (node (lf 3350935) (lf 7674593220167616217120) (lf 3350935) (lf 3350935))) (node (node (lf 7969822190145161560200) (lf 17047568519) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 106115288719513) (lf 1116998268757917760) (lf 106115288719513) (lf 106115288719513)) (node (lf 17114587355) (lf 7969885227341442498568) (lf 17114587355) (lf 17114587355)) (node (lf 3375413) (lf 7969786166841337839658) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11074117765) (lf 810731505138958360) (lf 11074117765) (lf 11074117765)) (node (lf 15235063971) (lf 7379472334386467536924) (lf 15235063971) (lf 15235063971)) (node (lf 13758931139) (lf 1080990369036763238) (lf 13758931139) (lf 13758931139)) (node (lf 1071986469458690250) (lf 7969669061156398088212) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1433735) (lf 128654941184052) (lf 1433735) (lf 1433735)) (node (lf 1342097980609806346) (lf 9150449846254446313516) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 8634058124478159274122) (lf 12349472816) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16712130791) (lf 7969786155846221561878) (lf 16712130791) (lf 16712130791))) (node (node (lf 47832447000599) (lf 125351037157387) (lf 47832447000599) (lf 47832447000599)) (node (lf 132504104607917) (lf 9150620987438333214772) (lf 132504104607917) (lf 132504104607917)) (node (lf 8855378520966094717072) (lf 6125057697579801018376) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3211535) (lf 8191237162221244547104) (lf 3211535) (lf 3211535))) (node (node (lf 18143888187405) (lf 981879286967664664) (lf 18143888187405) (lf 18143888187405)) (node (lf 12013887643) (lf 1144046259633258560) (lf 12013887643) (lf 12013887643)) (node (lf 17248690337) (lf 7305577262904345001996) (lf 17248690337) (lf 17248690337)) (node (lf 3195205) (lf 7305793455477668479024) (lf 3195205) (lf 3195205)))) (node (node (node (lf 40133852209157) (lf 774704906874748956) (lf 40133852209157) (lf 40133852209157)) (node (lf 125905692565667) (lf 8412580074508629049372) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217785703672605851654) (lf 1144050660095754340) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1957999) (lf 7305649324896429572116) (lf 1957999) (lf 1957999))) (node (node (lf 5436219409) (lf 1116992772206690358) (lf 5436219409) (lf 5436219409)) (node (lf 1351106279510458404) (lf 1080983768879988780) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 130306155323589) (lf 6272523563778688778248) (lf 130306155323589) (lf 130306155323589)) (node (lf 2097388) (lf 7674737329858134196246) (lf 2097388) (lf 2097388))) (node (node (lf 18143619768329) (lf 131956025982987) (lf 18143619768329) (lf 18143619768329)) (node (lf 20669964324) (lf 8412634131997808754742) (lf 20669964324) (lf 20669964324)) (node (lf 52232775720983) (lf 6494019600652427411464) (lf 52232775720983) (lf 52232775720983)) (node (lf 3522841) (lf 882806693040783396) (lf 3522841) (lf 3522841))) (node (node (lf 2214846487) (lf 981884784525885464) (lf 2214846487) (lf 2214846487)) (node (lf 140200686117039) (lf 9150611991234194735176) (lf 140200686117039) (lf 140200686117039)) (node (lf 1876069) (lf 6272613637970259607564) (lf 1876069) (lf 1876069)) (node (lf 3211601) (lf 891820490707484740) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1204357) (lf 3457393) (lf 8191246185913173721150) (lf 1204357)) (node (lf 18144022470681) (lf 1053954473191899160) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115288670369) (lf 1080992567120494668) (lf 106115288670369) (lf 106115288670369)) (node (lf 15503777959) (lf 828759097855049740) (lf 15503777959) (lf 15503777959))) (node (node (lf 81000833945388945089052676) (lf 918828887084204043) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11745419427) (lf 8855464061865049227292) (lf 11745419427) (lf 11745419427)) (node (lf 12101460473106039095304) (lf 82472767504396) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 9372026984762097385646) (lf 8191237155624174780436) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14161207443) (lf 109960223178824) (lf 14161207443) (lf 14161207443)) (node (lf 7449468967) (lf 8412580087702768582708) (lf 7449468967) (lf 7449468967)) (node (lf 14027448523) (lf 8781316786604770230280) (lf 14027448523) (lf 14027448523)) (node (lf 2105593) (lf 7453376403172240179226) (lf 2105593) (lf 2105593))) (node (node (lf 88520954912905) (lf 128658296324107) (lf 88520954912905) (lf 88520954912905)) (node (lf 135802102669463) (lf 981894682815037504) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610245066907) (lf 1071957875511640072) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326247) (lf 7674728331454972461094) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483101701) (lf 98965106622475) (lf 8191291226307494019142) (lf 2483101701)) (node (lf 10805813393) (lf 1053967667331629080) (lf 10805813393) (lf 10805813393)) (node (lf 13624729795) (lf 131957099724886) (lf 13624729795) (lf 13624729795)) (node (lf 1974473) (lf 8191246158425383026700) (lf 1974473) (lf 1974473))) (node (node (lf 385055) (lf 900818890580885556) (lf 385055) (lf 385055)) (node (lf 12416589989) (lf 9150395803058917769260) (lf 12416589989) (lf 12416589989)) (node (lf 120410416455883) (lf 118757322850326) (lf 120410416455883) (lf 120410416455883)) (node (lf 17248952529) (lf 6493992586751244533782) (lf 17248952529) (lf 17248952529))) (node (node (lf 99516339658901) (lf 139651399639112) (lf 99516339658901) (lf 99516339658901)) (node (lf 11215908654132681342992) (lf 139650057027636) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12396716465226540220432) (lf 7305604282303086018568) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 3547567) (lf 7305703374689027883040) (lf 3547567) (lf 3547567))) (node (node (lf 10671595675) (lf 139654620831864) (lf 10671595675) (lf 10671595675)) (node (lf 136901614297241) (lf 128657491755072) (lf 136901614297241) (lf 136901614297241)) (node (lf 140202699612367) (lf 8191264170624869285896) (lf 140202699612367) (lf 140202699612367)) (node (lf 3506485) (lf 7969876238833885413418) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13221798021) (lf 918817895927611416) (lf 13221798021) (lf 13221798021)) (node (lf 8338730055520019054755) (lf 8855211860285916020764) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15369576645) (lf 136355147104376) (lf 15369576645) (lf 15369576645)) (node (lf 1071985919098699946) (lf 6051252713483388846100) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1695919) (lf 1116991671687872523) (lf 1695919) (lf 1695919)) (node (lf 129204227498147) (lf 9150485875051465343020) (lf 129204227498147) (lf 129204227498147)) (node (lf 42336231399437) (lf 14497022040) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577781943) (lf 936849887629803542) (lf 16577781943) (lf 16577781943))) (node (node (lf 84023517438318590189256710) (lf 136348502523990) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 132504104607889) (lf 139653681676340) (lf 132504104607889) (lf 132504104607889)) (node (lf 14698569923) (lf 7231862342004387381256) (lf 14698569923) (lf 14698569923)) (node (lf 3326223) (lf 8191246169420499304480) (lf 3326223) (lf 3326223))) (node (node (lf 1279038238836817932) (lf 9150359763266782461976) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 11946770586) (lf 119860189904968) (lf 11946770586) (lf 11946770586)) (node (lf 140752388227232) (lf 6272568601973985820684) (lf 140752388227232) (lf 140752388227232)) (node (lf 3260743) (lf 7453376415266868084784) (lf 3260743) (lf 3260743)))) (node (node (node (lf 10268778629) (lf 900805696441352220) (lf 10268778629) (lf 10268778629)) (node (lf 15369347237) (lf 1144024266984456220) (lf 15369347237) (lf 15369347237)) (node (lf 1035937878814244998) (lf 9150666050922397696102) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1648378493358686254) (lf 7305658332095684329492) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 14026940557) (lf 105562176667712) (lf 14026940557) (lf 14026940557)) (node (lf 97318390292621) (lf 1144039661221216300) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062963875027697860) (lf 7305541231908302716936) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 141304358887615) (lf 7969930271034297679894) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 48930482233365) (lf 136354072559627) (lf 48930482233365) (lf 48930482233365)) (node (lf 101716973740181) (lf 1026940574022533174) (lf 101716973740181) (lf 101716973740181)) (node (lf 1540282755513507862) (lf 7674611221371986198536) (lf 1540282755513507862) (lf 1540282755513507862)) (node (lf 3391773) (lf 7305793448880598712356) (lf 3391773) (lf 3391773))) (node (node (lf 4228112411) (lf 7379562404179991855128) (lf 4228112411) (lf 4228112411)) (node (lf 17114325175) (lf 1117021363871088712) (lf 17114325175) (lf 17114325175)) (node (lf 195719848296484) (lf 7969714092754625363980) (lf 195719848296484) (lf 195719848296484)) (node (lf 3318163) (lf 999906881764573252) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 286725) (lf 3424613) (lf 936859785516154954) (lf 286725)) (node (lf 10805829787) (lf 9150449835259330035736) (lf 10805829787) (lf 10805829787)) (node (lf 9371810785588483047582) (lf 128656551362636) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15369543845) (lf 6272640659568023879692) (lf 15369543845) (lf 15369543845))) (node (node (lf 106507) (lf 128653329661963) (lf 106507) (lf 106507)) (node (lf 125906229502117) (lf 119857237114908) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933166964805) (lf 139654621642872) (lf 48933166964805) (lf 48933166964805)) (node (lf 140203773485287) (lf 7305703368091958116372) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 14027202705) (lf 1026926274868150283) (lf 14027202705) (lf 14027202705)) (node (lf 130303739076749) (lf 139653681610796) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695823) (lf 5534689829625983565832) (lf 1695823) (lf 1695823)) (node (lf 140203773386943) (lf 6272631660065350516762) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10330573015638421454856) (lf 1035953267681312868) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 99517749035156) (lf 139652607950902) (lf 99517749035156) (lf 99517749035156)) (node (lf 48934106505241) (lf 7453277314084833198088) (lf 48934106505241) (lf 48934106505241)) (node (lf 3178785) (lf 7969930278730879074340) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1335431) (lf 3408249) (lf 8191246189211708604484) (lf 1335431)) (node (lf 35736342732817) (lf 128653061701656) (lf 35736342732817) (lf 35736342732817)) (node (lf 1153027620231119008) (lf 125358956118102) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16175128805) (lf 891813890684928012) (lf 16175128805) (lf 16175128805))) (node (node (lf 112710479126669) (lf 1026915279751708683) (lf 112710479126669) (lf 112710479126669)) (node (lf 15503646887) (lf 1080992563899269148) (lf 15503646887) (lf 15503646887)) (node (lf 14564270279) (lf 12349177868) (lf 14564270279) (lf 14564270279)) (node (lf 202317723713584) (lf 7969930269934786052116) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 29138736029715) (lf 1026930675263766600) (lf 29138736029715) (lf 29138736029715)) (node (lf 11745452199) (lf 981894682009731124) (lf 11745452199) (lf 11745452199)) (node (lf 14966972619) (lf 6493929528659879837704) (lf 14966972619) (lf 14966972619)) (node (lf 3162371) (lf 6272631663363885400096) (lf 3162371) (lf 3162371))) (node (node (lf 119307817394313) (lf 1117019160754192486) (lf 119307817394313) (lf 119307817394313)) (node (lf 9076626847213796245654) (lf 8855355995265201438784) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122060489179290) (lf 7453367386077380771848) (lf 122060489179290) (lf 122060489179290)) (node (lf 3391789) (lf 7969885243834116915238) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2483200005) (lf 125353386082315) (lf 8191291228506517274698) (lf 2483200005)) (node (lf 7084274890716363292816) (lf 1144040759390683160) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 8338874188302428700867) (lf 139654620708950) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407546245291) (lf 6051207677487115059220) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1302673) (lf 119858848129076) (lf 1302673) (lf 1302673)) (node (lf 1515697) (lf 8412535047308448284716) (lf 1515697) (lf 1515697)) (node (lf 120410416439491) (lf 118757993938976) (lf 120410416439491) (lf 120410416439491)) (node (lf 2023635) (lf 7231871356900223533078) (lf 2023635) (lf 2023635))) (node (node (lf 10537312389) (lf 1035940071326973963) (lf 10537312389) (lf 10537312389)) (node (lf 12953460911) (lf 139652607934516) (lf 12953460911) (lf 12953460911)) (node (lf 14027432137) (lf 828750301493461000) (lf 14027432137) (lf 14027432137)) (node (lf 3293449) (lf 891813892027105312) (lf 3293449) (lf 3293449))) (node (node (lf 14698143899) (lf 8412417942723020161048) (lf 14698143899) (lf 14698143899)) (node (lf 16711622837) (lf 9150611986836148224064) (lf 16711622837) (lf 16711622837)) (node (lf 14967054497) (lf 8781623031379431981064) (lf 14967054497) (lf 14967054497)) (node (lf 3309887) (lf 882806693846089776) (lf 3309887) (lf 3309887)))) (node (node (node (lf 319495) (lf 1026904284635267083) (lf 319495) (lf 319495)) (node (lf 55528894275589) (lf 8855247889082935050268) (lf 55528894275589) (lf 55528894275589)) (node (lf 15369543813) (lf 1053968771943546980) (lf 15369543813) (lf 15369543813)) (node (lf 16175177957) (lf 7305631310497920057364) (lf 16175177957) (lf 16175177957))) (node (node (lf 3288473613) (lf 900819990092513334) (lf 3288473613) (lf 3288473613)) (node (lf 15771984035) (lf 119858310856748) (lf 15771984035) (lf 15771984035)) (node (lf 1495239061920055308) (lf 118761215164496) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 25233924184) (lf 7969849206241004863510) (lf 25233924184) (lf 25233924184))) (node (node (lf 819738705199775878) (lf 125358956118027) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12148170899) (lf 8412580088802280210486) (lf 12148170899) (lf 12148170899)) (node (lf 14564237461) (lf 6494001586253917896712) (lf 14564237461) (lf 14564237461)) (node (lf 3211543) (lf 828755800930730020) (lf 3211543) (lf 3211543))) (node (node (lf 88521223348365) (lf 810731501582188568) (lf 88521223348365) (lf 88521223348365)) (node (lf 1432179319744348190) (lf 1026940575230492744) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 15369789603) (lf 7453160222693544607756) (lf 15369789603) (lf 15369789603)) (node (lf 3195211) (lf 8191291214212866113584) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 548875) (lf 3359079) (lf 999917876880851032) (lf 548875)) (node (lf 10671579287) (lf 8412616101106624823320) (lf 10671579287) (lf 10671579287)) (node (lf 175926223028256) (lf 128657491853388) (lf 175926223028256) (lf 175926223028256)) (node (lf 196819964190790) (lf 828755799320117260) (lf 196819964190790) (lf 196819964190790))) (node (node (lf 1155211) (lf 810742499986800684) (lf 1155211) (lf 1155211)) (node (lf 1368103) (lf 1026940572277702684) (lf 1368103) (lf 1368103)) (node (lf 48933166964745) (lf 12349145096) (lf 48933166964745) (lf 48933166964745)) (node (lf 140203773485231) (lf 891813891221798932) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1812127763) (lf 128655746457664) (lf 1812127763) (lf 1812127763)) (node (lf 1062944631225090188) (lf 8412535051706494795828) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449747535) (lf 6493920521460625080328) (lf 7449747535) (lf 7449747535)) (node (lf 1153061708313116862) (lf 7453250302382673575962) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 101715094462613) (lf 1080989263955099748) (lf 101715094462613) (lf 101715094462613)) (node (lf 1396149973036613654) (lf 1053968768856539190) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 2040025) (lf 855785093397463048) (lf 2040025) (lf 2040025)) (node (lf 3195173) (lf 7969786164642314584102) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597579) (lf 3506553) (lf 8191291225207982391364) (lf 1597579)) (node (lf 10805829789) (lf 1026940572009267224) (lf 10805829789) (lf 10805829789)) (node (lf 4765294659) (lf 136354072559702) (lf 4765294659) (lf 4765294659)) (node (lf 16711999689) (lf 999900281742016524) (lf 16711999689) (lf 16711999689))) (node (node (lf 112711552835717) (lf 1080958477897957420) (lf 112711552835717) (lf 112711552835717)) (node (lf 11208532105) (lf 1144046257217339420) (lf 11208532105) (lf 11208532105)) (node (lf 13490495625) (lf 118756651761676) (lf 13490495625) (lf 13490495625)) (node (lf 132507192107185) (lf 7969687076654419230742) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 29138736029701) (lf 128656283328584) (lf 29138736029701) (lf 29138736029701)) (node (lf 16040452263) (lf 981896881033019444) (lf 16040452263) (lf 16040452263)) (node (lf 16040845519) (lf 7453160220494521352200) (lf 16040845519) (lf 16040845519)) (node (lf 3260675) (lf 828753601639006240) (lf 3260675) (lf 3260675))) (node (node (lf 7969822190145161576596) (lf 131957099946096) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12416639157) (lf 1026926274868330560) (lf 12416639157) (lf 12416639157)) (node (lf 192420910841886) (lf 8781532959386884407304) (lf 192420910841886) (lf 192420910841886)) (node (lf 3522861) (lf 8191327237512327004198) (lf 3522861) (lf 3522861)))) (node (node (node (lf 10000343173) (lf 702645113813434392) (lf 10000343173) (lf 10000343173)) (node (lf 11208532131) (lf 9150666008041444212760) (lf 11208532131) (lf 11208532131)) (node (lf 55530236715013) (lf 1117018066544164964) (lf 55530236715013) (lf 55530236715013)) (node (lf 131407411962027) (lf 7231799298206673846292) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1433739) (lf 1026919677798285323) (lf 1433739) (lf 1433739)) (node (lf 1400875) (lf 7379562415175108132908) (lf 1400875) (lf 1400875)) (node (lf 8634004080183119200394) (lf 12349390886) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1728691) (lf 828759098526138390) (lf 1728691) (lf 1728691))) (node (node (lf 30238247673875) (lf 1117004866834595916) (lf 30238247673875) (lf 30238247673875)) (node (lf 11879686289) (lf 1144039661758087220) (lf 11879686289) (lf 11879686289)) (node (lf 16174948553) (lf 7674566185375712411656) (lf 16174948553) (lf 16174948553)) (node (lf 3293453) (lf 7305793446681575456800) (lf 3293453) (lf 3293453))) (node (node (lf 18143888236565) (lf 7379472332187444281368) (lf 18143888236565) (lf 18143888236565)) (node (lf 9150449853405433594008) (lf 1144040762075037760) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 17248755921) (lf 6493920523659648335884) (lf 17248755921) (lf 17248755921)) (node (lf 3473729) (lf 972878686393663536) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1368199) (lf 1116976279532273688) (lf 1368199) (lf 1368199)) (node (lf 11611185315) (lf 1053942378832248860) (lf 11611185315) (lf 11611185315)) (node (lf 47834058006599) (lf 1117021365750136932) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906676909) (lf 6125057704176870785044) (lf 15906676909) (lf 15906676909))) (node (node (lf 5435957257) (lf 1035927978913873974) (lf 5435957257) (lf 5435957257)) (node (lf 26941055131661) (lf 1026940573351444524) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886871749) (lf 5903588682303826657288) (lf 130305886871749) (lf 130305886871749)) (node (lf 16711884985) (lf 7969876227838769135638) (lf 16711884985) (lf 16711884985))) (node (node (lf 18143619768341) (lf 15705260043) (lf 18143619768341) (lf 18143619768341)) (node (lf 1466531) (lf 1053952276181876790) (lf 1466531) (lf 1466531)) (node (lf 14094467220) (lf 7674593206973476683784) (lf 14094467220) (lf 14094467220)) (node (lf 3326231) (lf 828759099465662500) (lf 3326231) (lf 3326231))) (node (node (lf 86321998758028) (lf 8855247886883911794712) (lf 86321998758028) (lf 86321998758028)) (node (lf 17114341567) (lf 1117012567778066504) (lf 17114341567) (lf 17114341567)) (node (lf 15772442819) (lf 828747003226963980) (lf 15772442819) (lf 15772442819)) (node (lf 3490125) (lf 891817192172601406) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342703) (lf 7453376422963449479230) (lf 77978150488493595035746308)) (node (lf 14966579351) (lf 918817892639277080) (lf 14966579351) (lf 14966579351)) (node (lf 141300197744825) (lf 1053968770332934220) (lf 141300197744825) (lf 141300197744825)) (node (lf 16577847527) (lf 7674611223571009454092) (lf 16577847527) (lf 16577847527))) (node (node (lf 1155085) (lf 900814492534374444) (lf 1155085) (lf 1155085)) (node (lf 10847144907794593103878) (lf 1117012564825276444) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933703852041) (lf 114358336749576) (lf 48933703852041) (lf 48933703852041)) (node (lf 9372026984762366017710) (lf 7969849205141493235732) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 14161191059) (lf 139650862735424) (lf 14161191059) (lf 14161191059)) (node (lf 4228259887) (lf 7527136372163099492404) (lf 4228259887) (lf 4228259887)) (node (lf 6375989319) (lf 7674512142180183867400) (lf 6375989319) (lf 6375989319)) (node (lf 2105599) (lf 909828290133966874) (lf 2105599) (lf 2105599))) (node (node (lf 101715094462601) (lf 139653278367751) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015777091763) (lf 9150666024534118629430) (lf 105015777091763) (lf 105015777091763)) (node (lf 16711885001) (lf 936849886690279432) (lf 16711885001) (lf 16711885001)) (node (lf 3211559) (lf 972878685722574886) (lf 3211559) (lf 3211559)))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 8191264204709729747014) (lf 7158066364012550996100)) (node (lf 106113677893785) (lf 1117012564556840984) (lf 106113677893785) (lf 106113677893785)) (node (lf 13624713411) (lf 139653278367830) (lf 13624713411) (lf 13624713411)) (node (lf 2040037) (lf 7453376395475658784780) (lf 2040037) (lf 2040037))) (node (node (lf 7527046280383705464964) (lf 139649519812619) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1450151) (lf 8412526040109193527340) (lf 1450151) (lf 1450151)) (node (lf 1663051) (lf 12349259798) (lf 1663051) (lf 1663051)) (node (lf 16175177937) (lf 7674566193072293806102) (lf 16175177937) (lf 16175177937))) (node (node (lf 10268876947) (lf 1117002667811340360) (lf 10268876947) (lf 10268876947)) (node (lf 62126769446957) (lf 119858847727668) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843418185) (lf 8781325793804024987656) (lf 62127843418185) (lf 62127843418185)) (node (lf 3449251) (lf 8191102054232423186464) (lf 3449251) (lf 3449251))) (node (node (lf 1269787) (lf 17047568395) (lf 1269787) (lf 1269787)) (node (lf 136902151184567) (lf 139650862334016) (lf 136902151184567) (lf 136902151184567)) (node (lf 14967070879) (lf 8191246156226359771144) (lf 14967070879) (lf 14967070879)) (node (lf 3391797) (lf 891813892698193962) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13221601413) (lf 819738704125280280) (lf 13221601413) (lf 13221601413)) (node (lf 11476983971) (lf 981879287236100124) (lf 11476983971) (lf 11476983971)) (node (lf 125907840311491) (lf 1117019166055792742) (lf 125907840311491) (lf 125907840311491)) (node (lf 1071986469458690218) (lf 8191029990041315360788) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1695879) (lf 1080962874132037643) (lf 1695879) (lf 1695879)) (node (lf 11745468587) (lf 900814489246040108) (lf 11745468587) (lf 11745468587)) (node (lf 1679437) (lf 13154844740) (lf 1679437) (lf 1679437)) (node (lf 16712130743) (lf 855785094336987158) (lf 16712130743) (lf 16712130743))) (node (node (lf 47832446984211) (lf 126452897726550) (lf 47832446984211) (lf 47832446984211)) (node (lf 12953460881) (lf 1144040761269731380) (lf 12953460881) (lf 12953460881)) (node (lf 1794259) (lf 6272631650169745866760) (lf 1794259) (lf 1794259)) (node (lf 3244303) (lf 7453376406470775062560) (lf 3244303) (lf 3244303))) (node (node (lf 10477894764999764770828) (lf 8412490000317058220056) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12752142506) (lf 1144050657679835200) (lf 12752142506) (lf 12752142506)) (node (lf 140752388292816) (lf 7453151215494289850380) (lf 140752388292816) (lf 140752388292816)) (node (lf 3162439) (lf 7674728336952530599984) (lf 3162439) (lf 3162439)))) (node (node (node (lf 40133852274697) (lf 774704900767711243) (lf 40133852274697) (lf 40133852274697)) (node (lf 125906229436579) (lf 9150449837458353291292) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217821735768159698950) (lf 1080992568865325158) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129856897103) (lf 7674584206371291693076) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 9731940489) (lf 139650191646774) (lf 9731940489) (lf 9731940489)) (node (lf 1351106279510458380) (lf 1117012565899018284) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 114912724033677) (lf 6493884492663606050824) (lf 114912724033677) (lf 114912724033677)) (node (lf 141304358953199) (lf 7969885235038023893014) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 48930482233367) (lf 131956026204272) (lf 48930482233367) (lf 48930482233367)) (node (lf 20669964308) (lf 1053954475205165110) (lf 20669964308) (lf 20669964308)) (node (lf 48934106488855) (lf 828755799051681800) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195163) (lf 936849888569327652) (lf 3195163) (lf 3195163))) (node (node (lf 4228128799) (lf 8412535036313332006936) (lf 4228128799) (lf 4228128799)) (node (lf 140200686117023) (lf 1144039663100264520) (lf 140200686117023) (lf 140200686117023)) (node (lf 23891583044) (lf 828750301761896460) (lf 23891583044) (lf 23891583044)) (node (lf 3342673) (lf 909834889216999492) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 7969930293024530235454) (lf 1335429)) (node (lf 35736342749213) (lf 9150503878454858579992) (lf 35736342749213) (lf 35736342749213)) (node (lf 141300197695649) (lf 139653681872972) (lf 141300197695649) (lf 141300197695649)) (node (lf 131407143526567) (lf 7231916387398939181068) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 81000834017446539126980612) (lf 94567060389932) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12282290339) (lf 1144039660147474460) (lf 12282290339) (lf 12282290339)) (node (lf 12101460473106039078920) (lf 84671790792716) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 9372022478413690945710) (lf 7453376399873705295892) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 12013756563) (lf 119860189790215) (lf 12013756563) (lf 12013756563)) (node (lf 7449600047) (lf 1053947878001082420) (lf 7449600047) (lf 7449600047)) (node (lf 14027448519) (lf 5682272789415183171592) (lf 14027448519) (lf 14027448519)) (node (lf 17249018049) (lf 7674737332057157451802) (lf 17249018049) (lf 17249018049))) (node (node (lf 101715631349909) (lf 1080990363466727526) (lf 101715631349909) (lf 101715631349909)) (node (lf 105015642841255) (lf 1053952276852965440) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610245001371) (lf 7305766411889671651336) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162411) (lf 7969876236634862157862) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630585349) (lf 100064618266635) (lf 8781587036667273412678) (lf 4630585349)) (node (lf 12953329821) (lf 8855464059666025971736) (lf 12953329821) (lf 12953329821)) (node (lf 14161600707) (lf 136355146301526) (lf 14161600707) (lf 14161600707)) (node (lf 2040009) (lf 7969930265536739541004) (lf 2040009) (lf 2040009))) (node (node (lf 647199) (lf 900818886352863243) (lf 647199) (lf 647199)) (node (lf 11879620745) (lf 1144013272941756460) (lf 11879620745) (lf 11879620745)) (node (lf 129206509478091) (lf 93468823470106) (lf 129206509478091) (lf 129206509478091)) (node (lf 16174948529) (lf 7231862349700968775702) (lf 16174948529) (lf 16174948529))) (node (node (lf 10537345173) (lf 112159246434380) (lf 10537345173) (lf 10537345173)) (node (lf 11216124826914795126800) (lf 1026940573888315444) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14027448525) (lf 7969687068957837836296) (lf 14027448525) (lf 14027448525)) (node (lf 3178761) (lf 7674638256163890004000) (lf 3178761) (lf 3178761))) (node (node (lf 120407194837147) (lf 139654620708875) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953526453) (lf 1080983770222166080) (lf 12953526453) (lf 12953526453)) (node (lf 140202699612319) (lf 7969930263337716285448) (lf 140202699612319) (lf 140202699612319)) (node (lf 3522869) (lf 7453376411968333201450) (lf 3522869) (lf 3522869)))) (node (node (node (lf 7231862348606289805445) (lf 83571944112152) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1351717) (lf 9150359765465805717532) (lf 1351717) (lf 1351717)) (node (lf 13490495621) (lf 17047568602) (lf 13490495621) (lf 13490495621)) (node (lf 16175177963) (lf 6125039689778361270292) (lf 16175177963) (lf 16175177963))) (node (node (lf 7600842271574581133446) (lf 139650057429044) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 15772000427) (lf 1144024268058198060) (lf 15772000427) (lf 15772000427)) (node (lf 44535388872717) (lf 14899675230) (lf 44535388872717) (lf 44535388872717)) (node (lf 1144050661371723958) (lf 972878684648833046) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 84023517546408279848181766) (lf 17046757462) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 8855301943827497320592) (lf 1144046258827952180) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14698569875) (lf 7305649318299359805448) (lf 14698569875) (lf 14698569875)) (node (lf 3195157) (lf 7674755349754201849888) (lf 3195157) (lf 3195157))) (node (node (lf 1279039888305586188) (lf 1144008873553002520) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 104465551409306) (lf 1026930672914841672) (lf 104465551409306) (lf 104465551409306)) (node (lf 140751985574048) (lf 6493929530858903093260) (lf 140751985574048) (lf 140751985574048)) (node (lf 3293511) (lf 7674737344151785357360) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13490004101) (lf 85770967367708) (lf 13490004101) (lf 13490004101)) (node (lf 12148056197) (lf 981896879422406684) (lf 12148056197) (lf 12148056197)) (node (lf 1035941177416278150) (lf 1144046262183395430) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 140203907735787) (lf 7674593213570546450452) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10805715081) (lf 105562445103168) (lf 10805715081) (lf 10805715081)) (node (lf 95119232770189) (lf 1053968768185450540) (lf 95119232770189) (lf 95119232770189)) (node (lf 936861435992506508) (lf 7453115184498247565320) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 141304358756543) (lf 8191327228716233981974) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 48929945329673) (lf 136354072715384) (lf 48929945329673) (lf 48929945329673)) (node (lf 99517816152213) (lf 1035947773277290550) (lf 99517816152213) (lf 99517816152213)) (node (lf 1540279456911376406) (lf 8191120055436793167880) (lf 1540279456911376406) (lf 1540279456911376406)) (node (lf 3440925) (lf 7674728330355460833316) (lf 3440925) (lf 3440925))) (node (node (lf 6375596059) (lf 864774697110732824) (lf 6375596059) (lf 6375596059)) (node (lf 17114325167) (lf 139653681840200) (lf 17114325167) (lf 17114325167)) (node (lf 15369789637) (lf 8191075021639542636556) (lf 15369789637) (lf 15369789637)) (node (lf 3342687) (lf 909835988728627270) (lf 3342687) (lf 3342687)))))) (node (node (node (node (node (lf 548869) (lf 3457381) (lf 972888582535184458) (lf 548869)) (node (lf 10805829783) (lf 1144019868669444120) (lf 10805829783) (lf 10805829783)) (node (lf 1581121) (lf 1117004865827684428) (lf 1581121) (lf 1581121)) (node (lf 1062975421309026468) (lf 7305658327697637818380) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 221195) (lf 1116978478555529244) (lf 221195) (lf 221195)) (node (lf 125905692565637) (lf 128653330137116) (lf 125905692565637) (lf 125905692565637)) (node (lf 40136939708425) (lf 1144050660901060720) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407411994831) (lf 7453277320681902964756) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 7674638256168252833928) (lf 1026926277485690944) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 792728653582860428) (lf 9150666019036560490540) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5436465227) (lf 5903624711100845686792) (lf 5436465227) (lf 5436465227)) (node (lf 1153061708850118878) (lf 7305649328194964455450) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 10330573015638421438472) (lf 1035953267949748324) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 101167217803412) (lf 1053967669344895030) (lf 101167217803412) (lf 101167217803412)) (node (lf 66526426882073) (lf 7674638242969750470664) (lf 66526426882073) (lf 66526426882073)) (node (lf 3211553) (lf 8191291207615796346916) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597575) (lf 3424633) (lf 8781541999571487998020) (lf 1597575)) (node (lf 35736342700049) (lf 1080947480969527320) (lf 35736342700049) (lf 35736342700049)) (node (lf 1153027620231053472) (lf 126458467762262) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 15504023753) (lf 909828289194442764) (lf 15504023753) (lf 15504023753))) (node (node (lf 112711552868493) (lf 1026915282369413164) (lf 112711552868493) (lf 112711552868493)) (node (lf 8486322024707295297670) (lf 1117021360918298652) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027399365) (lf 108861046964236) (lf 14027399365) (lf 14027399365)) (node (lf 202317723467824) (lf 8191291198819703324692) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 29139004465171) (lf 1026930672914726923) (lf 29139004465171) (lf 29139004465171)) (node (lf 12819226795) (lf 1053952276047659060) (lf 12819226795) (lf 12819226795)) (node (lf 16040714443) (lf 828744803935240200) (lf 16040714443) (lf 16040714443)) (node (lf 3187075) (lf 7010501426313609642016) (lf 3187075) (lf 3187075))) (node (node (lf 119309428072601) (lf 139653412872294) (lf 119309428072601) (lf 119309428072601)) (node (lf 9076653869361651826838) (lf 9150503900445091135552) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 120410617757850) (lf 7674728314962298044424) (lf 120410617757850) (lf 120410617757850)) (node (lf 3440941) (lf 8191246172719034187814) (lf 3440941) (lf 3440941)))) (node (node (node (lf 4630683653) (lf 126452897726475) (lf 8191327257303536304202) (lf 4630683653)) (node (lf 1335331) (lf 1080992563630833688) (lf 1335331) (lf 1335331)) (node (lf 1613893) (lf 1035953273251348580) (lf 1613893) (lf 1613893)) (node (lf 130307900334283) (lf 6124994653782087483412) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 1433745) (lf 119858847449099) (lf 1433745) (lf 1433745)) (node (lf 1450121) (lf 1053942379905990700) (lf 1450121) (lf 1450121)) (node (lf 129207314800843) (lf 12349374500) (lf 129207314800843) (lf 129207314800843)) (node (lf 2023603) (lf 7305658333195195957270) (lf 2023603) (lf 2023603))) (node (node (lf 12147990677) (lf 128656551280651) (lf 12147990677) (lf 12147990677)) (node (lf 16174686383) (lf 8486529193584326639668) (lf 16174686383) (lf 16174686383)) (node (lf 16174948557) (lf 7231844327605877866504) (lf 16174948557) (lf 16174948557)) (node (lf 3178765) (lf 909828290536620064) (lf 3178765) (lf 3178765))) (node (node (lf 14698111123) (lf 1053928084912439320) (lf 14698111123) (lf 14698111123)) (node (lf 12953526425) (lf 1144039662563393600) (lf 12953526425) (lf 12953526425)) (node (lf 17248805073) (lf 5534689831825006821388) (lf 17248805073) (lf 17248805073)) (node (lf 3350935) (lf 891813893100847152) (lf 3350935) (lf 3350935)))) (node (node (node (lf 581639) (lf 1035911486239457304) (lf 581639) (lf 581639)) (node (lf 10773132750418740527108) (lf 1144013271868014620) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8412634141899923931268) (lf 9150621013826612281444) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16175177933) (lf 7674566191972782178324) (lf 16175177933) (lf 16175177933))) (node (node (lf 5435957261) (lf 918834388602028086) (lf 5435957261) (lf 5435957261)) (node (lf 8633859947400709554314) (lf 128654403878956) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912724082885) (lf 5460866824533992112136) (lf 114912724082885) (lf 114912724082885)) (node (lf 25233924184) (lf 7305793441184017317910) (lf 25233924184) (lf 25233924184))) (node (node (lf 819742003801809030) (lf 125358956437604) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 1499315) (lf 1053947878135300150) (lf 1499315) (lf 1499315)) (node (lf 14497235140) (lf 828753600028393480) (lf 14497235140) (lf 14497235140)) (node (lf 3227927) (lf 7305676355290286866468) (lf 3227927) (lf 3227927))) (node (node (lf 720662262378037388) (lf 981883685014241304) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12953575607) (lf 1035947774485250120) (lf 12953575607) (lf 12953575607)) (node (lf 15772475619) (lf 7674521151578461880332) (lf 15772475619) (lf 15772475619)) (node (lf 3391821) (lf 8191327243009885143088) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 286739) (lf 3457383) (lf 1071975470918910040) (lf 286739)) (node (lf 12819095707) (lf 1053952274168610840) (lf 12819095707) (lf 12819095707)) (node (lf 1441187619047604256) (lf 1117012568046501964) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 196819494158374) (lf 7010528436916257636364) (lf 196819494158374) (lf 196819494158374))) (node (node (lf 1269899) (lf 810742494416699403) (lf 1269899) (lf 1269899)) (node (lf 30239724199971) (lf 1035947771532460060) (lf 30239724199971) (lf 30239724199971)) (node (lf 48933703852101) (lf 107761266884616) (lf 48933703852101) (lf 48933703852101)) (node (lf 140203773452495) (lf 936849887495585812) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10134659219) (lf 128655745875979) (lf 10134659219) (lf 10134659219)) (node (lf 1062946280693858444) (lf 1053942380442861620) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5302214727) (lf 828743704423596040) (lf 5302214727) (lf 5302214727)) (node (lf 1148553160883421374) (lf 7305703371390492999706) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 119307280507029) (lf 1080989262411497483) (lf 119307280507029) (lf 119307280507029)) (node (lf 170428463505446) (lf 1080992565644099638) (lf 170428463505446) (lf 170428463505446)) (node (lf 1777817) (lf 882806691161735176) (lf 1777817) (lf 1777817)) (node (lf 3227941) (lf 882806693175001126) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1335443) (lf 3539321) (lf 8191327254005001420868) (lf 1335443)) (node (lf 10805829785) (lf 1035947771264024600) (lf 10805829785) (lf 10805829785)) (node (lf 5033730115) (lf 17047437398) (lf 5033730115) (lf 5033730115)) (node (lf 2040039) (lf 7305793435686459179020) (lf 2040039) (lf 2040039))) (node (node (lf 112711552966797) (lf 1116987274648551468) (lf 112711552966797) (lf 112711552966797)) (node (lf 1368229) (lf 1144050655263916060) (lf 1368229) (lf 1368229)) (node (lf 14564335817) (lf 122055186694156) (lf 14564335817) (lf 14564335817)) (node (lf 16175194321) (lf 828750302432985110) (lf 16175194321) (lf 16175194321))) (node (node (lf 10182728842672787832836) (lf 128656282812427) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16040583343) (lf 8412634130898297126964) (lf 16040583343) (lf 16040583343)) (node (lf 1712209) (lf 7674521149379438624776) (lf 1712209) (lf 1712209)) (node (lf 3293443) (lf 7231871362397781671968) (lf 3293443) (lf 3293443))) (node (node (lf 7969822186296669536392) (lf 136355146424440) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 136901614297269) (lf 128655746056256) (lf 136901614297269) (lf 136901614297269)) (node (lf 1576312102153994270) (lf 7453376393276635529224) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3211569) (lf 828759099868315690) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221568645) (lf 774702707851493400) (lf 13221568645) (lf 13221568645)) (node (lf 11476967587) (lf 1144046256948903960) (lf 11476967587) (lf 11476967587)) (node (lf 11953832472922519257092) (lf 139653279334500) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 131407411765419) (lf 7305586274501646270484) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1695883) (lf 128654941151284) (lf 1695883) (lf 1695883)) (node (lf 10994466657705893576714) (lf 864785692227010604) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8634058124478226456714) (lf 118758396592166) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 135255098540210) (lf 7231916392896497319958) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 30238650343447) (lf 14630838358) (lf 30238650343447) (lf 30238650343447)) (node (lf 16174686381) (lf 1053968768722321460) (lf 16174686381) (lf 16174686381)) (node (lf 14027399313) (lf 7969714090555602108424) (lf 14027399313) (lf 14027399313)) (node (lf 3326221) (lf 7674728328156437577760) (lf 3326221) (lf 3326221))) (node (node (lf 18143888236557) (lf 7527046284777389129752) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819259547) (lf 1117021363334217792) (lf 12819259547) (lf 12819259547)) (node (lf 14564335777) (lf 828743704692031500) (lf 14564335777) (lf 14564335777)) (node (lf 3522881) (lf 7305766433879904206896) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1630343) (lf 1116976279800709144) (lf 1630343) (lf 1630343)) (node (lf 12148056227) (lf 9150404801462079504412) (lf 12148056227) (lf 12148056227)) (node (lf 56630151028807) (lf 139653682069604) (lf 56630151028807) (lf 56630151028807)) (node (lf 15906480301) (lf 6272631656766815633428) (lf 15906480301) (lf 15906480301))) (node (node (lf 3288604689) (lf 128655075369014) (lf 3288604689) (lf 3288604689)) (node (lf 24741897609229) (lf 1035947772606201900) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 6051162634893771505672) (lf 112713566560397) (lf 112713566560397)) (node (lf 1153058410315055288) (lf 8191237156723686408214) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 13745439023113) (lf 15705260171) (lf 13745439023113) (lf 13745439023113)) (node (lf 1466515) (lf 9150485880549023481910) (lf 1466515) (lf 1466515)) (node (lf 14497120404) (lf 7969741112153366380552) (lf 14497120404) (lf 14497120404)) (node (lf 3408153) (lf 7305703376888051138596) (lf 3408153) (lf 3408153))) (node (node (lf 87971467526284) (lf 9150395792063801491480) (lf 87971467526284) (lf 87971467526284)) (node (lf 106115691372703) (lf 139652608098376) (lf 106115691372703) (lf 106115691372703)) (node (lf 15772442787) (lf 7305604284502109274124) (lf 15772442787) (lf 15772442787)) (node (lf 3539277) (lf 909831590682116158) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 1106053) (lf 3408241) (lf 7674737351848366751806) (lf 1106053)) (node (lf 14966841503) (lf 981896879153971224) (lf 14966841503) (lf 14966841503)) (node (lf 106115691323553) (lf 9150621000632472748108) (lf 106115691323553) (lf 106115691323553)) (node (lf 16040911047) (lf 7969759128750899150860) (lf 16040911047) (lf 16040911047))) (node (node (lf 42334217805837) (lf 900814488306286603) (lf 42334217805837) (lf 42334217805837)) (node (lf 10847144912192639614982) (lf 139652607737884) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12101460473106039095364) (lf 118756383326216) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 8855513644349823500462) (lf 7305793440084505690132) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10403111059) (lf 139650862153739) (lf 10403111059) (lf 10403111059)) (node (lf 3154468903) (lf 864790090273521716) (lf 3154468903) (lf 3154468903)) (node (lf 7449731143) (lf 7969660047360073564168) (lf 7449731143) (lf 7449731143)) (node (lf 17249067201) (lf 972878684917268506) (lf 17249067201) (lf 17249067201))) (node (node (lf 119307280507017) (lf 139653278654564) (lf 119307280507017) (lf 119307280507017)) (node (lf 105015777091735) (lf 1144050657008746550) (lf 105015777091735) (lf 105015777091735)) (node (lf 14564270233) (lf 972878683709308936) (lf 14564270233) (lf 14564270233)) (node (lf 3227943) (lf 7305766428382346068006) (lf 3227943) (lf 3227943)))) (node (node (node (lf 872488965) (lf 3383707) (lf 8781560015069509140550) (lf 872488965)) (node (lf 10805813401) (lf 139652607705112) (lf 10805813401) (lf 10805813401)) (node (lf 14161584323) (lf 128658296324182) (lf 14161584323) (lf 14161584323)) (node (lf 1876169) (lf 7674737324360576057356) (lf 1876169) (lf 1876169))) (node (node (lf 7527046286980976582794) (lf 819754097288069172) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1515687) (lf 1053941280394346540) (lf 1515687) (lf 1515687)) (node (lf 12175202411205714526218) (lf 107762206408726) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16175177905) (lf 7969714098252183502870) (lf 16175177905) (lf 16175177905))) (node (node (lf 10537312403) (lf 1117002666804314123) (lf 10537312403) (lf 10537312403)) (node (lf 62125695672337) (lf 128654940749876) (lf 62125695672337) (lf 62125695672337)) (node (lf 62127843385361) (lf 5903651732698609958920) (lf 62127843385361) (lf 62127843385361)) (node (lf 3482023) (lf 828759099197227040) (lf 3482023) (lf 3482023))) (node (node (lf 10404098780955983101962) (lf 1117024658043895920) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12416639129) (lf 1026940574693621824) (lf 12416639129) (lf 12416639129)) (node (lf 17114587343) (lf 8781541966586139164680) (lf 17114587343) (lf 17114587343)) (node (lf 3424565) (lf 7305793452179133595690) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11074183301) (lf 864774700399067160) (lf 11074183301) (lf 11074183301)) (node (lf 15235080355) (lf 8412490002516081475612) (lf 15235080355) (lf 15235080355)) (node (lf 15369543875) (lf 139653413552230) (lf 15369543875) (lf 15369543875)) (node (lf 1071986469458493610) (lf 828747003763834900) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1433759) (lf 1080962875944468532) (lf 1433759) (lf 1433759)) (node (lf 129204361732267) (lf 981894681472860204) (lf 129204361732267) (lf 129204361732267)) (node (lf 44535388921925) (lf 13289062470) (lf 44535388921925) (lf 44535388921925)) (node (lf 17114783975) (lf 882806692101259286) (lf 17114783975) (lf 17114783975))) (node (node (lf 47832447049751) (lf 15704580182) (lf 47832447049751) (lf 47832447049751)) (node (lf 16174817457) (lf 1080992565509881908) (lf 16174817457) (lf 16174817457)) (node (lf 1728707) (lf 6493992579054663139336) (lf 1728707) (lf 1728707)) (node (lf 3260687) (lf 7674737335355692335136) (lf 3260687) (lf 3260687))) (node (node (lf 1279039888305635348) (lf 1053936881005592600) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12752142490) (lf 9150503904843137646664) (lf 12752142490) (lf 12752142490)) (node (lf 122060287901856) (lf 7674512144379207122956) (lf 122060287901856) (lf 122060287901856)) (node (lf 3211591) (lf 7969876242132420296752) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9739988966106397196292) (lf 810733698323546123) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12148121765) (lf 1053952274437046300) (lf 12148121765) (lf 12148121765)) (node (lf 927851487757353094) (lf 1117021365884354662) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 13503521126143398363182) (lf 6494001592850987663380) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 10805715085) (lf 900825487650652224) (lf 10805715085) (lf 10805715085)) (node (lf 1351104630041640972) (lf 139652607868972) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 130306155323533) (lf 828739306377019400) (lf 130306155323533) (lf 130306155323533)) (node (lf 141304358953151) (lf 8191246163922941165590) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 48929945346057) (lf 136354072559623) (lf 48929945346057) (lf 48929945346057)) (node (lf 169328347742228) (lf 119858981945398) (lf 169328347742228) (lf 169328347742228)) (node (lf 52232641372183) (lf 7231889363602151653384) (lf 52232641372183) (lf 52232641372183)) (node (lf 3277083) (lf 972878685588357156) (lf 3277083) (lf 3277083))) (node (node (lf 6375612447) (lf 1053942378563813400) (lf 6375612447) (lf 6375612447)) (node (lf 12819292335) (lf 1144040762611908680) (lf 12819292335) (lf 12819292335)) (node (lf 23891583012) (lf 7305631306099873546252) (lf 23891583012) (lf 23891583012)) (node (lf 3359063) (lf 936856486981271620) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1597573) (lf 3539313) (lf 7453376426261984362564) (lf 1597573)) (node (lf 35736342749209) (lf 1144026465739309080) (lf 35736342749209) (lf 35736342749209)) (node (lf 141300197630113) (lf 9150666036628746534988) (lf 141300197630113) (lf 141300197630113)) (node (lf 135805726941383) (lf 7305703363693911605260) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 95117487743109) (lf 119858310512651) (lf 95117487743109) (lf 95117487743109)) (node (lf 15503515811) (lf 1053968767111708700) (lf 15503515811) (lf 15503515811)) (node (lf 119310502125765) (lf 90169349013516) (lf 119310502125765) (lf 119310502125765)) (node (lf 1974385) (lf 7674737328758622568468) (lf 1974385) (lf 1974385))) (node (node (lf 14161240211) (lf 119860190306376) (lf 14161240211) (lf 14161240211)) (node (lf 11879702699) (lf 8855301945472603127860) (lf 11879702699) (lf 11879702699)) (node (lf 14966989007) (lf 5903633718300100444168) (lf 14966989007) (lf 14966989007)) (node (lf 2105585) (lf 7969885237237047148570) (lf 2105585) (lf 2105585))) (node (node (lf 119307817394325) (lf 1080990361923141643) (lf 119307817394325) (lf 119307817394325)) (node (lf 7010591510958326464662) (lf 9150485886046581620800) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 120410684874907) (lf 7674701293364533772296) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195179) (lf 8191237165519779430438) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1409392645) (lf 105562176487435) (lf 8191327255104513048646) (lf 1409392645)) (node (lf 10805780625) (lf 1144039659879039000) (lf 10805780625) (lf 10805780625)) (node (lf 15235342531) (lf 17047568470) (lf 15235342531) (lf 15235342531)) (node (lf 1117024664420122824) (lf 8191327223218675843084) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 81605370723245044590002182) (lf 918833285130780683) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1450149) (lf 7379517379178834346028) (lf 1450149) (lf 1450149)) (node (lf 120410282221763) (lf 111061009776666) (lf 120410282221763) (lf 120410282221763)) (node (lf 141303419117745) (lf 7305649325995941199894) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10268876933) (lf 1026932874287022156) (lf 10268876933) (lf 10268876933)) (node (lf 11216124835161333678096) (lf 128657491656756) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 132505178595533) (lf 6051252706886319079432) (lf 132505178595533) (lf 132505178595533)) (node (lf 3211529) (lf 7969786161343779700768) (lf 3211529) (lf 3211529))) (node (node (lf 10537361555) (lf 7379400274593406222360) (lf 10537361555) (lf 10537361555)) (node (lf 106115288703129) (lf 1117012567241195584) (lf 106115288703129) (lf 106115288703129)) (node (lf 1144036915530023070) (lf 8191291192222633558024) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3359031) (lf 7674737340853250474026) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1105927) (lf 119856969080856) (lf 1105927) (lf 1105927)) (node (lf 29140078338083) (lf 1144008873821437980) (lf 29140078338083) (lf 29140078338083)) (node (lf 15369609413) (lf 1117024663613931632) (lf 15369609413) (lf 15369609413)) (node (lf 15906726117) (lf 6493974571253223391252) (lf 15906726117) (lf 15906726117))) (node (node (lf 1187857) (lf 139650056749067) (lf 1187857) (lf 1187857)) (node (lf 11745452195) (lf 918828887755554860) (lf 11745452195) (lf 11745452195)) (node (lf 12248998395249496195084) (lf 108864805060676) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2039929) (lf 999900282413105174) (lf 2039929) (lf 2039929))) (node (node (lf 100615582834835) (lf 17046355979) (lf 100615582834835) (lf 100615582834835)) (node (lf 12282405043) (lf 1144050656874528820) (lf 12282405043) (lf 12282405043)) (node (lf 14564352197) (lf 7674584199774221926408) (lf 14564352197) (lf 14564352197)) (node (lf 3277077) (lf 7969930276531855818784) (lf 3277077) (lf 3277077))) (node (node (lf 88521223397525) (lf 7084360455804573614104) (lf 88521223397525) (lf 88521223397525)) (node (lf 1564735) (lf 128656282927176) (lf 1564735) (lf 1564735)) (node (lf 15504023779) (lf 828744804203675660) (lf 15504023779) (lf 15504023779)) (node (lf 3408201) (lf 7969885249331675054128) (lf 3408201) (lf 3408201)))) (node (node (node (lf 13490135177) (lf 1026906486007955484) (lf 13490135177) (lf 13490135177)) (node (lf 15369412773) (lf 8412634117704157593628) (lf 15369412773) (lf 15369412773)) (node (lf 1035941177349128326) (lf 1144050660229972070) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 140203907735783) (lf 7969741118750436147220) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14026940553) (lf 119859653435456) (lf 14026940553) (lf 14026940553)) (node (lf 130303739125901) (lf 9150620983040286703660) (lf 130303739125901) (lf 130303739125901)) (node (lf 1062963875027697804) (lf 7674476113383164837896) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 140204310388959) (lf 6051252716781923729434) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 48930482233353) (lf 17047437319) (lf 48930482233353) (lf 48930482233353)) (node (lf 101716973625493) (lf 128657491673142) (lf 101716973625493) (lf 101716973625493)) (node (lf 12617996333166656798742) (lf 828759097586614280) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 3473693) (lf 7969876235535350530084) (lf 3473693) (lf 3473693))) (node (node (lf 4228112407) (lf 981890282084106264) (lf 4228112407) (lf 4228112407)) (node (lf 17114325151) (lf 9150666034429723279432) (lf 17114325151) (lf 17114325151)) (node (lf 125909316706469) (lf 828752500785184780) (lf 125909316706469) (lf 125909316706469)) (node (lf 3514795) (lf 936857586492899398) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p34041 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x443a408c1f32191203e0429114900b0c5c870407980c201e203bc06100ed0a4e0328292813b021404e41b7810e06da0dcc087037111ce03384728133021404c447580ce11d214bc065052d0a66032829882b7018c0ad415d80c605720acc06302b112de04584b68137021404d42d381120b4a3e0c8290f811ffe41488048fcf20d43f347a5906a1e923bdc8350ef51cae410872a8f1f20843c747d190624432392c8310e491f3e3e887ce8f7b1f443de47ad8fa21eb23c1c7d10f051dce3e887728fdb1ffc3f647e38ffe1f8a3c0c7ff0f01203640e880e8fd720743f547e1903a1f82403c81d100d1ff641b880c8f8f1f1c40a47fb8f8e1ff23fac7c70fe91f4e3fd88128f231fec3c8478b90221e2a394c8330e511e3641987d28e5f20cc3c640158e5e0052396c72d00291cae39580148e531ca400a47258e4a005284cc09121310c960488324a11b015c84644cb8126132a05cc08d017102d604680b4899b024c26644d181261342153c06d054d0b9e04882e688f301bc23c416180d605820b4c06b02d1020603480808167023405940b1811a02c205bc08d016d058e0358162a0af023c82b41c9811e072223dc06f08f511f6037847ca0ff10ec83f505180da41428a5c7150de5452633586f2a28f06348a151458bda00d28a1c10f02cb01ac0b2514189ea154a3d4c81d0f5143a607590e8a27f13dc836511f883a1bcc33583bd05151e8e103816780d6059a3cfc0f7011a02cc058913d04891d36337830885a30b443cf87a310661fec3d7874d06760264203911ea27b1c8c82f47518cde13ea05fc0bf0a161d4441887850fe208ac19a853a88ff01bc23f513b85e2099a89cc67d226f1c4c38651358206154a3e2c7fb0f8943f61498799802a43f43cc5133821205b40ac5131822200d2897c15f024112a602784a8852b019414a40bf81e6142c05f47578eae02fa896c5970bb944ae08291298a3e0372399c7330139449e1a280dca24b0d1c06e475f90221d7a891c7d50e79448640f87d10f9e10423ebc7750fad447e0e58244a23b13542a947e590661f9288dc091063e0372267c093099d435605f90d502b5134e04984d2a233147c2df511787161daa88ac03701391e863a087a0a2271ccc04c475b8eb602fa888c0bf0ea220c439e8078a21f01840b9815aa21b1d4405f510b86ae109a884d0c105294376030803b00ed43260b980e906261dae030876b0ff61e64149800f000a43223b5c0610e8a1dac86e50cb802a02fc8658728a20f1fec3d1510580d608540b147338e6602fa3a9c753017d440e87f8410a1cf1d043a542cf81120b3a180c08d01f20c0487351018482177287fc8270f951c9e39387f4a1fb1fec39748279052209a3acc759017d43ee0b68374a1f30aa41d050f7847a109a87ad05916f143ce15b83a8903703dc40d50f18a4203723cec8310f391e5e4108796a1df1e243a0c8210e8143a603290e8a1db0dcc85cd0b90dc543ae1608308a10b013484250e9807201da3a4c8330e91439e02980b0a1c30224032824b21c20b443ca88330f3d439611e84288f2702fc04d87338ea220c43a34731809601340f64727817e1ccc3ad40078f261e6439387310e7a1f7400347558eaa02fa003c00700f11f6641087d8a1c71e643fd87dca1c3092c14a50df886215dc23a50dd80ee000c0ac50db81320cec3a488330f5d436604990d78a360372869d0d3017d1d9e4108766a1ab1d9c4108754a1a71d5c3b481588f631cc43d84007800e11ca40dc08d03ca206a3b1c8310ec54346031803b01d205cc867c077217f02fc85f873c8eef20443bb50c5a18a1e4a866c8310f251dd641987748fab20c43ea50cb90661d4a864c15900ee431e3b190c590621cf23aec8330eb941f6049907ca1871cc43cc50c18f3202fc3988758a17f20c43a850bd857e10a240dc05101611cde39b881aa17727442c189cc8f8711642b3473b8e761f0a85cc8250f6b20d43da4735904e1cd43e5840aa16f0cc420550b588e215e2859c35f070542c636a871d076a1bba3dfc8370f7d42be119813d03d11ede3db840d0e6a1f2a856c3c321570d840a08382a153054c1c850a787921bba3b8c6d10e110d6e2db835a8e731ce43b850a582a63bd2851c23d0bb91fde41b87f6a1430f5c1ec836d05cd427e3be909d90521eda1adc35b069203722f8c02f006217c284dc0a5047607aa84cc25906520b9a113c339044e1042192c32505cd425e335845f09f5425633084c309f5424e128824f07b542461eb83db0122093c19382e6a11f0fb41eb508d86fa044c0a5506f887641ba845c0930a4610ec2695089877a0e02843c7170de511de0378476a10b01a407e819b01011da640887688c27184c30c86cea1070d841c05081819e035401a425384a2094c367507f80de148c23b507d8a4a134a83dc0fd040e064412250798a5a03723fcc8310ff141de36886eea0eb04041ae50738da21b5c31f507186461a6a837c0930a46132a836c5d30de541ae2e386f2a0d31c8c3795067812610d483344a980d203fc2548080a0cf139c28d84ca85130a2413a8034a0cb1b8c831c5f720c32094401c8351005417e33786f2a0bb1b3436283b7054a0e9282dc5410a9e037282cc5870dc9415e08f81c8a0ab155c2ac8034a0a70cd4353505184aa0c94153504f866a0bca826c471092d) (ReplayFast.packedGroup 6 0x48fa95bc1eb03d2014405a52b589861402959c7ed10114ac637885030b9a159a957c36502720e12956c66f015e0c2a955c58f24054aa602a80b8a2db024c048916ca54f1ffc40c52a58bee4816902880aa5471ed41bb52a1a13a0dca94fc08d012219b4142830ca53b09dc1c3529b8b261bba94cc3df0e114a5e1788e0ca52b024c04785a49bcf4a546f384d71bc14a5626c84db1dd54a4e1318376a523090421446bf8cba1afa947c6650de5395e32c865b0cba1a6a6e7ce611cae073c6e752798cce49e2946c3750f7a4a2e41786e0a513201c2fb52878b16159a942c5f72507201c3dc5281904a1b8a93fc27b060d49f60958374a4eb0f1c1de814a8fa7023404792748cf319e43e98758a4f7098c8325279812602342a384fea4ef024c04785b30b4949d611e81eaa4e7024c04792718aaa169a937c7170e15184630886cea4db1cdc35146bf8126024435f526b84ee0c32934c3910dc21cec4175267811a023c11b81eaa4cb19f43605063a0c61b82931ce911e2e0744715472580aa02d212cc6cf04b20f6a032c06504921c92930c10d21a9497e04585110fa1080e18c82030ea9497607280ef19d9099e1248266a4b7014407c82fb0169496608092578412037292ac4ed0de5494e080925184160372927c52b08f941862fd90610dc5493691f80dd011e0f6a925c6a524931cdc41552478cb61984265524582de05f47695243892a124477641b783f204340db5241a1a21d2a873d0e7013148fe048832701b941be845906f247b198432a523b8e521cfa86ac06321a90b3e12582cea473016c01a52378e2a1c1a0d2c0fd034a020291ac5e90db61b3a919c3510cde029c18552318c0e19ac33680b8867f1a8419f522f841a045c0b4520b8a46482a916c09709ca1dfc0ed522b87be0b341ea5229879e45e2181c30301f202d2913d09d0f9548961f3836707a9488e05781eea43f487c2145221809602d2904c2412411487e8b985dca43b200c2fb413b82760e0a90dc2770701486638e86f2a42f15543e15215864e1012909c5b1099948462aa8566a41f1634901520d8cba1bca905c43b08f148262ee85d9085245cc212520781f602d2902c7bd06e5480e2aa8568a4030d841ed51ff900617d28fec5550ad947ee042808912d547e61b08384a3ef116c2b751f58e4617528f9c71f0de547c638f854d0bb947be22f860693530b741ed492b925626a28f6c8270dc547ae2f08652a3d308f421251e7898616828f2c72106ae10a28f1c8250dc1478639086f2a3bf111c2fa51dd828a15b28edc5e50bc600d2495c715125547668da87e909c1475e2aa85a0a3ab1b142d051d3a39e1c328e8c1c10b45473e341868101ba46c42a885daa39b1a0c06e51cb8dc2472687f840ca36308ec11680dc925746c449551c78b061b928d8d1b10de5268e0a38384933f04f42b4496b866a0bd2495c92b12d5266e2c086e0928b1fbc3d682f6925716cc4cf85550b42471c36889a30dc620943f3892b128a130c4cd492b81160214270852f0a6a17542c5892aa38f16cc2aa85a30b421c2c383832f0a4e1a5c32583cf0d9d47161ef840ca3870b7432a51c185ba0f528dfc24f05cd46f61de9082a3770d2c21151b9a36a1df28dbc70307ad46d641386e0a367147c2a880dca36319744cd51af8a4e1a5a3bfc7eb0efd1f7603287dd0fb2430c005c75500160a528d6c08b0a261f428d5c08d01ee037224fc433093e11da8d4c0550165469e26784d3086a140a239c473224601e2894c20b020644a28d2c5e70ca5468e07284db00861cca8d0cfd71fbe124c7e94fd7890e12347eb519f8a421a5a8cec08f0b6e16cc06e80230391466e33785008b37166c82b478781321e1c114519983fe0e2c0ac51978c0a119c2558568a2c7197c8b147998f320a528cac5d10de545161098162a08b17bc8a25031a08a142c28a9030a08b41142849034a3270c841ae443f8412091221ec43f087a1b3a20fc41f0de5464628e8478a31f1a04383518d849243748628292a3170d7c1c0518980d6084c06e418d831a052a8c3c6610cb146163458706a307197435fc67d0cad1ae635f86b90de5460601b8076a2ff1c5c384517d8cce1bca8bdc1fb036d45e6202917786ce0f6a8bac3eb01b945ce1908217225545c610b9078a2df1a6c34c916d8bce19628b5c10f02d145a6114809b0f0f1d243c3515b8a5a456a8b3c52908fd41e61979078a2cb14a423e51638bc219628b0c65d0cb143be8778228a2bf10cc8aec52908ed456e382914ca2a314748a851598a3a11da8abc3730f6a1f24205515582b61da43964835a2a603dc41a51538d761ad43795151886611da8a7c03308cd4536197869aa27f00bc14546fd8dfa1bca899c6590bc217bc14542d181d60c4404482ed006e0b423d0c7a1059d44561098166a21f094c145510d8a5644262198478a1c7198c18450e18426043c0b050df8cc21bca86dc705065e1012868c74100ed432607d84f5016941de331830a8873431c03b4437887210dc367430580a60c1427c80b48df70cbc37d8404906f1c4483b483181ca01041788830906b44fc2a9479f80a207943cf43a78f2e0a4a1cfc39f0d8e0e9a14cc2991067438c23940bf81e602fa418c08521b51cce042873290530194884400780ce001a410c1f321a1207628890de902b07cc899481383e6)) (q (ReplayFast.packedGroup 6 0x1bcc2798552992b3224240806919c632542e085cf0b9a36646a880691afa0b146c54d7d80d601a469981f301de03540618e9500d215946d586f309aa01a40368d71062601bc6da80d300be00947dc866f0cc213dc6dd82e71a06143c6be80431d2f0bb43994c9599c632240348e97192a36fc24185651b5532566448ce31d2e12042e285c3192a120c034935d26aa15946c7535d80da01a42b28d68a6ab4d5437980010a12030c0358069002e15946948d470dda07cc078933f1aee0cdc99b866b0cda180c05a8d5b008233e219bc31700d20cda9aac06b00d21bcc2b28d291a8e07cc07886ed0d6f1424034805f267e35dc04483170fa21d1c9aa935d266e0cde35486b10d6e36b46d283371b014d7606a80c300d2009c00b866b0cda180c05a84cd1ab633e46d282ef09b202729aac65d0cbe4cda99fc0d300d2009499f82e70cba197c32493370116369299fc66d0cd20bfc99b808519f132566718c94a5e307049714f5b8db24bca74bcc9119c71604037806b19c61244243858f0b1a3d6c81d8ef30b8a3a5c7ab4f5b8b0201bc03585c10b9e3bdc7ad8e9782e63a5a7dcc0d501861ad4718c4e90aa5338e2c78c8919c617042e192f10b0216342b286f310da1b8441288030bea218c30180d30186005c012866b0cca19b432f885b10d602d442782e70a6a38c47dc82ef1ef94c4e7a4848b1e893d3e7a6848b1e9d4be681685cf1ea5338e2b28ce29fb30b147ec52f18aca01bc03592f10916409477385c5267d4bc6978902d1dd617140b98f4ea5e317042e78eef02e63d4a8a0cff70b823fea754c4970fc23a9e41586e09d474be44124e9b80de01b47d293131f4539567c184951f013226644806f00d2344c72a8e9f092a3a842c7806900de344c0358e4f1d463a842e28e6502e63a343768e9790da15e442e4e6b80de01a468984951d424c8c2408027002e119c2c7885b0a6a18cc4354e5580d201bc6448d131d4601ac727848101aa030c2e085c91d4206ac0bb84931d2e21742c1886d241e3a6c7358e549d2b454c2a94e5580de396473281e726aa374a644c4811912121c246848b1caa32cc06a80d100de01b403580690b82172473f8e531cd206ac0b992ed240615a42df86c50d921b3431187051d2a0ea49784e9b81aa03440618023039207bc735d153228139560358ea91d4e395474d85cf0b9a39ac9ab935b89e61bca9acc55f0b414d5e06a80c3004e005c2a984670c4a163c9765355839e21323edc06900da342c18982c51a191f660ba857510b91da668b84891a2900263ed87d90ed21d54004815aa6a70bc43994c9580d232529a8c249007603a40b980770e7e0dd439785f504d54d3e18c9116a69b0b147f1534b852a0e248254e75858239d29a4ced702e63d0a9a3cedd02e63d2a9a2cfff1e07121c7fb4df7839604ba2bcc6e710461fdc2bc4def9bde3c0c0e88df69bdf074c0e68deea68718cc23353418e261bca99fc1731e994cf630086f2a677130c3294c9180d201bc64853398cde02bc28153378c7e0b1416086091b02356c99ac24925cd1ac606a80270d614cce21884b6a4c307e4930467980da01a46b7805f1b8a4c4418d867891db0b1436046ff80da01a46b7806b1a621b6437f86d70e064c444768da0a66322bc46c82631321322e0348c8aa65f209469bc7b506e5250e49e8471128532260348c8899d733ac67681d11a6d33ae0e981cd19d54cb6401932b84c617ea994c027002e199c30084668d63199c32e84cc88e70c6c1898d9b0d6235fa009d31b1b210016009800508e54c9e2488ee6a64b01a46c7532380de4c8c24584911d2d4c8e03780691a26120c688530580d601a49825321828e4c7e1b08382a63b053c0a690caa637122c2488ff291db0e2c47653198cda1bca98bc06f00d2370c245903ea62b437439e82910fa14c4e037806d00d2122424a8d6aa5074a0c2fa531180de01a46e2860b1b65412e068806f00d63bec81c838b0c16407486d904a9e573b046b081731e554c3e036806b00d24c3c691817d1c8d4c3e036806902ee05c4685530d8cc21a5a985c06f00d601a46e18d330aea36d2984cd9702ea349a982d303260a343c0358069260f05b4693530580d64c0c0348d44a6074c0c0b981791c954c0e730816f1d5d4c06697816d1a294bfe32f84cca5fb05bc76d4e6b82de05cc7354d1980d601a46998d5102da3462808d0030c16404297dc1c103d14be63da8374a5ef05cc0bc8e50a5eb0fb421352f380da01ac1fd836707514bc61c58854a5df01bc03580691db236440b98f44a5db219c42c847110b94bae036806b07e20e7a974d0c702b94b9e1898828800f001c14a52e58d921b3412d52e386ce0f5a970c24925bf0c6c14a456b809603d4040452b803e009c016803320aa15aa23cc52b08f1463e389918ea5bb13bc96dc43509954b6636c87089af70ba417682e71af54b5e03182010eb14b5607b81e101614b4e22186ce900b030c060843500b200d20c4c18902c519de08d8168866f182c045824b10520a54402879b066e1f1c33b52d188ca015c30352cf8a4e192c22184cca59b0ec421252cb82c60ea2964c06b00d209040d551ffa3fe2092963c6a90ee14b1633f92c38dae1c1a960c55708cd4afe36a83b90ddd49be36c83f124dd4af622585f4a5134a243dc8376a5771bc487b52b98412) (q (ReplayFast.packedGroup 6 0x213c1788e368a273a6c037848100d6017c013801720023bd481c849101da408c16085dd1f06067401d86f30c020b142338fdf09aa495433784f9062640cc71c85071b59125e0048c9500d601bc2898ef5137217247ac817301d2400424b9023007a01dc035806f1dea17247ac81f302e603a40368fa501aa034c06880c300be009c39e87430f1608a411581cb080e0b147ef8313102210241c49019080a436c2d9919d20823c7c8d681cf206638e427584ca892f3254035806f0a263bd400489b90b923d640368fa5200214bc22382c1092e3e0c3ef88030f6a4d42289cc95001226e42e480bd00d601a428981b125de21742c1886d0dde1b444384fb7a686154a7a6c0d5018613cc99485528a27454c0048493192a26e42e480bd090201bc7f38f4d0a260b148d0451380de01ac77381f302e603a40368f99018603542a9881107120e2c8098513080e08ac379878909ee1d048c08e2e8a2701bc0368f990626030c06a855309aa034c068805f004a436c81386f31f7219bc33084f7203e0b9c71785131f6e3a5e01b8e969fcf030c24080d50aa6325400480bd26b53d8619a884e9afb26dc19a8912901f03ac037806d1ec6381c01d82f12482203a4dcc0bd09020354061806f207e124c24a90251afa40ea05ec06f017a3bf44dc8f610b8e0b147f04f6180de0b147ee84951fbd3bf6245848d1af6171c9a690089af740341628fe6817b1c7c24080d5018601b4035805f01d602f42458487091a35ec80d900d205e412477e82c10ba6154c7c48f6109aa13d401d81f326ca38fa80dc7150e46034c068806b0b96171c7af8efb10220e241c58405203935ee7d685c71f5102f6037806d137202f47d385c71d3526e68009003092a171c7ff40bd817a0c4c4dc80eb00de35ec1608f829af705dc24a8d7b03fe445a6bdc7150e46034c068806f1af610141db8870817b0c4c4dc80eb0e2a1c8c06980d100de02f480d936702ee12548c68389071610146bd501b8626212c41049b980de01ac77a8ef7092a171c77940bd862603ac38a8723017a26e49aa901b12294d5638a872301a60344037935526ce05dc88b918d1af60e242025367a07e172c7ac535580de01ac75985cb1ded406e18980eb0e2a1c8c06980d100de01ac2048d7b080a0e24408918d02fe3bd26bdd0170b8e406a4dcc7150e3e14cc4dc4009992a3224240806f00d601a49aa8009111a35ec6d98e9b1b6234ac2478da30582357412493670e461c7c38a85cb058a35246c1817501e221c49b58409107e14cc488536b80d201bc06980d126d336741db8404a6cf01a403782c11aba01ac6958db100be009c00b85dd033a1bcc30082c508ce360c26a925509f219bc07983131b5e33ec28380411b5b0bc46d2d0c10e6535ee446806926aa1204036806b00be009c00b8d7b1a6235bc6de84830a1236a41608d61049236b42ee819d0de6180416284671b12135427c866f01e60c4c680804105e23694860c84f02a222726d6c06d00d235bc124806b1a62034c068805f0e461c542e582c51a9e36240f980f1062620fc6d0840507120a4c3cb884b0ea920fe18981f300be0e2c2048293107e43026bdc88d00d24d54240806b091212146978da70aea35ec39187150b960b146a68d8702ea21c406980d100d2245420483b7080a367a6bdc06901a6009c00b80250de6180416284671b0e13e43378661113a35ec67f488d80de01a46c88d9709123652004cc9526aa01bc03580690b9200246c88d271b2e1e1e6a281b10fb1002664a9355111a4dac061848101aa154c2e3806f00d200243c3936319f6121467c4009a6d6030c24080d50aa601bc0368069004e005c0048d6b090a4d0c6b44009a6d6030c24080d50aa64da4004478781864d9a004c5c900de01a435e86af00121e1c6d1860b1b591e1e0378069090a1e1c6c140098b9201bc03486bd0d5e00246c084851b05002604a808500de01ac034805f062649743c38da31a52351c6d6857502ea07cc28b90d50012004423a478780d2025492e806f00d612140218d2b1a9205d40f9936d0f0e0bc41608d5ca6db034403780690396073c69d859b0acd4dae061848101aa154c34f85c90b8e01bc03580691b6634c46a781f326c6340404280e30d5e371428b8678a6d3030c240936781aa154c013801726854d8e00b92071ac719a4379488d992a4d542e4848100d601a49b182c1111a34c46a78d611b5207cc02482c51b1203bc6b1906aa6cb0c4c12482f11b4b1ccc04e846f0e961e5c14a4d6380da01a46b7831300de36cc26a80d300be00947dc866f0cc213dc6dc82e71a02143c6b1488d992a4d549b182c10b92171c069806f00d601a40128da51a5635240ba82c51b061bcc337866109ee0b9c67d9361109e0f0c4464da58b9212040358069090a34a46a381f3058a3604077906b00d201b46b483131ab61354069805f004a3ee4337866109ee36941738cf90a1e4d8402087329ac74d84399431180da01a418983111ac54d8e2798c9520d64d52446c88d079622bc85cd0b906e94d8617682f11aa94d7e4ac88fb066a22729aec5a70b7d4d5624080d5018601bc0348dc31b3236d49858489090a36fc6d582c126aa1bc4391871f058a23ec2a989591b1613d419a830f11394d56034806f1b6a370c2428dab091236fc2408dbb81aa030c6bed15319c7) (ReplayFast.packedGroup 6 0x1c9e03580691a0a038401b806d1c8e017c9b282c11c8916ae070803700da39f402f93651ce9003622f800c8a6f1c9c29d426b8b5e1d6a006c0bf09161e1c03487db0ba61bb4004806b1a0a15dc100806d1a16135428a848104d61a7c29b863f0c120b043ee8d0908ea0924006882884d701a4376806b1a0a08040c38d0701e214ec3f887f90b55061e2c08219034e21744ad81870ee64a2a05fc7870ba600240378e331cc23a7c03780691a263a3c376806b1c9e080428580ed00da39ec240805f004e005c05f8e8d0eaa1d6c3a0878f0f2e1fd4135846709aa14ec34f863f0c120b0414a82491ce509ae2f986051ce600ec12490dd04d62084149816b06e239941c4838b079a104c74940bf80de01a4689806b1c9e39647328173017e39aa6e9c8211ce502fe03785a909aa02fc6e984ef23ad02fe037806b1c9e01a468981731d1e080428580ed00be021401b8733017e3a1272cc06f00d2344c747806b1c9e080428580ed0b52017c72c87550eb61e5c3fd85ab0abe17442d0925500de01ac727806d1cf6009c00b8e6b232e054c7398e9784920a4a72cc0c300de005c042808b010e374c74e8e5903c213bc0594e8f80da01bc73d83131d0b0b147424e8d81aa01bc042808b1ba64b7474e4e618aca174a719c5d31b7712047a68dad8b9a1bca3c3c7870ba60024037806b0aca3a3472585771b5a173c7304dad80d6392c0348d0f043205cc0d4885c8f0f174c03780690aca343c746848b1d1d1db63b685af8ff616ba3b5c577129d1da63b48d9109263fca3b4c48d090a363a2e9c0090b5201b403580691b76174c44687690ed636b428a87871b1236f46988d6f01e60c4c2bb884305824b5c6b090c304920a4c1c4838b1b42339c2ea47879b5a16a42b887869b5b01bc03485a900d636cc69585730f0f17542eb86eb033a256c2c4885c8ed722342d4806f00d61dac3c384951de605dc2b9885d033a175a3c3c06f1d3616a403590391fbe3bd4076850b062608041608e5500760344061806f00be17542eb8723033a09140e581e51c72021417891128ed712342458ce48ba736ec004848101aa030c035805f0ba61e1c3b58487091a36b47198ed31dda03ac7a682c122a641b476085531d6e00ec26a84f503ee4d946f44e3380121dac2408dbb0ba61e1c243848d1b5a15dc1008481091a121c06a80c300be454c2a984d51d2e3f5c0758c9500e605cc1608f511efe20d49b28e329b5b01b40358ec91f3a15dc74b476b8012174c240806f00da01ac3b58fa51d8e124c2b98e971f311dae0048dbb0ba61e1c24080d5018601bc035805f0ed63bd4768849301d60c4c7738f4d22a60b0483685531d7e3acc273803b02fe07dc778807724be1cf23b5c0091b76174c240806f0ed646847ef85731d2d1dae00482010ba6120406a80d3018601bc02f802506261dac0bb81731eb241b47a6902322a620d47dc8553233638e481986610a220b9c8d182ed1f811dae18985d301d6002410087870b521dac88b83891b5a15cc42e83cb0786256c85c88c09b5b12040378ea12032339c2ec86f3033a104c42b86b501aa030c2a9866f1ec221aa673c0d301a21c8c38a8404992b145402f82010aee210c001c0eb06261f4486a873d000601da3c3c5d300de00243c38c9520011e1e0378009090201ac0348493091a3fcc76c8f4d02ee15cc6d6885c8ba71204037806b00d21e1c2e98069192d174e0048ce71b76454c2d4848101aa034c061806f00d601a400b80250aa63eec6c18d2b0ae6174c37985d90cde198427b889d26be0b9c7528cfa8ba7034c068806f00d21bac39187150ba6256c47d8d490b1210249b4885c9f77030c24080d50aa616a4036806b00d2005c28a8571090a210c4ac8e971b023eec37886eb0e46174c47d935f1a8e0ce41608567061e34a46b481f30fb24cdc09e86c924613eee03480d3002e009437985d90cde198427b889d26be0b9c67c8ea5a23e4d8274bcf4d1a1b1bcc38a895c99cf36ec004848101aa030c037806d00d601a402f8d0d1a26343c6828d0b1a2e14541008577062612146888f4d20d223ec68d855312b2135427a8339066a339c39982c10082342268dc06900da342c0378d13004e005c2a386af08ce346c3128e968ed301bc3b48ea51d42125474f4ea5891a122c752476980de01a43b48d129d2f182c4aa4dbb80121204037806b00d20b144468dbb0f0f36446938d97090a363c7a6906d0f0d36ee446848100de01ac0348c9520023b64249857302ee3fcc42e8f4d1b5b41b40d84c95911a12040358069090e123476e8ff90aee3d3483681b1268e2172446c06f111a125e24b848d0a27122c8044497a00202f624a8ffe8013325400484970916123428980bd058a402205ec481090e123405e8dbb19130b147fc45138012125c6448c950a2526e613192888a2702f4289848d090e120406a80d3018601b4035805f004a1bcc7a6902f1dda3e747eb85c922a63ee407583131ea2154c81481f309aa19bc33084f70a1e0b9c7198e971f75144e246848709161204036806b00be009c00b8fa92056402477d8fe30bba1bcc16080eb033a18047c284670076135433784f91c7a0bc48609364892f322464a8009017a1204037806b004e005c24b8513092612548108fff1de60b040bb85dd1f02067437982c50c023f74233866f09f2)))) (q (q (ReplayFast.packedGroup 6 0x2fc01e800d0ba60024240806f00d207dc1358d911b1e14542418d950eea038c6868cf681c71d3c06a80c300d2017c04280e300861d6c2398319062e154c6c68d7509aa026c0e7883f87a234e23bac06900de36440358d270aee14542d7426b817e00f400685d300121204037806904d6344c03780691b461dd467d804301c607dc10c85a9107e17348a98d0b0de520fe034806f19f6368c2ed8db10de21c8c38f84dd0582140c162894911f20c3c6c1833511311dd6034806f00d634ac10c85a91a1a176c6d887230a1603c416082c51aba360c1248313107e36746738389075a0a4c659879503961dd40f181b71a7534362e68d090de5342e06a80d3018601bc034805f004a154c26a866f0cc213a41738daf1af2144418b873305da0bbc6c182bb1ab9342637880d5018613dc9b1855284d700242d48219001a00f468486f10bb602fc0fb848101aa034c0618069004a454c16082c50aa619bc33084f705ce1e1c135857719ea33cc67782eb113933061898cc09a1300242e9800d007a1bcc2e68ce10aee3432670c06b00d234a466fc4831a5d323e03493231a2909ae2e986ed001a00f40348c8f0012174c006803d017e0b0424180e3010a07dc3c385770a2a08642d4848101aa034c0618069004a0b141358d871aae173412491530de6154c424866f0cc21824173882919830c5c6b9426b81c6021428a81f700be0c4c135484981aa030c37885db22a6154c335863e8f0f120406a80c300d601a402f8d2919d2120c02180e31a5e454c2a982c1058a135469093651a4902fe01e800d0ba60024240806f00da01ac0348d6b1ace348c6b485150402120c6b685cf0b9a3504034806d01aa034c061805f004a1bcc8a9855305820b1426a866f0cc213dc6a98d6505ce33c402480ef06224d4a01ec5d309020354061806f00da01ac05f8787092200f47c88ec71f46173c2e68f3102e61bcc8a9855305820b1426a84f7101e3e2a01ec5d3007a36b44244cb38046005c2c7814a909300f43c38491017e174c00485a900de01ac7ff8ef304020b144248fdc927b0e2c4084849862603ac035806f1de6034c06891951eae176c0b988110e461c5488b8389080a405a423c17305a343bc03b403d8f0e124405f85d300121204037803d108e0b44125824910920b047c0484981aa034c061806f004a1ad42a982c10cde19841738f66908f01bc0358e4f1d3e3ee42e78e8f1d3a399404585110582374a01ec787007a124405f800d0ba6002424080d501a6030c037806b00be00949a28ed90d6a3ee42e782010aa63ff49778f450cde1984045851101d20b9c7da8317219d146639e807685a3174c37681a30f0e00f405f80090902035406980c300de01ac01282c1058a0b4428c86b51f72154c26a866f0cd6198427b82e70c7e210430488471da23cec7d88fdb040203a418b85111051211e037806b01d60c4c14a8795219a430c3a4873d00ee211c75f88451bc5211e96b81730a223d5228cc6f10b52176a168c787092202fc2e9806f0b9e3e047ee8787092201ac05f806f0902174c2e78ef3007a00242d480d5004e03ac18982d1108e182431482950f2a430c3a4884125ae144428c9031207a190c26684d509e238dc422c2f101392106422844b1082198442442d181a60344061806f002e009435a865d0cce19a4168484781aa034c06880c300de005c012863f0cd6197c336855305a30b9c05a8fbf05a238da3c3c00d017e01bc66f46bb8fc23a9c43640bf801a174c037806b090e122c3c380bf268a1aec76b40bf8916121c0068ce10ba617342e780bf0f0e01d40398487001a002442385d3090e00342e7878702e63302423c4d500da01ac02f8ec51d6207dc37984f71bc20b041628ebd26ca3b3a3c3c487001a335400485d3001a121c3c3806d108e068c73c82c5192a3a0a423c009001a121c3c387f98aee21723f8c2c51fa91e1e0358cb6817f122c243800d0012120406a80c300d602fc3c3885d25da15dc775862b0aa51e1e240800d090e122c06a80c300d61e1c74a8eea8f0f174c2458487001a05cc67085cf19811aee0b981878b9e3d0a05fc4810012174c0068487091602fc0b581a3030d02fe0358e4d0aee02fa0c3c48b090e0034004848101aa030c037806d00d64d1476b8f8f0aa6325435e8fc4817f145406a80c300da01ac02f8e991c9a39e42a986bb0402173c35e93631cc63a0c6e88173010a000a006c5d30902009c00b800d0aca119c05f80d50186061c24586330aa632ca0c3c5d30f0e1bb4240800d00d2159405f80090b5201ac68285770fe21c7c68d81870bb51fc649e848101aa030c034855312b214d468a47278626182c4238828801b174c2b2800c8b5701ac03481f70402347a006c009017e174c3c3800d0e4e15dc22385810dda16ac24e87e110561f6e373895a8b57174c3c38009017e003439385770402145416285ab0fb613d465947db80da017c6eb8dcb1b9a139c2e78dd51b92022c0b980028b57145426a872704020b142bb806d00be021407085ab09ce173c16087f11cee397c73887db02e6437498a92e88fe3038401b808500da017c3f88173000601dc736873f05e21d2404e47f180da017c72e93651cb51f6e02f8e5f1d0e39c40b9881d224643722d5c5ab1d111c9e26a806b1ca213d42e78dc71c8607dc39382c51c91) (ReplayFast.packedGroup 6 0x7ee085816f01d600e4240806f03f63a6c874873d0e7e1d8c3a4872f058239541018e37092a38e2101c249004e005c10182f109aa09a42f9846683f703540618027002e3edc27384d502de03ac01c80770e7a1cfc3b187490582203c18982030b9207ea101c06f013602740e8884505da204478383d11ecd07ee037805f1c7638d4100925e821703ac01c806f090201ac77a849502fa3bcc03b873f0e8a1d243d880991bc6042c26a809d05e20b0475f410b80d601bc0368ec7062603540618027002e154c233869f0c0a0cf41788ebe8133035441a400f890214dc0048c91059e0b1401c806f024601ac0d385cf0dda0b04007816f00ea3bcc7688ebf067e3b8c04c8de30e9e07ec0f0810b1d550266035806f00da05bc76381a70072017c04282f1013204ac2e282671dee1e3c285820281330bc4124831310620264203874b0f1e1e5c133829306e20e241e641fb80d601bc0368ec70626173c77981a70186017c00b874f03c214c475587790eee021c0fd87b10eae14cc283833d1de20ba427780b48e9f03440618017048a02cc27c90688a6301ac03781cb03c245ec755433f80d601bc0368ec705823afc12483130dda069c06880c3004e005c209879d048a0e240e582930f2a1d2404c8de3232a180427c846681330bc404c400f9922002416782c500de14dc16086ed034e160401c812300d61d3c07680770e7a1d8c19f800f1da204248cc8fcf0f3a17141c48fe10402056219fc06f05821bb41628039024601b40358ec71f160424035806f00da3b1c07681a71072017c03b873d0ec60cfc7cb831503fe1f44298850710b6203c2778fa0867f01ac037806d1d8e069c3ce83890b8a05641008fa6801f03b4436821902460c4c874873d0e8a1d8c86687b10582003c1c486e1105620bc40687cf0f3a2044124829510421834206833e904343341898249052a20e402f860d067e14341f187d0902301bc0358ebf1ef204248cc479d882647e41e6400f80de01ac42a918d05260ec475f800f10ae46648e5474f859e14dc37681a710da16042238ea88a6f32440378009059e1d3c29b81a70f3a05bc091856d0aaa217a3eec2c107091e8619a84108f3b01bc03593271de51d3e09185cf0add07f60fe81b88ba7034c0618027002e4ca41ae866f0cda119a29bc537092a124c8104537a046124481c433783fe4d3a167c2cf00de330a168c7110de50b3e0048c91007201bc036806b02f214dc167833705a202ec0f981f51db23b1c7798ed1092a43a477a873d0e7e1bb4866875d025e003c14992690b1e21b2168cc91001205e4074803905a10cde1678c9101d2002401c806f00d60b142e98ed8859f14dc648800902f203a4061806f00da01ac00b81cb03a6073419b8fa31de638dc78e81f301620ba4167830105f63e047df90dd04920c5c3d042cf80d601bc779806d1f463f7442090e9222e1cf480b879d07a20b3c7df43378012074c0e58c9102f203a403780c300da01ac02f801709221d3c19b8ed91d8e378c77380b3016213bc17482c51de23b44420808b0a0e43a439e87450fa21ec410e833a866f072c0048c9109221d3c0e9806f018601b400b87dd1f22381c7cc80b301620b1427784f91f163e84045850710220cdc1e88f631f2e0c544104811858a43aa3eec00903963244248874f03a601bc65380d10046072429b8c9100de00240618017016602c433787dd058a223498d86f30b8613bc9ac47dd8fba21040618017016602c433781f3092205e4074806f09de3f4c3798811222e0e2467390128fbb21040618017016602c433781f3092a05e4074806f0de6211c3ee850b0a0e40d42e19032908f02240458fbd07a2445c80a484180de0c4c18c83171f9e0f447d847dd83e605e4074803900be433a3a7c1cd039605e4074806f018601b4035805f002e37bc7848f131d563c6405981f309de3c6c162808b0a0e3c3c399d0e9062642fa2e9c1f3108d14de2e981f300d601bc0fb8ef7192200240bc80690246120483585c10a6e06ac68486b783de21322e9cc91001205e407480390ba643443c445d3992200240bc80e9045214de0378009192214dc0e9806b1bc604240368e071c4a05e40748039024612042e98f4d1c5e124c71c85c10dda21247dc82c10c5238d403b8e01108210bc032873c8ba701ac0378de300d241ac3798e3b0b9a06ac2d78e388a6f072c29b45af8ae6217229bc0c3002e02cc27a8123090234342b743378186005c17e80b084970224125872884d7253c2c0920281c7074c8b440bf8d9215b2021c06f00d200f66a38d4d09063522006c4831ad9002601e800d0ba6002406980d100de01ac034805f004a02fc071826b066e368c6a48d2b1a26069c2e79195040236c43cf850b19f6021402180e709ba0b146c183130a6e1ccc35082e905da36dc6bc864505cd0cde24080d100d601a428a85af1a2234a46a381a30402173c8ca8da70f3e1bb467c808501ce1adc99f80411aee356c19b8603266d16be03485af0b9e1d3c3bac2c51a851d3e2d785cf0dda173424086f3062601a40358d1f0b5614542d4805f1a1221247dc925d0c12352c3ee881c8b5f120c28a80d100d2017c6478ce11a9a068c10085770f3e33fc1628d8708e716bc042831301ca1d6a135c0e3007a00342e9806f00d236446c78d45039f120c2e78d9481c7)) (q (ReplayFast.packedGroup 6 0x34c06880c300d208ac114840703960734202919d1a790a3e41c81f300d2042402f849721a603bc207400182a2011c007800900d20a3c6de84830a1236a424b8531083a00040ff833b1b410006084806900be05648698765010a022c000875d1a0236e4277833e8677011c19d839925e601a41478dbd0012048c06a80d104024c5c90185be867714c4034800f051e36f4023800902120544284833b01a603440618855107a101467382370b5e17548ce8d8921b634f40fc85368a6301a4007828f1b7a011c004810902a2142419d806d1ade034c06880c307120e2c6d0840519ce175486d8531233a34f404385af03f214dc6c445af858a011a29bc0691b8a03cc35086788a6303441c48047001204240a88069051e36f400785090676034c0368d6f07163684202848119ce175437f90db024601bc11b92ed0c461b242b4449780da01a46b78313081d107603480f3081f0b146c4433b80da01a46b7805f0836104c6c48da1062603cc1c581ff21a620e41d9883c851f05440078009021201a42e48dc3039f080428a85770eda0b3a0a8c009024605442b74187824615ba0a8c4810012048c023806902da353c04c80d501a2008c0a8841d047a175490185690b7e0724366908e82a3120400780690012011c0b5816d1a9e02646de850900da35bc06880c300be009c00b82450396061c37882c5265218046c48467062603cc82f84d509f24d7c6808151010a00fc3c94187801e01a437987150b96370c2bb895c81333d348364047801201a404c8047030e05bc0b88d96830f011c007806b00d2349c2468edc808f00240918099260a01a4007806b008e349c24585cf25f9011e004812301324c14007806902de061c0238577092d061e034800902460264982800f039e4c92023c069013200240b78123260a120403685cf1b2a011c0c385d10de6174c165418780d20264004816f02464c142e78d95008e08f4091838710fa04ac460404780d20264004816f030e33dc042804700da359c2c08123260a08640b5800f09020344061805f004e005c28480e70c0a119c26a828f048a17142c681cb1b3223ec4ad809b04021b9c3a3882f0fa21f3c1898319081d0a3e00b8481004e0264004816f0c0a119c26a8069030e33dc073800f0a1201b46b380d3004a101c147866f0cc213b41738d93057e35d46608431067a35fc17687af06750a3e04c80090246465498241878132002409193050186061a023c069013200240b78123260a030c01f8047008a33dc6c78d59030f0c148ca409980d202640358d27030e2234007828f0aee14662c7885c8a17163c122428f851e02640348187111a125e2e28d98862f201c753428f813201a40c38d95001e1424004806b1a4e04240368d670246034c06880c300be06a46a2883903e603c418b8767233220540ad8d8d071211a42bb8d99051e1d5c3c5822b0452101c0e581cd080a467469c428f907201a40358d27021201b46b3805f06260a3c6bf872b008a0afc6ac431780d201ac69381f300da359c02f87890eaa08a418c8317039a363441f8d74867b1f9425b4187830e02640078009024601ac03485cf0b92365c0d78d990ae221720c3c06900d60264693800f0012048c0d48d450fb221746cb85770b823662085cf4d01aa030c27a91f30aa5026608580e901d60384007848b0902061c7e58e1b01323cda0c3c10b01d203840078487091a120406a80c3067a1af42a9849709ea061c7fc44979bea173c715433d89022234037800f09164d1408580e11c5200240358edb021203a4989806d1f2600e415f8f75049207ec27c919483f7030c013801708ce02d419f85f305d21d843c882688217002401c80770e7a1d8c007848b001201ac08581fb067a223476d81090b8a0b3c805433d821607ec007848d00d60cf42e78edc867b003c24685cf00d2003c004812300d606bc2e487f9201907ee39e87630e7e002401c800f091a048c036806b00d2017c0d48839067a36ec7a58edd1f2a080c40a81f30212401c287843103f50cf60348009024601ac0d488390e7a1d8c39f800f091600e4036805f1e923b6c7c9881503e604240ad846908da07ee0fd8728859f08042bb815a83f70a3c3e8410b8e7a1d8c007848b090e1234004806b1ff23fdc76b81090b9e45047a185771025003e0378c91059e003c08581fb2636173c7ff41fb82160024035806f001e3b64648816f059e00e42e78fff01da14640078c91001201ac0378ed902de042424082cf0216173c7ff80ed0b8a400c100850b03f6174419e8fc7082e174c379433d80de01b47c8805f06261f4404480871f6a0f4478941fb80d601bc76c806d1f22017c1cf8fed06320e2c41e90d282173244004806b00de003c76c816f059e01a40918497200206bc2e485af2005003e1678c910012120406a80c300de01ac0138017058a14dc007810b248a3f7c24a8fdd1f6e01bc04c8e1f01c200e426a81fb0e7e01da0fdc0e100de01ac768806d1f1600e43a4809b013a0b040e88f6f1e1e0bbc4208fb1231a0f441c58fce8217003c2408537059e0024648803900de03ac085816f021207ec04c8e9b062643a439e873f0e8a43343ae87b10582395412482950c120cfc06880c3002e117c09781cb01620ba419d833d080e1a7c12283cb0c7d0cfe06180171bee02ca101d20320cd) (q (ReplayFast.packedGroup 6 0x340b78839001e121c01c803f00020424023848100da017c2e0800301d2010c7cf800b040607ea021c009001a05bc00781cf0ff1000e036805f1ea63cbc10085150aee0b140018f38801b00fc0008009001e048c006816d008501962418dbe808701a42b6855500ca010c2e2809b09061dac6d5409b8b8a01a43b58dbe80cb01a42e785c10ed63542006c1cf0002011c00686ed10d900360e78839007e00042c0800f0012048c24080d500de01b4034802710ba4bb423485770ada1b8436286c90aaa20ac31187370ce621c433f868510d6134c35186a50a5e120c29a800d1b5602742e28d46807f00fc0048001008e1bb40e7816d10da111c2c0800f09024bb43708825100618a42fa8862807f000402386ed039e0024007803f00ca02ec223858101361aec24e409b800200240078047007e019405d848100da054408582c50a3217049ab857709aa3cd47a08dfd01d6026a032c047000200fc0e7800f0012173c16080e702de20e401c810900da171428c84690aee3eac7c380650e7a43a41628fe481cf011c00085cf0dda00fc2238581001e01a424e87e1105617146df85770fb502ee240812300d205bc6a6810b058a33b46a1806900da350402f85c11a32080428a857708e500fe24081cf001e0024013801701ce05b401f846710b64bb429a862510d500fe00480e702da03c40f984d5007e02ea04ec16d09160c4c04e403f807e038a05dc00901ce05b40e78001008e1bb4436883901e207cc007850909161604084805f0a3211c423485770dc220bc3e782c119160114125831100ca02ec3c28319081608aa188c06d00d2125a125c1f300da01a499a8cf11ae213e40f3c5c30de5039e073800f0916120400080470012079c2e885c50496142403680690dda0b04379932909f213b430082c50c7e33c46818cef19ea33f43048201049203cc189808b1051092e00085d1090212da0f3c4810a12122c061806d00d2009c00b8d4119da0b146a180f30626079c23380b50be6180430282e91a7e1bcc02282490b8609a46a887910aee210c96b41e7891601a40f38045067d079e034848b19da13bc6a5843109aa120437685090a5e042484b808b00d201b46a082c51a860c4c07981e70d3e14ec19e87f283cf01a40368d4100be18fc30482c1087234fa073c00f0a12122c29781cf00020024084804701a601a40128095007e039c0f3824b1a96136429b84ff0cde198417382c51a860b04188453780d201b46a0848100be009c00b846710b6181469f85370ee9092e2408027002e092c23386330c52250c29a895908e22672125c5c501ce0254284848b0a5e034c01284d509fe19bc33082e7010a01b4034805f05820b141888d651b1636146b98cc1040210c4125431180d2017c18893611b4914c606a8027002e13b497f846683cf000424081e70ba2495425bc027002e4cf423341e78002003c023802701aa0254245848100d2005c29884670996180430281e70e46170c38f82c5096e35420f3c00f091601a400480950a5e048c2ed859d0b6633ac0f388888a63122c04a84ed0a621bca29bc249062621149b2874b029e0e9a298c0690e46170c38f82c51aa20b0425bc30f1a8615dc9af4497858a359204ec0f103e61424084806900be02743f284b7192502ee07881f30a1202ec869822b0716102a21cc2490f3110768618294881f16740e4433f858234fa19dc3d1084d02763b2809d0ea5092e1258752851f190c37940bb8f121e143b387d1013b11b40ad400d80da01a40068d68813743a439f87490072027408490e90e7a1d8c8cc873f0e9200e402f80bb01360bb40e882c11e4e3c941e88efe83f707cc08481fb0ece1e2411481d3058a3872101c0e9021610e40fdc2cf1fb1073e2c78000801707cc074810921d20c4c39e87410ec64334409847108da002a05dc085017505462408487091600e4084806f00da017c7a78f3302a237e404280e105823ca405dc24901764374234923a82a305441608f2882a301b4799803900be09240fd84ef058a3d7479e808b086248ec87440bb8492021407090dd0e7a1d8c866806502b611ac05d8294800300240848047001e048c0368001091a122c0b781511f52073c96482c51fc603ac87483130e7a1d8c86682c11f0a46341248389052a0b3c8259048839f003c000848b091a05440368fa9001205bc02387f92092073c2ee934d00da3ea40b7810901d643a4189873d0ec6433416091991f0a40748c6824908264d2a0e7c00f0916123480d8efc82a30024000816f024601ac03481cf03562174004800102de003c034812300d6073c0d58839090e1234036805f08da05447ce8c891ea23f5c07481f30e6505460078009021200040b78069024601ac0e781ab0ff205442408f4d20d50546240800f091a121c0048123205e080c0858150839f073c2e48009000205bc0078487091a01b47ce902f191232547eb41cf8012048c2e48481001e00040b781090406042c0e78151801e002401c848d008e01b47d68e3f208e35ec042843121d21cf403282c11f1100060048001001e15d4091826a80030024007812300d601a40a8800103560a3c236885c851f05440348009024601ac00081ab1072353c0368d6f008e003c1478389071636840f9806d00d235bc084805f058a362418980ef0eae43543c585772616) (ReplayFast.packedGroup 6 0x262c13182f70f4e1eac84e87ed09c625b422385550cfd0cee296832901b9076684f837483ab26ac33488a881c7075439981d508d2038c23481d50ba6198c0ec851909aa1bc40458085011216740e08cd1195202dc07b80f90675038e32f8663010a022444f896504c6251404580850a32138429784e3088e198c3788087011213b42ee856f0ace082c40d855501c637c43248dea83b314640ec872b0e66198c32f8087011602142e982110b361af427184470c4a1eac3c087411116076c3a3c1230ad91d0622382110b3616cc0e481110ad91af63f787ad0c4b1af48fd86248e571cac3318087010a02244b681c1197a0bfc64e472b8e561cce4b685b313691cae0ec872b23f6174c0e0889e8e57197c3d387ff0ba6070444f89650e4f098c2fb45d3810e022c0448cbf0c9232f20ecc9010b66245a0eac46903aa1c9c28c86f1011602140ec84e10a5e13b42ea41d983b2197c33186f1011602243f487ef104e1eb439586bd23f6174c38386430c8a3342395c0850112224c35b890483b3221428c86f1010e022c04284ed0baa1764297821909c21dfc0ec47278a32135437887270382168c2d286c50d9a156c1ed8649099a149c38389b48e4f146426a896d13021bc4043808b010a0224393852f0bb61cac32186451c260784786472b8de21c9c29785db0476198c34f808501121c1c38686c70d860ff41ae873307b61cac70c86a11c151cce043808b07a2192479186a11e211c9e33186f1010e022c04287270e0e4b0c38686c70d861b6449583fd0e660f4432490511be23c2c7908f230c16481c07d8f1b002e4adc28e92b88e6724ac04280890cb60f6c837872b1c2a3864708851b0c16491c7028033054d1cae32d86630de207842ed851b240e007c92347278cc6020c043808b010a022432186450d1a1a2c7e18e131e1a481c07d81bb002e037237fc6c707a91af60428089116a1adc4cc46958662109a0eac4690a321bc4043808b010a13b42ea85d90a5e08640818231047a13843f7878303aa076444241d58116021428c852f09c21fbc3d6878309aa021c04486630cbe02dc34a812303aa220443a86b784c60bda34ac087011602142b4856f2406415c8338df08d271a4c452865f115113b62c08519011602142c5858d0d6e197c34a86630d7a14d422584ec8d7b24dc44b86bb84c6418a34ac08b010a249c34a89928d6f022c042892f13621a5629a91d88d2719b4331898a8cff15b409183788cf3162c2ea46258b66227a2e9c6d10dc622c22d7c23d0bb516ae0e0824a8a33146432f866b128d146628c89410cc2262a28cc5370a32198c33789468a6f0224042826305ee4a843d3451991361984454450f86ce0e8224bc6f1096d11a6234849688e71634377446988d222f423988d50a322334225850e8a33197c468450f8116021429a84ed89c21fa43ff85f4896f159c36286ee88d311a424bc4ed117d11a60458085096e13843f48827092e12dc468846908e62354331888f066a22e426a88c7066220ec3788083010e15549018567024601642238451245a21dc09b823d257600d42ee85d9042e17bc2a78541256e41e491f859d0cb512de463808b010a13b445f84b70fd6138c223847889db198446844b7905614bc46386f1096e175424bc5810b2a125a25bc5b311bd125e37088da88f3162c908446988d22354239c65d11a111a646880850112198c44782f50cc222fc04580850f561eb43f6881f0d4e14d445e84e3088e162c2b38555118d10e61f892d888631a9c92486e6867f03ac002433d8d9a0e92192c36107ad0c460b3916b036509ae07d80b6800f149c194864f0d2d00160028006849b1c5438540e7806e039a125c5550b4508ae3678437040717ac01a41fb9f8e45447e541cf8c2e11e20a8c23702c5042e12a832481cf0384873807681c7077c82b40bb8cc217b42608652813b1c7c6b1409b849a0a9a04cc69301b61a52023c2dd0611010e3978794807f0bec01cc0550161003e02784ad0101002e8ff86e28013182c96f400381aa034c333930c8003000c000800f00121204035800b091a121c776806909163bec0858de9024600e40d58eb703a605e435b40398902002c246806b09163bec24380991dd9002e0358069024612046988489090a34bc6948f4d20d634cc2b8806b00d209ac69840038002003c00484810006002c24380390b8217342e7806b01aa030c3798d0d1e9a3ac47778de101d205e40fb86b5223a038a005c0030002011c0078dad0b9e170403580691a6616ac68f806d1a4612047a68d090f0d000e2c0806b00d20004023800f090201b401380170006002c6978d230a121bb42c782c51a4a03cc02185310c0234b4233808b09f219bc1608ce91a420bc4124803e808701ac0008069001634bc023800f058a34940368d230582348412480430de500fe457884f007e227202fc74b0f1e09a2021c0f30a1201a4035806d1a46174438f87150b8634cc2d580430c12212c973404380d201ac0368d2301aa034c34d87271a6900fe23892e70dc2208c41687f70e7206140fb857a801b143c999400b800201ac007848b1971000e0358ce1090e122c7754001801e01bc000803f001a121c245800300163d3c2e2804325f1002e023800f001a121c245803f000601b47cd800902de017c00587f0800700042e781cf0012))))) (q (q (q (ReplayFast.packedGroup 6 0x181a703c6290db9381609e90af0e4a07b2700c361028e09fc1c24dfd81a60b9a6fcc20903d137de1eb83d90122374a6f7c08f01220f626ebcdd3006a37560df8d429ba70db41b780349ba3023c04681ec9b9b08cc0f780f50355372e2f2825a9b7b0f641eb80910d8e36f26e4c3ed084935f66be88ae9903320419a8b02910b22142804dc7866a102a6dfc31f05cd36f638b83ed21420f6419487089b77111401a4db986ce0fec36c8d5107511cce1ea87330d9d36c638b83ed0e1536be22f8da9886a13326d3c63518c5369609e85910add368e11c84269b1720ac29a926c9b0b20bc82c4d7b81ae085c8504d7982464a32358c5930d6135de1b383fb07ad35661b383fb07a9350633986a49a7f0cd43524c9f812e327a664c03506da08aa4d8c71113611e2e3c587171991338612e90ec9073160494645d38126174c41c871f19c234cc6b187ef0baa133c268858f01b603640198031003e110421a874905ce35042b681df1ab1342e816903b090e36fa553c6e1104a1ed44a38af08f2716048f146b1827a15ba2e9c5550e3e174c2c6920f0baa159c445854d0c6634622e9c71f1ac615542d181c5036a16ac6858d3f23c2199435885d31a36163c5ad91e10cca34fc3c98a9914b22a9c5408a87138e29dc82c844b265a20923c9cd3f23c219943c94d0b8e3e358c2aa85a3038a23dc2d58d0b0cce151c3f785d50b02163c12280f70a06111c22f8d7716b2002c5a44d779ae21b8441288030f6a35dc54c932b14b135de4c0932b1aeb49f44eb4981a4fa28ea3c9c555096a30745828c6f012e098c3c981230ada111c4c047938f26076a6b8cc6d13562c0a6b2d1b903ad35666a190a122f21b1c8c74d538db617ac3674d5182160f526a5c0ab08c2140a6a1c3db07ae0c9c1734d418e4216bc3f782410e9134fe33391e09a7b18cc6274d3b8d960f52699c66723e534be94183749a5b111c2b64d218246076a68dc5550ace480c68cc4351a2b016423345d38a9a174a358c3ed0d6134461db89369a1b1dec0eb4d0b9a1613340198027003e1d242c788749a171c7c064851b0fde142c2ea4d09888e1d1a681c36707ee0f5267fc5910ad133f6077933499f71b6c1154cf98aaa33de02d8cf180ae15b2676c3670daa1b3a675c3310e6b1cd43714ce9880a0f521eec36707b9322e1988c8a99cf312462d927b15e1338628d8ce0926f0a9449b4ce18a8e133a458cacb15d6054c4ee4741839222c41ec472b8cfe1d04293872a8d63199c35886690de2024c38688ab0a4e1a0c27680dc99930fb44554cc387f248fa660c6d5076a0e8265ec4710b0632f265fc1c507fe168c362870a997b1b84415880d0c1932e610c91c499530f7c85b4ca186ae108a64ec6db074932562cf86ce9927035c1224c918c762caa647c5470bb5322e10c841099130d6489249b18da21c1a4d5c2632549264e131898da40a17e24c0c4e312e74acc2fc494f80a602e24a4c2410bb1251e1318372928b1104969494386ce0f9c1eb49378db6143a499c639190924b602980b2925747fc37049278a36175247cc25d06e523de2ae81c70b45236e28d84cc91a30fec36c870a917f0d9c91a48bd8876148c266479d886a1e72458c1c922f122ae37f870a91330d9c1fc83d4912f0f5410781c8911b02b4185488b89ce146c2b385570aaa134a444c0c909a51fe63fc86e0910b134c28d85028e93024c01a814b0e9121f609a912e90ef036420248758126159c2b484352261216e23091dc90ab0ec41cf484d8b1e212e088814a90931c443c44847800224e2422c0011269210e00088f69083048c1ba438f87be0e3a41cc027107120fe10c840c907b1c6c379483ba2061b8241cc0d509a5110e22184d2906b040c0f548318e2a4b0a407c5470e3e203a410c6d70c45207e1d1881d841a045c0e4481584ba204e99786e68f6f1edc1ba481187be472a3c5c3ed0f15203e1a786c08ff34a8c41247f386ea489c20847f1a1fe1b8a3f7c71f0bb50c4618881b08f171c5c3c547e988c61f6e14386068fb30b1418747b1931a000431b89308f5f1c545ad47ab840a03723cec27b0c0d1e6600088ba8f27427c1bc478f800221ea3c5c70d0e161b5c00347898da21c2a3c3c5fd0d9d1e0e1a6830e8eff0004496477580b6465a3b8c2112339011e33180468edb010442247198e324b1a133c03b04cd1dae19092588ecf019c40e440f8422103a01fc0f9007d062610381888ec3085c86d44398e2e10e23aec36107a91d5e32f91ea8e9f1c4c962459b8422166a399c64d21311466388877083ab13b439980b481c7022c042874f19521d3c0ea865d01c6197c4c784690a32022c04486631156098c26a80870eae3c347b48053017207044b947578e9e075432e80e30cbe263c234808b0cc622ac13182e50ea633223a7c1d5010a02243248ca103aa192432e80e30cbe263c2348519010a022c04486631156098c17b87ab0fda138c2258933010e1d3c4b9859d1e0a424c3a9c05305151d3e04580850a32022445582f70f561fb4270852f0ba51d2e26784cd0aaa1d2621a856c8e83133c266844123a11cce00e801f05ce036c266472b8de21c1c38686c507a2168a002c60b00091af60e085a48cff0704312c5a30d9a0f6a2e9c6f10cf113b606380c905ce00cc26641d581c611a428c808b010a02244d581d50cca) (ReplayFast.packedGroup 6 0x54436686df06ce15a409e8f54954f35c41b386cd02a21f7475e871f22fa38fc55349fb97322d840a989fa9c7f070493985ab1e223c3c2e28e3f1c8d3af66b88f611da219c475e8c5c9da305446b88f630dce20943da858b187a21047684f639ec21f745ad44d18d9a216c0e084d09ec335c40a887dd0d9a3c445534f5d96ce280c0a98bae9eab0f3466d4e3388964caa6b8c1511c661c7c8be893d1ae124ae223892a9ea711642a287c30ade155c7a986f10a0613ec0f2907d0bad3d4e2ee85d503ca3d2683e84fc9c6738cc33886f30e2a3bda78ec001112938ce71981511ae31f745534c3d80021aec44a41518fba30f46b881510d9a0db41b38569027a051431c828b079a3ddc581826316b13c360e085a682a305446b8871f22fa3bde49e8c5c9d131c7c2ec85dd1e1e150c2df493d8aaa07046a1803312793a1e3788f0d0d5938ce0e085ab07ae350c1ed909b1e1e16c4012923e9c3b08b40ef8e489ae305446b88c849c0b07042d58f0f1c9135c661e8151107a1c6c3388d710d9a0db41b785690ace216c229925509e642042ea85dd1e1e077c9ae4d718e3630f495f8d709bab1c6c95f4dcd89e617726b8c71b107a19c40a88e89036d30f60a8858d190924f62d5872da426169a395c0c7018a101238cc32b05951aae57f826316a5134636692731d0e169a12cc25d059506de7248d7b045a3c720a8c7dd0e2a1bcc6b88e33036e054436686c706da15a477f870905ce1aac7a483d882a31c5437981b70e32387c6ea83d707aa054470e810b04b21b142b48567027a077c1e685dd0d7212a449e425987aa387c38a8eff0e161c2417385b70d56009477b41b78e2a45f41fd83ff0c7206dc366836f079e159c0b48e0509a106de1ff83fd0e2a1bcc70f81b70e5615a412c81df0bb217748f89329236509661ff83fd0e2a350c12c80250e063cdc2ea472b836e0fec1ff8dd502d218e438a917d0ac6134411b81ab1b9a48840f744d1879a3b745c88c3d02a62922217c2370bb906de1fd83ff1baa05a43958e1f07fa1c548be86f30ace15bc3628557027a13447a98639079a3b748038ff9011610bc0db81df0bba47c442291b2836f018c0e590911a863c5c7bb8247036e0434024872c9ea71c542ea86ab0e0d38ce6b887150de619c47a98dd70d9a15a42b3885b08a613cc7198f4983be17726ebc7151c3e3c141ea8f3305be0ca438486c50ace216c2298dd69e673ccc7a446ad8d5a077c2ec4f538e2a1bcc3388d711ea21b3478886cd0f86159c4b7877f1d093d461ff83fd1c3e3d240128d431ea2077c2b784590efd3d4638a85dd0a8a1dfa7a4c7151ce63d062ea85dd0b6e46c279ec4451ba53cee38a91d29ae31f742c68d709e7310cc23d4f378a8615449264ed18d9a37447684eef9e0a1c547778e730bb535c66b88b588fbb0d843ee46ad8ade13cc2ea43498e4608f41a486c70d5a1bca79ac3e722153cce01282e69e631c8c1adc23d07ce4b321a4c7d30e4608f478283ed07aa109c1a486b905ce16bc012835a9e430ef48f24efd82a63b7275ecf210de536e6190840482a33c1438f8dd51c3e36e436c83fb1eb6234477f850f1d7a054477e4f2f82a63ca6238857c9e4f3a641c04f25888e002a78ecf1d03d53c8e641833517a11ab61f684270d5a1c22790c7230e2a0d9c36681c123a2169c2da85b10b96024c26681eb1c8e007c06380b49e3b1bcc27b85da9e37070427885a69e33454c2ee4e79866a098c4a391570f720f7c39b8e789e2316cc8e84f0f837635ea786c5bf0a7a1772785c0c90b7d3c260e083d707d20fac783ce1f0382350c84d802501ba12ec2d886bc9e0b0ffc0dd83d69dfb46cc77e4eff87fa1a0c3844efd8332177277bd1b10bb93bc638a91cf0e0d3bbe1fe83d506521c32776c545225939ce2a4853d01b91cae38a8e1f038216cc1eb8d43197e1af437983fd004a1cac84d8e7301b93a163668e849da33a142b64ecf82a632d2762c35501b93afe40192bc840717a41014ebd9baa0f541eb810b03764b2a753cd5300693a960e083d69d3f114c2b64e9d87623282553caa7167d32863908ca09d37070462d47dd828e1f7274cc26f04fa00d274ac3c723c93a4e333850299032c0c640826322ae0dcc1ef87b907b21ea416682f29d1f1c4c8be4e8d8896002a6d1cda301b935461ef90a88a1f0d9c6a8850e9cb3202c40187cf102e102c72c86a49bab00bc6ea40ab815607ba744c1c118b9096612c8d429d0f12fc6e944f189e207aa742c85b08a6374a741c21902461eda73ec3351cf744843534e5d866a414c72e840a9cf3350428c476f8f6a1dba73bc7110a3214b43c44e7588b23692739c5bb09761692736c527128a134a735c3fd0a320ca43ae4e65838249c2730c6710de5397e21e847e9cbb1cdc3e647dd8fba0e0a72dc6d70e11396633983df0a3139568da88190d4504ee1e1813a899f146c2674e519c76393602a81ec9c930f6c90a83d69b7b0fb46de4e47880a4282722c525099938fe06392b69b7f0d542134777849e36fa396c7770e5938ee0f481ed01ee02d271bc3350e6938d6335801f0156118c4424e3387ae0f64010836d1bad35ee0658d7a9c5f000442c4021811e00846fb4dfd9ba60f526ebcdfd1bad387e047802b1a8524f676e8f951b2e3f347a5893d1fe13876917816901ae428270cc5e504e2)) (q (ReplayFast.packedGroup 6 0x111c0bc8a6d06ea15b40a38b0e9f0f2dfc38a8f869ed73dac31e8f7f02d626c42dc81670b822de47b284d516fe2db42c28f8b0c122de45b6855308fa11c407f8f591b6605cc77a4f8b8c5e2e327b5c7151ed63da43834f6b9ed21c5438686c5171e14bc5c88b791efe161c370882b0e6e1a9c41288031eca23c44778f8b0a9e0fd45b383351ed53e2e38a870d0dae2e345c7852f17222de47bf85870dc220ac39b86a70fc22db4826844b170e0fb45b3833526322b1a7b2c7150b6e148428d87070d8a3d92348c6d70d221c227bfcf691efe2dfc7c4c7150bb13e1e7b485d8903347b440c4f7f8b1e27da7bac7150da24a6a7b3cf690bb53cee2dc85da96ff1c5447888ef1e763da4383824d04120cbc7bf8b911ece17545bf859913ed3d9e08190f096ff05ac7bf8b911e763da412682090e2a1c1c7ba8f671f0e032429382450d7a2dfa7c3c32f0c5e1a5a7bfcf3b1ed2093410487150e0e0cbc7ba8b6707be086447888ef1efe27dc11f80dd0a4217542c091ca9eff2d9c10c840d0f96209c87a4f759e763da46d84f679ed23cec10c871511e223bc383824d231e0cbc1ef82091ece03745b381030baa16048e5863917213d9e12183f49e771b5c5c686d117223dd45bc87150dc620ac3f08f3b161e3d9c2e2858b0e1a2db43398cbc9ecf1b147b38b8f0da22e445bc86d7171a1c542b38569088e05044fb85871ed21754297854d209a2db279dc6d117221b147b38b8f0dc620943da8f7511e223bc1ba81231efe15a453685c5045a3cea7b3c6d117223d9c5b386c504321c543718825105e200c3e787a11ed72b1c7b586f29eff048c09589f71ef3163c2b44f6b8cda19bc5c38b7500164af47b54f758da22e447b38b6704323dc61ef8f6fa3921b8a7b5cb6d088e4a1a7b3c3ed1ece3da62d98b7e9ecf08c412186d70d8a1c5447888ef0e1a1a0437f80071ecb16845bf4f6382564a32340c68123993d862118f538646494a1fac3f507e603724a4c58f12913d462d985da9e7b3a446cb816f1db91a6606b80d90d313cd604680930a013cce905919109f50aae1d182ab07513c8e1cc86ce9e37057c1d24021811e024406580cd22f2008207ac0f501693c3e2f28271053a0da412d4f0b853a096a310c6210d9d3c2611e81ee9e0f00d40df8df69e0b0d7c91a4eef87361b3a775d3031a8a4c1c6874ee7827a4aaa768c4570aae15b2762c08f01220f6a734cfaf252e3d92729c0931ca5385e10b83d69c07380c7d98e2105de3dc2701ce0305d60bc470b4e039c060bb47b5431f863e0c8c32a420d841a058a0b0c20d022e0582729c4350069345e7628e691a2e05cc729415b8212056a762cebd1a6205e475b4ebd82da05bc6a744418882132a74dc3a5228a0e82744c6cd0d963cf2743c0c51e153a1625f84fa9b0f361c7ea84871fb906f60de85a29c8f1b6c6e686ce9c670e9470fc11b0d9d38761b18365006937361b48dcc9c0b01548644dd7842a06c26e6c36b006935ee957838506c600d26b8d055006a04dc2b440e79b2e039c7154cc3846e175a640c5352099310e7f88fcd08123d2a61ec6dd0d9d044e08981150d9d30061b583a08f3b028c0f546258bc2198c16e8655117a1e740e0862507b20cbc382821722f11e763ce866305ba02bc13d830c97331c04367479d85ba178433186590caa149c3ce84ca954f0fa48ba49d183760f6245ec66320d1216e5728ad70b0a274a27bc55b099906de0a8858109ee06da3eecb390b062ca2298cc430b063002179cba10b062ed20dbc1510b0206dc179853118b90bce1b381c105e6426c1ed8d4307ae14f40128cc285e707041ed8d4305e60b7c783453186ce387c38a8d5907f64b6478283291e6506de69981b6897313fc8d384b920f906de0a88581036e14c455386ad97fa160c61f45318b021c5455386f30a621ab23d6c7ad15aa16244e847ad8b06161c4e646ad8d5a2f7c358c58914491ab62c18587141d14c609e82371b9a15ba268c44720c106de45e81b719090bce6bd822d0bad06de0a88581107a1c6c0db8aa715b22b9c2c289d70d6208dc6e641b78e3620f445e87dd02a216042688531107a134438d81b703761ab474385bf1c3a036c2b78405088e0f541668b5b04c64cac40587ad1e460bca298c6cd06da0dbc42d856708a613cc84085d51e1e16fa268caa70aaa38142688f0d0a62159a553d2171ea522f63ee88bd16b22f3c74d8c80917b05442c0863d0efe22f426886cd0ace25bc74248bd9ea2375a458c1bb0b7d0d268df875c82a31f740a8823d0e461bcc55386711e6a22c41a48c5c91630d2411e8555038216ac49e8f0d03d24adc0f58f0f06da0dbc45e8805024604f42a880f502c64a1c61e88b106ea1ee460e8bfd100e38ca458cae311622e6456e4c3d96762c4c4f88b2b1666054c5ccc44b1c7d2a9e0a8823d0e461bcc72384f70b162e643ee8b3f18ba30f455386c71ae1391e2aa8f1a9733054439186f3173219c41a4823d1c8e17742a892b703823a22723c58d0692321271fceeb1a52122c7734b9989ee16342c588451732134462d4d718fa61c8c11e8dbd07da36c438481bb084e16dc1918ec4973313dc2c68f0918b513de39186f3047a17742ec84f309ee3c3c2b381eb0d9a155474383ed1bad2a9e3e98723047a0fb47828eef084e0f542db8355223505463ee8d71154e) (q (ReplayFast.packedGroup 6 0x168c269461d8c3a18828e6c50d063a1d52777c36b02363bba878c32321e1387e00f80808233046470f50c5a18a01e28e2c437247103b607680788d3b0ca4293864f0d3a001c26687130066358c17340f381e60c6c2458004a13b139c84e46118c2a184275dc0a303dd373e36c871307f61c2433e850e839b07346e74e439e9635166a281771d5d37760bb817d02fe390a6eccdd905de0bac6ee4dd99bb20bb475d51c3a692363a8c7c5b7231d46e61ed820f07a946de11785d89ba3051c6e851778cd645da8dac08d012249aa8d6c58b23e145de22f8f34a2df162c8fb4e718b1615a272bc4131bdd35ce04680910de20c326abc2ef05da39c26aad16f0cad33d6048808f22ed33be6aa8d5719de0bac67a4d5785da0bbc6ab43dd8122023c1fd83dc8faf033c06680930122395a3b3c091011e48020fec7670fae07f26aaccf31aaa0bc46b940bf88be02fc3b651a385f60c841ed820f01b946768ce82d91bf946862aa84530ace1734742519d806a071c6fb519b897616c42d051998bc200c416e836f171e458c1ed8527038e132a8cbc0910126458a3edc66d08ca1f6a8cac2dd008e0c3407c80b2a3231794139876ca31b0f4c367518184ee0c22093c12706e945f625e8652a2f709241b9517984920a5a4b9c97309c945d60e089429b470d0c6d144eb89d603ec28d8552a2d308f42ec515785ba48928a8c2b50845453e23f84fa89eb13d48d44e9584823a520d6c1ab059206b28a2c551228308fc2ee4f618db60ea2650c3bd194139de1f68e771092146438b8f608e670f4c2cd87329ec33d845bf51318d0a1952719c3fb1aee08341d4421387420e941098e3302c544be38b83f1237544961f68422a2470fec49b5121866a1a94205911f8ce64a6288ec2d907b5446e2c09062862f0c5c2fd51179abe12347c05113803a453a888cdd30d9d442e07590dca207014405c50ff84ba419287ac5350d4d43be22f85669ea714b47a950eb89861af270bc2111c2d435e03090d6a1d303ac07780f31a99435e03180671a5521f62aa8367038e21f207ac58f0add012e02580f4992b01642b3440f992a0f6a0e8c66305ba0f641ea86cb023a103c32c41cda1ae07440e650e7822204542d150db875a462a86bc1d30399001628b8004a1ab038403c50d383ea03c43ad50d181321a5c296870aa19b147423e4f018e2e0fd43854df58baa040c2ec41cd9bea07346f641d183a23c02072c8190d4d017e02082f100be0392864d30902fe05cc76e50c1805e3aaa692cd2502fe05cc7694d259a4a05d46c450bf805e052a85bc02d08cd42be25385dca14f044c0a550a18d120b8432a4ead8b8208542b4855902c53aae302902a9a3b3474756848d1d551ae637984f30d7204142a9418d821e063284fc0c501b2154a0d9c7230b1e06cc2ec81ab0ad20ecc10a8676a13b146c6d45099812e276a824c01b209141f632f8466a0f308540b3504b80b600d422b902a9bd702240438deaa09300c423350479f220e2c7f6503b8cc620f2291c71b0bb90c0618082fb04b5083608b820c88ff148c21d847e9f9f197c7e750358986169a819c5b30b4540c62c78a3e924f16c449385a0a05f2a9c3ae911b0845026e196809aa05b08d474a502b80b60a2a814c1472165409e29284caa047051c90150218cc2486280fc5350896406e35192a70be9405682a8566a0270d2c023500b899216827fec3b3046a10827f3c3ab23153f9602d8e52867f0c4c19f4fe187b2024437986610cde42827eec205011e040c86b4fdb83c607227ecc06122213f5e28d84eb04d602cc00f8053008e13327eac2c5008d3f3e2f086549f9719f432a4259866209627e1cf9507163fc27e0c3df0e1616a42bd4fbf9eb6238a7decf5b11e53eee7ad88b69f6f179c5c74fb58d8e1b140e091b723a1002628b8249001133fe09e8cfe9f67002c4a84fb1888e116c00588629f3f111c7cf4faf888e14bc2594fab8c7a211a147c28f0b413e9e31886dc9f430d2c1654f9f88b6002c4654f97846a3e4e1e381b0971b16445c64f8f8d961b0c1d24f7f90461fdc2be4f69824642e27b3c06b19693d9638992d89ea31b3c2b083849dff19b405f86069b932e3c16e8d3a971f198c8e14b8d88b648425bfc7171b912de63898efe96eb02bc8cd45af8e4616ba3f4c66f0fd11db633591ee81cb03943b64ac78cc24ad20c4c10f031123c636a871b07764a6a477c063263920ce39192088013182c419800886a3021c930434386a20d0c06e47898e2a3d422a6c7150a9a2dfc7b3454d8e2a2de42a68f690da21c1c19787888a9b1c542a68b750a8e2e3c5bc88ef11e239cc2dc8b8d16ce1e241ef852f1cba2b1c5c8c66f10792e365bc86d10a9a2dd42a4853d0e2a23c447783f5109217048534b799efe15345ba8b790a8e2e3c2a4853d0a5e2dfc38a88f111de2e4482c882b0e6e1a9c1988b8d07ea109a5c6cb91171e2de482c882b0e6e2d9c829905f158d15367b2854d0d5e2e327b5c04d01013d967b58b8f16f214bc7bf86731eca18f47c58b909ecb2de47b284d50a5e154c06386971efe2e3c3398f8b0c5e2e427c5c6a3249241627c3c58b0bb12e367b58f7f16f22db42c28f650a5e1c5447888ef0aa218e45c88f870b821c3438392c307be0fd43628b8d16ce11c482c8825105620bc3da87e10f9e1034826849b0446) (ReplayFast.packedGroup 6 0x10be378842ea5eb1c5c97a52f985ba3f3a979c3ad21654bbe36685570ab23a644d152ed89fe00e427d52e9a42a1d2a973c27b24014b7e2978788a5a70b6c2f78f0aa59f1b642d9824ca59b0b6c12d52bb88021a42931d2710c4542862ac90a0a4af43bc364876ca4971644902523b8b22485a534c3b914d1487e34291a4a16f006485b51f78bc21b3a8f4c527099534160ba8d04a353023418351698052052a073d26301cd44be1368279006943566fa82450bb1433e0908202a14b12bc27d50a1815a052a826d0490ad93ffe493815c9faf4b3c2d047df8fce1f7a39ec135027e00d2081c1030e790a4e18c82929f970fb46f741b3848206ca7c5c0fb1fad06de2f981b682a317cc0a849498e4625227bac72322d13bf63908d629dd31c4c91d46b3820a1aca75ec3b1225d39562f590a09bd700dc86a402d8cba3f2a010c02d00411a3e38a868e816707940594d5383be495a684c0851bd513d607d84f49067163c4194cbf82e23af2010c019004116f62de8cbe99730da46a94c8f81ee46a25acc14b00b248425abc055086a13bc23340ed8a3603b220cc4190de50a6618d8298867b1b1419e401380263ffa5a7c58d0e3617525a4c145026e080a59bc71d25752cc6373882510064a3468485f4964f16448fb4b1d866214bc3534b0f87623ba255bc153244d223633783d3111a374a4f5c55519fd267e1e58f74933716342b4467782c623c40b4411b8b1a19dc4788163021e046c2b446778cee45ac2b448d38e46487c8f448cf88a2159a3eac58f133d1ebe15082a50d2d0d4e36c8d7706ce0fec40f416786a6059a3a7d24b0dc5177e2ef876c82cf1ebc0b34665854a21521fad211213a475a0b3cb5b07ea059c2c68b5882cf2cdc0b3858b07e9059e1fa86650a5e176c2c789eb043216040b38b57164e14d43708b31104620b441787f70e721f3c3a7926f161e054c0c2848b0af91d3e58e87a120be2ada332c3f50b02199458786d90e0e19cc370882b0e6e1f52332c3f50cca19cc3a747d582ce1a8c5ab474f82ce2d5c2c08e548ccb0fd42c0870d0dc2208c3df86650b1e27aa332cd51166d0fd60b385d90baa14bc1fa8b1d048227ac59b83ed16ae21243868b590ce63e2a1fac5d50a5e059c1fa85d50bb237d446788d30e7a19944d88b588ccb1fc4332473d8a42431a332ccb90bb1150e2c38efc87eb2d5c424870d16b219cc40c41678e3e0d4c5ad83f502ce2d644d886af0ba9059e1fa835316b618ec593871f02ce2c742ec85d504322cdc2c186af102244da1facd33166218ec59383f508961cf21fac58d16b2002c39e416796b6234c46783530c761994593874f169e49bc587871f07ea090411887d513d617542c48b37219a059c23890a487eb0d4c38f88cf11a61fbc2a1855107ea1abc38647d58e3e173c12182310d02107c360466596b618ec59386651692199c598844b06a61c7c3a78b4f257a20243f187d50baa14bc59b858320991f563328b490cce2cc431d8b27257a201c415899a8ec71c7c647473d8c662d2228bc097195911d620092d886a72d6c2d98b3e859f1c841a9415d9bea154c2ea4077865641441ea401181c200dc03b873d0ec61f540428061040214541678577219e00440ae829108e90a6628b860b05311c3e2de85a50b42083c362870ea59716942d086c50d921c3c1e8865aa58f070471d4eb98cb2194c194869a9bb33ae46ec8ddaa58b054c3b752bf85ca096a796cf2d1d8605cc6b3432b86560a9a8c5c20f08090ebe1d7918aa5770f041c086c70ddd4ad602581a8a5670fb4774cee91b61473e32f91cea24b1c5c892481990321a8a953c2631a6d4a868f286c9206945868229160a5330d542144dbb828a15946dd52978b0e246a941c1c10b7d47860b981751a010bf62f091e50cd6473c563824f00a60bf48f0468f8dae16dc34787069dd31c5c21284231ea61c22765cde71dd13ae604a8dd91d720bc476542ed812a0bb47345271887a11da649c0c7192549b607b80b6a4d71b5c385526183d601440f4525f80ae014c0f6525d80c20c4c8674f05878a486a753c35f1e0a3a9a142d1db050a48026bdc2851af5496608881c8a4af044410281c8816703dc02880b28edf04ac0c0876f06e9494e38f920ca4a31964186852725b9492632e866306b910c629a8430a48f14d473d41bd8b6a06f2922c6612675490633182dd06190a0e0a18282a47719f4384523988c215b2918c2232395489e37381810e7220b2910c27721b543e6337830e87570d7c7f383ab21f2108a141c28323f14856018801f02953cf6049852524a1392e37884229a1f1514281417d9e7a343c725817d1a4d343e0bb81711a1d484e36286cd074547a639191e886a70d4c21151518bce178431f4cc18e3a454466052098cd219bc2a951458e2a463c8a280dc9c874324721520588b215ba900c66d0c0d47ee3398fce8def198c16e8658882b0e6420a86f7080947c6563845323df00d42f782e523c947ae0a48cf923f147962619186a3c302c406380fb212a0b9a8ecc6f123a713ec280917981f602c286ec6cb0d860e82863c32f24ad3f6e0888fda8d670c8c359835c8f23026434d85270cb11d1625e8661234905660ac90c721b903b627385528077092401d80ed04d21e443a250c5a2f200ec86251cf8bc2181a878c10521e10a4e1c582928c43)))) (q (q (ReplayFast.packedGroup 6 0x974024844711660f341b888c506620ce419a863f096614bc40c81ab00f22274427804710d101e6339800100da237403c873f0e5e099c66748dd80da01a49888d6e913b161c38a889d12ae232e33186f2918b1a7c2f986df0c12204431f48b38d3e17cc36f86090c7e061c3718825100617dc12e881106620cd47ad81ab9166011c4d941a784b200040d381ab079624d245bc63f1272238c3bf41ab84b200040d383c30f3242e409192ab123d069e31b81a704b20f0c1e5806b00d216440d58123116e23644c883750f72201c2fa8979088e484245bc6e3104a200c3da8375119617d422392111189069e45b82590432069c0ce92031ef21b340688023039209641e58979030e3dbc1ef83d6918317d44c248b780d601a42c8813d046e06aa441cf250add215e05790f8902301bc034800b1f5e03923f9c25d008e220a3dbc7151cb516563f988f4867b09dc165425984b20cf42ca858b0f6e484442f47b790ae0cf42ca886d1f6209622cac7b70b2a204412c8597263a0504460459580d201ac12c859703624c743db88b711ba05047b38fbb0432061c7b8859491bb22dc12c8597263a050446e48b78f6e204612c85971ed24c723f9c7150cf216cc47547b784b2215c03580690b224c740d88141043223644ad87f31eb623cc3db83df11f51ede09187b7030d1fce42b89ba81d303a4075883a8ae3171497d433d867a1fcc12c818700d601a42c5817d024615c485c8543118115c6035806902fa048c864806d00d615c445b88c1073e41641ef91c88ae30dd4036806b0f7a1ed441787c920b2103447483df073d0cf619e885712b620447de433d90ae26ec12c806b00d215c412c80d301a201b4035858b067a0e2420288ff12133f0c76e48ff8b0e257219ec8f500d609642c5821900da0e7c19e83df0ace111c22d88ff0b0e3eca47fd1cb030d20460358ece8fe705ac12c80d1018601ac03487f3048a162c0a3817c8fe7096403580690ae3162c721425990ae061c036806b00d200044228571088e09643f988ff122605043c78e2f04463cb47578d45102223941c591ca91ff1e6412c8857108a20e603580691072242471748398fe6048c03580691072390a12cc571088e215c4228001030e0344061821911fe38bc12289130f324a5c12c4913828e24462b686cd07052046036806b10220e7a486c25d1207419449248ff91fe163c98e4571830e215c422806d00d615c41cf83df120608647b7490380d601a448189098b1e06c2481c7f300d601a47178e430aca01ac03491c291ff048c42b8845028242e43cc47f380d601a447f457190ae21140c3806b00d233542b885810aca1fcc10c88ff83523bac71747f384b24c7c3cc42598dc220943da806d00d20dcc12c883a8ae3000448d88e5030e01ac03488ff07be15c40a98e2f215606bc0d88e830f3115c60c38857108a01bc036806b00d23b646938ec31dba161c2b88e2f1dbe42ac0d781b10b921d843cc812304323b6c77080f30fe523fe000891b00d623ee65a85958b2a01bc0369047071615d47ca459580d6165476a85751fe11656037806d00d6165242bc79d1f55210e36986ee8f3b163441b4595a08e3b8a0c3c8431222061c06980c300da01a431b890320ca09741658915121a49248a5438d8a5e03920c3c79d122a061c2d988fe830f210c488818711f62454421806f00d21b8c41187bf0c6218dc48489030016111c259852f103219cc38a838d0e0e1b1499941879086165448988fb0b02061c48a88430dc2208c3fb859710ae15ec0a98fbe830f210c0c389118c7a244a0c3c843030e2442471c06f00da20862f386851041061e2d4891510861b8c41187bf030e19cc38a870711f61b14999858b071b245433987150e0e1b64471870d07be23ec037806b244e215c0a9838d0c163bd2913c9150e2a1c1c3629226a667245438a85810b0e215c913cf79033a1762306d2450d92479a0c3c8fb0b52061c2c3933310ad061e371882b101a16a499988570c1a245438a88430b1617642ea8219094e061c913460d8aee1832999c8430dc620ac39b89150e2a165c351852f0ba9244631889088f3b244431d8842847308e43ce532f8d9a3b2c996c2e507b5393602c8e4ca657198c16e89a907b21b2c1b382170de61bec5c753278aaa415a992c3ed1bde4aca7d0c3bf078e01a4036931d0b0216442c980010f32211449288130d7609747d08894a64716ec125531d80d201ac0d753178d9a15a21dfc3bf21554ad691792b4a62b09748314dff87f63ba23d5c08f0f550bae1758dfe9be302140458df0a62740e43508fdea61b162c2b7530ba0aa15b2766ceaf1daa102476650cf8ae23b6281bc7150d213be63678ecb8aba156c01a4de78d92433a6f2cde71d96379426e8ef88a1319bc68745078a1214342839036a613040420b835c8417177410585d4a5cf1c5412685d902061752672c6f70a4e2e3a665c5e125cd289e2c48583144d325e2a886c0807733946678c97199614d401d53078cc617bc16d8654a0ef0b7483b4305860a07ba56ac1c70aba048219dc09106750cfe245833e81c303840024abf87da0f522e9c5d323ad2ac656a89cd157e2ac49628a52a60717b4264865a8c8f1b2432385a69aaf355c64c52ff9ba63922791cdcd1e454bf606784c70b4a169c8b886c90cb53d4e3848f530e15) (ReplayFast.packedGroup 6 0x1cfc4a6878d08b23b5c216844e801306c400283bd004a0d5c19880090b02216412c886b0f6220444314259836221642c08025000a0d5c198858712b21ec440889508013000400b8005077a030c012834b01621b844158823105a1cdc3df87390012239443c88910b1616547158545012e239a004c001036200141de802506ae0cc4037806d04b221ac7178cdb0aca18dc4318cd7199a33543529063085a002212cc123000a0ef40128259000200140368219082e06040a9891b0b163f0a12cc0050e46000403580691c8610942c583df2152246a0d9c587156d06c612c85f6804b06cc3be81b1095e00942668844836706c4012800504b206cc120825900d601a465981a884b30f1c00241b3916e00120d8c00500d601a40d88f9703621df40d984a7000a0354068823d1eea484497a85be836706cc01284cc836706c4002823d25ea26ea0d8c0250efa14bc037806b00d2008c00b81b1110e23640d9814b10da04ac000884504b21dfc31d927d134226dc3dc87370d46182c6898ea102ee393a0d9c005078e23120d8c1b10efa001406a80c30c6e18cc2a9866b20d106c6012877d0046005c0d8814b0366129c2b741b1867a238c0d8433d9f420012012c77d000a0ef439184290b9e17248369153067a22dc034806d0596035406880250f1e3d340ae856f0ace21a41be93271a851e3e3be8005077a1c8c21485cf00d201b4165825d04fe237425392110dc6209490e89628efb1fcc44e885d000a01b403483bd067a18dc165878f04ba1df2434c0050fff1984834477d800a1c8c2148219116e01bc03580690b1612cc223845920c2228c431893f10fe05f404b812303ba1df4413905912a11fce44e885d0fe6162c03780691f3e12ca3f9c89d10ba1ffc31b88690fe521ce12e8d3690d301a403784b3088e1b8c41287b5100621cc47485f510d123a600b800b06ea048c963896290e701a403784590965217e8008f950c16403a3ffc58b10b91fce37188250f6a1ffc31b86e3104a1ed443f894710e61fcc83247ffa4fa0dd4091858b24061ffc42f489d91ba23ac4c888e904ba227499848eb8c6e2172474c8dd254a2362462c8c50009237600283bd118b44944dd485d90ba21140d9c069000a06cc46284cd90b200140008e2f0f32246c26688e507624bac49c44cd8dc2208c3df8001000a1c8c0a990a9099a0f7c21348c5800a0ef498f485d908a001439188c50b021774120885990b216242c1885c90b34a5c42c48c5918a097401180170002237447185f7029609fc48148e3800a008c00b927491bb048c0a387f90f312316002806d00d2008c00b82cb078e0ef4000814b047a4bd449c48c1a62e0e0a45bc72321c9219e43383849167198c32a4895a62e0e1243dd16f10c51ffe002859725911ec60d880050e46008c00b916f08b6052c37992870d9a180c1c0478f800a01ac03482410b2e3e4a3b8c4871ead0cf6002806d00d20d2c19e46e58b3206c22fbc58f036113360028219047a1dbc43d41b1800a01ac034824103610966036930f1cfd069e11e814a830f1ffc3be4049858247e2002c0050b16012203cc12323f101260028581034e0964000818701a6034406180231c5e01241e2893500f209143c7822323960f7c49c832503924c9c8a587710f123ee42d0407984b2000402483c5126a00143d884cd00f21c7c36486cd251e24347a844cd800a012412c8001075a23941e289350b021b9449c88251006069c71780d5018601ac01380171236054c38a914b0bee249498c865f0cd602d426689190aa618046f245f7828e17dc005825d088e268c433c6cd0ad91ec612c8001078a24d42c086e5104a200c36389a304ba09fc2fb892480f3051c2b6932923e5012612c81a7000a01241e680011eb624e2024c6ed04b100ee13b89a2800b069c12c8001030e0354061803b00921ec44338e2f12520b043bf80790a5e246c82c858701ca20ac19a833306721cdc44a86a32412001483588b690cf061c12c8001007601243d881a70c7a0b043188867134201e4297895520b2161c072882b06660ce439b86a3000a22dc45989a6800b01bc0358069000a36cc2bb8d30800b01bc036806b000a3e9477a8f8302a64312002c06d00d600142bb8ec8916f01bc03680691b863eb4002903e916716cc4b447b1926218c44ce477f8c5e18c449a4079800200ec03c86290c6e24a203cc06f00d201e425984470dc62094401803b0c62230203cc6df0092000445b404980760004315863b125100ee024803b034e09640c3806f00d601a403c87b110da264431d82c5136e22cc4578d7d0efd22ce01d87b104b20b04162889d808e26ba3d8c63d00f11dfe44e8d251cf61f24297880323be12ca03cc049007609640008845124a0f143cc92a504c6225481d877e809300ec31b8635108900ee02480790f6222cc12c8001124a069c71780d501860b1416092570aa64a5c000892524ae2464371882f0f9e069c717889d00da01a401d48b38092069c459863710c522ce31b804900f21ec412c86e3105e1f3c162889d10d2228a44ec18700d601a419a8d250f4121a64cb89890357198c8a540798092000431d86331249012602486e3104a200c00085f5088e06ac31d8078835748444b84079a422247a024c18704b21b8c41288030be61b7c30481a700de01a434f85f70bea)) (q (ReplayFast.packedGroup 6 0x2734558822314a51e360008467206a071c8f7478587f634423bfc4cd0d9d1df614192ab02d11a7693985550d391cfe5f881690aaa0a0c2b686e5888e47fa34ec001104a200c2b684470bea2fc476884650bfa4442141c169089e0a0a34ac36f06c2052a2fbc0010aaa159c93984350986374c8fb8d1a889f1b442c6841e8507048c0b4855501aa113c2fb907f0b661c5478890330b7a23440da820d21aa160434a8283079a335c66e8cb50aee2f849468b228d2b2e745fd8a77141e088c6b2428382d2452c38a85b324a6190c141870c8bef05a42cac5b323ad13360009044889f05a409f80010aaa16cc38a858f1bea40cc20f89270ace475c2ea88750d860fd4273855305ca00b220fc0010b6649dc97382f4882f3da4901428382d203541b087670506105c227841f173d113e06a841707f62d84141876706c20f7c0b486e310461efc1c8844f0e021c0c4fd92cb07861324099c38302660962227c3df01aa0fec20b8b610dc6208c3df83910506113c84183c313f5105e20b82832296197c839441786c2105c36f828302d24544216444f80021b7c3b3836102d209bc13e91511df1105e141876706c205a420b841f8da20f141c0838304fa04e4114441785062ffc20b8331066a2b6c33182dd2301105e3b3828317fe107c1ef840b0f9a1cdc6a08416885b1554367441f80020fec5b783ff07fa0f7c0b486c50d863ed4380870323ce2f8453c8b8f25962f5c56d84b5098e0cd404b80dd08161f243e587e70f821384854852f142208fc3c4433d8d0a3eda141c0d5173a2fe4141841f067a2fea20fc0d5173a0d841ef8169082e3ed453b8e3715b23dbc90d82230786283a20bc16905eb16cc91b428397f20fec06a8b9d07be05a43b0833d17f60a0c50783c305e90a0e3b384170816103419a822315b229dc035c28300d5105e3e5882720b22f7a19ec3c505eb0d841c0921b057e2b6419a8cd284b300047934229800209bc74c85ed1df1069e32e934082d32fa412c86d117da05a4339867d034e2faa0b4c2590d8e2fa40b483fd05c60f520b4c00117d209643618b8f15ae03545cd86d117da1b645b586d717ce2f6c38a8921123a248c19e84170e1a16e406e80df083e1a7c19a8e37034e1b8c072831d07c619d4412882f0eb61f443d287cf0fea1e14208853902d2197c31f416989aa194c32a92db09960b3401882f502d2025c26e8cb702a608a220fc001067a248c38a84170e1a16e406e8be917d619741ac8c96882f000419e8be904b21b0c5c78ad701aa2e6c3688bed0e2a248c1ef83ff1c6e03745f585510cba33ac360433d97d209643618b8f15ae03545cd86d117da1c542db870d07be38dc9298bea84b31c545f4830504b216dc8c2430587fa1a343844259a2960c1412c8bed01aa2e6c5f58be90cc62b5c19a84170a322f6c1ef83fb067a2daa20bcbe90cc62b5c32f8be517d603545cd86731a7e205c40187b50bea251c2238b250b1a0f1424b433d81aa2e6c20587cb0f8242a44cf8a0a860b096431c8bec84b3000438a80d517362fa4491825917d619f432e8ee907be0ffc06e8ceb192d096638a800101aa2e6c5f489230dc620bc3e781a70ce61c1c384821707be03742058331066a2b5c33182dd20ee2e3c32b80a7036317b481341a78dc620ac39b80d517362fa43a78d3f06622b5c33182dd008e460412e90ed16490566051907681ab000438b83ed1bde03542d985b90b6e2fa408c8bed02b21c2477486730d1a2fac06e874f04861a520acc00101aa16cc5f485b70b720fb46f787170d8e2afc17180dd048636fa08cc00107da37bc1e48e7681c30b348fd40d39b621b1438b83ed24d61c3445585a101a6452a06ac71707da49ac38688ab0de619145f491d701a71e2c333869c81a31a1496140c3878e1082037c5b31f1101b683c922f049501ae000867f23a20b6476540698b66284a013c20503be0912012c4530acd008e0758158802f362c37040058232058a000c0050002009c00080050792009400086e5106e21c400086e5000a01ac0348023002e05f40d38e42804f0f04841800500020f24000863d000a000438e80250dde1b142b38605106e009c00b8467204226ca012c58d0001000e2438f9a80030004002800301aa034401280e10b16484411e8f7516fe16fa012c001000600142c584a700131c8c8514001800a000c0618723047a1bcc01280090002051c4898305070d00060128009000a000c11e8845000220e445d4025908a06c442c4009800a0ef43cc8001108a00941a58f1d00061c8c379823d002e1aec9468925024619ac18181ee8007001401280e1002e008c0d88009029601b4982841700d601a40be85c50e460d5c06a80d3004e162c20f806f24d61c2c38686c500061a5c83e856c80df01ac0708017004606c4004814b00da01a40be858b108d01b6070806d0362002401280050696213c4288e2f00de16043d8927b10c50386162802480df214471780170046052c35d887a80db005c01181b10012052c012888712b6236416281b110da0094002806d00d601a40be93050b02086420b839f258a23ca004c025000a0ef400482bf070d0026002802500120afc7f3403786360382004c1b1002e00141de80c3004a0d2c058806f00d601a4000800910da22bc443895b11e621140a98ed91a4e377c01b8deb012e) (q (ReplayFast.packedGroup 6 0x25560008f5292a30004897473d80021cf24a6c00125f9251e0008f22927f000497f493b80022d22081c0010205234e00088d292730004959488d8002223249ac001191124c60009160925f00046dd4929800235ea142c001050924960008f3c84070004101492380023a9a490c0012289247e00090d8923b00048e2491b80023f9248cc00121e1245600090c6921b00048d149038002368a47fc001233923ee0008e4691eb00048ed48f38002449a475c0011e0123a6000904a91cf000480a48e5800237f21a1c0010685238e0008fdc91bb0004817468180021a0246cc0011e0d23160008e889177000472948af80022a9a451c0011ae122760008e1c91230004739488780023cda43fc0011b9921ee0008e9890f300046e94875800237da438c00119911d26000874884570004115486d80024ae2435c001247d21a6000924c8ed700043b54833800220ca431c0012355217600091b090b300048d94851800244a2427c00122e121260009172908f000489540dd80020372422c00120b500d600080349073000482a41b18cfa0b740d84827857e1b020d8c1b10e0d204604e925302a11fce1b083ff1c2e21223e8c5b301a91f366bb820d07451f2e1b083c324351f062668b8e8f331e84829821925bd1e3e2d991e68f0f000438a8f408efb417c86f81b689ef16cc81984f70b491dce83f86228e7f475417a473b80021b6412684031de11b4e33e85b305ea03a489c86c5005a0f44819469d8cde421a0f6c001015e488c99c8b751fba07b22fbc6d90bed05762d9841f02ba1b14493464b8cc244c22fbc00107e22c3a2cec66f015e0c320d8d183036200b220ac45300d311843c6404f809e2ff492980688143000481a81c723ce130c32e83d122c2195c8b8854b014213fa141c2dd1a761bda0c3c65107b501a6000804f17de2ff40348555030e197c2f08283127610542fb84c90b3a37da2fbc0010aaa197c2f082830a2e07448b187570b4e0b9417187330a5a071c01a869b0c3e115c22245178002070473284c91bed10560278bef0aaa061c5fe865f0bc20a0c034893b11ee06141b682e507a90a0e23292d10ad9061e0278bef0aaa01a45fe893b17ea0a0c26191e7206a39940da81c703a229ec56e8415012a061c28b84cd00a248e220ac00123e21184563432581724aa4028856c850700040278bd917de15540348bfd12760a0c2da8be3082a074453d8add012e0c942c6920f0236346c2b385a722264aa402c81c7195a326c01a85750866329a192c04f17b22fbc5fe80690506105453d81d115ba025c5fa85551806061c0da83250b4e2cac68d82632235061e0278bef0aaa17dc2c092030ace048c22381db030e17d22fbc04f1806418c370825d04c62094595877b1a4247e220ac5550382399420a864907b10a0e0278bef0aaa01a45fe893b11ee16842d58d1b14f616042c7858d1426300c7b18b2b0eba47ac141457b81724aa402991ce8a2f40d42619187248a0b8c8c6852d0da61a6a20ac00103823c3437984c90b9649846fb4289863e03e41ae41698786420a0a1c14307a240d20a1c6610986479432b85e722b504a68f386c90a2901a6034804f17fa2fbc49d81290aaa1634907856700b2050c3c684350b4e0f3c1e8843726061b4c8ad41438cbe20f2094c04f17de01a438d8bfd0aaa1634094406982d2050c0278c0317de2f8c2c38069009e2fbc95581411656048c85c8c0282d300040b481430b02013c5fe8bef127623dc2aa85ab0496475c901856723ce07141e783d1098e346c02c8b5902ba3f3c4a4914d19f61bea0b4c001028616040278bfd17de24ec47b85550496475c8f591e7038a0f4426384c91a3617dc0ae8fcf05120cbc20a90828287013c6018bef0286145c59585550af629ec7b1816900d115ee0278bef251a048c2b8c5712405145e0278bef02862f8c2d48bfd0aaa47ac3218a7b0c9615ec5fa865f0bc24be4379924515ba02e42e1851717b115ee0278bef23d615541b08c0317fa24ec83186e104ba208c8fc9083255e1fdc0a084cd0af6284c367815307322dc2325c3610c22456a321d023028e15c22cac095059a25aa0a1c04f18062fbc0a18b2b0aaa16ac53d8f63142605a66bc8f788287013c5f788f717fa24ec0a18a7b02d2155412591d723d6479c1e884c7099206145ec8fcf260e346c23b8add0172163c04b820d17c632bc6538577193505a6000804f17de23dc5fe893b065e155412591d723d607141e884c70c86192c0c280dd0f2241a465c872a828700040e0816923a2050c9974515898647941e885a485070b940c2c0011d96402c01a4169a3f20d840e090eb24be26a471d4129a3ce3ffa074c5b30d921b0c2d0864b05e9035635e86f30c9219fa027c169009e0a0c907404f82d203a48f580d50efa33e42aa82830ada119439f80552482013c90185810b661c54788903311a208341e6878f196232d46638c8d02de1e62074c00102d21554141856d24e6165439f8ed11ba603a45fd86d10f0d03a63be8a0f01aa2e7449781690506480c2c0928b0dc21dcc39d88230d3a1fdc36c8fb516da2f7c53b815321520f8c11181810af615f40c283e1025214540748fd88e7f05a414192030b0216345fd873f0dc116562ca87b18cbe452a2cac1690aaa49cc141856d0f1a10d42ca479993c2098c506478f959a) (ReplayFast.packedGroup 6 0x447c00b41c582660a8c0e2825d0dce20943da874186e6059a151c0910052032c06692730e81071609986df1d3a18a41e68c5d19aa15543c1905f0b86092c0e2919b2472037404082a29d3b04cc0918e99a51a059a744d14302ca0d941c149698b1225a2674d07f09f50a8e1518341059504ce09987cb19d11e0e33780a70f0539fe00f80ad00b22212674c13319d209dc8fc83610ece4abc0a489b304061b3c71186d7195a19bc37991a118b933a609986290c5618c413b91f906c21d9c95781491366080c367907319a9099e8dc8ce880873b947608ed31d9234c418a82490086099a6e6c6cd1b9a40ca021c0430529237636b88dc826718a40994e538ac61b3a099c62b026534b6723928699ab17a402786e118de26b64128ebf183925a62c189fc8bd324e402741338266320c09986e3104a200c2f448dd840633521bfc26f04fa0dfc56c45e98dae316463589ad0aaa0d842f486ce869328fc5e39231153904ce85686310266013c49c83610ece25a41de8e4f20d242241c1867121220d240a3813911ba07224b4c6e1105e1f3c5828c6f14962f443d0815104462aa249cc5830b1228aa2f4c5e90bd617d46568d2c82671b5c09983bd0ece24e209dc27d00b20e1a099c6d70ece0d8438a8e531cfe0f0c099813b210600cc00f85e921221b3c4b490569cff18c436b804f0d6239fc741c7150dc22eec73b8af09cff1b5c2d983610ece47ac21688f704051ac62c186b09cef20bc3e7882b0e6e448243dccad10f60e1a739c363195a48e444e4e6d866a275a72dc3ff07fa21a2729c3ff1c2e49aa727c3bd0d9a15642ab82589c8f11742288cad107239c22a1c58b1c52150a711c29f1c452e4e2a68b929c8b162c5cf4e338ce241a2717c203085938a60b291430ab215a2099c3c30265388e16c825a936726cc41c4e1d9672161c4f64dfd86962de24d9c2d913651bee10786fa9bf3116428148cf907216440a5803508a225c22c8c5910ad21644467873c83fb04340fe454b8d92152c47a4ad586de2b526fbc361210637ac8c590909bd70d8484191bf07a9379e12091ac9bcb06fc2e881e89ba716247b1430b86160c226d1c6c31b45346e22b803499d70f1c68d4b6f96de33ac9014dcd8b6637326e8ce870bb537361e7824c9a3704f411a81ef256a07a25b7c1c70aaa092c2d385b116dd10be11b8d1b085d0d2606b83eb0691370e43d91f8924335f438986d90806163c4904dbf8b660bd44b191af0b4136ee10682aa9b63136c2eb4da38d9216cc7eb82f49b173f3c8b1868b09952c3e58785b712b135f620086831ec935ee2ac8d649af31bc42ee4d71869622da6b2c28104e200d269dc8391a75212621285d9109217726a2c5e30bca32b26a0c4db0bb534ee39e8f789a4304441eb454b826e15b2185c92d061514fe2a5853f01b9100e36c84030b721c2a68dce0503dd344e1a780469a2311444514cfb87ce3a720c4c189073d33ae64a814a874b163c880416382c60e9266ac8390d9d334e36485a0999f01342b643a9907223ea0cac3a1032a0ea21fcc3f707f203721cbc0ad1109058e1af839702c6043c1c14cad829232b2664ccc70ad2159c229873c998f155c41c873d08c215ba65bc5eb0d9217a439e85688fdf03742a887ee992b32542b44bff8aaa2ffa65ac51d24e12646422899101b932ce34789cd161d32c6937852d0871207e1b383e7103e250a657c6cd10fe11748ee4cad827200d2653c3a9041a4b8a587c5970e2a2d244228b0e99370f9c212436b86d63c6a4acc71512b11e1e38a85970f0e2d244224c978b6216848cd85af098a131c46d4c8d86ce38ca645c3fb25e1322609b803497ff33e48874bf9826e25c23e6c3fb0f9924de1f383b1126d08a636c83fb04520d4a46ed19b0e461d9c1b09089077a42440e288dd17eb090c94c4bf3907200925f8c4c123b12fae26486f697cf0f1c4694b79878e2de25f2c361077a486a5f1c3c710652f861ba81668ae315c42d540c38482030a5eec71f0a8e17724abcdd112ad2e7e0a38dd1173d2f6605781ea97af05049554b9f92ae15a25cdc72321ed2de6391929091a708f43e988d31ee91a26343868901b91dce3b991a496df4ba47224b6d903a0ea2399c3ed0db249bc21c873324492dae82b81c924b241325b0c58f1ef21b143898b4916f224825a4c5b9236d06c638981b08ba71b4c2d985d2964743443844b1d8dae256a587d14101b92b6e38a85bd0b66435256cc8390ad125664ac8706959b480c2d9850fa1ce2d62114c2290a1d2afe11187a0800b00141cf4121824248e401a4ab786820d3406e44dd8d9e39b42af84fa89b7032406c8244873b0e74165434383760d0a26bc4db09ba136426b8e2289bb3fd426e8e2689b738a480284db1fed2ac668d8e64954f04f438a82370b1e07bc2ee8e050add29e60e085ab1cca4c8c995874a94a7130c7324a0d97e628342c38bdc94172c7499c49fb9a4a3cfa4e6c401206d064e0c992129377346c8eb49b7a446322c42b49b3853e4b924d7c14725e5269e36486cd24c526861078df8933b0f1c4ad49979bde23ce1aa88f29323090c2ee498984860372069c5b301a5261607c80b692f3088c962400180024cba4b8c00126150cee000833a8f5700043d5496980023be24b1c0011d9525760008de692b70004992495980024b9a4abc00125dd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12cc3378631229d0a368bb80bf0eda04d409f88f482d30ce486540158e5a00540b48167051a42e4091872d002a2c9c9558f790c66013c6148c5d0d8a31642c18e828e5b00544fb872d17ae3122396c0150e5a27de146801502ce42e409189f7255631224fbd0b9024649ec9558af08e5b050487f91f8851b1cb437188250f6a059c1ba812321da097441187bf002a163c9558f790ade111c4fb846512de0a324fbc6e3104a200c2fa8c4893af048c4d049c78c6e013a4e0c0bf08be4644143897080f701ec02e492981220234186423384663aea3e5cbdd103624a23afc5450e2a3bb42ea881b033616cc3af84fc82d309fc0b4472d8f9600522a1c8d90a8600d21c8c13d1d8a1cb439e415787c6055c1c849bf926a1b024d0c44723f9255e06080cd06b9219e36b8863925e1b3a418d1772322331c877479f8cd645dc22f90ef1c32331a3afd08b09651d762d988308e87117c8fe472d86da0b6437ec3db23724962358c23703de02a491187d50b1e4b042b74431846e04f42c781e9245e06b2208cb49070505f62aa872d049500560be86e3104a200c00a85810d62283c2188a3b08b61042256c715240a485c3e184590a8a155c2ea820b0bba1e7c7a44431886217d20bec0150b12161c2c086df17be38a437188250f6a05f461f8adb185105f62c08b9f079a059c1ba81230ade12b40be4643942a160c504438f9382160c4df428d90721b3403c82d9051a0e3c1ea454d828a04dc47a4543837e268449f42a38d8a0932142ca0b10ad01ae1b0806b0dfa3a92097cc9310c500565c980150c6e04bc00a858b1c521b7c72283cd0dc220943da816706ea048c2b78447095a002c0be8a3a825f005431b812f002a15340b382850a862f0c1518a3a8a8700542a18f5d0b1638a465d4543802a04bc142854d02ce162c151800b0863111c208d21114610a8e2c58e290dc220bc3e781530a8618ec1628411154a3b4c19a8a58850b1b8441787cf150e2ebc31d8a24825f04bc36f83cd002a072e2c58cda825f09dc5f38277002a162c44a81490016111c94386cd24364a1c13b8767056e01e641c82d925c900565c9804f002a072c0978079002a1b8436f828502ce204c946815104ba048c15184310c6628ec618815308e23dfa218c82b0e6e18fc05f843108e23dfc0a989d714362604523443195ce30ec4c08c048547319431980bf15fa31d42188c14850b255c0a3856d088e38040058643189104be0278015025e072e37088230fee219a0aac7131ac504be04e807903960054370882f0f9e20ac39b87e1104a1ed4142816706e60dd412e8123008a26dc151875d08e23dfc0a98155025e286c523875f0a6a1d0c353910b09351d7661f8a7918510a8e6288a7918f10a160a381c584ee47e203cc079038a29b44fb8166838b0a8c14280790dc220943da86df079a059c0e2854d10264a347b1825d024602fc7298097194a28c495491fc854700543708823138e29da03ccb9305460a1403c804e88171db48bb8a4080f309fc00a86e110461fdc4e3807908161d745d7440b802a1b84411827f138e01e441787cf0fee20ac4068633144a11c4307857d0716054c2058e6d148d29066a280be944b2b9c5128abf187501e661b8a4100f22f224e3c7f7138e2a7c7978a8685472e4c14280150dc2208c3fb8d7505462e74433cbaf17921d767ae8f2885471b8443388250f4a200c8f986670eba283c1518a3a8ebb088c91883df0eba2a04027475d97ce2be4609825d0eba025c16682f69503002c83292bd088e09745b38c048367048c0d94867904a200c53b8a99257a34cc5404411844610444338af90f4231aa433c00b20ca111c12e8867170e048c19a81b315cd2bf663a833515f90a1604e82851aea09ec00a86e11b9a059a4fbcf6313ed373694681231b9a37c405f8eff088e394c7498a471ec62a92749c82b0fc239ce640804e9ca7286c7b18a80850b35d400a86df04f64a7c336914b0dba04b422b84650bfa0a1444e8e52825b4abc096814910cd37c654f812b14813736543812b144935d600a8cc18dbe18fa5f3ca9914762f0c6188079844601e40d94b87948e2a9461d800b0446111c5b3c1b30246219a5a4c6cd1ce52cc62c78be694071c545a4406ba52a01aa321c6430b5524be3638dcc874b1c8c1d249298a8e3a4a486c3212611100e38a84029217021c6f848ff8aae3a7a472c561125d20a69288654876b0ed4660441d81d64972176c08d12190a1694f892884d30cc417642278cc64652096d29f050904966f788fe802f37bc47240158c6218ac314804f0266059c373882f0f9e208c3df882b0e6e20943da86091d3200545e18c3113162e1c51d8c6b1026054c113812d21520e4c1f083e322f60a5441487950a661cbc8298268802b04cc00b804f1d32048c0b386e7105e1f3c41288030c1243b4132825d04c2335400a8151136e1b9c4128803166217d42aa844b1819005637388230f7e3d745018b67121e242c9348393024a005418c841c99ab11242fa40178c62005a4c0c53520a5153637388250f6a153200bc13302ce005c37388250f6a18a42a6c1c524f6260454c41c59aea296200bc01702661b7c7aa40178c5202740278133038a1b5c8a5866f0e2a059c2a6801714761b844128803002e0a8e95e8a1a802f1b8441187bf1ec62a1c5528a812152) (ReplayFast.packedGroup 6 0xd8490d8a77062e1c7c9068df719263c6218bd31f02721d9c841826f06c204ec13e88390ace24746568383088e00940b0812304fe097490d8a77087a013c2e384db192644d46fb82af0c7e18548d286f10416392420281b5062e276c50e8a4d1392190e29a922c862f0c5c3218a270a6a0e3a18bc317121227d22e3c44716e214bc84f8e49153e06d44dd85b10b8e1ae42a9872b17b62f964ed8a1d245a27225edc38f062e310c500438fa176190c916838e96e31774378863f0c2a46945b8443da10609f43b3826f107204ec98f8cad004a09fc1b0921b14ee04e42b3891d08660e0c22381610246390c26d8c931bee44d40278e43192641d4864825d055e18fc30a91a50de2082c2028e49036a10f405e83ab12122b245b48335172910f62c486e1062e24244128d0d14d504ee98f856506c2420c13e826f243629dc21e871f241a424460a813b0c56176c8b28bda887b013c609931f0aca1d9c841826f195a0d8421e8a770e564c7c2b2813906c22f94602801307b636b41078405153e036c71891d69827304c0274c15a63e04e43b38c930b8a354c0c28df698270d841ea931f0aca420c3b3826f195a301421ec5c10026459430c843c980b4c7c2b281390ece420c1378cad04fa0d8490d8a7717ca004c2e68dad180a2a7c8eb84c5030a13a42768552980b035c84f90df1bed2f9698f8767210609bc656836117ca10f25fbc71b0ddd2fc600a8c8497cf40746d0848b20312a662298a9897cb186436e4bdb802a004c6014b71802a292259bc45317e21bca54fc1c91c9105860b090e107ad29e62a2867120d929de8de826f0ece00447238e4f250d244e981915b030906260c48420922317b45e490810d351c0e26091868a4b149432b46b58c920f6a30dc61b059519162438f8081d703ac71e43379fa23b4c7c689fb066d104628f8552877f4b6c75c43bd8922122c7e9413b8d6a36b2008c3bf00220ef411e87d3116e051c48981ef027641a4208830287833bec9218d30877f2e7c00843ab9b123f8c2458fde870f37a48f08dfa80230ef4008438582a6376214ad2e1052a0c4c7f442758d9a155c656838480231ddc13a8bf500210e0e09d8093086a2a1a1a8c94307ce07f6106839e82c719842804011a1061c0c5fb87671c9e15a4381813b04ee09d40fe8bf7077e09fc0b18767153e02e41378a87086610d4727863f1d120afc157915106fa18448d2865b0de2392c1e88429041229e443585050022013a0fec70303fa0e1c2b28b3683fb1c0c09d863504ea408482490b71c9e444c45d862f1e721c741df8277055e0afc1d580b90782108c7448bf70dde20dc3638383243229e44578505124e354c1ed864500222dc450980371ace07f40a98bda83fb34ac5f38d348023004428940eb892a122c71c40118a5e17240088d991ace34e46c88d9b1a4e07f46c94011802229dc0758177091a3b62075d00d1dba4004807900703fa3c5a008c011091a07ec7c890031e263b6418980eb0ae60d42008c0111f29144e05e85128eaf12246954703980a420a21bd07f249e1d5a1d5c3bf075509d6841872304ea2f943b3827d04de32847278a87122218e43159153182615a42ea837d086e1c0c36e4c1392222fde2b2931e9223013c13a8be519421d9c72785670c56163448883ed0db92446488837d04ea3c843b38e4f0ace09bc13e85cf150e10f40094ae79c7e2b9c5fb4be584ea0f9c6504275980a016c3b3827517ca1d9c602805b18262a7c7194c138aca0e0c3b3889d082241a422b8670980b30142b387671c9d301613f858d180a24441be8139029218fc1378b4917ad058e31f82af02c5301639185cf21792fde66f8d2a84eb09d422b8a87913a2a1a421c71d10852fd6390920c97cf182c5fb403794ee2f9c0bb8ed91bbe00dc7704be79c56400401b900e94ef3e540bb8ec28ed31da453b4bdf9ad612146b44bdd94ee013a0fec60b03f92f5e009804e8a2740042898d968f231e4432a4617a0fe185c3ab40659b5601946da4bc98caa195c04984cc87830f0438e8428973b35847c2848b1f05004676e9001002238aa5c9cb931ada12246b54b93891a12547d143ef87de35ba008c01120192e1e6b78fa509163ea25b3cfc71f8a121c6bf4b01a49e11123bbc2c32105000e0018b0087df3e742438fa485f30be43bb416386be1b6c1d083ef06be1b6c0b14b498c3210f48409270964f35746af84831ab52c066b68d69090635aa001c0030922122c7cc400380063e8a57ecd810906360a573c491090e3bca552c51f0bb129e63918bf48027004c53c8f031b2910462b2845308212a7e72785670ad2114c09c8a999692096205ec0bd1b2a12246c840bd891a02f2543ccad07052a068b2924f136129de53b8ff894f34c6c2418d8e94ef365c243900087571b541af8fe70e3a0f041d583ef055e058a536c59319b529665fb8c7d1602260460c4a4788ca05148fe454ba2ee117c2a54a41948202fa392c725240e3a1c2eb4a41a2ee117c3358ed1110a014c4b891910162032407d84d3212d28ee4ee858715d5289661a8587147d1d7e2c4858314451cb603f85450e5912b638a8459095a481482f875e943721749304a1587f64b3a358c13d0d6105f62aa817d086a169a507d235040623ea505c9a123fd005600a8b929413097417b49f7903602c42a485dc8e5b)) (q (ReplayFast.packedGroup 6 0x1b7c3af8a0c8fcb013c3ebc583185d1e6e2f8877104fa09bc18b83830b02159a30cc5810ad21b7c30c92108f1f0f444894619852a18fa2f8c0df0a0e0d7c36c85eb0c321dc42f882af042517c636c85f10f1d18661c185eb0a0e037c36c858106be1dc4137827d0c3200a43c7c2af1d3518661af8619107204e42b4477181be420a2f5c0df21550e8636c840105420e82099c6db054a04cc2f38213028242ca1c1c0df0bd6420c12e838301be4c7c841826f0246097485585eb0a0e40a41af8a770f1e1dc46a1478f81be4c7c3b3908304de32b413e8839024609748558a770bd6141c81484c90b4e1dc60da86a18dc220943bd9063153a28fc0eb8bc68bd7141c1af80df210642ac2f546198db213343678213053a20e2173d27305cd17ae36c8d7707f636ea2e3d2771b7d08a6841876706be08a228ac4470a5e4252283c361001a037c841826f0ece09f498f86df027217ec46e863e86ff1594460844481bf29dc1d6801524a6037a13ac3ad034e003206fca77075a005400683c301be16045cf8adb0ece0d841bf88950dfa0b942fd85071211037e1d68a77002a1b7c06f82751c8a18fa13aca77075a005406f800d07861b7c13a851515b509d61d68a77002a037c1e185c725162edc3e78a2d18962a3455f8aec81bf0d843b383ad001a1b5c2f382c101be09d436745c7875a0d843b38a77002a1b7c98a91f90dfa0524172853b818218fa28ac58b0c7d141e223804f00161d7a274c54711d903a62d980e90f1e145415141858b6623dc0c2449d8cc2452a1c7c767029232b43308b3683af088c0eb41078c76013a006c00d14ee041a006d25300190e1e905916523ad0a6e6a1829b24b10b9e266842c807b00f47a784910ee10a6e06b82e72371041e00a8107006d003601b83c514ee2fc4006864104fe47e402c8a770bc20d8414d91970272346a006ca77006e0f140068bf085374afc172829b04cd00361b08767001a00dc1e282c1056e47e49578149099a4afc41c8c3c801b18c4006433f8bd6388a19bc1bd01b90c7e082831e852b114465640df8bce037a006c037078a003431f4203a416443432941618cc64602006c0370592003209dce050275003600680370582051c8fc413ba0da07ba083c3c5190903ae6ec816f19dd037e14f92be81731f5c41f8106801b00340248036808302b401a400d806e003453b83c505820adc2b08565027205241bd85810ece18441018f510c3201045f8407780ee2932021cdad0b8213a42d04041806e0f0c09c837b078a29dc95f8699017611142648a9f213e0104027914315ce311405c8a508083013c37388251006304495e8c4e801b00dc16091f914ee00dc1e283c3058a0b0415b8149255e0dec3b38203001a010488992bf01d501060218149255e1d9c1018161024618241b88275195a24245a48611086a111c0208c848173054c5cb4041808e194c05c86f1008214bc84f8e4921aa06d42e48be51612037c09d804e81bf0e1c79582f113f501061058e49036a2944601813b0081003653b8037078a0f0c16282c1056e0dec0218149255e1d9c101860906e2037c01982471c464afc075856310e2184430c8c0309aa05840068e0509e641b45248337134d00361c78b8700822e741d5881b16ae0a5487487950f361f943fa833f20720034821433f8a0e14ec3508dc5067e41021c7ca49066f161462240df84ea0094656404382924abc3b3820302c2048c3048371002a013c02392bf04ea32b44848b490c22114c21a84472552194c37889390a5e427c4888e49153e43540da89270b92154c06f80430b120e3a021c6e310561f844128803093a0cdc2e383871e560bc402181731989171e2fa85c6927324e402049a79e560e1c4fd82f11611244639586430aa51cbe02891788d331d9c6568dc281d700dc3b3837f23f20d849578a7712120a7c2b392110d8a2a7c06c8699134d01065ce83ab170e092414a87950e5e03ac020913a81d703ac68045fb829203021aec5ef0bf50c7e18f835c9213052447348c1a2ca43346a0847c90ef375c18845fb899a17ec0488bc890df036c064879106ba095416547d796d22814569838517651dde0e0855b0992169a35cc3d103d5190e06d8876806f4c8401b464184fe473a30ac0c701921a6a2fdc099099a193432080cd122110f6191835c886710cc24484951b6d10ce6e0848d207910ae2648444806f42ac01b4383a0c6313a1bec5450cc2140a060c8391a5900de01b858b1182420c13e827f04ee09bc53b86310c7a18ec161858b06fa38a436e80c11c8610ac6969273070510ae41c8317002a21ba1c1c58b0ace34b425380cb019e16fc2eb43178d921f5c41c40c189b60c5c72380c10196091218bc58b0ace1b2441c8e5f0fae29e4259413b8b0a16245748c41180e190c54440378eee00da03bcb9502a6310201bca7706c2420c90d826f04fe04ec31783170c720afc38d86ef0d8a0d8403b931f02c2048c841825d0ece32b42b3842b004a111c21992a9006e013c21e84db192644d434d8382887b1c6c2ec85231c2e14bc72481b50b8e10f42fd45c7938a27549168a18887b200c40b8a0713ba414c52742999d8e123469140379c86136c64991350d36082c2028383006e359c6c68d9b1b22349c1c58298870702f45c383ab201e365c80480f320010c5e2c6813b8276) (q (ReplayFast.packedGroup 6 0x18cc8e786290dbe100436e865f0bc2465c22b846510f20c5a0d6c241035910ae32f90688817148429691f48803197c84383a287e72cb47b18a16878b130c37b43c385ba20a21dfc4ff0bb612f42dc80dc877b089c02a924080bf402480384d900bd0e8e3148633074600548e7919708ae119443c43af8986491475c86150a424bb21d6c47119ad0e8e00a865f239e178436f876d08ca0e8c36e831680bf0ae41638f951f9a092402f43178d9e10b418b83bf05ca036c3c843a38f6200521c7cab914b649f44ec438796da0f5a1c2c23703dd0e065d48223143d0dfe051883486fb465c137437b8b822244200824c86bf49b413585dc8537148428f870c8363179c3b9403b85ba00ec0d8427d85c60372137c68d0d16037212cc71707e61a420a4c5551b46219a0a3c6cb12b9050631386168273162c25640df908a1772035c4c3206a169436486f9248901263a18a40804f20e47bc400d81be009c3b38361001a0eb41528c9d2166436c891810f04de09f4491837b0c5e318a006c0270c5e01240a3800d009201ac01386d706c21d9c01391eb027238ba035c0df004e1d9c1b0800d0092052409c88dd0dfa0b9462d4027804e01ac1e28141263d009e03583c5263e420c13e826f06c23c143b38027001a39ac31c86d10fe60a6c848811104b224744a288910b8e3f6c27e414180d61b541af83c50272050474d82af075d09fe6c383bd15f908a644884fe80d701ac4d780df00d608a4642806b2442436c13783ad21660e3c0134229a1b609f41d6922106c21b641fd8d770452045c1d1406b804e0034747806a8093012498f418585ba1bf2035c00d004e037c14d818504fe19bc0358c5a84ff061413f80df0536009c0db8c6c830b061400680270cde452a0c2c27f030a09f43b3826f0a750616006802704fe06148fc429b804e1274006427f804e09fc20541a58cce1c4c33e86bf0a7e26fa0c2c1490c7e1c5422c858b095a27dc1be40c188c6181a01bd1930e19009e01b8027264100de01b802721060d8490d81850ece09fc13e826f01be03044998671107a18fa01bd2530536009c841827d0ece09bc4b18a870992169c855931f02720d840c280370f1e0abc0fe4185804e0d8490d908304fe4c7c855827d04de1d9c543829b12c629dc38a818515b6452c6d180c10b660dfc2de88c10aca19c402784c507020ff43f78887034a004a1c0cdeb0d061c3214dc027210609bc1b0921b263e0a6c13e838106c21d9c09c8839099a1b3c67686d100190e061c08027210609bc13e876701810e0606f8c63004e420c13f8361243609bc98f829b034e18fa1bdc76712c50d962cb8b0e86c7149c38342e7885600d214ac5970c7d09d636c83a3220a1c2a096cd8b086a458a05cd2f7260101de29a897280771b0c0164027809201dc013837b007501de01383ad001a055453b83ad001a0f0c03b858b15b60d8a03bc049004e0b1416083c50c7e19b494f812d23020b6414a4027875a003401386330c7601248a380df04ea0f1416482c505820f0c53b81472296454c3548a492206013c03b8ad314ea2f145b48ba71766025c225858502a637a42b28de080ef440c389812318b615542d990330b7a1e2489b81b5048a0f7c1e880b906ca0b9a013c3ad0092451c1bd8275058a0b0400683c3078a037c53b814706c6009c31b86712295009e1c38a4917f616cc8eb855520662f3c8818027183e31ec03b8c41160e2aac04b84711bc5009e2d98715004e1e24297851b0aa613b41ea83df1cba2c0a013c1b52206048c10c8c9309b6009c34b84ed0e1a0b9c1ef840d06cb1f243bd81d686c709d406f83c518b50b9e5378a5d070a2a2213bc6c30dea194a13ac04906f609dc16082e704ea0b040248767056e0dec36192bf06c61b1413b83c50c7e4abc34c845109921114252921086c70a5432042e7a55e0524173427785820d844d183ad001a0d8416091f90dfa0b943b38cad04ee069c1e285fb0c7d09de22b8640838b11748fe4161a0f21c2a06fc0df14ee488400a8663001a05842f386d70d0a18c40e282b50ee5071606f827714ee488400a866302c218a48da800d0c5618c4027850707024a74342921f0bce1b5c18784eb16ae014444e843b0c460ae4009416182c21b7c0e285f10c7e037c13b850707020d941b1929d14ee488400a8663236a21ec2f58a99098242922f8c0df14ee488400a8663001a19f4389834f22a61b02283c0df14ee488400a82771fa9071653b80df2442005413b81c506c247e44d481e32481071606f8a772442005413b81c509a3089c028924082c3037c13b81c5210629dc06f9221002a190433191b5058a058416d8294838b071406f4443910a01448bc80b109f6032422140df81be09fc86d84d081e739047108d011c7a38e40798e0889a3037c13f8a77002a1784320919706c2420c8fc82b7257e0a5622b8cac8267355c73740df81be0a540998dcf0a0e0d7c841826f263e42443b3827d036a048c12e8a77205242ac41c863b0d42160440d84d10acd17ae0a48bf31959141e929813283fb07f41eb442b92c610aa1c1c035099224c214ac13314ee494c00a413381be141c1af81330ece18642f88c5d0ee209bc13e8839070616042b4825d0bd64844223829520c2206a30cc77104fa09bc2f883830b020c5c2b487670c321e6c14a87e49037) (ReplayFast.packedGroup 6 0x1a6407985310b7216dc20d80f30d3200341e3858b159a1c8c97a84130e121b143638e711aa6423a298c7230e1a104c7c3441b86aa0d147e580dc81e71a641e38507025a003439186df01e60cc420d858b09b2177429780e518c103ce34c83c70a0e04b400687230dbe0adc16486ad0b16106407986f5046213642e4858b0b7e14a425984470016289226cc6f30c8e19c220cc58b0e46104c10b85dd0832150426c40f38b1609ac39186df0dea08c437986710c8e15e42e486e1104a162c2df85290a6203ca323d2030dba2d64088864702251bd639184268d5b1a643918f870b1613f411884130ace1b3499383d68d5349ec5a24699825a1b7c283863e89571c8c6f784ab084d141e04e863b0a0e1a4635491f281870fb406145078a0e04b43488bf50d311a862b48c950ace41240a546998d3216e45b58dbc8d330fb489b46919dfa034c283468b8e2a3cea19fc26d067d1a0e2f792be8c97179c32542778de209da327c5ed0e0500962ab802489bb10b426e4641811e1fba090c8ff024117e640585f88c4f04dc472461986de34820a1c733128504a636c8c8c814302840a181288c2f03244a645fb811e2232176c0f905d9143e28792028be320942a6c8030a99171e37088250f6a0034096829b0dc22094401800d0a9b171c953854c8b8f2ccc2bed2bd009d15362a68adc8af31b8441287b50535141e74a863b001a04b42f486e1104a200c3da804f0536141c953854da57a2b8a298caf7254e0e02283c00d16664af4648429b947e0a6c54e812b169913b62aa8b6e89a30b740e888aa89971a143db43378fa6325c19b44ad85ba089c1de84d10036007c8fe849b0d96225c4d4449b8dee339426543b38766326a1a1c2dd05060f646e48527068510ee33182dd171e46e43448790862f49ec571426ba55209ac9369103016e47f418b438194ce025c599429b86ea2d32101c2370e4a07ba096c6290001017e36c8dfe80471c54383919f0bb50006011800100be080a059c7150259008e000802301660e04336836700421bcc276846508ae0a6c2f282d91e150f561b38ca687030004011805f06ce3bda02fc02300be0002179c5b1098e475a0aecaa50bb9017e8cb91cf08ae119443f85e10c4a12940ae40238046000402f82038e2a18cc096c6d906ce0fec96c8b2306520f5202fc00100461b648cb91cf0bc2119422b887f0d9e10b441c82e50259008e011858100be080c22d921118b9080e02f86ad0047008c22d800d00be059c946812323fa3172011c05f183a0034000805f0c660e2437388230fee20ac39b87e1104a1ed40b38c3f155231e45fe8c8308e2049c7b18535093615f42bc88130d4e0804011405f800217848cb91cf08ae119443f80b30c661b8c415873708b6017c17985e91a761534298804f0b0630242c1853520a62baa02fc43b0166473c223845b000217848cb845708ca21fc31986e310561f8428387370cbe080c00685f30af629641c08d3b0b1e0edc256829d1b9638ac7ca8f770c160b84807869b0c9e21bc290805e87031b8c41587370fc2141c52c85c7105e1f3c2f885fb0702185c027438195c60e043d0461799023d8c51545fb957a2afc4f845f196ba3d8c52745078a0e2f4a2a6c29d259912b62c783b72001129614e92be88770ef48e743238d9215342b640b38c6e0004191858101660fc421d84ad173502ce191858101661294256c633020b00240828f74894b0c8c2c0842b001a12b221dc00d0646160421584a5087517ae2b48c951095104611e92b6864718a41914105820a10420fec36707ce489408581fc864702cc2158001064610ac05985eb06621b844158737183a013c87a8c8286471c5c1f886d908720c8c1ab90d08bd70d5c05943178e463742059c0b3062e17aa059c0010bd619b418783e70762108464780b31dfd17ae21580010be20d9c1f39225021607f42f582ca8be30ec400043a187621b0c36583f107422c8a2f5c3b30842064442a45c795462ab453d8a8b150614d42388ea8895708c44c44419895642ba18bc66d0de635cc276845708ca0a6c16c83090832005a14dc8a3006a15946f2415d88ca115c45180350aca06fc7284001853616040ae8317002a00042cbcf750b72002428f823d02fb0fb44cb92f480030c5c62e829b0b02057400081c102fa4842296cb3313022caa14dc29b02ba19b4834862500290a6e2cb815d0dc20c5c29688250f6a210414d80148b2f0c5c0068597167d0a6e11e81e90e460fb497a81bb132e16dc14d85ae8b2f14b40ae8317002a1b84412800d0b2e048c3da8be08b2f08f43c48f09148e481a296c31718ba0c5c370852d104914ee00681668a5b057400a823d0f6a00340b3884125f5000632f815d239e465c0004507979a2ea45d08c81176913f625384ab0ba9000683481c10eee452c7268001037a24fa276d2010a9a3bfa26cd2110b7d1316336908688032aa47b18a4a874728c47b18a9082bb18cc006840107460c5c0ae8581095b3174252d2730aaa480c9088c9502fa071c5f1814a82bb0e8c38b84010b020c5c31b815d08772fa42c18c288803100421d8317190510ee20083170746034c62c44018c5218dc200831718ba307421d844723fa048c0068e9888771b8441587e118f2013c6408c3e88030c5c1d1800d01a6059c4b78a91251a04ac5f18a30862f)))) (q (q (ReplayFast.packedGroup 6 0xb7492080ad014e193c0468879002e46e472d826f097a195a205d0b913ae002a1dfc3b306b2005406880e916150d6605e83b3002a03441ac90ed04ba102c176c2dd008e4904327808d015a21e400b864305d90d665ae88e116420d642098abc86b31b8c4158737104a200c33086a920a6130c29791df09f50d1e9208149015a21e205ec09d0179081e16e8266817b105406883b3002a1b4c31580bd08b2162c3e5930c817b1c4c330867d0a8e1b0415a80bb0d7e013c23d882709d20d64163834725da004c05e84bd25ba118466d81a5077e21e42b2855f040e1eac341812088370b9400b44158c760ecc068801524f2151c2f984150d522bda20ac555082a42521d9c00d01a20ecc33790870836059c85c8123094d106e45e83b2882702845a243b38766104c93d90b90246002c4d08af08827102c068871721bd0ece06881670cc2421c068800b088e2d1456390950e5e47f21afd27b1609028626186f705061b2405043298ada015c18bd13f02950c16889902a844f338400f40d1a1fe007e006801e8133160c85a401f825a026400f8b2f14fe42e4091812b14324aac605401f801a034400f8099025a31bc50a8c4881a304b404c83b3003e1fc406886e3060a42e4091812b062e1c5436c8a1512ce28b4113892115da39dc6254317a0620c5a182cb4d142a2cf2068ca9d142a2a3200fc3b308260c14002812d0132005420d843901e61b8c85c832902461c540688c4b145a007c7bc8aed0d8a39da068c12d01320014371882b0fc200542098305083610e407983290e2a42e409185b301a247f42aa92032556111c738858106be39cc51c443988260c1420d80f3025a001404c80152172048c19486bf0da62d845164329a0620ca220dc12d013242e4091812b184a4aac5114305825a001404c83b3002a2d3420d8b4b025a026437187f110562cf439b892f060a1e6455a441b8da62cf2209c3b3013204b40028015153a026409686e30fe220ac54687370da624bc54d83050f32295a1d9c12d000a02645d68a73163603cc85c8a0102464aac5db4329a172048c18bd203189d089e1b38148803f0c1411386cb003e126a06fc65d24c9026600680df01310c1692082271352470402382ed0036083c0e48ce50b62131c6694149a38232a402340df801a002c223844b009e0ecc0b38149062e002c225804f088e0f741fd86d906ce100c38a824d0b1616dc26592d9060a037c72f826f108a03f42594149865242e40058123088e47f40a4840b8016111c85c812323fa100693d8af686530ca400543f38aaa368c43143f18bce23ea1c0c30506c90c5e18b8381001a026600286e3104a1dec005844707e242e4091856f23fa16042c7809887e32c545308b33165a16cc12591fd242206d4091858f03ae278a1c0c00d000a0054371800b088e112c02784ad000a0e041d9d0b90747048c98643a187fa1c321c0c3810746162c943871524221b145a08e7715650e0623c8b18862f001400a8d130702001400a800d07420c5c369927b15c10e8600a8b330da62cb21c0c63b1d1a013a150c44b132509d61ab912484d7098c64f4149895a317204cc3f314f9001604c8723000a09041d9400581320ec414d800501323f9c0968b4d153a28fc5128f62800b141c04c83b11fce1c8c0a483f10db249bc2018cb104d6102c2c5800513220064014814b04ea1b34738400587e21b64937826b08720ec434682a107420012135c3b1054a19946009104829302641d88723029202647f3840104d649ec209426b8762162c1358abd13e22cec1c085871c55100604c8fe70be21b8a14dc6d912b5072e2f4854d23c505261f391ba81e7161c7b140998a0e026405bc3c70482163c1d289490a3e21dc03fc07f0395026609680b70132003407986e3104a1ed414d8149145a49f4546435f947a0d7c61987bd1b0903ce0798b4c816f0264200841b117a0d2c85c8123094e1a3c12c80b6894f1b8c5058c5c883742e493d81230826052420d85811105106e52a8f6313a5104e52f8a3b1ec62772200c099001a1004079c0f302cd100600683a38dc647fc5998329888e112c5a2832924210e3e3da92a7071d03ce1f684ca813303cc2c080991bfa003445e84ed02ce1b8c41287b5146249f4548435f947a2a6c93e8b4a81e7026445e8dfd001a03ca194c58b009d03ce079816701a60e8a079c40102cd0266079812d0a0e026466083290e4613f494383ed05450ca62dc85b7083644920e5c0ff0aa503ce04c80f30b021a640e580f3025a0034371882510060ca42c09211088e17d451241cb8482252403f887681e702640e586988133141c096800d0e460f1c07986730132104c1af8581159a17742ec852f0b72456c6f7840b0a9e09bc40c800d1c3a160409684a70ade048c1ba87b9100e31ac3938af286bf04b428380f30132104c33983c7001a1c8c373882510561ed439b86991f0e162c2dc85b70bba0d7c20d852f0a9e1a8c19d8e03071d104e11882431cae452c1378670881704b466040b787da12aa04cc0f3078e141c096800d013202dc2c0840b0d36035c20985bf0b021b7c3239068882716042878329944a1aa451d40b78a0e03cc30a80b70ce60f1c096800d0e461b7c370882510561ed439b84130b16102c34d907101ae0ca4701838f0d4614bc33c84d90b7d104e1e385c681e7) (ReplayFast.packedGroup 6 0x1c8c1d88422801f02040078cce8a5314a42ed45798af21544943406580ca342a2c8c56708ae1cf2032c0650916124481245798cda179413986068aa31b243ed88388a9f45d4631454d8e22417a2a1c58f1a7620e422b85668a8304f422f80f484ff33a413f453f88b64a1a29cc2c30c0d0dee36c837a8a6311fc8668f3909f50dee20f837b0f11147636a84728a1f18a42874517851a04b2287c5e108be0a3470c8281107225c4208873c8a13009492b8d7b21dd141e2f09244864717f419144fd851640ac67841858bda2fac0c244a58db612920f2ce751dce0792239c71b08e50bc664c8d5705e23a020acc367238212cc4d483f709fa10ec1a6815889fb17b40df84cd12a202a492043b586ce0f9c1da44eda42a23fa258c369096113660a28e4d0ad907160a281c484271b24366821285cf47f40a28137099a0b9a267c4c116e9132e1b391c080a7014c8bc44b99ef63df42458b2689670d9c1fd91c0896309b496944ab854a3272052c5510cce029425c44a5993a043c74d44778db20d9c3e6445d86ce1292218c555086222fc65c873c8863155491c8367141d106e03e829e86f7100c36c837a883336944f58cff08a21b2424d4233827a08ca20ac0db065e11dc311441188a602ec2608b0081bf1c4c33e80df1dd21c1c10b853e87d319bc136891b12a2023427f433b812246a203ec0a904f201f422e814500b90a7e68888e6851320e42c84267a2ae3172101c58b001a11643e192050a121cb485041e58b162a9c6d2813d08ba080a09dc237225902ae0558105002a19848f940ab820a005404c8415001a02ac09d81e50a8a013c2c485830f5a49ec4f241e5827607940558105002a19848a585e883cb026408280150cc202ac2c08459242e079209dc0ab0b02041400a86610132099c09e813b0add099e04c82370156160408280150be6330c09e8e750faa15bc1c281e90d922d5c108833a839f0b6c2ce41cb9cea1ac2055c09907d2041400a8661039e41b40e58025020a005433086df0132106c208916d229602ac45188791caa0b9413341cf8396009408280150dbe026420d84110bce19848b68d4b114600bc72a81cf045a08ec42e86890e89073e08280150132175c19f87610689072e08280150dbe026420c841b0be6013c20885e70cc245b400683cd14a61bcc8a58dad0ba2352c25580a50ad60a240e7856508a62d5c2a18431053e072a0e7c5e7001a198427d80130982073c837861b05ca1d4a255c503094f15940f7441b820a005420d854512564252218c28b049e44ca20dc545020a005433080990b1611640f2c7c3240a343c27d86cd03ca12f42eb914b1c2e16fa19dc66109fe194c8c380a5067510662188098882b02bc205d077057e49021f4c0af020a0054832825d248101ae33086f3038201aa082c00d020904c60df813103d1041639180990efa0412055c14501550ece41c877e86c724941b14343868641da1a2c0bb247a0b9401a41cb8596003c28084fb096215aa082c099039604142c085968397072c1a2810486ff09bc6e4434586960ecc04c41cb8dce20940e592a701320dfc56086e710461efc67589cf15be42a41ef8b9b06aa0d1419b8ae0879f3afc41241cb820a421c0e5866302cd072e04c8105210e072c2f9867106fe0fb417f8b2c86ff0414373837f01310efe29a804e86ff209440185970b1615f219fc41b11b10bfe0e08517028a39348fe410581321c8c11e810506962e6c45b82ff08323e1a17fc10505fe22f404c834b009e0cfc0048581135a1b8219fc09917360fa419f83eb22310cfe0e08239066d0bfe04c810506962e6c3e985af1eea1604370882505fe147445780a306fe0f44183825d24390bfe08288bd013216ac2d784cf1eea1c8c37987d3047a072c19f926103d607a417f8565118a0f6a19fc0991eea160437088250fce0d2c5cd88bd0b5e16ac267852f0dbe0f3c20888bd0fa60cfc2058f09077e025422384e5183910462f9863e881724ec31343bf8fa625c40548f08820b1c8c0e585f31cc202643e9823d0e460414379858b1f0e10e40048e870a8222c420841058132072c1df840b02090efe04c87d30e462e6c1f586f3077e032421c85bf013210547ba44398ae207043bb8e65028a21e435a44158b0202645cd83df16f216ac37088230f7e20945a292a715962bac85489dc877f02645cd83e907d61f4c0e586df115e10441e883bf0012102e2a68792877f148448f91510cb50cde2aa8336839702641ab81cb076708f497a41cb8e42358c04c823d235a40b40e5438f8cc209bc8be43598b1e177204cc00d013102f62c59216813303441d98015017a0d6404c83bf0dc643b412e8413071e102c85c812b024649ec005844701ea274a205c82b0e6e102a1c7c0d1076600541ac809921da097420986e3104a42e4091927b017a17cc456838f24962bcc1f0c8ff0aaa47f491c878c877f1b8c93d90ed104a20ac12e88030e6e104c52d8a5523be09f204cc3bf076602f41ac80d1002a03a45a086e3105e1f3c41187f710561cdc26a906504ba104c58c88c711862acc71b8d3f20a61e841f083e30a1a03c486987f50ff61f1c29c85ad0cf6026459a440b8dca09f62618661212a2b1c79a852f01f61a8c339860d0e1e195c2dd827c877f0ecc1df927b06b2005406890ed04ba102c56184138cc2)) (q (ReplayFast.packedGroup 6 0xfac213428785be340a121c2430462096434780dc82c344540b04273842e4a0a0d9c59f20ad050e0e7826a8273178437b8273050e4664264803480d72d0403585812422111c3ee800b08b62d2a035cb5d00d628545a0406b80d604e40968b4111ae2c445ae8715074216cc2c5858f00da2ce48eb8b2913da41fc0a986e110461efc6a8926b16a211c41608ed882732d045a581390cf2026432e8b5c82732d0450a8b5c80d72d7409c806b02cd02c644280b11112474a09ccb5d02722c7c34e81b31696050c04c41b396ba1c548a4413994ca04e410c82230b3a163c0378b40827304e459c86c50db22c440558b4b21de117c2c7856d036627b209cc71511ae17943ee8e1d070204e22f2c7150dc220bc3e7840d07be1c2c2d98b4080d701ac5a0459d8b3a27b22d7c0510222078c0a545a98c7227b22cec5a90db235f42ce885301be059a2d4c6390b51167631c859d0b5327bc055863313d1167636c88530806463c49a454f8d9217fc2b644fd84ba4a92168c66305a1135e42e84d18b660bd4197824c899f006c1b789a90161123e24a804e809b01340cd800d029506860d08f6a8913124c0274455891e013a212c489009d044e2fe81128317062c25443d3891a013a1c1c485009d04560a581150acd0dfe248804e86ef070416e837684d709ec09641cf84d610941bf922317b2044404781cf0d0611545ba83d31289073e1bf922317b204440e7808f099e38d447a8382899f0dfc0e08bd8884b09ac1bf8bd9011e488c08886c30fd209ec1c1d20108aa0b6401a41cf870617843f491970d06073c01a438388aa133a1bfc66d20da117c99c42cf9ef228a2166cc7f18aa0b3c166800d134a0e82167c1b502aa1c542c593190c7d0b360da89a5014231da0dacaff036a2f2c1668335059e31ea166cc7f06fe0b345508aff182e025c62a8555064a328c1628ca486ff31540748c7686ef4cac33f42cf98fe1c4c9068c76859b315463f865d18ed09ae13d859c836b09ac16681b5059e0b046898c7683a3470416e8dc90506074432786c707b248cc29388eb20e217ea17fc66305ba372414181d10f16149c30a907106150b36166826b036a31fc63b871709a10b3613581b5059a0b541ec81c118a90b3613581b5059a03640dd83d707b21b1c16e869722fe31fa166c26b036a0b3463b866323820b743658790859b09ac0da89a50e2e240c064837f18ed09ae1f68c7e83b7071c1c141b598ee06d43ff8c16836b00345a982ff154226940da812b17c6290a0dac2ff15fe2a840068b53084a319c355809709aa0ddc3dc87bb0f521e0435b81db059a06d41ed86cd06da0c9427e826a884b10ac63b42ff98ee315463f83ed05fd1086273906701da444c8248805241d0f06289804e86a32f9c1a8861a875f0e240b581530dda0bc409982c90f46451c6d98f5902f23a82178c4810bca3ce423d90cd006205941e041338dda3bd2075c0eb05e204ca1adc01d217d0d561aa835b1a9a12246a7435b891612347af43559eae352424a8f5886a312542469016846b2e4c5c34005800a45d41b38ec50bee33ec1ad83b107ce08d421284210de20cc41a886e310561cdc15a90dd0ca619cc3528c6086a30ed41b38ec50bee153c0024235800a08d41a8400586ce3b142fb8cfb06b60ec449b922505c60b948ab83e706aa392c21083af0b52001426b8653055e437226bc00504ba0ec4210926d001a16bc37188250f6a135c1b98b3289af3aac26b45a987ce0ec41aa842122ae392c1d7926d06ce3b142fb83b50da90ebe1ad83b106ce3b142fb893719f648941719157075e194c35f885109fe03dc35a43af8b5e185435a4355876216a466e9157076a0ebc1aa83671d8a17dc1ad83b1244a0b8c70b88470d6a1b721d7c35506b60d9c762922505c6455c1d78e17108e1ad415f80048d6b198497643af8762250c1f382bf056a007c1cf83af103916a615f85a912860f9c372801f0d6a0ebe1ad83b106ce3b142fb893719f60eba372c3670b520d6c1d88ec50bee24dc67d9157076a318c36e83af8d7e0eba36ec9850dab32945578b09012e308a35fc6c90d86168440f442387ce3ff41a8435b8e460d6c1f383b1084a250c21183671d8a081447984c70d6b207415a88548d5b051441c4345868a15a2354c71722911a6638d929a88c7118c8e78e34877b19b42f0862505ba473c1e191e507790d162ac86c90ade11841a2468d973a445c24a84891ab910d63478403139a03721cac39507990e8638a85b30aaa4844901806f1bea175447b91d7124e474421a8b59045e037446d826f07411a266798e1109163852341c28704e600d2129c8f71ac904763678253023a246a33dc3131d2d19e60828014878b023404984fe86871c5c1f6834309a10ebe33083c5075d19964d486cb0ded197638a87d08cb702842f092f905ba1fa4327801710f20cbc4d491b9040e415c5cc4385827a0e12323c13d01e9189e2c592048a8b15146fc44a189423ce20bdcd171bba189c65f817b1a3d189e6ee8d051a0d14a69388cb50a51186e6ce84891b3d06c634281b08c1b459423e90cd1b6117c62e489588bd3399c6a6816f1d69179623e847b0192387a2e3c6d517ed16fe5098a4508e228aa2ddd165249e1c1a2d7c5210d35000605f800086a30ec41a883e7056a165a14dc3b10535084e36282128b2f) (q (ReplayFast.packedGroup 6 0xcb442188370c6a34bc634407f86c61c7437786c50ace09041d28f9302ba01fc279906886c71c7437786c5133642c4714916b042a0d721acc00d10860d621aec2410e3a17621acc83716a90cb638e86ef02461b142b442ff892a1d5a167c76b12a90b36162801281970b3c16683c7059a0b3c4a483a504822dfc41980cb24e64462167c2cf05fe30fa190c8310a8202c217fc2cf000e30a211fc23f0a920d62167c00d0b06005416682ff000e013c4b78921059d0bfe2c082f598ba105c5ad42cf996602ca058c0250092117c335813f242202c2166c2cf0599095667a81291ab2095420d42cf800e292c2c38c3e839717cc0e581b6859b30a42c38a30854713b422142958d02037438483210d810a3e7588d4702de398a12bc02f005233220f0d3270ad1005e0df864f21be133433080170df61952097c12f03c2136a129c00d0799093612e82be848b2e444ee800713a5044e02c92150296044c68a406fa32e01ba097c205025d08ee22d857883fb00140fe42098bde117208ec667023907ee8bb89c083a345dc28441b58d0e1d120cfc0550e49064e42484288273198c1e1411d8e3e13a2081c5e706b903de12e81230c520002076c1d105fd03ae1fc84ca81bf3ba465480de81d314d422592bd203e202440186730fda205c0b386a70cc60b74198865720ee12d404a84de81c31b8c412882b0f4a1cdc06ad04f01c234fa069d2570259026e1a583e70b2d01be09c83bc80db1bb46bf404d8ada064c2b74043908226da011c4710b0a0eba003c0070eba24bc2aa8610800f113c026800d01aa001c3c480430046034c93b85b300da100c36c92cf06f624642688da301ba03fc2aa824b23ae47f4216811d072a0e72036c0e901aa0cb415382570136414400680d3079a001c3c48043004614bc03786af095e0ad415c863f0d2e458c15f91cf00da13ac1668eeb060e28145148a4d1422276c238833503f503a600680d3079a035401180070f1201bc93b85b30d5e12bc31f80e91da215548eb91fd1232139c2548775059503a6062824b23ae47f4107909d227203b206ac0d50b660bd436285a11362001c3c48043004601bc257863f0da61d8c3a540d58b661c5438682f50d8a40cc1e885a1000e1e2402180231f9e06d2026c0232555010e2d9851b0a421cfa011c5550e2a010c01185b3051d010e2d98023034e001c3c492770e2a26c417a870d0d8a40cc1e8820f1f9e0ff4422863e8047001c3c4806f0b66008c3b1853d009a1b14021404d89a21a5c17a40238046001c3c480d505ea148402684f681ab1e2403785b30d8a1684006803711b5013600385b30e2a1c2c26882f5041e190434b40378b1e4852011cfb503821c54003878905ea148426885b3006e035401140378b661b4c3b184f6800f49dc2d98715000e00dc11d81df2066169436284d106c6135a01bc5b324ee1c542de80370d8a1684819804d0baa37d447183fd0e1a09bc1fa404d8b6600dc36285a108fe001c50a844f001a439c02680d30b9e067c1e685650b162f5a01bc007001a034c20f84d105ea067c26d85650ba60fcc1d08696800f16cc38a88d1000e00342e940078b6600dc12686c50b421c5438680070dfe093201bc03701d6031c064844f01d20bd43628e710c7d03a6380869701d20fca075c209006e034c93b85b30e2a03ac48a832f02061c0429385d50d7a09141b2859881d7082401b83fd0b660bd436290331362034c93b871501ba249c14a80f6806f034c2d987150c6603ac0809319087a00da075c5b323ae4aac075412f83c204ba075c5b301d61c5438680d305ea1b1481983d11f9e03dc0dacdaf23f903de0e084da81d712d431992770a4e001c167885d0d2e13241be82a301fa03dc31a87150b6637d407480eb025a49dc2d9825281d703a4075870107e503ae07485b3049a1b1493f88f7001a034c2c0806d0c6649dc2c591fd088e35940da80eb15a62b2455d8ae912f22972151d2770b661eac48a82a320650df611f822f06f90b3e319800709a20cbc37f41b5836a0e0450e82cf149a284464087df09c516662cc863e8a2b09bc3e04507968649f454a42bf8eda04b2135c6e7104a1ed41b981cf8a2a27a40e785ff0bf9073e2d489ef04d627a431489f10bfa16742d489ef04d627a431b81cf09da117c4f0866b13be3ccc0b391cf0a0e0afc16182c116cd16a628a85a88bfb17f428a89e88bfb17f431989ec8bfb17f431a89ee8b5318d44f4451593e209ac4f7844f13cd09ae0b3861513ce27c413586d313d909ae4ef85a913e2272c135833513c6002c28a80e48b5327c425981050156278c13589f087432b1c2aa91fd0b5e40d2135c4d504d6278442989e70b160e82135c9e3257a201c415826b0dc627ba135c9df13c64af440188170b5214d4829826b13951856002810484d7185426a89ef1d1a09ac4f446158a6a059c31a89e908964af440488030fda205c35384e50662025483b45fd8bfa18dc4f0411588b645bc2c58057022917f630a882b0e6e17f230ad1c713c917f64f18535025a1a9c28389df0856059a283c33504f6272a0e7c5fd0dce20ac39b81cf0ce6059c28389e6839f073c4e58d3f13be17fe35489f08bfb27842c189e48bf722bc1fc80148bcb11c41d7438786ce0e1a2f1c5b91afa2162219c4332081167e2f186068703287484c89c885bf) (ReplayFast.packedGroup 6 0x2d142c08481079618bc08e85f5257a111c2428c11092e14c466b411d98ae1604240880b0f7a0dd40918c2f060e0eb207ec4810be6318c04c927b01f9038e5c288f118c630bc2c180e3170a04742c983bb19b504760058c6281c712042f9838901c6318c35d809901fb1ac457b40e38b260f2c66d40d7801a2d1205dce6904d20bbc7b6408b8e1a24642ed408981ae0fac0dd82df03d207ac7f0925b07b1021e16e81db135102161f6871706860b744558dc901460f64108826e810711dc15b812880df28d40038a50807f4ac42e185af049500e63fc8166806319ac6d6402d89f2129a00bc0e32502106c006802d002e1e940378085011211a4447896b23e62352016c017001a0934331914b11bd005e3da88f90062005c09c80e30f4a0214044812d003e00b4126808323fa07043bb8145026e21e499680348063005c09c80e30fce1e9404580850112111c439812d00621adc271889a80631f9c045808509c6250200bc7b511f2093409c801708c2473c01884c30f4a0214044802c8063118412687a5010a02240b1805123fa00b64b286b7113d005e04187b5068e09343308017006600c42ab8025017613042f68453088a0ecc27d861f094614c200bc1390f6a1e94126808306ea048c05f80170d9220e41728209049a01bc0718085011202ac452896b131e00b44cc40178f6a01bc0718375024602fc04183470272093420386df0ad215b422c801705ca00d407e84ef007e00e4090819904a60fc4777864d023a18fa01cc083049a0b9401a84ef007e0b8c33083d1037e045c86f803903860fc404386c321e5021e064824d0d9e194c13b86910d3500fe037808701163c5496a83d1037e00fc20b40fd8106093417280350f6a038c1ba81230ada11643c68569010e022c04280fd1c4e37b425e849f037e045c71290df1bbe170c7168577039202ac4a941c986a6257a07ec083049a0b9401a87b500de038c1ba81230ad20d1c20386df01fa048448581990ca23bbc12940fd8106093417280350f6a0dd4091856d08b20d1c1e88117038603f487941c380de101c07186df010634ec12940fd8db6038c36f8d330c7d005e3da806f06ea048c2b68083068e0934203808501120ff47068d0901fa06fc00b833f07321dfa07ec24d010a022c0448e13097a1ed40378375024615a42b68083068e127c05f84590f1a419c6848e0d01fa133401a81c904b6083c10282b11c1e37cc2048e0a81fb02240428d09103a376c0378407005e070c2148df30a1603f4344804e88531ed41ba8123010643ec013886087fb022c04484ef19a10d1e3668375024623fc91c8878827301bc41787cf0f6a093404182dd0272193c47c8346827309343da806f01c6101c09c837705ef23e400f413980de20bc3e787b5049a34dc12e81490d9a1b2c1ba81390e8d09364da800712d901be07186e300de038c1fe810505ee093438b82e90d261bca126c0e3020a266400688df085220943da80e3049a0dca214c5e113690bde0718105104a1ed43d28085011210a44c588a9001a059c1ba80f705ed10a6214889f000e22d2214c42d001a10a2216c0e3020a20943d2808501120bdc12e842d087a1e94044808505ee097407187b5003e0dd40e08123047a07a221ec8250f4a022404282f704ba038c08287b5010610f41ba8a5302462204095886524760f8221ec41f01c510b6071841f12c910a60718105104a1e940428089119a282407187ff02590ff60378083000a17dc4da406f87fa01bc44980e3010a022493d8905083620943d282f704ba243c20fc5e1057d01be487806f0966245a20dc6e301c501be1fe80e3002a0214044806f112614dc48285e123da1e9c12682f680df038c00a808308362414312865b00de240220dc0e3002a02641bb890081c7038c20d80071379106e071897a882f3fbc7a384091f910ffe4d482dd06de0f641ff851487fb003445c410382061bda071c00d01c50fd62c6802881c7038c41e428385ba198c14186650df6195a1f9c6c90aaa155c24d43ef801a2c5a07cc6790132338416e8663008e49040a48929066203e4054836f0e6a14541ef89d0879b003493d861502cd0bc600c9168819f163471482f11de903360488093019a033c6aa40b9817217a21e1c0330cc617bc16d8380878300d443c911c84a3094401a439d89722c9c2488644870319548f4865886fb3f1c7f684091e890dee2b7856725ca1ab2128c251049e225c849432d865a45721b1c59b0bd50d762aa911886b31e8c83c85d8865b18b48b3432b9d6605fc6954029879200a2183c47b1e7214aa118c6b9060d00a631c800d005101fe33988b2805300a441b90b1162600a4118807f039d08c60148359065a210c41b90b10c7a2cec595819382d6054c238858505e23bd48a18ea0805318e40c98029106e08c212bc63d009d08c69088c60832718e40c98029106e18d46384193888e0cb469740298c7a00a202dc257209100a6469836306e21c7437786c50052181402d82c30326266c350814b227a43020c9d0b106ba090443b40298d3e01fc38e86ef0d8a0dc41b1863511a6210c79c90b113363254350814b0052064c469837102960444014802f242a4214118832b10e908c611882cb11e614f41e0436587de2f7c249848d1f310d8e38e84b686b30d6442188372422315a1acc44706b2))))) (q (q (q (ReplayFast.packedGroup 6 0x2c011804d001a041c59a85850b1a232436889590b6e1e7458c871100da2acc19a80610a5e14d42918b2d059e009419682c907550186026800d16322acc19a858d11921b444ac85b902361e740308e5d04320f7c29185190d660b24692406d820e008c006800b00da03a4596406d8a9a0132030c04d0b1a003446486d112b216e408d800b166a16143ce8b191cf60ce431783b905820adc585813b075d008e026879d07920ee40b5804d00da01c4083800b0da212042c68e290c5e0b0415b82c51502008c09c833b12b2018424a848d02ee0cac2e48ef280c3005c005804d09022a040118139067601d403080710da204a419980731f0604cc7d2826102de05cc7508f591aa6172478f9313207207e421985330eaa1c143cb829306a101ce00b8333001601d40398487091604ec5bb8c27254a11bc235901b04c2182c4778ec88277005c005804d08da11c45be81531d823b2477d93350be2087c75b402397562d8c0118bb8827305ac2408139092a216c0bf8e7c827304a419a8ae515861794577412980e23f7c692848b1cf501b61dc82c90dda0f240b58107009a1c44368800b090218bc15b82c502c22a04094804d02d618bc38886d1001612040b08a81184e2ddc5d592a504ca09840368139053234ac17f860b090a406a09cc17502e20dd43dc87b5100e1f242fa840d088e0e2c1b2406d802e435c6988db31ade01b40a6814f08de11ac1488168825316146988db302a611c45be41078b1a013441b800b185603e45198585077218bc5c085e518a503e64cf804c8017013403f800b020e095c62f400b820e002c07c810518961aa409c40f992ea17da005c9c7025203e4006804f0c762d0462580ab0966002a07cc0f90253013c31b8128827304b412e800d01d904a6006863b01fb2d04579927b189503e602780d7001a03f400a803b1682312c5de87f101f103f6259863b18b103b68768b4081af1c5498c40858e2a005436c840307f60d9c6bb92d9070e415c30e80b280ff013407e807f010a035c0278ce10e2a162c82f88cb044e00540768254824f1c5436c83fb096623441ea92d90b6e1eba076c6e310561cdc38a926702761e1c29780e50d460cc43398475002a0b5c871400b9ab20b641fd8def0cde42e40058447024625c447f8396810b1a7c1f68def010a17dc082804f0476312203fc0fd009a095c03f8c5b12fa1a7c042c3ed010a0cf4076407f809a095c5f680fd01ae049c5df812904ba18dc62682dd067a011c6ac841306620d041e182a70272202c40187cf102e052435286cb00fd04e620982dd12fa17d4223858b06f612b2094c3730c6e4a14626412784ae316a08ed30d1ce211446578ad90d923c2a07ec04d04ae03f45f6863704ae2bd406b89ab189903f602680fd01ae047493d804f024e19cc31b8bb7066a1d3a093c12707f61c5496c4127a4f618dc5db8b7b012b005c19a927b12c243b439a90b90dc61d3c072825f063a0f8c0918825105e14343d287cf0f4208640788759220e0b4c4b5809503a607bc546411d95ae047431b8aec823b013406b8ad7001642e422383a281fb013406b8257009e18dc02680fd189a259c2fb804d023a049c4ce8a2c824f2dec02687170dc6208c3df87f7184a161c0a98fc12151047636290b9024639c207ec29b020a038e4d58af481af095c0068b43164a038c06b8ab30c6e0f3459e40d7801a3af431b80d681c7003412b8b431632038c19a8ab301fa06ac00a40fd801a12cc0b340e3801a059c006825716862c9407280e303562aca071c6e3105e1f3c297800d16321e8438a82190b16177206bc105167901360678c63009a18f45f740cf81ae033c627804d0c6e2fba067c401009a2fbc876825d019e038c33780af0a89038e0268bef0b16260c876825d019e01f414f837107860bd2067c203003d01b60368d88809b033c0268c6307960474536404d825231840718af7009a18ac62b40e3825231840068b4524f634f2026c01701fa0e240068b45023a1b9c415880d104a1ed4067897f009a2a5c0938145185e313c2388cbd01c6183c18d844d089245ec87e404d825231841a780cf01fa0edc1c4800d168a04743738825100618cc62780e3257a111c6088233027a2dd49119339255a146c436804c8253317400b80cf01fa0edc1c4800d168a0474373882b0e6e20943da880312fe04a430482a5199a45ec14b87950c52313c95380e319aa43b457b8447089a112c394825d1822049c1428a96825300345a2811d0dce20ac39b81291782033c240898302722bdc93d9053189e14d432f850f182104e60678139028b09ec28b41398d3e1b7c240863e81fb00345a286df019e03f48768c4f04ba145a094c0cf023a04e4094814504ba04140908c4e828b00344098b4482531b9c41287b5001a2d1409483728273001462e4129801a2d1412e8517003e313c055826304ce2bda067c00d168a033c6318a37023a1b8441287b5025249f454b4129819e318c006811d168a04a46278815024104a60678c63023a1b84412880302524af460841298dc220940068b45254e2bdc4c180ab0cde31748f98158824304b4231854b057d033e2c6862f1baa30bc62b8471146e04745c28153019d047608e8c4f0fae369a08ec11d146e1614617411d824204745c241218fae23c4631411d801a2d141c480fd001a) (ReplayFast.packedGroup 6 0xcc40238c5a817f01fc0118c5b004602fc0a6848102a606d431f4153804601fc05b806d021a25f4023841305ba0bb444c8ab6829b0274036c02300fe02fc62680e300da04ac0f7410d81c601b4095825d004601fc05f9289189902fe0718023016e01fc5df822300da04ac3198c5f017e09741bc87b50f921e8413d8af4817f02dc011807f01c62efc111806d025600340b580bf181e07640ee809715ea0ef462d40bf890213b492b845f0cd602fc2ef876d239e110c7998885263215ac2e685d1007901fe0718dd300db00340118b430b12038c05b8b19044601b4091810d167a0344370882f0f9e01fc026410d816e003458c86e1105e1f3c3198b410f422acc0fd817e80ff02dc0068b190e2a417c55987a100fe2d02036c00d01c602dc58c822300462d0c2c486e1105a1ce40c088250ef6075c08680b7001a2c64370882f0f9e10340ff883b062a06e43bc87c500da0f92071c14d00462a5400685890dc22094531816b01c618a454692a714aa18ac093804c829b008c54a8589150a2a5454786e1104a200c0068a630902053454692a7257a32f452a8a7d0ce619bc407863e829b00345318a910bc20532071c00d14c603dc07440238b1a008c5428585016e12040b5862f0c1a2a3c2389001075e29a2011c58d01c618bc6ea812b0c7218d40118b7b184a064c62340e38c72038a03fc63300fd03a605b805d01322dea071c00d00460662061c0ad075102de05b81f5018502de1da80b6818725f405b85f7009902de0fa83f5016e31340068b430186038a03bc00d1686098c54a8c0f0896025c03b40c383ea0fd445e8c5a816f07d41fa80b7181e19ac843804c816f0fd40fa820315ea0fd40fa8a95012e1354061800d16862e0c4bb869f001614d461680b700de141c095858502a61ee43d987bb0ede1fac3df87f70e72086c11084e509c242a41c981830632121c2bf851101d216b2101c4c5009905fe13d801e81870fd40bf80c318be026462541ef93722bd2061c1f502fe07bc1fa8c4d018619a40fcd14b0099030e1fa8af504c601340fc80c300dd07e600692850a0d05fe1fa817f03eb022c02641ef801a0fd45a08b43013218cc59e41998c6a2cf2079c63516f5020e026807f80fe0f74490808280ff066412e805d013200348768b0c80bb0e2404c805d01e6007c670807e81e7003407941738bde00bc172836d037e479444b40f380ba0e2404c8015120e29cc5d68b1b01e628045e380dd8b1e33242f7802f003a198438a8a03047e0e3c137817301b901fe0068b1a80bb07bc0fa8e8f00ba07d436f86090c7e01fc85c81230c4d01fe0fa805d0c121b7c31f8481001a01ac0fc923b00fd07e622c8481071200541d0807e83eb07bc00f825d0712003404c90ed000e2cf20f7c389013207bc00f825d001a43b45a641ef801a4a041c48099169a07bc00a87b506e6097417641ef8712026400a8afb1a66198463883350dc603943a788250a5e19cc3d280cf0986195c2ca84fe82eb329415d8ca280bb0e2404c801503de43b485c825d0246007c02e89870c4e0f84623405d87120054876825d003e42e409186e3104a1ed40fa864b0d0a1b5c330916d0bce0d1c1a282e50d9e20e42af86310cc2487c027907f02ea0ae415b82b500ba3e2c00941f587120054876825d003e19848b690b90246026431383e1189d07be1c486e3001a02645a68b470dae005419e87150c562ad473b806a83db085c20241db824607b20a8c0cb02a103de87680f72171074e3b6845f050209c45fc8d6481830a0406041c9a1da059a0e1d25f051506fe1b6932c81530b7433180a9061a41dc1a68279037e199404983fe837f0b7433180a9061a09e483b834d011e06fa054c08d014602a41ff81bf837e06ec28a41a58116001c371871524f639dc5db40a59afa100c00381a5014900660158019232e0a2a0d8c68f0e2a4aec3378403000e10d444880a7234e08a20d5cb1901c22aca0d4c815003d05fe3198c5e82fb038c626417385c22f2205dce6901760bac70d40018cd6177c15f828d0002117c151408b82e6022a0bbc65f0a71022e0be823d0e2e02240be83ed047a1f4c38b8b9b02ee16dc045417d800e05f4240800a82fb05fc0be801f05822c720becfcb02fe1a3c12181a90d1605f20d4c68f04b21b5c2a488910b7223aa0bfc6df0c7e05fc16081999a66007a0bfc6df04ea18fa061c357018505de4cb842682e705cc84341758dae06c20b9c66b0c0604b2074c7fb01d105c61dc851c82c7058c61c416f99c205a619182be82c7001c613416188ae167a060c0c10259055e5ad835f18dd053e0098dad0ed1053667082be827714b459040f189662b3a03ac1f50a1a03c41f287c500e904e63198c3520b21b8451f85831bce013a00bc01722a904ce00b8cfc8253005c8e64119802e4b5a083c0170e5103a600b875a80eb005c3ac40739dd606a403740718aa216442b4406d82a62cd2030c639004500a631a8a2c804701344cf8107004601b403082e9144201c400b800b009a16343ce82450052285c4ff844b0a6a18bc1dc8a2f13e611c495e901b1002202433a92a50f7e1ff43f1826502ae183c20e849880e30ba4005804d0b1a09140148a1713fe396495e406180da008c083804d01f2274c0308e7913fd01b6011804d001a267c0e740238046018608c804c8047)) (q (ReplayFast.packedGroup 6 0x27f45c6800a80ef01dc03f8bac80ef003458b807711fa05ba03fc6df07de2ebc5d9927b159e198c8a58bb480f72ed41688bae80ef01ec5388bad00ee01b4068407782d6013c006896900ed01ee538807b02d616042c480d3009e003408a407b801a01de7b18b1680db02f40054039a3fa002a00ec66319ea132c16e80eb109e149200dc01b058601da00dc07f00ee003401186df007201b42f0801b01160a0400e8e07214d00760118077011201b4006807f007202c432f82810bc2465c054401b8046003403f8039016201dc04a825d0dbe094c052801b08ca015c0b2856f00f6173c775801c8163485476840a5804601b432f85e1232e022403b80a5015318144b891fd049e0e02052c07f00ee00e4011800d00da465c1ad814b107218142b3807b0b8223dc005409580720034011804f0b1203dc0e74089807201fc03b800d004613b422f866b009e0b040e886291e6600c601880128073008c01c866b22ee143c01c807f0046163c41880b0807301dc0118605011201dc12e800d004603d42c781230ace484436485570c0602540658038812b465c1c0824f0a8501ee011801500ee013c03d82c10025022603b8281004501fe03b802300da465c03f813d1da235ec3ea407f804601b4215802300ee1814011806d00f61b7c129865f00ee013c161814e80f7050421b40778046107c036c0230077003407b81668047002c0118015007602640558061a4e610e42d581e71561009e2c787d5070a191c93386b1085e1b245ab80550cb20b94013403b8076010e003800a8077008c006804f171601745a6803b0b0630d201dd28d024615c40054023820a022c0118c4e805b41a411e802c805715540364023820a013c021875f0aaa0044015802300760184036c01f060a0ca2030d06924e6041404585710872048c3388ea3027100ee834855500763c3411e81c109e100ee04581050075010e021810501161ffc637405f929208542c781ac808700ac6758023009e06a42c18105011630d201dca9d1ec628fa015c08b020a00a645e8c6e80470044082808b16990076135806e8017002c030801c8017008c0058481003a013438886d10c6a0f2c3178c250b760eb46234023803a018401180f3005600a400e804d00c2002c6128585003a01843ce862f0bca311a014c01d00c200a2015c6350039008e0b8801d807601343198043003a2dec02f8c48803b008c01d804d02aa0034015801d15a249ec58c401d8016008c021801d00760134389800d0dc6209440192bd00da2cb458588c908061cec2f185b70cce029436c829480db002c01186e3104a200c95e882f0f9e010c01d804d02aa49ec4508ac315e22b846be86d901bd010e026803b004600ac1c481a7002900ee011801d00da050c03b802b00762eec011800b003a01b401d86e3105e1f3c41287b5189243b412e80431d7e3032038c6b1024d01b601d807719ce01c401d806d004600ac00a86e3105e1f3c41287a517762bc46e3904f06ce48aa036c02300da007203bc03b0a7501c662c803b8046003401d807101fa198c0fc407180e2008c006802b009a002c03b8b1900f62acc19a871501ca1b8c29a8e77165a1b64055407b8152007203bc02300e249ec00e804d0152002c011804d093a1b8c1e78ae080e300ec026800d167a00ac5db8023003a02a4576809516f61b640d2403b801a00ac011803b163233840118121003901b612e81208077008c00e8143001a048412e803b01c243b4559403b803a008c090825d01d900ae0fa80238046007462d80a918c5008e0068b43004605f2004c723047a3dd400480892231008e62d87b10099007601d801d0046163c0158c4d0f3e01b401d801d005631344be8023009a01c42bd80770a86119409f828100f501de01982e51b1501c62c78070805701b4015801d0076317c4be802318c6002c38a80dd00ee232c57a406d8076007462d403b81f2008a015c01d001a18e45a1804d0c660074011899f189a26ac57a8c5b0cd219f4407803a8047008c00e806f0052008c00e806100dd007603f80d1004601fc05b86e3104a02fc953806d13a627fc00e90ed04ba00ac41787cf0f6a0d1c0a48a3080db01fc04c86e3104a02fc953801d21da0974015858f199201b41048af080db163c03f80990dc6209405f92a7003a43b412e806d0057228419d866f06620e341e2401d803a00ac2c78cc924f225d2015c07f0dc6209405f92a7004600aa00ec07f0dc6209405f92a700460074015ca33013a274a00ec07f01320da401585f3001a163c699801d01f902fe0068023039e232406780dd02cd01fe00680b7004601fc58c8b3d039e18cc2c7851716820974371882510561e9439b80bf064220c406a8ab2817f003405b807f167a18cc5a08023039e145c12e858f1192059c0d58071878601c203fc02300fe270c54685170c66097454986e3104a20ac3da87e106f2048c8b780f5150a18a4027844708be160c5478c8114f901fe07b80b7004601740748bb712ce258451686e30b1e20ac41787370f9e089c664824700fe2bb46998c4b0f42414c69f8dc7076e0a74112821d02520c741d38ccc80ff03a40118a2d12ce163c113806d99920da400eccc9005e0074012839105b20f048dc81e08047002c05b802301c601fc5df8223021a01b405f8c0f013a02dc5df8c5f248e) (q (ReplayFast.packedGroup 6 0x35cc001846108a621fc00480bd001e01b40408195076e332402d8cb7082a327466684b1086220748c4819101960b1c78b85051e963ddc03f8fcc8007000c689800f004a01b466040258132000c2588d730cde0a942f38037004a159c66483a9042602b43ec40378cde0264004800d1b5a163c28184ed0185000e004806d001a000c83f875122b223fc01b8024800701346b9866f0006159c908856f1cfe26ca001c099009a0a943048009017a19bc030807d0ada01b40278009001a36b42e185d1006e029427d82cd073a0194001803d09a609fc0fb8505026501f604c82a50db61b2436686231b5a1372030c09900da068447f91fd0ada22142b5819720b90136007806d00671b7c04e863e801f02641c4800900da013c337800d028a18a498c845f03a207ec0b0847b1996158405e8dad0b86174400792b1212e00f400982cd073a09fc03280510b5e03bc15b818d0c42000c5738505062619ec8618118805f1b645a640278992002a004c0270012006c645800a804f009c0028021009a002400d83670aaa4bc473281c1037a15c417983f710d241fc0df8137100a0b9a013c00b0012006c64580270057008c6374027812a0066006825d039100561b386ce80130014004807d0b16006400a8cf5053e00bc019826d05b20a1c1e08899023a21140e08d5303c635e418640198b16002431d807d00da198c1f9914b250e39c40668451026e0a7c4a8802680130794004863724a60184002800d00461b7c048808d1d8a37bc453801912ae0e5405d4009800a01b400a8367127a002a002c009000a3cc4014c63700350016004800d0052006c67a83b1013600141f39225128607f40858517073e09c417c815f103a23a40c491fc805318dc004c00919f602ba004c0090116008c014400981160034004800502ad002601180090116313c04c801f001a022c00d8bff0dbe3e9a004c08b1e62006c04c90690fa6162c338802b001102be31d801a80eb0e24371882b105e1cdc3e78d3f20a61e846e3831d00e902ae1728f0e814f1b3c67286f708821bdc16e840e814343b45ad409980da006a04ac12124e605a2047c4b30035008e01180858aaa002a013c3c305b60bcc0de8ab70611008e7928023250e013a011c6e3104a200c95e802700460414042834b084501c691a83f08047023c0138023002a01c434f8c1d024e1e140594085811e0342011c071004e198c34f808f0be6452c37980cd010a008c04c82830b1602541f985690ace32541e181371175021634f80270cc6452c06682dd06ce22644d48159011e007c993825d19ee418422385670ada00344264071811e01c40428ba9004e023c0388efd174a185460d408580e2023c04580a7174901c604780270be6101c05080070e2a029c465894b010a00540598127196601c2053c155004d02860478027013a3082047cf25004e023c33780ab0142039405780d2814302843718825004e029c42b92ad04ba0b540ed92a2814f009c0558cf5011e028437188250cde029c12e92a3024623fc8fe856d110a15640568250814f009c33786f301560d9c67a806d01420dc42f986df061e1d3405680a705b220e406f85670342038c39e8d33024e029402640e3809e485491a81a301c314c4071801281a719bc1b38cf501ca02b405382fb07b646e4070932709f615b406986fc81cb14042818dad1115038e8a9863e81c30d9c68191b91121037e79a897081bb00d42668839141e104206ac4c30015034e3378e85024a12ec2fd40a1801a059c047c0a1011e0244950800a8143009c050800a819f16840054027819e009c2f9800d0116055a067c615004d02fe125800a804f009c0a885f300860084030c00b005707040308777038a06fc2c588a2804f010c2f98027001649cc015800d00d2055a015c5550be6007c67c800d00560c5c738406989da01b42aa806907410226223844b009e11e40054027804e026404490ff003e198405f83dd24f2033205fc58f04123322044c00d004e1b8c41287b50112007c12e87408113002c0368027013217cc36f927310fa34cc0444027827a17cc11b8ee70b1e191c0f28aa7070a009c0e5819e80c3294c03040bd8f06007a05bc09900ba2d92051c0a301b6032419b800a814735c411e834b173602f405180b6817b0d2c5cd87d3115d02de16082308153010c63940a58aaa163c2b2803e812b070416e837707b208e430b88ae811310c431f407f83e204ca03dc1f303e2347203bc2f1022622442ee404980ee2ec431c804880ef003458b8077175a01ec56792a7102e098c03f8ba3131a2ebc2238bb504fa002a03dc07b009101fe03b8bad0092003458b807f009e0a8403d8ace80ff18f402440778c6a01265d9800d162e022437188250f6a0bdc5d9807f00361b8c412800d162e01245d692a701522ed2024cbb300fe1b8c41287b5001a2c5c044807713fa23f4335851704ba0de4091850f009102265da80950112209403f800d162e2ecc03b89fd11fa006c0528bad254e02a60788bae814b04f447f85170a9e074a04ac089104a01fc5d9807713fa23f45d1813d00362ed404a8bad025a3b441fd8baf05020cfa04ac80300fe15f2044c6e3176501fe5d99281176601dc4fe808900da01fc5d6800d162e4a9c5678419175d02260368bb30dc620943da800d05ee2c5a03fcbb300ee) (ReplayFast.packedGroup 6 0x2e01b81bf0066007c929805f0d9a0d841b7800b00ba070c01f80930c9200d41ec92610e6208f411b885d121a0182018c03f0ba900b604280bf00ba159c01f8da880131bc402f86610011008601b808509b200dc01981bf191238ea00fc0372296007c8348020803f1bcc8a59069005a001c0df8033003e1b3401883d707b600d41938a1a803f01ac01981bf00be002c02e85c30b9603540f581e924c2012c05a88d9006a1cac0878131128e390c00f406b8d921b2c0c3805c809b075484d804d10d621d2016c03f005a00bc00340338066009c02e405f806e017a030c3950e31017e05f80a32656001a02ac3db07b2085c914402d806e0182008c3f500aa0fd4008804300590046021800d07ea000c02f83f50002004400d801304c64a4c3de80890bf1017e1fa872321be001a02ac7231196001a01ccd271dba0f4c76c402d88560012008c1230e460fd401680430c66000401c801f002208f403a8581102100e602a89488023048c03783f5003e0044036402d808600e44a4807307ea007c091802c8073048c039804300aa0fd400f802d805a00e4006806a80ab0e947bc805f06b900e61fa8f09047a2cc42b581e9041a008a016c043005a0fd4120800d047a01ac00f402d824600e401683c700860fd4003872302460fd400f85db001a232c7028f0900d500b61e3802d076241e2016c72302460f1c1fa801f00ea1704039802d0ada1b143668529059202e402a828f06fe01946a4405582f205b469480651a5500b609180730e460f1c1fa801f00ea01e478481e900aa028c8af83f50e461bcc0168601060602d431f82b70ce22e6c064882104e501e61fa83c7003e003403640758ade17742ec84a91d5a05ea039c12300df0214738406d808601ae001812b001d01a60428568809f11ac02740658906013a031c48b009d002e2d1800a80c31694005405d8b4e002a026c4bf001500fe2d8800a807b16d4005403b838e002a01bc1c1001500ce2ad800a80631574005401780c6005a017c4c7001500ae49684ac805305cc04980ad09de00d406f8111099d00962d5800a800300040544023800201ca00fc00100dd006e0008b08803300045ea40158002321a009c0011845003e0008aae801300040db91490151001e0008043190900160008c8480072d7c000c0090006007c699800080070004057801b0c660006004800d0032001422f80070002097400582fd01410006002801903a2117c0018009001a145c8e78001001e4522003c019000a117c0018009001a004c8e780070001004e00c80290db20fec002866b08be38640e8917706ce000c004800d05020aac06f91d31072043c0c78748800b006401483670012007c1388281000a0f741fd86d910721b3c47a86190a9d001600980190c6e0012009c009044d001600280130dc620ac39b800d027601aa009c0190052000c004800d0c6e013c01291970bc2197c05582bf018218a441c8437002a008c4a7854301623594015802f001623dc2e285c1006215941608177002500c60e38ad507360732017c0190006009401485e10156465c32f80c11072005436c800914bd00ae30285668047197c011804e804b00ec00c402388be1204314853103a217848e78177058200c200cc02500320014011800b005e00cc5e18019004a00bc011802b18d500ce00c80250046002c017800315f100be939809906ce01b4004800d07c201a41048135027e0372015c0190132008c03a80071329009600c801b01310066004801f0032006e37188250f6a0974001800d0046002c1b9802f17fd0066004801f0006253c002802300ba02dc5358b89158a2dcc19a809702e9003e8fe8555001a00fa001c0190cc6003c0048003003e09e4136800d0c76162c8a580cd0512233c56c8695022226a200cc0090006006400f400f8006002400f825d001a003c04781c8801f0024001801f04f209b400d8cf510720d9c13d800f246a119c01c80030012007c13c826d19ea20e41b39235054a1cf416084a4801f006c67a83670012000c00f827904da09ec00280250106021c00740258012000c00f827b1981003e0048003003e09ec015400380060b04007806d000609ec019400f8132000c13c800d00120094276866f009a0f14036827b04da00dc01e80df07d20abc109804f00461d7c36d83f1180206c4007404d806e173482f403d855e0b0c0368099009e002436f908d0aca1294070403780da002404c800304f60094027866f0dbe00dc16182af042615a484684a50a6218fc2a38512806f0b0400140258b1e0264001826d19ea3322001c00320bd003e1ef8009000a008c1a44003813235cc001846108a621fc02686db054a003c2af822b004a0edc1b54025801e170c012820d017d009604c8d7300061184229887f001e1594026855f0cde23ec15284ab028e3d841e882c50611003e04c804d054a35cc001846108a621fc00480bd001e01b4027866f000a00340118025006e1d7c01e80610ac6052c0c681111ec210fc162830f09ea0a947b086090c260fe4346823507560d54282807b0265018604c8d730006118402682a500f215a201ec213094a15a201bc025013201341528d7300061184229887f001e002403682e902d60edc664805b196e327416584b1197210c440e83010196158c07340258132013415286db0c12)))) (q (q (ReplayFast.packedGroup 5 0x10676e816b035e3a4416182b90212056c7bb8ccd0eca092402281068037001c00c8cd9003600440cd80610d8a014200dc01b1b2e0dfc0318ff92212400200dc455091e10946c791091b2100460208011009200d402f801b04161b1c01b804280230104024800d0096015402f801b06c6004436383d6808300640029135006a00ac362856709e60102018c035006101ae0118310802300440f6400188420002030c6990001017e2e3800080af00443214055969e0002029c11b000101464cd8000809b19dc000404b8022324a024c8370001011e008872a808700447244041907a000201fc01120f500ee3758000806b1c6c00040338dd20002017c011009100b60088a0680571bbc000402980222f42013c011179900962c6800080470f2c000401f8cc200a200ec1df00b9004e06c80c901b6147c009401b88e6000200cc63d0001005631a80008027247c010400f999a217c8088573219d002e6c68ff107a612247f68f391fd500261be83831885001e3178000800b18e40004003810a159a000c001000a035c00180058032001c0008633010a14fc00483250086004c00d800f002a025c1df83350086000400880051956009c32f85e1063d00260038043010a00440048025006e002c26c802d007e171402e92b703d601340638054800f0004335845f003e001a000c00d0001006602180110031000e008801c8003010c0158003000213f4011402b8086000c00089ab0035008604280ce803f03542f086070042140400f80528053035475c4027994615ec0034023803a404c003401d813a017c002802706ce26a400e92410046044402b80328047001400e907724820aec002801d20ee0b740138d0324820af41b38663019a00a4011810108760aa47c74029800a0074920802706ce26a402f811704f200ca00ec005004e0d9c16e8d030996198c0668029013e0fe400e843b005e1b24067402980be0014013802b00520d9c4d482dd1a06198c0668033023e045c03887911f1e00d40118f79025d00d615982ad008d00ce1b389a905ba340c44c8663019a13340818791036601c2015c36713520b746818663019a04440c28051006a13340b987910db6029a014c005004e0d9c4d48663019a00ec16e805f005205cc32780408053017c1b382dd09960e6433180a7099a027c162830a804f017c00282dd0cc6033401986cb0cb2102c014809f004e21e2014c663005200aa019c2dd0cc6081c8e091b9018e36e4197830b20ee195c014c4c10051008606a84fa8013002432f801e8017031411681bb256d00260218009002a494c0024009803e002402f869f0ce2017c0058ec50041) (ReplayFast.packedGroup 4 0x400880490622390c0164001800a012400080470026336402b803500561b142a9935b0acd00060098cd90022001c866800b0012005c00084a9006100060098cd9002e03fc00390cd0022002c1be8c43002a001402480210a3e01842a986c50d86159c2b4818b1d9a15d400040319fd63f142048f428043004400d40178022005c43b806b006a46da00bc00b1c52005a00dc0350bb1005e008801319b2001c866837d0092390c2df400b858e0ad40098cd9000e43340088049006a176443b83591c86002c01c8ccd071627e2009c019000e004c2978011000e006c7fc8065002e400200dc52f0022001c22a84251fe6005e8b285d68027128466b842519b5004600880130061000627980011d7230fa008c0110032005400380050036172423e80410096005c0108042802f012c00a8019008200fc03086c5000a17240b580070586066c15c8ccd002e0004067401787063a2c7b98ed71ff6042412480450ae6080400b804f02c5012e00c804100c21b142e4804b03360142025c015000a364424480211fe500fe1178237007e013402d80431b2212247f9404387060f4c6c74041845e08dc00c85c9002a40348008043008200fc026805b17b901060338019000e3b74100857702c6013c0204043803200142e48015210a2f74010c0010041)) (q (ReplayFast.packedGroup 2 0x401d933c801700040ce81df10950026000803b0012158c92a805c801300040068563033a346400e86a0800f008c000c0250032017c0088001007a006a000c053001200040038049004d002600482b90026336407f803500561b0c000802f000e433400280490052002c290851f001d002e00f85528013) (q (ReplayFast.packedGroup 1 0x338a000c00d000e00940008035018e031404285670012003c03b80fb006e07aa007c035004a1772005c02500d10006019800080130164006800b0012) (ReplayFast.packedGroup 0 0xc8025000600940058001000a00d4004800f02ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34041 : (runProg 6 (evenMask 217) (s34041,get4 s34041 0) p34041).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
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
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [60] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 33] [60] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 10] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 46] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6203 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6619 := (m.poolC false [33, 46] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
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
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h64 h84 h93 h94 h106 h107 h110 h112 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have good : Claims4 f s34041 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3775,(R Z7750 u28 28),(R u1 Z4 1)⟩,⟨(R u7 Z723 7),Z4832,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1597,(R Z5706 u63 63),Z1597,Z1597⟩,⟨(R u116 Z2598 116),Z6952,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨Z189,Z4099,Z189,Z189⟩,⟨(R u84 Z906 84),(R Z5008 u53 53),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1818,(R Z5869 u53 53),Z1818,Z1818⟩,⟨Z2859,Z7107,Z2859,Z2859⟩⟩,⟨⟨(R u71 Z368 71),(R Z4439 u45 45),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1114,(R Z5306 u63 63),Z1114,Z1114⟩,⟨(R Z1975 u110 110),Z6727,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3255,(R Z7297 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4647 u45 45) u63 63),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z5485 u45 45),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2242,Z6831,Z2242,Z2242⟩,⟨Z3456,Z7547,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3854,Z7798,(R u65 Z24 65)⟩,⟨Z769,(R (R Z4868 u45 45) u107 107),Z769,Z769⟩,⟨(R Z1653 u94 94),(R Z5751 u63 63),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2657,Z6988,Z2657,Z2657⟩⟩,⟨⟨Z286,(R Z4224 u45 45),Z286,Z286⟩,⟨(R u84 Z948 84),Z5049,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u116 Z1847 116),(R u61 Z6055 61),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2888,Z7154,Z2888,Z2888⟩⟩,⟨⟨Z436,(R Z4483 u45 45),Z436,Z436⟩,⟨(R u71 Z1163 71),(R Z5351 u63 63),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2013 71),Z6750,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3305 126),Z7383,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z587,Z4702,Z587,Z587⟩,⟨Z1389,(R Z5597 u63 63),Z1389,Z1389⟩,⟨(R (R Z2342 u110 110) u125 125),Z6852,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3521,Z7612,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3931,Z7829,(R u1 Z41 1)⟩,⟨(R u112 Z803 112),(R Z4894 u53 53),(R u112 Z803 112),(R u112 Z803 112)⟩,⟨(R u65 Z1703 65),(R Z5814 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2746,Z7033,Z2746,Z2746⟩⟩,⟨⟨(R u71 Z318 71),(R Z4278 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5211,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1903,(R u61 Z6319 61),Z1903,Z1903⟩,⟨Z2928,Z7211,Z2928,Z2928⟩⟩,⟨⟨(R u106 Z482 106),Z4531,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u84 Z1209 84),(R Z5394 u45 45),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u112 Z2061 112),Z6780,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3353,Z7441,Z3353,Z3353⟩⟩,⟨⟨(R u93 Z635 93),(R Z4742 u107 107),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1433,(R (R Z5631 u45 45) u63 63),Z1433,Z1433⟩,⟨(R u112 Z2485 112),Z6877,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3575,Z7669,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4019 u45 45),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z873,Z4941,Z873,Z873⟩,⟨(R u106 Z1756 106),(R (R Z5836 u45 45) u63 63),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u126 Z2806 126),(R Z7072 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4312 u63 63),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1062,(R Z5260 u45 45),Z1062,Z1062⟩,⟨(R (R Z1948 u46 46) u54 54),(R u61 Z6611 61),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64),(R Z7256 u28 28),(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64),(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z540,(R Z4625 u45 45),Z540,Z540⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5431,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u106 Z2166 106),Z6802,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3418,Z7483,Z3418,Z3418⟩⟩,⟨⟨Z680,Z4787,Z680,Z680⟩,⟨Z1558,(R Z5678 u107 107),Z1558,Z1558⟩,⟨(R u121 Z2538 121),Z6909,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3656,Z7715,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3782,(R Z7759 u28 28),(R u1 Z12 1)⟩,⟨(R u71 Z739 71),Z4838,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1614,(R (R Z5724 u63 63) u107 107),Z1614,Z1614⟩,⟨Z2613,Z6967,Z2613,Z2613⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4118 u63 63),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z910,(R Z5027 u107 107),Z910,Z910⟩,⟨Z1823,(R u61 Z5959 61),Z1823,Z1823⟩,⟨Z2864,Z7123,Z2864,Z2864⟩⟩,⟨⟨(R u1 Z389 1),Z4450,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1124 u94 94),(R Z5312 u63 63),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1984 7),Z6734,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z3259 u125 125),Z7325,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z573,(R Z4678 u53 53),Z573,Z573⟩,⟨Z1341,Z5496,Z1341,Z1341⟩,⟨Z2262,Z6835,Z2262,Z2262⟩,⟨Z3471,Z7561,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3861,Z7804,(R u65 Z28 65)⟩,⟨(R Z780 u48 48),(R Z4874 u107 107),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R Z1658 u94 94),(R (R (R Z5792 u45 45) u53 53) u107 107),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z6996 u28 28),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨Z290,(R Z4239 u53 53),Z290,Z290⟩,⟨(R u84 Z997 84),(R (R Z5053 u53 53) u63 63),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1857,(R u61 Z6079 61),Z1857,Z1857⟩,⟨(R u116 Z2905 116),Z7167,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z451,Z4494,Z451,Z451⟩,⟨(R u71 Z1171 71),Z5360,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2021 71),Z6756,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3319,Z7406,Z3319,Z3319⟩⟩,⟨⟨Z593,(R Z4707 u63 63),Z593,Z593⟩,⟨Z1393,(R Z5607 u63 63),Z1393,Z1393⟩,⟨Z2401,Z6859,Z2401,Z2401⟩,⟨Z3531,Z7623,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3959 u53 53),Z7843,(R u1 Z45 1)⟩,⟨(R u1 Z814 1),(R Z4899 u53 53),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1715,(R (R Z5824 u45 45) u53 53),Z1715,Z1715⟩,⟨Z2755,Z7042,Z2755,Z2755⟩⟩,⟨⟨(R u71 Z322 71),(R Z4284 u45 45),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5220,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1914,(R u61 Z6379 61),Z1914,Z1914⟩,⟨(R u121 Z2961 121),Z7223,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u106 Z486 106),Z4542,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨Z1217,(R Z5404 u53 53),Z1217,Z1217⟩,⟨(R u112 Z2071 112),Z6786,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3373,(R Z7448 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z647,Z4749,Z647,Z647⟩,⟨(R u84 Z1438 84),(R Z5643 u53 53),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u112 Z2489 112),Z6886,(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3615,(R Z7691 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4034 u53 53),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z887 u20 20),(R Z4958 u45 45),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1767,(R Z5856 u63 63),Z1767,Z1767⟩,⟨(R u126 Z2813 126),Z7078,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4334 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1076,(R Z5283 u107 107),Z1076,Z1076⟩,⟨Z1953,Z6714,Z1953,Z1953⟩,⟨(R u116 Z3106 116),Z7266,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4630 u45 45),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u121 Z1276 121),Z5441,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z6810,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3427,Z7506,Z3427,Z3427⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4793,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u93 Z1581 93),(R (R Z5683 u45 45) u53 53),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u121 Z2547 121),Z6913,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3674,Z7729,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3823,(R Z7767 u28 28),(R u1 Z16 1)⟩,⟨(R u71 Z746 71),Z4847,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5731 u45 45) u63 63),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2640 116),Z6975,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4194,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z935,(R (R Z5032 u45 45) u53 53),Z935,Z935⟩,⟨Z1831,(R u61 Z6003 61),Z1831,Z1831⟩,⟨Z2869,(R Z7133 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R u65 Z418 65),Z4458,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1132 7),Z5324,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1992 7),Z6740,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3291 126),Z7347,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z577,Z4686,Z577,Z577⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R Z5504 u53 53),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨(R u106 Z2283 106),(R Z6841 u28 28),(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨Z3495,(R Z7590 u28 28),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,Z7818,(R u65 Z32 65)⟩,⟨(R u112 Z794 112),(R (R Z4879 u45 45) u53 53),(R u112 Z794 112),(R u112 Z794 112)⟩,⟨(R u1 Z1672 1),(R (R Z5803 u53 53) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 (R u84 Z2702 84) 116),Z7011,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨Z294,Z4247,Z294,Z294⟩,⟨(R u84 Z1001 84),Z5196,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u116 Z1863 116),(R u61 (R Z6131 u28 28) 61),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 Z2911 116),Z7194,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z467,Z4502,Z467,Z467⟩,⟨Z1182,(R Z5369 u53 53),Z1182,Z1182⟩,⟨Z2031,Z6760,Z2031,Z2031⟩,⟨Z3326,Z7416,Z3326,Z3326⟩⟩,⟨⟨Z597,(R Z4715 u53 53),Z597,Z597⟩,⟨(R u84 Z1425 84),(R Z5622 u107 107),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u112 Z2429 112),Z6864,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3550,Z7636,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3986,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z845 65),(R Z4903 u63 63),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u106 Z1740 106),(R (R Z5828 u45 45) u53 53),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2764,Z7048,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z327 71),(R Z4299 u53 53),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1046 u53 53),(R Z5239 u45 45),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1922,(R u61 Z6471 61),Z1922,Z1922⟩,⟨(R u121 Z3045 121),Z7241,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z500,(R Z4598 u107 107),Z500,Z500⟩,⟨Z1222,Z5409,Z1222,Z1222⟩,⟨(R u112 Z2076 112),Z6790,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3382,Z7464,Z3382,Z3382⟩⟩,⟨⟨Z657,(R Z4775 u107 107),Z657,Z657⟩,⟨(R u93 Z1487 93),(R (R Z5649 u53 53) u63 63),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u112 Z2499 112),Z6893,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3620,Z7701,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z141,(R Z4046 u63 63),Z141,Z141⟩,⟨(R u84 Z894 84),(R Z4982 u107 107),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1773,(R Z5861 u63 63),Z1773,Z1773⟩,⟨Z2821,Z7084,Z2821,Z2821⟩⟩,⟨⟨(R u7 Z343 7),(R Z4356 u53 53),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1088,(R (R Z5288 u45 45) u53 53),Z1088,Z1088⟩,⟨Z1960,Z6718,Z1960,Z1960⟩,⟨(R u126 Z3201 126),Z7272,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z550,(R Z4638 u45 45),Z550,Z550⟩,⟨Z1288,(R Z5453 u63 63),Z1288,Z1288⟩,⟨Z2194,Z6815,Z2194,Z2194⟩,⟨Z3437,Z7518,Z3437,Z3437⟩⟩,⟨⟨(R u7 Z707 7),(R Z4798 u63 63),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1586,(R Z5694 u53 53),Z1586,Z1586⟩,⟨Z2556,Z6926,Z2556,Z2556⟩,⟨Z3689,(R Z7737 u28 28),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3828,Z7778,(R u65 Z20 65)⟩,⟨Z758,Z4853,Z758,Z758⟩,⟨Z1641,(R Z5746 u63 63),Z1641,Z1641⟩,⟨(R u116 Z2647 116),Z6981,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨Z268,Z4210,Z268,Z268⟩,⟨(R Z942 u20 20),(R Z5043 u53 53),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1841 u52 52),(R u61 Z6031 61),(R Z1841 u52 52),(R Z1841 u52 52)⟩,⟨Z2875,Z7147,Z2875,Z2875⟩⟩,⟨⟨(R u65 Z427 65),Z4470,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1146 7),(R Z5344 u45 45),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1997 7),Z6745,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3301 126),Z7370,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z582,(R Z4691 u63 63),Z582,Z582⟩,⟨Z1374,(R Z5589 u107 107),Z1374,Z1374⟩,⟨(R u112 Z2287 112),(R Z6845 u28 28),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3505,Z7605,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3895,Z7823,(R u1 Z37 1)⟩,⟨Z798,Z4889,Z798,Z798⟩,⟨(R u65 Z1695 65),(R (R Z5810 u63 63) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 (R u84 Z2710 84) 116),Z7018,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨Z298,Z4263,Z298,Z298⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5205,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1898,(R u61 Z6215 61),Z1898,Z1898⟩,⟨Z2920,Z7203,Z2920,Z2920⟩⟩,⟨⟨(R u106 Z476 106),(R Z4510 u63 63),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1202,(R Z5387 u107 107),Z1202,Z1202⟩,⟨(R Z2052 u48 48),(R Z6769 u28 28),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3337,Z7436,Z3337,Z3337⟩⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R Z4726 u63 63),(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨(R u84 Z1429 84),(R Z5627 u45 45),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u112 Z2437 112),Z6870,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3568,Z7662,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4002,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z856 65),(R Z4933 u53 53),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u106 Z1749 106),(R (R Z5832 u45 45) u53 53),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R Z2770 u125 125),Z7061,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z331 71),Z4306,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u93 Z1054 93),(R Z5254 u53 53),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1928,(R u61 (R Z6551 u28 28) 61),Z1928,Z1928⟩,⟨(R u121 Z3057 121),(R Z7250 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z514,(R Z4610 u107 107),Z514,Z514⟩,⟨(R u84 Z1227 84),(R Z5413 u53 53),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6796 u28 28),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3388,Z7470,Z3388,Z3388⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4781,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5662 u63 63),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u112 (R Z2503 u110 110) 112),Z6903,(R u112 (R Z2503 u110 110) 112),(R u112 (R Z2503 u110 110) 112)⟩,⟨Z3645,Z7709,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4062,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z902 84),Z5000,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1814,(R (R Z5865 u53 53) u63 63),Z1814,Z1814⟩,⟨(R Z2850 u63 63),Z7099,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z363 71),Z4426,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1103,(R Z5299 u53 53),Z1103,Z1103⟩,⟨Z1969,Z6723,Z1969,Z1969⟩,⟨Z3245,Z7278,Z3245,Z3245⟩⟩,⟨⟨Z557,(R Z4642 u45 45),Z557,Z557⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5477 u53 53) u107 107),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2210 u41 41) u59 59),Z6822,(R (R Z2210 u41 41) u59 59),(R (R Z2210 u41 41) u59 59)⟩,⟨Z3447,Z7532,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z716 7),(R Z4812 u63 63),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u93 Z1591 93),(R Z5702 u53 53),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R (R Z2585 u49 49) u54 54) u58 58),Z6941,(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R (R Z2585 u49 49) u54 54) u58 58)⟩,⟨Z3750,(R Z7744 u28 28),Z3750,Z3750⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3776,(R Z7751 u28 28),(R u1 Z5 1)⟩,⟨(R u7 Z725 7),(R Z4834 u53 53),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1598,(R Z5707 u63 63),Z1598,Z1598⟩,⟨(R u116 Z2599 116),Z6955,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨Z194,(R Z4106 u53 53),Z194,Z194⟩,⟨Z907,(R Z5011 u63 63),Z907,Z907⟩,⟨Z1819,(R (R Z5870 u53 53) u63 63),Z1819,Z1819⟩,⟨Z2860,Z7120,Z2860,Z2860⟩⟩,⟨⟨(R u71 Z369 71),Z4446,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1118,(R Z5308 u53 53),Z1118,Z1118⟩,⟨(R Z1976 u110 110),Z6728,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3256,Z7300,Z3256,Z3256⟩⟩,⟨⟨(R Z570 u28 28),(R (R Z4648 u45 45) u63 63),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5486 u45 45),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2250,Z6832,Z2250,Z2250⟩,⟨Z3458,Z7548,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3858,Z7799,(R u65 Z25 65)⟩,⟨Z770,(R Z4870 u107 107),Z770,Z770⟩,⟨(R Z1654 u94 94),(R Z5752 u63 63),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2665,(R Z6993 u28 28),Z2665,Z2665⟩⟩,⟨⟨Z287,Z4230,Z287,Z287⟩,⟨(R u84 Z950 84),(R Z5050 u63 63),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1849,(R u61 Z6059 61),Z1849,Z1849⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7155,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z440,(R Z4484 u45 45),Z440,Z440⟩,⟨(R u71 Z1165 71),(R Z5354 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2016 71),Z6751,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u112 Z3306 112) 126),Z7387,(R u126 (R u112 Z3306 112) 126),(R u126 (R u112 Z3306 112) 126)⟩⟩,⟨⟨Z588,Z4703,Z588,Z588⟩,⟨Z1390,(R Z5599 u107 107),Z1390,Z1390⟩,⟨(R (R Z2344 u110 110) u125 125),Z6856,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3524,Z7613,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3939 u107 107),Z7833,(R u1 Z42 1)⟩,⟨(R u112 Z804 112),Z4896,(R u112 Z804 112),(R u112 Z804 112)⟩,⟨(R u65 Z1704 65),(R (R Z5815 u63 63) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2748,Z7038,Z2748,Z2748⟩⟩,⟨⟨(R u71 Z319 71),(R Z4281 u45 45),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5214 u45 45),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1905,(R u61 Z6323 61),Z1905,Z1905⟩,⟨(R u121 Z2955 121),(R Z7217 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z483,Z4534,Z483,Z483⟩,⟨Z1210,(R Z5395 u45 45),Z1210,Z1210⟩,⟨(R u112 Z2064 112),Z6782,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3355,(R Z7445 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u93 Z637 93),(R Z4743 u45 45),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u84 Z1434 84),(R Z5639 u53 53),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u112 Z2486 112),Z6878,(R u112 Z2486 112),(R u112 Z2486 112)⟩,⟨Z3579,Z7673,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4026,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z882,(R Z4944 u45 45),Z882,Z882⟩,⟨Z1757,(R (R Z5837 u45 45) u63 63),Z1757,Z1757⟩,⟨(R u126 Z2807 126),Z7074,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4318,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u93 Z1064 93),(R Z5267 u63 63),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R (R Z1949 u46 46) u54 54),(R u61 Z6619 61),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),Z7258,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨(R Z541 u107 107),(R Z4626 u45 45),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u121 Z1270 121),(R Z5435 u45 45),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2171 106),Z6806,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3422,Z7494,Z3422,Z3422⟩⟩,⟨⟨Z683,Z4788,Z683,Z683⟩,⟨Z1559,(R (R Z5679 u63 63) u107 107),Z1559,Z1559⟩,⟨(R u121 Z2541 121),Z6910,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3658,Z7723,Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3783,(R Z7760 u28 28),(R u1 Z13 1)⟩,⟨(R u71 Z740 71),(R Z4841 u45 45),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5726 u45 45),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2632,Z6971,Z2632,Z2632⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4119 u63 63),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z915,(R (R Z5028 u63 63) u107 107),Z915,Z915⟩,⟨Z1825,(R u61 Z5975 61),Z1825,Z1825⟩,⟨Z2865,(R Z7129 u28 28),Z2865,Z2865⟩⟩,⟨⟨(R u1 Z392 1),(R Z4453 u53 53),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1126 u94 94),(R Z5319 u45 45),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1986 7),Z6735,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z3260 u125 125),Z7326,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z574,(R Z4679 u53 53),Z574,Z574⟩,⟨Z1358,(R Z5498 u63 63),Z1358,Z1358⟩,⟨(R u112 (R u106 Z2279 106) 112),Z6836,(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨Z3472,Z7581,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3862,Z7808,(R u65 Z29 65)⟩,⟨(R Z783 u48 48),(R (R Z4875 u63 63) u107 107),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1659,(R (R Z5793 u45 45) u107 107),Z1659,Z1659⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z6997 u28 28),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨Z291,Z4243,Z291,Z291⟩,⟨(R u84 Z998 84),Z5054,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u116 Z1858 116),(R u61 Z6083 61),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2907,Z7181,Z2907,Z2907⟩⟩,⟨⟨Z452,Z4495,Z452,Z452⟩,⟨(R u71 Z1172 71),(R Z5362 u63 63),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2022 71),Z6757,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3321,Z7407,Z3321,Z3321⟩⟩,⟨⟨Z594,(R Z4711 u53 53),Z594,Z594⟩,⟨Z1421,(R (R Z5617 u45 45) u107 107),Z1421,Z1421⟩,⟨(R (R Z2423 u45 45) u48 48),Z6860,(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,⟨Z3533,Z7624,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3971 u63 63),Z7845,(R u65 Z62 65)⟩,⟨(R u1 Z823 1),(R (R Z4900 u53 53) u63 63),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1724,(R Z5825 u45 45),Z1724,Z1724⟩,⟨Z2757,(R Z7043 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z324 71),Z4290,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1017 84),(R Z5221 u63 63),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1919,(R u61 Z6387 61),Z1919,Z1919⟩,⟨(R u121 Z2962 121),Z7227,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z487,Z4544,Z487,Z487⟩,⟨(R u84 Z1219 84),Z5405,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2072,Z6787,Z2072,Z2072⟩,⟨Z3375,(R Z7449 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z652,Z4768,Z652,Z652⟩,⟨(R u84 Z1440 84),Z5645,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u112 Z2490 112),Z6888,(R u112 Z2490 112),(R u112 Z2490 112)⟩,⟨Z3616,(R Z7692 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4038,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z888 u20 20),Z4960,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1768,(R Z5857 u53 53),Z1768,Z1768⟩,⟨(R u126 Z2815 126),Z7079,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4338 u45 45),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1077,(R (R Z5284 u63 63) u107 107),Z1077,Z1077⟩,⟨Z1954,Z6715,Z1954,Z1954⟩,⟨(R u116 Z3115 116),Z7267,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z546,(R Z4631 u45 45),Z546,Z546⟩,⟨(R u121 Z1277 121),(R Z5446 u45 45),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R u106 Z2186 106) u122 122),Z6811,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3428,Z7508,Z3428,Z3428⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z4795 u53 53),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u93 Z1582 93),(R Z5684 u45 45),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u121 Z2548 121),Z6920,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3675,(R Z7733 u28 28),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3824,Z7769,(R u1 Z17 1)⟩,⟨(R u71 Z748 71),(R Z4848 u63 63),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1638,(R Z5739 u53 53),Z1638,Z1638⟩,⟨(R u116 Z2642 116),Z6976,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4203,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z938 u20 20),(R Z5033 u45 45),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1833,(R u61 Z6007 61),Z1833,Z1833⟩,⟨Z2872,Z7138,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z421 65),Z4462,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1135 7),(R Z5326 u63 63),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1993 7),Z6741,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3292 126),(R Z7355 u28 28),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨Z579,Z4687,Z579,Z579⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R Z5505 u53 53) u63 63),(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,⟨(R u106 Z2284 106),(R Z6842 u28 28),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3498,(R Z7592 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3868,Z7819,(R u65 Z33 65)⟩,⟨Z795,(R Z4880 u45 45),Z795,Z795⟩,⟨(R u65 Z1689 65),(R Z5804 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z7012,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨Z295,(R Z4250 u63 63),Z295,Z295⟩,⟨(R u84 Z1002 84),(R Z5200 u45 45),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1866,(R u61 Z6151 61),Z1866,Z1866⟩,⟨Z2914,Z7195,Z2914,Z2914⟩⟩,⟨⟨Z469,Z4503,Z469,Z469⟩,⟨Z1191,(R Z5372 u63 63),Z1191,Z1191⟩,⟨Z2036,Z6761,Z2036,Z2036⟩,⟨Z3328,Z7418,Z3328,Z3328⟩⟩,⟨⟨Z598,(R (R Z4718 u53 53) u63 63),Z598,Z598⟩,⟨Z1426,(R Z5623 u107 107),Z1426,Z1426⟩,⟨(R u112 Z2430 112),Z6865,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3563,Z7639,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3988,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z847 65),Z4925,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u106 Z1743 106),(R Z5829 u45 45),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R Z2766 u125 125),Z7049,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4300 u53 53),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1049 u29 29) u53 53),Z5245,(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,⟨Z1923,(R u61 (R Z6495 u28 28) 61),Z1923,Z1923⟩,⟨(R u121 Z3046 121),Z7244,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z503,(R Z4599 u107 107),Z503,Z503⟩,⟨Z1223,Z5410,Z1223,Z1223⟩,⟨Z2079,Z6793,Z2079,Z2079⟩,⟨Z3384,Z7465,Z3384,Z3384⟩⟩,⟨⟨Z663,(R Z4776 u45 45),Z663,Z663⟩,⟨(R u93 Z1490 93),(R Z5651 u63 63),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u112 Z2500 112),Z6894,(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3633,Z7705,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z156,Z4054,Z156,Z156⟩,⟨Z897,Z4985,Z897,Z897⟩,⟨Z1788,(R Z5862 u63 63),Z1788,Z1788⟩,⟨Z2825,Z7088,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z344 7),Z4362,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5289 u45 45),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1962,Z6719,Z1962,Z1962⟩,⟨(R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126),Z7273,(R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126),(R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨Z551,(R Z4639 u45 45),Z551,Z551⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),Z5458,(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2196,Z6818,Z2196,Z2196⟩,⟨Z3439,(R Z7523 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R u7 Z710 7),(R Z4805 u45 45),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1588,Z5696,Z1588,Z1588⟩,⟨Z2560,Z6934,Z2560,Z2560⟩,⟨Z3690,(R Z7741 u28 28),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3829,Z7779,(R u65 Z21 65)⟩,⟨Z759,(R Z4855 u53 53),Z759,Z759⟩,⟨Z1649,(R Z5747 u53 53),Z1649,Z1649⟩,⟨(R u116 Z2649 116),(R Z6982 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z269,Z4211,Z269,Z269⟩,⟨(R u84 Z944 84),Z5044,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z1843 u52 52),(R u61 Z6035 61),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2876,Z7149,Z2876,Z2876⟩⟩,⟨⟨(R u65 Z428 65),(R Z4478 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1148 7),Z5346,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2007 71),Z6747,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u112 Z3302 112) 126),Z7377,(R u126 (R u112 Z3302 112) 126),(R u126 (R u112 Z3302 112) 126)⟩⟩,⟨⟨Z583,(R Z4695 u53 53),Z583,Z583⟩,⟨Z1377,(R Z5590 u45 45),Z1377,Z1377⟩,⟨Z2334,(R Z6847 u28 28),Z2334,Z2334⟩,⟨Z3506,Z7607,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3911,Z7824,(R u1 Z38 1)⟩,⟨(R u112 Z799 112),(R Z4890 u53 53),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨(R u65 Z1698 65),(R (R Z5811 u53 53) u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 (R u84 Z2711 84) 116),Z7019,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨(R u7 Z314 7),Z4266,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z1007 84),Z5206,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1899,(R u61 Z6219 61),Z1899,Z1899⟩,⟨(R u116 Z2921 116),Z7204,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨Z478,(R Z4512 u63 63),Z478,Z478⟩,⟨(R Z1203 u20 20),(R (R Z5389 u63 63) u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2054 u48 48),Z6772,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨Z3339,Z7437,Z3339,Z3339⟩⟩,⟨⟨(R u93 Z628 93),(R Z4730 u63 63),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1430,(R (R Z5628 u45 45) u53 53),Z1430,Z1430⟩,⟨Z2441,Z6871,Z2441,Z2441⟩,⟨Z3569,Z7663,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4006,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z859,Z4934,Z859,Z859⟩,⟨(R u106 Z1752 106),(R (R Z5833 u45 45) u53 53),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2771 u125 125),Z7068,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z332 71),Z4307,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1056,Z5256,Z1056,Z1056⟩,⟨Z1931,(R u61 (R Z6555 u28 28) 61),Z1931,Z1931⟩,⟨(R u121 Z3059 121),(R Z7252 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z515,(R Z4614 u107 107),Z515,Z515⟩,⟨Z1228,(R (R Z5414 u53 53) u63 63),Z1228,Z1228⟩,⟨(R u121 Z2126 121),Z6798,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3390,Z7471,Z3390,Z3390⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4782,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R Z5672 u45 45) u107 107),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u112 (R Z2504 u110 110) 112),Z6905,(R u112 (R Z2504 u110 110) 112),(R u112 (R Z2504 u110 110) 112)⟩,⟨Z3647,Z7712,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4074,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z903 84),(R Z5001 u63 63),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1815 u107 107),Z5866,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R Z2851 u53 53) u63 63),Z7100,(R (R Z2851 u53 53) u63 63),(R (R Z2851 u53 53) u63 63)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4434 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1105,(R Z5302 u63 63),Z1105,Z1105⟩,⟨(R Z1971 u110 110),Z6724,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3246,Z7283,Z3246,Z3246⟩⟩,⟨⟨Z559,(R Z4643 u45 45),Z559,Z559⟩,⟨Z1317,(R Z5482 u45 45),Z1317,Z1317⟩,⟨(R (R Z2212 u41 41) u59 59),Z6824,(R (R Z2212 u41 41) u59 59),(R (R Z2212 u41 41) u59 59)⟩,⟨Z3452,Z7539,Z3452,Z3452⟩⟩,⟨⟨(R u7 Z719 7),Z4826,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u93 Z1592 93),(R Z5703 u53 53),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6942,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3756,(R Z7745 u28 28),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3778,(R Z7754 u28 28),(R u1 Z6 1)⟩,⟨(R u71 Z733 71),Z4836,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1604,(R (R Z5721 u53 53) u107 107),Z1604,Z1604⟩,⟨(R u116 Z2602 116),Z6959,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4107 u53 53),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z908,(R (R Z5021 u45 45) u107 107),Z908,Z908⟩,⟨Z1820,(R (R Z5871 u53 53) u63 63),Z1820,Z1820⟩,⟨Z2862,Z7121,Z2862,Z2862⟩⟩,⟨⟨(R u71 Z370 71),Z4447,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1121,(R (R Z5309 u53 53) u63 63),Z1121,Z1121⟩,⟨Z1977,Z6731,Z1977,Z1977⟩,⟨Z3257,Z7308,Z3257,Z3257⟩⟩,⟨⟨(R Z571 u28 28),Z4674,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R Z5487 u45 45) u63 63),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2251,Z6833,Z2251,Z2251⟩,⟨Z3469,Z7557,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3859,Z7800,(R u65 Z26 65)⟩,⟨Z772,(R (R Z4872 u53 53) u107 107),Z772,Z772⟩,⟨(R Z1655 u94 94),(R (R Z5790 u45 45) u107 107),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u116 Z2693 116),(R Z6994 u28 28),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z288,Z4231,Z288,Z288⟩,⟨(R u84 Z952 84),(R Z5051 u53 53),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u116 Z1852 116),(R u61 (R Z6063 u28 28) 61),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7163,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z443,Z4490,Z443,Z443⟩,⟨(R u71 Z1167 71),(R Z5355 u45 45),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2018 71),Z6753,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3317,Z7399,Z3317,Z3317⟩⟩,⟨⟨Z590,Z4704,Z590,Z590⟩,⟨Z1391,Z5605,Z1391,Z1391⟩,⟨(R (R Z2345 u110 110) u125 125),Z6857,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3528,Z7614,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3951,Z7834,(R u1 Z43 1)⟩,⟨Z805,(R Z4897 u63 63),Z805,Z805⟩,⟨Z1706,(R (R Z5816 u63 63) u107 107),Z1706,Z1706⟩,⟨Z2749,Z7039,Z2749,Z2749⟩⟩,⟨⟨(R u71 Z320 71),(R Z4282 u45 45),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5216,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1908,(R u61 Z6335 61),Z1908,Z1908⟩,⟨(R u121 Z2956 121),Z7219,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u106 Z484 106),Z4535,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u84 Z1213 84),(R (R Z5396 u45 45) u63 63),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u112 Z2067 112),(R Z6783 u28 28),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3357,(R Z7446 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u93 Z641 93),Z4745,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u84 Z1435 84),Z5641,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u112 Z2487 112),Z6880,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3611,(R Z7689 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4027,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z884,Z4949,Z884,Z884⟩,⟨(R u106 Z1758 106),(R Z5853 u53 53),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u126 Z2809 126),Z7075,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4322,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u93 Z1067 93),(R (R Z5277 u45 45) u107 107),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R (R Z1950 u46 46) u54 54),(R u61 Z6675 61),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),Z7261,(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨(R Z543 u107 107),(R Z4627 u45 45),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u121 Z1271 121),Z5437,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2177 106),Z6807,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3424,(R Z7502 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z689,(R Z4790 u107 107),Z689,Z689⟩,⟨(R (R Z1579 u29 29) u63 63),(R Z5681 u45 45),(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨(R u121 Z2542 121),Z6911,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3663,Z7724,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3784,(R Z7763 u28 28),(R u1 Z14 1)⟩,⟨(R u71 Z742 71),Z4843,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5728 u45 45) u53 53),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2634 u49 49) u52 52) u59 59),(R Z6972 u28 28),(R (R (R Z2634 u49 49) u52 52) u59 59),(R (R (R Z2634 u49 49) u52 52) u59 59)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4190,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z917,(R Z5030 u45 45),Z917,Z917⟩,⟨Z1827,(R u61 (R Z5991 u28 28) 61),Z1827,Z1827⟩,⟨Z2866,(R Z7130 u28 28),Z2866,Z2866⟩⟩,⟨⟨(R u1 Z398 1),(R Z4454 u53 53),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1127 u94 94),Z5321,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1987 7),Z6737,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z3261 u125 125),Z7337,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z575,Z4682,Z575,Z575⟩,⟨(R (R Z1362 u25 25) u28 28),(R Z5499 u53 53),(R (R Z1362 u25 25) u28 28),(R (R Z1362 u25 25) u28 28)⟩,⟨(R u112 (R u106 Z2280 106) 112),(R Z6839 u28 28),(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨Z3489,Z7584,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3863,Z7809,(R u65 Z30 65)⟩,⟨(R u112 Z788 112),(R Z4877 u45 45),(R u112 Z788 112),(R u112 Z788 112)⟩,⟨(R u1 Z1663 1),(R (R Z5794 u45 45) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2700 116),(R Z6998 u28 28),(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨Z292,Z4244,Z292,Z292⟩,⟨(R u84 Z999 84),(R Z5055 u63 63),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u116 Z1860 116),(R u61 Z6087 61),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2908,Z7184,Z2908,Z2908⟩⟩,⟨⟨Z454,(R Z4498 u53 53),Z454,Z454⟩,⟨(R u71 Z1174 71),(R Z5365 u45 45),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2023 71),Z6758,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3323,(R Z7413 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z595,(R Z4712 u53 53),Z595,Z595⟩,⟨(R u84 Z1422 84),(R Z5619 u107 107),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R (R Z2425 u45 45) u48 48) u63 63),Z6862,(R (R (R Z2425 u45 45) u48 48) u63 63),(R (R (R Z2425 u45 45) u48 48) u63 63)⟩,⟨Z3534,Z7627,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3974,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z840 65),Z4901,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1728,(R Z5826 u45 45),Z1728,Z1728⟩,⟨Z2758,Z7045,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z325 71),Z4291,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1023,Z5235,Z1023,Z1023⟩,⟨Z1920,(R u61 (R Z6411 u28 28) 61),Z1920,Z1920⟩,⟨(R u121 Z2963 121),(R Z7238 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z496,Z4546,Z496,Z496⟩,⟨(R u84 Z1220 84),(R Z5407 u63 63),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u112 Z2073 112),Z6788,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3378,Z7461,Z3378,Z3378⟩⟩,⟨⟨Z653,Z4772,Z653,Z653⟩,⟨Z1443,(R Z5646 u63 63),Z1443,Z1443⟩,⟨(R u112 Z2497 112),Z6890,(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3617,(R Z7693 u28 28),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4042,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z891 84),(R Z4962 u53 53),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1770,(R Z5858 u53 53),Z1770,Z1770⟩,⟨(R u126 Z2816 126),Z7082,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4350,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1079,(R Z5286 u45 45),Z1079,Z1079⟩,⟨Z1956,Z6716,Z1956,Z1956⟩,⟨(R u116 Z3117 116),Z7268,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z547,(R (R Z4635 u45 45) u53 53),Z547,Z547⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5450 u53 53),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6813,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3430,(R Z7512 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4796,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u93 Z1583 93),(R Z5685 u45 45),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u121 Z2550 121),(R Z6922 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3677,(R Z7734 u28 28),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3825,Z7776,(R u1 Z18 1)⟩,⟨(R u71 Z749 71),(R Z4850 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1639,(R Z5743 u53 53),Z1639,Z1639⟩,⟨(R u116 Z2644 116),Z6977,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨Z247,Z4206,Z247,Z247⟩,⟨(R Z940 u20 20),(R Z5034 u45 45),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1836,(R u61 Z6011 61),Z1836,Z1836⟩,⟨Z2873,Z7141,Z2873,Z2873⟩⟩,⟨⟨(R u65 Z422 65),(R Z4466 u63 63),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1137 7),Z5341,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1995 7),Z6743,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u112 Z3293 112) 126),(R Z7356 u28 28),(R u126 (R u112 Z3293 112) 126),(R u126 (R u112 Z3293 112) 126)⟩⟩,⟨⟨Z580,(R Z4689 u63 63),Z580,Z580⟩,⟨Z1368,Z5506,Z1368,Z1368⟩,⟨(R u112 Z2285 112),(R Z6843 u28 28),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3500,(R Z7593 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3875,Z7820,(R u65 Z34 65)⟩,⟨Z796,(R Z4881 u45 45),Z796,Z796⟩,⟨(R u65 Z1692 65),(R (R Z5806 u63 63) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z7016,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨Z296,(R Z4251 u63 63),Z296,Z296⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5202,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1871,(R u61 (R Z6195 u28 28) 61),Z1871,Z1871⟩,⟨(R u116 Z2916 116),Z7197,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u106 Z470 106),Z4506,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1197,(R (R Z5382 u45 45) u107 107),Z1197,Z1197⟩,⟨Z2042,Z6763,Z2042,Z2042⟩,⟨Z3333,Z7420,Z3333,Z3333⟩⟩,⟨⟨Z599,(R (R Z4719 u53 53) u63 63),Z599,Z599⟩,⟨Z1427,(R (R Z5624 u63 63) u107 107),Z1427,Z1427⟩,⟨(R u112 Z2431 112),Z6866,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3564,(R Z7645 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3990,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z849 65),(R Z4929 u45 45),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1744,(R Z5830 u45 45),Z1744,Z1744⟩,⟨(R Z2767 u125 125),Z7050,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z329 71),Z4303,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u93 Z1051 93),(R Z5249 u107 107),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1924,(R u61 (R Z6539 u28 28) 61),Z1924,Z1924⟩,⟨(R u121 Z3048 121),(R Z7248 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z509,(R Z4602 u107 107),Z509,Z509⟩,⟨(R u84 Z1225 84),(R Z5411 u63 63),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6794,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3385,Z7468,Z3385,Z3385⟩⟩,⟨⟨(R Z674 u46 46),Z4778,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5652 u63 63),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R u112 (R Z2501 u110 110) 112),Z6895,(R u112 (R Z2501 u110 110) 112),(R u112 (R Z2501 u110 110) 112)⟩,⟨Z3642,Z7707,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z159,Z4055,Z159,Z159⟩,⟨Z899,Z4989,Z899,Z899⟩,⟨Z1791,(R Z5863 u53 53),Z1791,Z1791⟩,⟨Z2831,Z7090,Z2831,Z2831⟩⟩,⟨⟨(R u71 Z361 71),(R Z4366 u63 63),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5290 u45 45),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1963,Z6720,Z1963,Z1963⟩,⟨Z3242,Z7274,Z3242,Z3242⟩⟩,⟨⟨Z553,(R Z4640 u45 45),Z553,Z553⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R Z5460 u53 53),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2198,(R Z6819 u28 28),Z2198,Z2198⟩,⟨Z3443,(R Z7526 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z713 7),Z4807,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1589,(R Z5697 u63 63),Z1589,Z1589⟩,⟨(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),(R Z6936 u28 28),(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58)⟩,⟨Z3696,(R Z7742 u28 28),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,Z7787,(R u65 Z22 65)⟩,⟨Z761,Z4857,Z761,Z761⟩,⟨Z1651,(R (R Z5749 u53 53) u63 63),Z1651,Z1651⟩,⟨Z2652,Z6984,Z2652,Z2652⟩⟩,⟨⟨Z270,(R Z4218 u107 107),Z270,Z270⟩,⟨(R u84 Z945 84),(R Z5046 u63 63),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1844 u52 52),(R u61 Z6039 61),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2877,Z7152,Z2877,Z2877⟩⟩,⟨⟨(R u65 Z430 65),(R Z4481 u45 45),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1149 7),(R Z5348 u53 53),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2010 71),Z6748,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3303 126),Z7378,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z584,Z4698,Z584,Z584⟩,⟨Z1378,(R Z5594 u53 53),Z1378,Z1378⟩,⟨Z2336,Z6849,Z2336,Z2336⟩,⟨Z3517,Z7608,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3915,Z7826,(R u1 Z39 1)⟩,⟨(R u112 Z800 112),Z4891,(R u112 Z800 112),(R u112 Z800 112)⟩,⟨(R u65 Z1700 65),(R (R Z5812 u53 53) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 (R u84 Z2712 84) 116),Z7027,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨(R u7 Z315 7),Z4267,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1008 84),(R Z5207 u63 63),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1900,(R u61 Z6247 61),Z1900,Z1900⟩,⟨(R u116 Z2923 116),Z7207,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u106 Z479 106),(R Z4518 u107 107),(R u106 Z479 106),(R u106 Z479 106)⟩,⟨(R Z1205 u20 20),(R Z5391 u45 45),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u112 Z2058 112),Z6775,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3351,Z7439,Z3351,Z3351⟩⟩,⟨⟨Z629,(R Z4731 u63 63),Z629,Z629⟩,⟨(R u84 Z1431 84),(R Z5629 u45 45),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2443,Z6874,Z2443,Z2443⟩,⟨Z3570,Z7667,Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z87,(R Z4014 u107 107),Z87,Z87⟩,⟨Z864,Z4935,Z864,Z864⟩,⟨(R u106 Z1753 106),(R (R (R Z5834 u45 45) u53 53) u63 63),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u126 Z2800 126),Z7069,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4310 u63 63),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u93 Z1058 93),(R Z5257 u63 63),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1937,(R u61 (R Z6559 u28 28) 61),Z1937,Z1937⟩,⟨(R Z3069 u107 107),(R Z7253 u28 28),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨Z518,(R (R Z4618 u63 63) u107 107),Z518,Z518⟩,⟨Z1232,(R Z5416 u63 63),Z1232,Z1232⟩,⟨(R u121 Z2128 121),Z6799,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3413,Z7474,Z3413,Z3413⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4783 u63 63),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5674 u107 107),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u112 (R Z2506 u110 110) 112),Z6906,(R u112 (R Z2506 u110 110) 112),(R u112 (R Z2506 u110 110) 112)⟩,⟨Z3649,Z7713,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4086 u107 107),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z904 84),(R Z5004 u45 45),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1816 u107 107),(R Z5867 u63 63),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2853,Z7102,Z2853,Z2853⟩⟩,⟨⟨(R u71 Z365 71),(R Z4436 u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1108,(R Z5303 u53 53),Z1108,Z1108⟩,⟨(R Z1972 u110 110),Z6725,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3247,Z7287,Z3247,Z3247⟩⟩,⟨⟨Z561,(R Z4644 u45 45),Z561,Z561⟩,⟨Z1322,(R Z5483 u45 45),Z1322,Z1322⟩,⟨(R (R Z2213 u41 41) u59 59),Z6826,(R (R Z2213 u41 41) u59 59),(R (R Z2213 u41 41) u59 59)⟩,⟨Z3454,Z7541,Z3454,Z3454⟩⟩,⟨⟨(R u7 Z720 7),(R Z4829 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u93 Z1594 93),(R (R Z5704 u53 53) u63 63),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u116 Z2589 116),Z6943,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3757,(R Z7748 u28 28),Z3757,Z3757⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3780,(R Z7755 u28 28),(R u1 Z7 1)⟩,⟨(R u71 Z736 71),(R Z4837 u63 63),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1606,(R Z5723 u107 107),Z1606,Z1606⟩,⟨(R Z2611 u122 122),Z6964,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4114,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z909,(R (R Z5025 u53 53) u107 107),Z909,Z909⟩,⟨Z1822,(R Z5872 u63 63),Z1822,Z1822⟩,⟨Z2863,Z7122,Z2863,Z2863⟩⟩,⟨⟨Z386,Z4448,Z386,Z386⟩,⟨(R Z1123 u94 94),Z5310,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1981 7),Z6733,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z3258 u125 125),Z7313,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R Z572 u28 28),Z4676,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z5495 u53 53),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2252,Z6834,Z2252,Z2252⟩,⟨Z3470,Z7558,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3860,Z7802,(R u65 Z27 65)⟩,⟨Z775,(R Z4873 u107 107),Z775,Z775⟩,⟨(R Z1656 u94 94),(R (R Z5791 u45 45) u107 107),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u116 Z2695 116),(R Z6995 u28 28),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z289,Z4232,Z289,Z289⟩,⟨Z969,(R Z5052 u53 53),Z969,Z969⟩,⟨(R u116 Z1856 116),(R u61 Z6075 61),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7164,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z446,Z4491,Z446,Z446⟩,⟨(R u71 Z1169 71),(R Z5359 u53 53),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2019 71),(R Z6754 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3318,Z7402,Z3318,Z3318⟩⟩,⟨⟨Z591,(R Z4706 u63 63),Z591,Z591⟩,⟨Z1392,Z5606,Z1392,Z1392⟩,⟨(R (R Z2346 u110 110) u125 125),Z6858,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3530,Z7615,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3955,Z7837,(R u1 Z44 1)⟩,⟨Z811,(R Z4898 u53 53),Z811,Z811⟩,⟨Z1712,(R Z5823 u45 45),Z1712,Z1712⟩,⟨Z2751,Z7040,Z2751,Z2751⟩⟩,⟨⟨(R u71 Z321 71),(R Z4283 u45 45),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5218 u53 53),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1911,(R u61 (R Z6363 u28 28) 61),Z1911,Z1911⟩,⟨(R u121 Z2957 121),Z7220,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u106 Z485 106),(R Z4539 u53 53),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R u84 Z1215 84),Z5403,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u112 Z2070 112),Z6785,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3372,(R Z7447 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u93 Z644 93),(R Z4747 u53 53),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u84 Z1437 84),(R Z5642 u63 63),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u112 Z2488 112),Z6884,(R u112 Z2488 112),(R u112 Z2488 112)⟩,⟨Z3613,(R Z7690 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4030,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z885 u20 20),(R Z4951 u63 63),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1761,Z5855,Z1761,Z1761⟩,⟨(R u126 Z2812 126),Z7077,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4326,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1072,(R (R Z5281 u53 53) u107 107),Z1072,Z1072⟩,⟨Z1951,Z6713,Z1951,Z1951⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7265,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z544 u107 107),(R Z4628 u45 45),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5439 u53 53),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R Z6808 u28 28),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨Z3425,Z7505,Z3425,Z3425⟩⟩,⟨⟨(R Z700 u110 110),(R Z4791 u45 45),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u93 Z1580 93),(R Z5682 u45 45),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u121 Z2544 121),Z6912,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3672,Z7727,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3789,(R Z7765 u28 28),(R u1 Z15 1)⟩,⟨(R u71 Z745 71),(R Z4845 u53 53),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5730 u45 45),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R (R Z2637 u49 49) u52 52) u59 59),Z6973,(R (R (R Z2637 u49 49) u52 52) u59 59),(R (R (R Z2637 u49 49) u52 52) u59 59)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4191,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z928,(R Z5031 u45 45),Z928,Z928⟩,⟨Z1829,(R u61 Z5999 61),Z1829,Z1829⟩,⟨Z2868,(R Z7132 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R u65 Z415 65),(R Z4455 u53 53),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1128 u94 94),(R Z5323 u53 53),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1990 7),(R Z6738 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z3263 u125 125),Z7346,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z576,Z4683,Z576,Z576⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R Z5503 u53 53),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨(R u112 (R u106 Z2281 106) 112),(R Z6840 u28 28),(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨Z3491,(R Z7589 u28 28),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3864,Z7812,(R u65 Z31 65)⟩,⟨(R u112 Z791 112),(R Z4878 u45 45),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨(R u1 Z1666 1),(R (R (R Z5795 u45 45) u63 63) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z7009,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨Z293,Z4246,Z293,Z293⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5056 u63 63),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u116 Z1861 116),(R u61 Z6091 61),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u116 Z2910 116),(R Z7192 u28 28),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4499 u53 53),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u71 Z1175 71),Z5367,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2030,Z6759,Z2030,Z2030⟩,⟨Z3325,Z7415,Z3325,Z3325⟩⟩,⟨⟨Z596,(R Z4714 u53 53),Z596,Z596⟩,⟨Z1424,(R (R Z5621 u53 53) u107 107),Z1424,Z1424⟩,⟨(R (R Z2426 u48 48) u63 63),Z6863,(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,⟨Z3546,(R Z7633 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3982,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z843 65),(R Z4902 u63 63),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1734 u42 42),(R (R Z5827 u45 45) u63 63),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2761,Z7046,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z326 71),(R Z4298 u53 53),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1044 u29 29),(R Z5238 u107 107),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1921,(R u61 Z6435 61),Z1921,Z1921⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7240,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z499,(R (R Z4590 u45 45) u107 107),Z499,Z499⟩,⟨(R u84 Z1221 84),(R Z5408 u53 53),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u112 Z2074 112),Z6789,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3380,Z7463,Z3380,Z3380⟩⟩,⟨⟨Z654,Z4773,Z654,Z654⟩,⟨(R u93 Z1485 93),(R Z5648 u53 53),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u112 Z2498 112),(R Z6891 u28 28),(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3619,Z7698,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4044,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z892 84),Z4964,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1771,(R (R Z5859 u53 53) u63 63),Z1771,Z1771⟩,⟨(R u126 Z2818 126),Z7083,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4354 u53 53),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1082,(R Z5287 u45 45),Z1082,Z1082⟩,⟨Z1957,Z6717,Z1957,Z1957⟩,⟨(R Z3120 u122 122),Z7269,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z548,(R (R Z4636 u45 45) u53 53),Z548,Z548⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5452,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z6814,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨Z3433,Z7515,Z3433,Z3433⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4797,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1585,(R (R Z5686 u45 45) u63 63),Z1585,Z1585⟩,⟨(R u121 Z2551 121),Z6925,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3679,(R Z7735 u28 28),Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3827,Z7777,(R u65 Z19 65)⟩,⟨(R u71 Z751 71),(R Z4851 u45 45),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1640,Z5745,Z1640,Z1640⟩,⟨(R u116 Z2645 116),Z6978,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z267,Z4207,Z267,Z267⟩,⟨(R Z941 u20 20),(R (R Z5035 u45 45) u63 63),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1839 u52 52),(R u61 Z6015 61),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2874,Z7145,Z2874,Z2874⟩⟩,⟨⟨(R u65 Z424 65),(R Z4467 u63 63),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1141 7),(R Z5343 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1996 7),Z6744,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3294 126),(R Z7358 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z581,(R Z4690 u63 63),Z581,Z581⟩,⟨Z1373,(R Z5508 u63 63),Z1373,Z1373⟩,⟨(R u112 Z2286 112),(R Z6844 u28 28),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3501,Z7598,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3881,Z7822,(R u1 Z36 1)⟩,⟨(R u112 Z797 112),(R (R Z4882 u45 45) u63 63),(R u112 Z797 112),(R u112 Z797 112)⟩,⟨(R u65 Z1694 65),(R (R Z5807 u53 53) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 (R u84 Z2708 84) 116),Z7017,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨Z297,Z4254,Z297,Z297⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5204 u53 53),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R Z1893 u45 45),(R u61 Z6203 61),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u116 Z2917 116),Z7198,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u106 Z473 106),Z4507,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1198,(R (R Z5386 u53 53) u107 107),Z1198,Z1198⟩,⟨Z2049,Z6764,Z2049,Z2049⟩,⟨Z3335,(R Z7434 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R Z621 u45 45),Z4722,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u84 Z1428 84),(R Z5626 u45 45),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u112 Z2435 112),Z6868,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3566,Z7660,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3998,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z853 65),Z4931,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u106 Z1746 106),(R (R Z5831 u45 45) u63 63),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R Z2769 u125 125),(R Z7058 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z330 71),Z4304,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1053,(R Z5250 u45 45),Z1053,Z1053⟩,⟨Z1925,(R u61 (R Z6543 u28 28) 61),Z1925,Z1925⟩,⟨(R u121 Z3055 121),(R Z7249 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z512,(R (R Z4606 u53 53) u107 107),Z512,Z512⟩,⟨(R u84 Z1226 84),(R Z5412 u53 53),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6795,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3386,Z7469,Z3386,Z3386⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4780 u53 53),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5661,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R u112 (R Z2502 u110 110) 112),Z6896,(R u112 (R Z2502 u110 110) 112),(R u112 (R Z2502 u110 110) 112)⟩,⟨Z3644,Z7708,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4059,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z901 84),(R Z4998 u53 53),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1813 u107 107),(R Z5864 u53 53),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2848 u53 53),Z7096,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u71 Z362 71),Z4422,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5291 u45 45) u63 63),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1966,(R Z6721 u28 28),Z1966,Z1966⟩,⟨Z3244,Z7275,Z3244,Z3244⟩⟩,⟨⟨Z555,(R Z4641 u45 45),Z555,Z555⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R Z5473 u45 45) u107 107),(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨Z2207,Z6821,Z2207,Z2207⟩,⟨Z3446,(R Z7527 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z714 7),(R Z4809 u53 53),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u93 Z1590 93),(R Z5701 u63 63),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),Z6939,(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58)⟩,⟨Z3716,(R Z7743 u28 28),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3832,Z7797,(R u65 Z23 65)⟩,⟨Z764,(R Z4858 u63 63),Z764,Z764⟩,⟨Z1652,Z5750,Z1652,Z1652⟩,⟨Z2656,Z6985,Z2656,Z2656⟩⟩,⟨⟨Z285,(R Z4223 u45 45),Z285,Z285⟩,⟨(R u84 Z947 84),(R Z5047 u53 53),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1846,(R u61 Z6047 61),Z1846,Z1846⟩,⟨Z2878,Z7153,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z431 65),(R Z4482 u45 45),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1158 71),Z5349,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2012 71),Z6749,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u112 Z3304 112) 126),Z7379,(R u126 (R u112 Z3304 112) 126),(R u126 (R u112 Z3304 112) 126)⟩⟩,⟨⟨Z585,Z4699,Z585,Z585⟩,⟨Z1388,Z5596,Z1388,Z1388⟩,⟨Z2339,Z6851,Z2339,Z2339⟩,⟨Z3519,Z7609,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3923,Z7827,(R u1 Z40 1)⟩,⟨(R u112 Z802 112),(R Z4893 u63 63),(R u112 Z802 112),(R u112 Z802 112)⟩,⟨(R u65 Z1701 65),(R (R (R Z5813 u53 53) u63 63) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2713 116),Z7031,(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R u7 Z317 7),Z4271,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5210,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1902,(R u61 Z6271 61),Z1902,Z1902⟩,⟨Z2924,Z7208,Z2924,Z2924⟩⟩,⟨⟨(R u106 Z481 106),Z4530,(R u106 Z481 106),(R u106 Z481 106)⟩,⟨(R Z1207 u20 20),(R (R Z5393 u45 45) u53 53),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2059,Z6779,Z2059,Z2059⟩,⟨Z3352,Z7440,Z3352,Z3352⟩⟩,⟨⟨(R u93 Z631 93),Z4739,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1432,(R Z5630 u45 45),Z1432,Z1432⟩,⟨(R Z2453 u107 107),Z6875,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3572,Z7668,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z88,(R Z4018 u45 45),Z88,Z88⟩,⟨Z869,(R Z4936 u63 63),Z869,Z869⟩,⟨(R u106 Z1755 106),(R Z5835 u45 45),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u126 Z2803 126),Z7071,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z334,(R Z4311 u63 63),Z334,Z334⟩,⟨(R u93 Z1060 93),(R Z5259 u107 107),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R Z1947 u54 54),(R u61 Z6603 61),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨Z3071,(R Z7254 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z522,(R (R Z4619 u63 63) u107 107),Z522,Z522⟩,⟨(R u121 Z1265 121),(R Z5417 u63 63),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u106 Z2164 106),Z6801,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3417,Z7479,Z3417,Z3417⟩⟩,⟨⟨Z679,Z4786,Z679,Z679⟩,⟨Z1553,(R (R Z5676 u53 53) u107 107),Z1553,Z1553⟩,⟨(R u121 Z2535 121),(R Z6907 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3653,Z7714,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4098,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z905 84),Z5006,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1817 u107 107),(R Z5868 u63 63),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2856,Z7103,Z2856,Z2856⟩⟩,⟨⟨(R u71 Z367 71),(R Z4438 u45 45),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1112,Z5305,Z1112,Z1112⟩,⟨(R Z1974 u110 110),Z6726,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3254,Z7293,Z3254,Z3254⟩⟩,⟨⟨Z564,(R (R Z4645 u45 45) u63 63),Z564,Z564⟩,⟨Z1328,(R (R Z5484 u45 45) u53 53),Z1328,Z1328⟩,⟨(R Z2214 u59 59),(R Z6829 u28 28),(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨Z3455,Z7542,Z3455,Z3455⟩⟩,⟨⟨(R u7 Z722 7),(R Z4830 u45 45),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u93 Z1595 93),Z5705,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2596,(R Z6949 u28 28),Z2596,Z2596⟩,⟨Z3763,(R Z7749 u28 28),Z3763,Z3763⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34041 ok34041)
