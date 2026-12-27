import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s39640 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162391) (lf 8191210137324945391642) (lf 57349)) (node (lf 14966579355) (lf 1008906378532012043) (lf 14966579355) (lf 14966579355)) (node (lf 855787295844221082) (lf 954862088592457780) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1108007568553951382) (lf 1103490771363348516) (lf 1108007568553951382) (lf 1108007568553951382))) (node (node (lf 10268844169) (lf 3522881) (lf 7305703380186586021930) (lf 10268844169)) (node (lf 10847144912193109417990) (lf 136353133158520) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5033730115) (lf 1053944579600367670) (lf 5033730115) (lf 5033730115)) (node (lf 141302345490641) (lf 6272586614173472079880) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1204243) (lf 11543830539) (lf 8560226107782356140102) (lf 1204243)) (node (lf 846773498580123812) (lf 6862999526919656341528) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 57729796874249) (lf 8043744292016778559552) (lf 57729796874249) (lf 57729796874249)) (node (lf 1621361843598311496) (lf 8191075021639542636556) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 7896026205551489900678) (lf 1105948) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9002857885867424759972) (lf 128654940471324) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16040714439) (lf 136354475212896) (lf 16040714439) (lf 16040714439)) (node (lf 206716307161192) (lf 6272586621870053474326) (lf 206716307161192) (lf 206716307161192)))) (node (node (node (lf 1204363) (lf 3391773) (lf 96767761055776) (lf 1204363)) (node (lf 87046201075363972919787536) (lf 981886979388424203) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 96111964126363120197550110) (lf 14228488276) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122610245001371) (lf 1103490772168654896) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 1206973497100812292) (lf 3359063) (lf 107763951239216) (lf 1206973497100812292)) (node (lf 15637815463) (lf 1008926169741606923) (lf 15637815463) (lf 15637815463)) (node (lf 11953868501719538221060) (lf 8486466144289054965814) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15504007331) (lf 96766150443016) (lf 15504007331) (lf 15504007331))) (node (node (lf 1220629) (lf 837753102634795032) (lf 1220629) (lf 1220629)) (node (lf 16040468655) (lf 9150422813661565763608) (lf 16040468655) (lf 16040468655)) (node (lf 1044949476249731208) (lf 9150539933640156676168) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1648378493358686254) (lf 7305766414088694906892) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 101715631349909) (lf 119858310889483) (lf 101715631349909) (lf 101715631349909)) (node (lf 135802102669463) (lf 981886979388424220) (lf 135802102669463) (lf 135802102669463)) (node (lf 941365585509941392) (lf 1103492968507588616) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 140753864720572) (lf 8560036930209727168534) (lf 140753864720572) (lf 140753864720572)))) (node (node (node (lf 4630683653) (lf 3244331) (lf 127554087092256) (lf 4630683653)) (node (lf 2885984291) (lf 954868679756480523) (lf 2885984291) (lf 2885984291)) (node (lf 12819325087) (lf 102266661453876) (lf 12819325087) (lf 12819325087)) (node (lf 53332690034719) (lf 1103496271069052996) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 1302667) (lf 3490145) (lf 1044942878038360132) (lf 1302667)) (node (lf 1044931881714614408) (lf 1117019160754192486) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 56629748359235) (lf 9150485882748046737466) (lf 56629748359235) (lf 56629748359235)) (node (lf 57731273252903) (lf 108860778528776) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 99516071190661) (lf 1116976279532273688) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953460911) (lf 8265105198911463276568) (lf 12953460911) (lf 12953460911)) (node (lf 8634058124478226456714) (lf 15436709990) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 2007267) (lf 7010456383720266088468) (lf 2007267) (lf 2007267))) (node (node (lf 120409073901723) (lf 864790093830291508) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953526455) (lf 1008916274136809500) (lf 12953526455) (lf 12953526455)) (node (lf 14698569923) (lf 134702523645972) (lf 14698569923) (lf 14698569923)) (node (lf 2105537) (lf 8560181045397803286550) (lf 2105537) (lf 2105537)))) (node (node (node (lf 319495) (lf 3522871) (lf 891813892429758502) (lf 319495)) (node (lf 3557072931) (lf 981894678989979720) (lf 3557072931) (lf 3557072931)) (node (lf 106115691323553) (lf 8265096207105371308084) (lf 106115691323553) (lf 106115691323553)) (node (lf 122610245099727) (lf 5534653800828964536328) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 3288473609) (lf 3506547) (lf 108864402407486) (lf 3288473609)) (node (lf 129205167022243) (lf 963853888912588824) (lf 129205167022243) (lf 129205167022243)) (node (lf 127008023109831) (lf 123157785346106) (lf 127008023109831) (lf 127008023109831)) (node (lf 127008828350631) (lf 7305586270103599759372) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 84022336846697872777953286) (lf 109960491499548) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12550856883) (lf 98967589650460) (lf 12550856883) (lf 12550856883)) (node (lf 5436465223) (lf 119861129461846) (lf 5436465223) (lf 5436465223)) (node (lf 8121147447) (lf 828759098391920660) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214846491) (lf 1116991672695062580) (lf 2214846491) (lf 2214846491)) (node (lf 9150449853405433594008) (lf 128657222451228) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1761367) (lf 16442900502) (lf 1761367) (lf 1761367)) (node (lf 3227913) (lf 828753601236353050) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 155659) (lf 3293463) (lf 7674737332057157451802) (lf 155659)) (node (lf 8191210140627843104918) (lf 12214951990) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953559227) (lf 12215222326) (lf 12953559227) (lf 12953559227)) (node (lf 1794139) (lf 1103509463061299236) (lf 1794139) (lf 1794139))) (node (node (lf 1138699) (lf 3227975) (lf 1044936280029069354) (lf 1138699)) (node (lf 12282355879) (lf 1008922873824018516) (lf 12282355879) (lf 12282355879)) (node (lf 13356277955) (lf 1053947878135300150) (lf 13356277955) (lf 13356277955)) (node (lf 141302345375905) (lf 84671522357256) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 3422740499) (lf 116557292929035) (lf 114362765934666) (lf 3422740499)) (node (lf 846773498580074636) (lf 8264952076524132401176) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 110514274869385) (lf 119859653066816) (lf 110514274869385) (lf 110514274869385)) (node (lf 16712016073) (lf 7305658327697637818380) (lf 16712016073) (lf 16712016073))) (node (node (lf 13745439023113) (lf 98967590330420) (lf 13745439023113) (lf 13745439023113)) (node (lf 9002857885867424645268) (lf 864791188308672540) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53331750363153) (lf 1103458883646619656) (lf 53331750363153) (lf 53331750363153)) (node (lf 141303956185273) (lf 7453178242589612261398) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 1597587) (lf 3244321) (lf 891813892027105312) (lf 1597587)) (node (lf 106113677861009) (lf 128655343837242) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115691405487) (lf 1117015864433901664) (lf 106115691405487) (lf 106115691405487)) (node (lf 990912328639266970) (lf 134702926594110) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 112711552835717) (lf 3391835) (lf 114361021104176) (lf 112711552835717)) (node (lf 12416589989) (lf 1117012563415990362) (lf 12416589989) (lf 12416589989)) (node (lf 117111747322053) (lf 9150566945342316298294) (lf 117111747322053) (lf 117111747322053)) (node (lf 860259) (lf 936849886690279432) (lf 860259) (lf 860259))) (node (node (lf 29139004497941) (lf 864774695634010123) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819226791) (lf 105563317338136) (lf 12819226791) (lf 12819226791)) (node (lf 1486230763019452426) (lf 119860189937736) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 16040943823) (lf 108861046964236) (lf 16040943823) (lf 16040943823))) (node (node (lf 828750302635278484) (lf 1409035) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 135802505322663) (lf 12482723868) (lf 135802505322663) (lf 135802505322663)) (node (lf 1728595) (lf 1103473177566429196) (lf 1728595) (lf 1728595)) (node (lf 17248805055) (lf 891813891356016662) (lf 17248805055) (lf 17248805055)))) (node (node (node (lf 11074084997) (lf 3244337) (lf 96768029491236) (lf 11074084997)) (node (lf 6644097059) (lf 981890277923356683) (lf 6644097059) (lf 6644097059)) (node (lf 1581121) (lf 7822284277342989189172) (lf 1581121) (lf 1581121)) (node (lf 105784551419033653416149022) (lf 16443293766) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 1433735) (lf 3359079) (lf 1071965575314260038) (lf 1433735)) (node (lf 1400875) (lf 136355146457208) (lf 1400875) (lf 1400875)) (node (lf 98530627489893313900199942) (lf 8043735281518988918842) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214782563847118798918) (lf 114358336749576) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 810731505810817156) (lf 98965106622492) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12953460881) (lf 1053962169773408280) (lf 12953460881) (lf 12953460881)) (node (lf 114912724082829) (lf 1053959974776651860) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023635) (lf 6272613642368306118676) (lf 2023635) (lf 2023635))) (node (node (lf 981886983952621706) (lf 954862086109429812) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 16711622839) (lf 1117002666804314140) (lf 16711622839) (lf 16711622839)) (node (lf 186922681647172) (lf 1103496267847827476) (lf 186922681647172) (lf 186922681647172)) (node (lf 3162371) (lf 122055857782806) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1368199) (lf 3506491) (lf 1071957877524906022) (lf 1368199)) (node (lf 12148056227) (lf 13422878792) (lf 12148056227) (lf 12148056227)) (node (lf 106115557105825) (lf 117659824472116) (lf 106115557105825) (lf 106115557105825)) (node (lf 14967070879) (lf 76974940848136) (lf 14967070879) (lf 14967070879))) (node (node (lf 5436219409) (lf 3408249) (lf 7674737355146901635140) (lf 5436219409)) (node (lf 8633913990596238000266) (lf 128653061226520) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8486466157489772093574) (lf 1117021362931564602) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 135805189808295) (lf 6272586616372495335436) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 84023517546408279781031942) (lf 116557292929052) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12550824083) (lf 123156845821980) (lf 12550824083) (lf 12550824083)) (node (lf 6375989323) (lf 9150593984532266614870) (lf 6375989323) (lf 6375989323)) (node (lf 2040055) (lf 936849887495585812) (lf 2040055) (lf 2040055))) (node (node (lf 2080595991) (lf 864791193073483830) (lf 2080595991) (lf 2080595991)) (node (lf 1414164371814629402) (lf 14630469660) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 52232641372183) (lf 16442933274) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178765) (lf 6494019610548032061466) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1106053) (lf 3490073) (lf 828752502127362080) (lf 1106053)) (node (lf 35736342732825) (lf 864793387331960843) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953559213) (lf 1008911881190768704) (lf 12953559213) (lf 12953559213)) (node (lf 1558297154224275482) (lf 16443031590) (lf 1558297154224275482) (lf 1558297154224275482))) (node (node (lf 614411) (lf 3195211) (lf 108863060230186) (lf 614411)) (node (lf 127005875298467) (lf 1117009264881107028) (lf 127005875298467) (lf 127005875298467)) (node (lf 13624729795) (lf 109963377180726) (lf 13624729795) (lf 13624729795)) (node (lf 9445746397716005126304) (lf 8560009900915381501960) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 12013707411) (lf 1105931) (lf 127557308317776) (lf 12013707411)) (node (lf 7449485359) (lf 1053942378563813400) (lf 7449485359) (lf 7449485359)) (node (lf 128107132035269) (lf 9150593972437638709312) (lf 128107132035269) (lf 128107132035269)) (node (lf 131407411765419) (lf 93467883945996) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1261025489527685128) (lf 100067101990966) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 11437512784544503578662) (lf 981884780365135900) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123709085573325) (lf 1103469878763061256) (lf 123709085573325) (lf 123709085573325)) (node (lf 1121531563521933496) (lf 7010483406417541988374) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 872488965) (lf 3309861) (lf 1044936279357980704) (lf 872488965)) (node (lf 864779649745617040) (lf 12483387450) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 106115691372703) (lf 6863008549512073887796) (lf 106115691372703) (lf 106115691372703)) (node (lf 14832853197) (lf 134704134553680) (lf 14832853197) (lf 14832853197))) (node (node (lf 253963) (lf 3162463) (lf 891817192172601406) (lf 253963)) (node (lf 15637880997) (lf 15033491552) (lf 15637880997) (lf 15637880997)) (node (lf 954875284611965122) (lf 126456051843126) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 860229) (lf 7305766411889671651336) (lf 860229) (lf 860229))) (node (node (lf 46732801187861) (lf 954846689523597323) (lf 46732801187861) (lf 46732801187861)) (node (lf 1450033) (lf 13691453464) (lf 1450033) (lf 1450033)) (node (lf 120410282221763) (lf 136352864600136) (lf 120410282221763) (lf 120410282221763)) (node (lf 1076488969238724782) (lf 122055186694156) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1269787) (lf 819754097288069172) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651925158) (lf 963875879145439260) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6107619411) (lf 16442818572) (lf 6107619411) (lf 6107619411)) (node (lf 16040845503) (lf 104463671476246) (lf 16040845503) (lf 16040845503)))) (node (node (node (lf 13221601413) (lf 3375413) (lf 108862657576996) (lf 13221601413)) (node (lf 15235063971) (lf 12886007872) (lf 15235063971) (lf 15235063971)) (node (lf 1441187619047604256) (lf 105565196386356) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123710025195727) (lf 16443375696) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 1695919) (lf 3309929) (lf 1044949475108126800) (lf 1695919)) (node (lf 10994520702000933650442) (lf 16644137080) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 118210990497987) (lf 1053959973031821370) (lf 118210990497987) (lf 118210990497987)) (node (lf 128108608643271) (lf 130851011411976) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 954862087049461892) (lf 100059182235659) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3959857203) (lf 1053965468308340760) (lf 3959857203) (lf 3959857203)) (node (lf 114912724033677) (lf 119860995244116) (lf 114912724033677) (lf 114912724033677)) (node (lf 1728691) (lf 87970862596116) (lf 1728691) (lf 1728691))) (node (node (lf 18143888236557) (lf 981883683873701940) (lf 18143888236557) (lf 18143888236557)) (node (lf 136902151184565) (lf 1671196) (lf 136902151184565) (lf 136902151184565)) (node (lf 121510330785989) (lf 1103512760522489876) (lf 121510330785989) (lf 121510330785989)) (node (lf 3252619) (lf 828750302701420570) (lf 3252619) (lf 3252619)))) (node (node (node (lf 40133852274697) (lf 3244351) (lf 107763280150566) (lf 40133852274697)) (node (lf 99517413499013) (lf 116561923858516) (lf 99517413499013) (lf 99517413499013)) (node (lf 7121298999747529801888) (lf 123157382692916) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1843297) (lf 5903633718300100444168) (lf 1843297) (lf 1843297))) (node (node (lf 14026940557) (lf 3506553) (lf 114362363281476) (lf 14026940557)) (node (lf 97318390292621) (lf 864785696656195608) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729259987013) (lf 1035940077366984768) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076843046387410583718) (lf 7453178237092054122508) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 100615985504407) (lf 119855827861532) (lf 100615985504407) (lf 100615985504407)) (node (lf 169328347856932) (lf 837768490630152220) (lf 169328347856932) (lf 169328347856932)) (node (lf 14027448523) (lf 123159932829786) (lf 14027448523) (lf 14027448523)) (node (lf 2023655) (lf 104463537258516) (lf 2023655) (lf 2023655))) (node (node (lf 6375596055) (lf 112162400288779) (lf 6375596055) (lf 6375596055)) (node (lf 105016045559963) (lf 15033171996) (lf 105016045559963) (lf 105016045559963)) (node (lf 12618104422856248573974) (lf 1103489671583268896) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3293453) (lf 7453277323980437848090) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1597573) (lf 3244315) (lf 828753601639006240) (lf 1597573)) (node (lf 53330676293657) (lf 954865381221548043) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738356244535) (lf 15705145516) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610379350171) (lf 1103489672254357546) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 1663115) (lf 3391829) (lf 909828291610361904) (lf 1663115)) (node (lf 11208532105) (lf 1035945571099918422) (lf 11208532105) (lf 11208532105)) (node (lf 15235375299) (lf 8265096208204882935862) (lf 15235375299) (lf 15235375299)) (node (lf 843875) (lf 91268592222216) (lf 843875) (lf 843875))) (node (node (lf 14161207443) (lf 94568201642008) (lf 14161207443) (lf 14161207443)) (node (lf 7449468967) (lf 7822257240352062128152) (lf 7449468967) (lf 7449468967)) (node (lf 936859236700815496) (lf 13691846728) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 130857655943338) (lf 855785093665898508) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 101715094462613) (lf 13691617419) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015777091751) (lf 1116992771199516700) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709085556881) (lf 134702523547656) (lf 123709085556881) (lf 123709085556881)) (node (lf 2105533) (lf 8560009908611962896406) (lf 2105533) (lf 2105533)))) (node (node (node (lf 1409392645) (lf 3260711) (lf 8560181050895361425440) (lf 1409392645)) (node (lf 8265006124671624741008) (lf 1116994971498381370) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 105015911309487) (lf 7084387492795500675124) (lf 105015911309487) (lf 105015911309487)) (node (lf 1008927827197329612) (lf 134706147819630) (lf 1008927827197329612) (lf 1008927827197329612))) (node (node (lf 1187975) (lf 3342687) (lf 1044939579503476798) (lf 1187975)) (node (lf 15637815433) (lf 15436144742) (lf 15637815433) (lf 15637815433)) (node (lf 954875284410613892) (lf 8043645209526441345082) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1603338648525766692) (lf 7674728314962298044424) (lf 1603338648525766692) (lf 1603338648525766692))) (node (node (lf 83418980840614172431630340) (lf 1008889888475185176) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1369129474381430800) (lf 8486457120597125791768) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 129206509461699) (lf 14362968150) (lf 129206509461699) (lf 129206509461699)) (node (lf 811059) (lf 8559964871516177481748) (lf 811059) (lf 811059))) (node (node (lf 85231410240267290920763402) (lf 837768490630152203) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9076653868811560468630) (lf 12885426204) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14295916691) (lf 1103472078591655956) (lf 14295916691) (lf 14295916691)) (node (lf 140753462083774) (lf 7453376400973216923670) (lf 140753462083774) (lf 140753462083774)))) (node (node (node (lf 7231862348606289805445) (lf 3522869) (lf 127554355527716) (lf 7231862348606289805445)) (node (lf 12013887651) (lf 1116998270033264704) (lf 12013887651) (lf 12013887651)) (node (lf 106115691421857) (lf 981896881033134132) (lf 106115691421857) (lf 106115691421857)) (node (lf 15101321431) (lf 16443572328) (lf 15101321431) (lf 15101321431))) (node (node (lf 2214731789) (lf 3482023) (lf 1071984267011932264) (lf 2214731789)) (node (lf 129204227498147) (lf 864774695634042904) (lf 129204227498147) (lf 129204227498147)) (node (lf 127008023060679) (lf 1053962172055109690) (lf 127008023060679) (lf 127008023060679)) (node (lf 135805324288199) (lf 7010429357724455305228) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 30238650343447) (lf 102263909990428) (lf 30238650343447) (lf 30238650343447)) (node (lf 12282405043) (lf 126454038577176) (lf 12282405043) (lf 12282405043)) (node (lf 990906280989769868) (lf 9150593983432754987092) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2007221) (lf 91269397528596) (lf 2007221) (lf 2007221))) (node (node (lf 1279039888305635340) (lf 12080021511) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12953526425) (lf 128657088217116) (lf 12953526425) (lf 12953526425)) (node (lf 1098999269653364884) (lf 1103478675795738646) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3547567) (lf 87971265249306) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740205143286557491204) (lf 3375425) (lf 8560181054193896308774) (lf 9740205143286557491204)) (node (lf 56628540137507) (lf 1671175) (lf 56628540137507) (lf 56628540137507)) (node (lf 9445602264933327044768) (lf 136351522422836) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1585320401457250336) (lf 828744803935240200) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 11879587985) (lf 3416479) (lf 130855037943876) (lf 11879587985)) (node (lf 103915728511141) (lf 1008900884732313624) (lf 103915728511141) (lf 103915728511141)) (node (lf 57729259986953) (lf 8043735284817523802176) (lf 57729259986953) (lf 57729259986953)) (node (lf 8121032807) (lf 828750301761896460) (lf 8121032807) (lf 8121032807))) (node (node (lf 118209782210711) (lf 123151744991243) (lf 118209782210711) (lf 118209782210711)) (node (lf 101716973740181) (lf 963869282075574300) (lf 101716973740181) (lf 101716973740181)) (node (lf 13893198023) (lf 1117021365079048282) (lf 13893198023) (lf 13893198023)) (node (lf 16577781943) (lf 114359142055956) (lf 16577781943) (lf 16577781943))) (node (node (lf 12819112095) (lf 981884783385329718) (lf 12819112095) (lf 12819112095)) (node (lf 105015911276699) (lf 1916956) (lf 105015911276699) (lf 105015911276699)) (node (lf 122609976533143) (lf 1103478676735262756) (lf 122609976533143) (lf 122609976533143)) (node (lf 3260687) (lf 909828290133966874) (lf 3260687) (lf 3260687)))))) (node (node (node (node (node (lf 155653) (lf 3211543) (lf 7305793443383040573466) (lf 155653)) (node (lf 12819095703) (lf 1035927978913873974) (lf 12819095703) (lf 12819095703)) (node (lf 855787295844155546) (lf 12081004596) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1108003719927611542) (lf 1103496268921569316) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 13490069641) (lf 3547567) (lf 96768432144426) (lf 13490069641)) (node (lf 11745419427) (lf 963886877550231636) (lf 11745419427) (lf 11745419427)) (node (lf 5033746499) (lf 102266795671606) (lf 5033746499) (lf 5033746499)) (node (lf 123710025113761) (lf 828747002958528520) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1543675923) (lf 98965106622475) (lf 122059079008326) (lf 1543675923)) (node (lf 792728653582860428) (lf 7084360455804573614104) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12101532530700077023300) (lf 1053959973434474560) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 136904835915977) (lf 6272631652368769122316) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7896026205551422750854) (lf 1138716) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9002857885867424759956) (lf 12080021532) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16040845519) (lf 15705358438) (lf 16040845519) (lf 16040845519)) (node (lf 25233924214) (lf 828747003898052630) (lf 25233924214) (lf 25233924214)))) (node (node (node (lf 1335435) (lf 3440925) (lf 8560081971703559094304) (lf 1335435)) (node (lf 106113677910169) (lf 1008908580172857402) (lf 106113677910169) (lf 106113677910169)) (node (lf 11732417495893935505438) (lf 14362706006) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 999920078253867210) (lf 1103496269726875696) (lf 999920078253867210) (lf 999920078253867210))) (node (node (lf 95117487743109) (lf 3424599) (lf 7674737344151785357360) (lf 95117487743109)) (node (lf 12416508041) (lf 1035947770123173978) (lf 12416508041) (lf 12416508041)) (node (lf 112713432342723) (lf 117659958689846) (lf 112713432342723) (lf 112713432342723)) (node (lf 15772442819) (lf 855785093397463048) (lf 15772442819) (lf 15772442819))) (node (node (lf 29139004465171) (lf 837753097467133963) (lf 29139004465171) (lf 29139004465171)) (node (lf 11745452199) (lf 7822284261949826400280) (lf 11745452199) (lf 11745452199)) (node (lf 1663051) (lf 1053959973971345480) (lf 1663051) (lf 1663051)) (node (lf 16040943847) (lf 104463000387596) (lf 16040943847) (lf 16040943847))) (node (node (lf 101715631349897) (lf 119858311290970) (lf 101715631349897) (lf 101715631349897)) (node (lf 105015642841239) (lf 1008908577555300380) (lf 105015642841239) (lf 105015642841239)) (node (lf 1008921229322190992) (lf 1103496267042521096) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 17249001711) (lf 7305703369191469744150) (lf 17249001711) (lf 17249001711)))) (node (node (node (lf 4630814725) (lf 3309867) (lf 7305658340891777351716) (lf 4630814725)) (node (lf 6644080675) (lf 963875882433953856) (lf 6644080675) (lf 6644080675)) (node (lf 12819292335) (lf 9150422829054728552500) (lf 12819292335) (lf 12819292335)) (node (lf 53332690001999) (lf 16443277380) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 1433739) (lf 3514795) (lf 936857586492899398) (lf 1433739)) (node (lf 1044936279761125512) (lf 1917063) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 47834058006599) (lf 954875283671515194) (lf 47834058006599) (lf 47834058006599)) (node (lf 56631493189671) (lf 8191246156226359771144) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 117108257235077) (lf 1116976279800709144) (lf 117108257235077) (lf 117108257235077)) (node (lf 12953460909) (lf 1053959970750119960) (lf 12953460909) (lf 12953460909)) (node (lf 8634058124478159274122) (lf 1917132) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2007251) (lf 7453178241490100633620) (lf 2007251) (lf 2007251))) (node (node (lf 120409073868947) (lf 900818890580885556) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115288719513) (lf 1035937872303685660) (lf 106115288719513) (lf 106115288719513)) (node (lf 14698569875) (lf 1103486372243030036) (lf 14698569875) (lf 14698569875)) (node (lf 17249018081) (lf 111060741341206) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 581639) (lf 3359035) (lf 936849888703545382) (lf 581639)) (node (lf 3557072901) (lf 1008916276754251848) (lf 3557072901) (lf 3557072901)) (node (lf 141300197744801) (lf 8486457135990288580660) (lf 141300197744801) (lf 141300197744801)) (node (lf 14967070935) (lf 5903588682303826657288) (lf 14967070935) (lf 14967070935))) (node (node (lf 5435957257) (lf 3539315) (lf 8560199081786545356862) (lf 5435957257)) (node (lf 6862972516324592599178) (lf 981868287690506264) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7896134315035445444742) (lf 9150593969139103825978) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 135805726941383) (lf 82472767504396) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 84023517438318590189256710) (lf 13691314204) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12282388643) (lf 105564659515420) (lf 12282388643) (lf 12282388643)) (node (lf 6376005711) (lf 9150566962934502342742) (lf 6376005711) (lf 6376005711)) (node (lf 7986798679) (lf 96766955749396) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214846487) (lf 837769595309211702) (lf 2214846487) (lf 2214846487)) (node (lf 1531963) (lf 14362001436) (lf 1531963) (lf 1531963)) (node (lf 52232641470535) (lf 1103509462121775126) (lf 52232641470535) (lf 52232641470535)) (node (lf 3260681) (lf 7305658335394219212826) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 286739) (lf 3326231) (lf 108861986488346) (lf 286739)) (node (lf 1318945) (lf 1116992772206690358) (lf 1318945) (lf 1318945)) (node (lf 12685107381) (lf 112162669690938) (lf 12685107381) (lf 12685107381)) (node (lf 52232909905947) (lf 1103512761596231716) (lf 52232909905947) (lf 52232909905947))) (node (node (lf 106507) (lf 3293511) (lf 107763548586026) (lf 106507)) (node (lf 15503581351) (lf 1035944471588290644) (lf 15503581351) (lf 15503581351)) (node (lf 13624713411) (lf 105565330604086) (lf 13624713411) (lf 13624713411)) (node (lf 1153045214564942032) (lf 828750301493461000) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 5570224147) (lf 117656804573195) (lf 122059347443786) (lf 5570224147)) (node (lf 3288719403) (lf 8486313005409049673752) (lf 3288719403) (lf 3288719403)) (node (lf 128107132035271) (lf 9150566950839874437184) (lf 128107132035271) (lf 128107132035271)) (node (lf 136355080093896) (lf 91268860657676) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 18143619768329) (lf 98967589650443) (lf 18143619768329) (lf 18143619768329)) (node (lf 1499191) (lf 900819985864507420) (lf 1499191) (lf 1499191)) (node (lf 1513254010252492816) (lf 1103463281693196296) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1153058410315284712) (lf 84672461881366) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 1597603) (lf 3277089) (lf 909828290536620064) (lf 1597603)) (node (lf 123705863905425) (lf 12482723847) (lf 123705863905425) (lf 123705863905425)) (node (lf 106115691405471) (lf 15436447846) (lf 106115691405471) (lf 106115691405471)) (node (lf 999919527894007962) (lf 134703329247300) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 774698310208405636) (lf 3440987) (lf 122057602613296) (lf 774698310208405636)) (node (lf 11879620745) (lf 1117012563684425818) (lf 11879620745) (lf 11879620745)) (node (lf 112713432342661) (lf 1053965470321606710) (lf 112713432342661) (lf 112713432342661)) (node (lf 811077) (lf 12349145096) (lf 811077) (lf 811077))) (node (node (lf 46731190542357) (lf 900803497418096664) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040452263) (lf 9150449835259330035736) (lf 16040452263) (lf 16040452263)) (node (lf 113813212455107) (lf 123158724870216) (lf 113813212455107) (lf 113813212455107)) (node (lf 16040943791) (lf 8560181039900245147660) (lf 16040943791) (lf 16040943791))) (node (node (lf 828746454143238280) (lf 1409163) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 135802505322647) (lf 1116994970222805020) (lf 135802505322647) (lf 135802505322647)) (node (lf 5839167571) (lf 134702523580428) (lf 5839167571) (lf 5839167571)) (node (lf 16577847519) (lf 936849887629803542) (lf 16577847519) (lf 16577847519)))) (node (node (node (lf 13221568645) (lf 3260721) (lf 891813892295540772) (lf 13221568645)) (node (lf 11208532131) (lf 981890281211904064) (lf 11208532131) (lf 11208532131)) (node (lf 35738356162593) (lf 8043645206227906461748) (lf 35738356162593) (lf 35738356162593)) (node (lf 12913153249393488019486) (lf 1103509465343000646) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 1695879) (lf 3457383) (lf 13557497930) (lf 1695879)) (node (lf 10994520702000933650442) (lf 16643981319) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 98531217785703672605851654) (lf 8265096210403906191418) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108203214782563847118798886) (lf 8560226073697495678984) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 954846693886673028) (lf 98959536390155) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 864788446912544912) (lf 119856968712216) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 121509793849541) (lf 117661971955796) (lf 121509793849541) (lf 121509793849541)) (node (lf 2023603) (lf 828750302298767380) (lf 2023603) (lf 2023603))) (node (node (lf 981886983751221386) (lf 954862082686615563) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 136901614297241) (lf 116561923440668) (lf 136901614297241) (lf 136901614297241)) (node (lf 186922681647124) (lf 16442884116) (lf 186922681647124) (lf 186922681647124)) (node (lf 3187075) (lf 127553416003606) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1630343) (lf 3522875) (lf 7305766428382346068006) (lf 1630343)) (node (lf 12148121765) (lf 13422362635) (lf 12148121765) (lf 12148121765)) (node (lf 106115288670369) (lf 9150548929844295155764) (lf 106115288670369) (lf 106115288670369)) (node (lf 14967038159) (lf 828743704423596040) (lf 14967038159) (lf 14967038159))) (node (node (lf 9731940489) (lf 3424633) (lf 108864805060676) (lf 9731940489)) (node (lf 8633913991695749628042) (lf 10200776728) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8486466157489704943750) (lf 136351925076026) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870068535266394310) (lf 828747003226963980) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 87421443301523) (lf 116553869918219) (lf 87421443301523) (lf 87421443301523)) (node (lf 6863008549520194945170) (lf 15704883228) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 7449731147) (lf 126458199326806) (lf 7449731147) (lf 7449731147)) (node (lf 16712130791) (lf 12349243412) (lf 16712130791) (lf 16712130791))) (node (node (lf 4228112411) (lf 864791193341919286) (lf 4228112411) (lf 4228112411)) (node (lf 1414164371814563866) (lf 1117012562409111580) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 12618104422856248672326) (lf 1103509462390210586) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3195149) (lf 828755800259641370) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1138821) (lf 3522841) (lf 7453223284083444187168) (lf 1138821)) (node (lf 53328528777241) (lf 864793392365174842) (lf 53328528777241) (lf 53328528777241)) (node (lf 12685058221) (lf 12886310976) (lf 12685058221) (lf 12685058221)) (node (lf 1558297154224209946) (lf 1103509463195516966) (lf 1558297154224209946) (lf 1558297154224209946))) (node (node (lf 1155211) (lf 3178833) (lf 8560181056392919564330) (lf 1155211)) (node (lf 8486322024707295297670) (lf 981902375571374166) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14161600707) (lf 13691699254) (lf 14161600707) (lf 14161600707)) (node (lf 1153045214564843680) (lf 90169080578056) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 14161191059) (lf 136348502523915) (lf 130855843250256) (lf 14161191059)) (node (lf 3154468903) (lf 100065759117336) (lf 3154468903) (lf 3154468903)) (node (lf 114912455598217) (lf 126456722931776) (lf 114912455598217) (lf 114912455598217)) (node (lf 129207851638955) (lf 8560054939110678544396) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1261025489527668744) (lf 102266125246522) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 11437512784544503578646) (lf 1008906378532012060) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123709085573321) (lf 1103472077786349576) (lf 123709085573321) (lf 123709085573321)) (node (lf 1153058410180968632) (lf 7231844335302459260950) (lf 1153058410180968632) (lf 1153058410180968632)))) (node (node (node (lf 1409359877) (lf 3162407) (lf 107762877497376) (lf 1409359877)) (node (lf 1008894837821472912) (lf 1116994970222804999) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12953575607) (lf 7084369478396991160372) (lf 12953575607) (lf 12953575607)) (node (lf 15101305045) (lf 2007224) (lf 15101305045) (lf 15101305045))) (node (node (lf 647215) (lf 3211615) (lf 909831590682116158) (lf 647215)) (node (lf 15637717129) (lf 1117015861950873696) (lf 15637717129) (lf 15637717129)) (node (lf 7822338331541218279556) (lf 15704965174) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 860197) (lf 104462731952136) (lf 860197) (lf 860197))) (node (node (lf 46732801122309) (lf 963853892201398296) (lf 46732801122309) (lf 46732801122309)) (node (lf 1369129474381430800) (lf 1117004867975446552) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 129206375243971) (lf 128657089200212) (lf 129206375243971) (lf 129206375243971)) (node (lf 974931) (lf 127552744914956) (lf 974931) (lf 974931))) (node (node (lf 50029859676187) (lf 819754091852234763) (lf 50029859676187) (lf 50029859676187)) (node (lf 9076653869361651925142) (lf 981890277923356700) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14430150867) (lf 1103509461450686476) (lf 14430150867) (lf 14430150867)) (node (lf 140753999085790) (lf 7305793441184017317910) (lf 140753999085790) (lf 140753999085790)))) (node (node (node (lf 11074183301) (lf 3391797) (lf 8560181053094384680996) (lf 11074183301)) (node (lf 11476983971) (lf 12885426187) (lf 11476983971) (lf 11476983971)) (node (lf 1441187619047604256) (lf 9150449850652492824628) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15101321435) (lf 1103509466014089296) (lf 15101321435) (lf 15101321435))) (node (node (lf 7600842271574581133446) (lf 3342697) (lf 14899675230) (lf 7600842271574581133446)) (node (lf 102816082665643) (lf 94568200765464) (lf 102816082665643) (lf 102816082665643)) (node (lf 127007083520195) (lf 117660227125306) (lf 127007083520195) (lf 127007083520195)) (node (lf 135805726957799) (lf 8781650052977196253192) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 954862087250813060) (lf 100064886702108) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 3557187619) (lf 123155503644696) (lf 3557187619) (lf 3557187619)) (node (lf 121510062301325) (lf 9150566961834990714964) (lf 121510062301325) (lf 121510062301325)) (node (lf 1108019663920054450) (lf 8560009907512451268628) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 15944730714125) (lf 981883680853491723) (lf 15944730714125) (lf 15944730714125)) (node (lf 12416622745) (lf 981901273039798300) (lf 12416622745) (lf 12416622745)) (node (lf 117112149942421) (lf 1103469879702585366) (lf 117112149942421) (lf 117112149942421)) (node (lf 3318163) (lf 7010483408616565243930) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9739988966106397196292) (lf 3277119) (lf 7453376409769309945894) (lf 9739988966106397196292)) (node (lf 810742502000967812) (lf 116561923440651) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 9445602264933595545776) (lf 9150593965840568942644) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 53332689952801) (lf 6051207670890045292552) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 10805715081) (lf 3539321) (lf 8560226106682844512324) (lf 10805715081)) (node (lf 103915460059301) (lf 112161730002968) (lf 103915460059301) (lf 103915460059301)) (node (lf 40136939708425) (lf 128656552230976) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266164902) (lf 84671790792716) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 118208171548823) (lf 119852807454731) (lf 118208171548823) (lf 118208171548823)) (node (lf 169328347856916) (lf 864790088797028380) (lf 169328347856916) (lf 169328347856916)) (node (lf 14027448519) (lf 9150593986731289870426) (lf 14027448519) (lf 14027448519)) (node (lf 2023639) (lf 107762072190996) (lf 2023639) (lf 2023639))) (node (node (lf 6375858207) (lf 954863185621057590) (lf 6375858207) (lf 6375858207)) (node (lf 103916399648923) (lf 1117015860944044060) (lf 103916399648923) (lf 103916399648923)) (node (lf 122609976631495) (lf 16442982432) (lf 122609976631495) (lf 122609976631495)) (node (lf 3162383) (lf 96767358402586) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1204359) (lf 3277083) (lf 91270202834976) (lf 1204359)) (node (lf 53330676293649) (lf 963872583899070522) (lf 53330676293649) (lf 53330676293649)) (node (lf 35738356244527) (lf 1671340) (lf 35738356244527) (lf 35738356244527)) (node (lf 121510733373595) (lf 16443064362) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 1155085) (lf 3424597) (lf 12349472816) (lf 1155085)) (node (lf 15637733541) (lf 128657222885462) (lf 15637733541) (lf 15637733541)) (node (lf 8338874188302428700867) (lf 1053958873251741750) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6913024067) (lf 8191102041038283653128) (lf 6913024067) (lf 6913024067))) (node (node (lf 12013756563) (lf 94568201674776) (lf 12013756563) (lf 12013756563)) (node (lf 11879702699) (lf 8264979098121896673304) (lf 11879702699) (lf 11879702699)) (node (lf 8560226109437932765320) (lf 1117004871196672072) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 129207784521898) (lf 891813890684928012) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 88520954929289) (lf 116559776374868) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015777091735) (lf 864793387331960860) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709085524113) (lf 1103486371437723656) (lf 123709085524113) (lf 123709085524113)) (node (lf 2007261) (lf 90170020102166) (lf 2007261) (lf 2007261)))) (node (node (node (lf 2483134469) (lf 3309863) (lf 8560199065293870940192) (lf 2483134469)) (node (lf 1008911880453030032) (lf 900825487650652224) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 105015911309471) (lf 7822257255745224917044) (lf 105015911309471) (lf 105015911309471)) (node (lf 1826911) (lf 16443228222) (lf 1826911) (lf 1826911))) (node (node (lf 1302673) (lf 3375457) (lf 891820490707484740) (lf 1302673)) (node (lf 15637880969) (lf 15435874315) (lf 15637880969) (lf 15637880969)) (node (lf 954875284611965060) (lf 105565599039546) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1892455) (lf 107761266884616) (lf 1892455) (lf 1892455))) (node (node (lf 99516071190675) (lf 1008889885857349643) (lf 99516071190675) (lf 99516071190675)) (node (lf 167130062790672) (lf 1053958871238475800) (lf 167130062790672) (lf 167130062790672)) (node (lf 129207314768067) (lf 14631403610) (lf 129207314768067) (lf 129207314768067)) (node (lf 679987) (lf 5903651739295679725588) (lf 679987) (lf 679987))) (node (node (lf 85232590831888008332066826) (lf 837768496066019380) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115288719541) (lf 1116998268757737500) (lf 106115288719541) (lf 106115288719541)) (node (lf 14698602707) (lf 1103473178103300116) (lf 14698602707) (lf 14698602707)) (node (lf 135255903944894) (lf 7674737329858134196246) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 1105927) (lf 3359031) (lf 7305703377987562766374) (lf 1105927)) (node (lf 15235113123) (lf 112163608911944) (lf 15235113123) (lf 15235113123)) (node (lf 106115691389105) (lf 13691682868) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025162911) (lf 16443621486) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 3288473613) (lf 3359091) (lf 107764890763326) (lf 3288473613)) (node (lf 129205167038635) (lf 900803493189877784) (lf 129205167038635) (lf 129205167038635)) (node (lf 118211393151171) (lf 119859250413626) (lf 118211393151171) (lf 118211393151171)) (node (lf 128108608413863) (lf 81373255860236) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 47832447000599) (lf 105557411463179) (lf 47832447000599) (lf 47832447000599)) (node (lf 12550840499) (lf 15704719384) (lf 12550840499) (lf 12550840499)) (node (lf 990904631520952460) (lf 126458065109076) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2023543) (lf 828755799856988180) (lf 2023543) (lf 2023543))) (node (node (lf 1279038238836817932) (lf 12080701492) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 16711688377) (lf 14227767324) (lf 16711688377) (lf 16711688377)) (node (lf 1098995421161226388) (lf 134702523662358) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3383707) (lf 828752501724708890) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9740205143287027277830) (lf 3408193) (lf 114360350015526) (lf 9740205143287027277830)) (node (lf 56628540203047) (lf 1671303) (lf 56628540203047) (lf 56628540203047)) (node (lf 9445602263833815416992) (lf 7084387493895012302902) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 193520556703776) (lf 7305586267904576503816) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 14027071633) (lf 3383707) (lf 111063962566726) (lf 14027071633)) (node (lf 97318390243469) (lf 128654404419608) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729796874309) (lf 1053958873922830400) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274569) (lf 7010483400919983849484) (lf 7047274569) (lf 7047274569))) (node (node (lf 6715326495144419672198) (lf 126452897726492) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 99517816152213) (lf 981883680853491740) (lf 99517816152213) (lf 99517816152213)) (node (lf 14966972619) (lf 136354072559706) (lf 14966972619) (lf 14966972619)) (node (lf 16577650871) (lf 122055723565076) (lf 16577650871) (lf 16577650871))) (node (node (lf 14966595743) (lf 981884780365135883) (lf 14966595743) (lf 14966595743)) (node (lf 105015911211163) (lf 16643981340) (lf 105015911211163) (lf 105015911211163)) (node (lf 135804116066455) (lf 134702523777060) (lf 135804116066455) (lf 135804116066455)) (node (lf 3293455) (lf 12349292570) (lf 3293455) (lf 3293455)))))) (node (node (node (node (node (lf 286725) (lf 3227927) (lf 107762474844186) (lf 286725)) (node (lf 14966579351) (lf 128655075369014) (lf 14966579351) (lf 14966579351)) (node (lf 846779546229620890) (lf 1116991675178090548) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1108007568553853078) (lf 16443015204) (lf 1108007568553853078) (lf 1108007568553853078))) (node (node (lf 13490135177) (lf 3342661) (lf 891813892698193962) (lf 13490135177)) (node (lf 12282290339) (lf 963886874261880843) (lf 12282290339) (lf 12282290339)) (node (lf 6644359235) (lf 9150422830154240180278) (lf 6644359235) (lf 6644359235)) (node (lf 141302345490593) (lf 7305604282303086018568) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 1812111379) (lf 100064618266635) (lf 127556637229126) (lf 1812111379)) (node (lf 846773498580123788) (lf 7379508360984463310872) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 114912455614661) (lf 117660629778496) (lf 114912455614661) (lf 114912455614661)) (node (lf 16712016103) (lf 90169349013516) (lf 16712016103) (lf 16712016103))) (node (node (lf 1253401) (lf 136348502523932) (lf 1253401) (lf 1253401)) (node (lf 9002839869819446395028) (lf 1116991671687872540) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1712209) (lf 136354877866086) (lf 1712209) (lf 1712209)) (node (lf 25233924200) (lf 7010456384819777716246) (lf 25233924200) (lf 25233924200)))) (node (node (node (lf 1597579) (lf 3490077) (lf 855785095008075808) (lf 1597579)) (node (lf 123705863954585) (lf 1008908580441292858) (lf 123705863954585) (lf 123705863954585)) (node (lf 11732412989545260630046) (lf 14631141466) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 999920078253867162) (lf 16443113520) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 112709673787525) (lf 3490135) (lf 108863462883376) (lf 112709673787525)) (node (lf 15637880999) (lf 14630469639) (lf 15637880999) (lf 15637880999)) (node (lf 117111478853827) (lf 9150548930943806783542) (lf 117111478853827) (lf 117111478853827)) (node (lf 15772442787) (lf 882806691161735176) (lf 15772442787) (lf 15772442787))) (node (node (lf 46732801122323) (lf 837753102903230488) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819226795) (lf 7896071238244798824472) (lf 12819226795) (lf 12819226795)) (node (lf 50033081278531) (lf 117661166649416) (lf 50033081278531) (lf 50033081278531)) (node (lf 131407411994831) (lf 8191210129628363997196) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 6789122479188201341064) (lf 15704883339) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 100617327796375) (lf 1035930175722176540) (lf 100617327796375) (lf 100617327796375)) (node (lf 1008921229322158224) (lf 16442785800) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 17248936159) (lf 96767089967126) (lf 17248936159) (lf 17248936159)))) (node (node (node (lf 9463472261) (lf 3178801) (lf 91270471270436) (lf 9463472261)) (node (lf 2886000675) (lf 963875879145439243) (lf 2886000675) (lf 2886000675)) (node (lf 12819292319) (lf 7379562419573154644020) (lf 12819292319) (lf 12819292319)) (node (lf 53332690001951) (lf 1103509465208782916) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 1695883) (lf 3539297) (lf 13289062470) (lf 1695883)) (node (lf 1044936280432230536) (lf 1916939) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 56630151028807) (lf 13691732026) (lf 56630151028807) (lf 56630151028807)) (node (lf 61029808136231) (lf 8560181037701221892104) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 117110136316053) (lf 11542953995) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879686289) (lf 117657945423896) (lf 11879686289) (lf 11879686289)) (node (lf 114912724082885) (lf 136355146989688) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007219) (lf 84672327663636) (lf 2007219) (lf 2007219))) (node (node (lf 837756402512576650) (lf 112162266734644) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 136902151184567) (lf 128656282812444) (lf 136902151184567) (lf 136902151184567)) (node (lf 8043744303020015894674) (lf 1103489670777962516) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17249018049) (lf 114359276273686) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1122439) (lf 3391803) (lf 12349390886) (lf 1122439)) (node (lf 1315079680977813508) (lf 128656283328584) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 106115557171377) (lf 1053958873117524020) (lf 106115557171377) (lf 106115557171377)) (node (lf 122610245099679) (lf 7305541231908302716936) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 3288604689) (lf 3252619) (lf 114361960628286) (lf 3288604689)) (node (lf 8633859947400709554314) (lf 1008889885857382424) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8486430125394151096454) (lf 126456320278586) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805726941351) (lf 6051225687487578062860) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 84023517546404981246148614) (lf 13690437643) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12282388627) (lf 13691617308) (lf 12282388627) (lf 12282388627)) (node (lf 7449747535) (lf 1053965472469090390) (lf 7449747535) (lf 7449747535)) (node (lf 7986798647) (lf 855785094202769428) (lf 7986798647) (lf 7986798647))) (node (node (lf 4228128799) (lf 837769590141796363) (lf 4228128799) (lf 4228128799)) (node (lf 34638576050203) (lf 1117010363385823260) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232641470487) (lf 134702523695130) (lf 52232641470487) (lf 52232641470487)) (node (lf 3293449) (lf 91269800181786) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 548883) (lf 3408153) (lf 8560181047596826542106) (lf 548883)) (node (lf 35736342749213) (lf 1116992772475125814) (lf 35736342749213) (lf 35736342749213)) (node (lf 12685107373) (lf 12483657786) (lf 12685107373) (lf 12685107373)) (node (lf 52232909840411) (lf 1103489671985922086) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 221195) (lf 3408201) (lf 7453376411968333201450) (lf 221195)) (node (lf 15503646887) (lf 128657088217099) (lf 15503646887) (lf 15503646887)) (node (lf 14161584323) (lf 9150449851752004452406) (lf 14161584323) (lf 14161584323)) (node (lf 1013431976714698912) (lf 7305631303900850290696) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 10134659219) (lf 119855827861515) (lf 127556905664586) (lf 10134659219)) (node (lf 3288719399) (lf 1053941279052169240) (lf 3288719399) (lf 3288719399)) (node (lf 114912455614601) (lf 1053965470992695360) (lf 114912455614601) (lf 114912455614601)) (node (lf 131407411962059) (lf 828755799320117260) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 18143619751945) (lf 98967590363188) (lf 18143619751945) (lf 18143619751945)) (node (lf 30239992635415) (lf 112162400288796) (lf 30239992635415) (lf 30239992635415)) (node (lf 1513262256791027728) (lf 1103464381204840456) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 9445854497302812360888) (lf 8559982887014198624278) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 7158066364012550996100) (lf 3195173) (lf 936849888300892192) (lf 7158066364012550996100)) (node (lf 123708011454617) (lf 12483354682) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953575611) (lf 1917100) (lf 12953575611) (lf 12953575611)) (node (lf 15101305051) (lf 134703463465030) (lf 15101305051) (lf 15101305051))) (node (node (lf 918813498284261508) (lf 3490139) (lf 127555160834096) (lf 918813498284261508)) (node (lf 15637815461) (lf 1035951068658057312) (lf 15637815461) (lf 15637815461)) (node (lf 117111478853765) (lf 123157516910646) (lf 117111478853765) (lf 117111478853765)) (node (lf 811045) (lf 999900281473581064) (lf 811045) (lf 811045))) (node (node (lf 46732801155093) (lf 112160387686424) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040583343) (lf 1053952274168610840) (lf 16040583343) (lf 16040583343)) (node (lf 120410416455883) (lf 126457259802696) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040911055) (lf 111060070252556) (lf 16040911055) (lf 16040911055))) (node (node (lf 828750302635278472) (lf 136350985674872) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 135801968320663) (lf 900825483422728220) (lf 135801968320663) (lf 135801968320663)) (node (lf 6107603027) (lf 1103490769752735756) (lf 6107603027) (lf 6107603027)) (node (lf 16577847487) (lf 12349259798) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 10000375941) (lf 3309873) (lf 1044936279626416164) (lf 10000375941)) (node (lf 11476967587) (lf 1008911878707740736) (lf 11476967587) (lf 11476967587)) (node (lf 175926223028272) (lf 8265006135112823734324) (lf 175926223028272) (lf 175926223028272)) (node (lf 12913148743045081579550) (lf 16443326538) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 1433759) (lf 3178857) (lf 1044946176573243466) (lf 1433759)) (node (lf 1342097980609806346) (lf 16644104312) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 98531217821735768159698950) (lf 116560715481146) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 108203214755541699262988326) (lf 122054918258696) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 954862087250813074) (lf 98965375057948) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1466419) (lf 9150566928849641881624) (lf 1466419) (lf 1466419)) (node (lf 112713566560397) (lf 9150548947436481200212) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859795) (lf 7010483405318030360596) (lf 1859795) (lf 1859795))) (node (node (lf 8043618172539877081226) (lf 963869285364187188) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953526453) (lf 126457528238108) (lf 12953526453) (lf 12953526453)) (node (lf 1531270608053633044) (lf 1103503964429336596) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3195139) (lf 6051252716781923729434) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1122313) (lf 3162431) (lf 104464745218086) (lf 1122313)) (node (lf 11611185285) (lf 13422911560) (lf 11611185285) (lf 11611185285)) (node (lf 141300197695649) (lf 119858847760436) (lf 141300197695649) (lf 141300197695649)) (node (lf 14967038111) (lf 81372987424776) (lf 14967038111) (lf 14967038111))) (node (node (lf 10805715085) (lf 3449251) (lf 8191246189211708604484) (lf 10805715085)) (node (lf 97318390292645) (lf 1116976278524887064) (lf 97318390292645) (lf 97318390292645)) (node (lf 1646665) (lf 8043681241621995257920) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266394278) (lf 7010456379322219577356) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 100615582834835) (lf 117656804573212) (lf 100615582834835) (lf 100615582834835)) (node (lf 1482805) (lf 1409052) (lf 1482805) (lf 1482805)) (node (lf 6375989319) (lf 15705227350) (lf 6375989319) (lf 6375989319)) (node (lf 16712130775) (lf 999900282278887444) (lf 16712130775) (lf 16712130775))) (node (node (lf 6375596059) (lf 900819990092513334) (lf 6375596059) (lf 6375596059)) (node (lf 1414162721943142426) (lf 1035951066443415580) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12618104422856248672278) (lf 1103472079396962336) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3244301) (lf 7453250302382673575962) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204357) (lf 3162395) (lf 90170691190816) (lf 1204357)) (node (lf 53328528777233) (lf 900822189115768890) (lf 53328528777233) (lf 53328528777233)) (node (lf 864795044787683500) (lf 1116998272247857216) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 1558295504352788506) (lf 1103512761730449446) (lf 1558295504352788506) (lf 1558295504352788506))) (node (node (lf 1269899) (lf 3342673) (lf 127554758180906) (lf 1269899)) (node (lf 11879637157) (lf 1008923973335646294) (lf 11879637157) (lf 11879637157)) (node (lf 15235342531) (lf 1117004869988712502) (lf 15235342531) (lf 15235342531)) (node (lf 1153045214430625952) (lf 6272640657369000624136) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 10403111059) (lf 83571943637016) (lf 127558247841886) (lf 10403111059)) (node (lf 4228243499) (lf 9150404799263056248856) (lf 4228243499) (lf 4228243499)) (node (lf 128106595131529) (lf 15705047104) (lf 128106595131529) (lf 128106595131529)) (node (lf 130857656139978) (lf 7305703363693911605260) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 88520954929301) (lf 105564660129856) (lf 88520954929301) (lf 88520954929301)) (node (lf 11437512780695877238806) (lf 1035927976698888220) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123709085556937) (lf 1103473177297993736) (lf 123709085556937) (lf 123709085556937)) (node (lf 2105589) (lf 7305631311597431685142) (lf 2105589) (lf 2105589)))) (node (node (node (lf 2483101701) (lf 3211559) (lf 8560172043696106668064) (lf 2483101701)) (node (lf 1008911880453079192) (lf 1116994971229945914) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12953575599) (lf 100067638165556) (lf 12953575599) (lf 12953575599)) (node (lf 15101305037) (lf 134705074077790) (lf 15101305037) (lf 15101305037))) (node (node (lf 81605370723245044590002182) (lf 3277151) (lf 12752191550) (lf 81605370723245044590002182)) (node (lf 12416589961) (lf 1117015862219309152) (lf 12416589961) (lf 12416589961)) (node (lf 918844288368394372) (lf 136351656640566) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7046996005) (lf 8191210127429340741640) (lf 7046996005) (lf 7046996005))) (node (node (lf 83417800140907063963435012) (lf 981868290710913048) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 167129056133136) (lf 8043735262827291246616) (lf 167129056133136) (lf 167129056133136)) (node (lf 129207314784459) (lf 14228750420) (lf 129207314784459) (lf 129207314784459)) (node (lf 974899) (lf 828744804740546580) (lf 974899) (lf 974899))) (node (node (lf 32437539397651) (lf 819754097556504628) (lf 32437539397651) (lf 32437539397651)) (node (lf 9076626847213796245654) (lf 1035933474257109020) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14698586323) (lf 1103464382010146836) (lf 14698586323) (lf 14698586323)) (node (lf 140753999085758) (lf 107762206408726) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 13221666949) (lf 3424565) (lf 114360215797796) (lf 13221666949)) (node (lf 12013854883) (lf 1116998268757737479) (lf 12013854883) (lf 12013854883)) (node (lf 175926222913568) (lf 8043681235024925491252) (lf 175926222913568) (lf 175926222913568)) (node (lf 123710025195679) (lf 1103512764549021776) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 1187857) (lf 3285391) (lf 15570763880) (lf 1187857)) (node (lf 129204361732267) (lf 819738698689249304) (lf 129204361732267) (lf 129204361732267)) (node (lf 118211393167559) (lf 9150548933142830039098) (lf 118211393167559) (lf 118211393167559)) (node (lf 131407277777095) (lf 6051198665889813790732) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1237015) (lf 102263641554972) (lf 1237015) (lf 1237015)) (node (lf 3557187603) (lf 9150593950447406153752) (lf 3557187603) (lf 3557187603)) (node (lf 990906280989769924) (lf 1053965472334872660) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2040053) (lf 828752501322055700) (lf 2040053) (lf 2040053))) (node (node (lf 18143888187405) (lf 1008905281637974068) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711622837) (lf 1008922871206674460) (lf 16711622837) (lf 16711622837)) (node (lf 121510330671253) (lf 1103472078725873686) (lf 121510330671253) (lf 121510330671253)) (node (lf 3449251) (lf 7305631313796454940698) (lf 3449251) (lf 3449251)))) (node (node (node (lf 79791760533807327459983364) (lf 3309887) (lf 7674737338654227218470) (lf 79791760533807327459983364)) (node (lf 1368103) (lf 117661435486294) (lf 1368103) (lf 1368103)) (node (lf 9445602264933595545760) (lf 126455917625396) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 193520556818512) (lf 6124994647185017716744) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 11879456905) (lf 3187075) (lf 122058944790596) (lf 11879456905)) (node (lf 95119232770189) (lf 954857689203769368) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729796874311) (lf 13691781184) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076870067985174806694) (lf 8781343810401557757964) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 118209782161559) (lf 119856096296988) (lf 118209782161559) (lf 118209782161559)) (node (lf 1387137825643986964) (lf 900818886352863260) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14966989007) (lf 126458467762266) (lf 14966989007) (lf 14966989007)) (node (lf 2023607) (lf 108861583835156) (lf 2023607) (lf 2023607))) (node (node (lf 10805829787) (lf 954863182198259723) (lf 10805829787) (lf 10805829787)) (node (lf 103916399583387) (lf 128658296324124) (lf 103916399583387) (lf 103916399583387)) (node (lf 122609976631447) (lf 1103509462792863776) (lf 122609976631447) (lf 122609976631447)) (node (lf 3211535) (lf 855785094605422618) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1335431) (lf 3293467) (lf 828755800662294560) (lf 1335431)) (node (lf 87045020344130017658339344) (lf 963872580610506763) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 35738356244511) (lf 136353133461624) (lf 35738356244511) (lf 35738356244511)) (node (lf 122610245066955) (lf 1103509463463952426) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 9887580933094851559428) (lf 3490133) (lf 7305766433879904206896) (lf 9887580933094851559428)) (node (lf 12416589991) (lf 14362402902) (lf 12416589991) (lf 12416589991)) (node (lf 1613893) (lf 116560447045686) (lf 1613893) (lf 1613893)) (node (lf 15772475619) (lf 7305676339897124077576) (lf 15772475619) (lf 15772475619))) (node (node (lf 14161240211) (lf 810731504870522904) (lf 14161240211) (lf 14161240211)) (node (lf 11879702695) (lf 1053944577587101720) (lf 11879702695) (lf 11879702695)) (node (lf 1044945627757707400) (lf 8265096218100487585864) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1071985919098699946) (lf 12349177868) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 101715631349911) (lf 116559775957003) (lf 101715631349911) (lf 101715631349911)) (node (lf 101717107859607) (lf 112162668757020) (lf 101717107859607) (lf 101717107859607)) (node (lf 1008921229322191048) (lf 1103489669972656136) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2007229) (lf 7305658333195195957270) (lf 2007229) (lf 2007229)))) (node (node (node (lf 4630618117) (lf 3162411) (lf 114359947362336) (lf 4630618117)) (node (lf 1335331) (lf 112163072073792) (lf 1335331) (lf 1335331)) (node (lf 12819325111) (lf 8043618184630142189620) (lf 12819325111) (lf 12819325111)) (node (lf 53332690034775) (lf 1103509464806129726) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 1433745) (lf 3408225) (lf 936856486981271620) (lf 1433745)) (node (lf 828759099600830600) (lf 15436177510) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1630279) (lf 9150449853951027707962) (lf 1630279) (lf 1630279)) (node (lf 61029942616135) (lf 8560172030501967134728) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 117108257235091) (lf 1035911486239457304) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879702701) (lf 116558433779736) (lf 11879702701) (lf 11879702701)) (node (lf 8043708269824413548682) (lf 1117012568046501978) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1666396739890462770) (lf 6051225691885624573972) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 85232590957989897410068490) (lf 864790093561856052) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12416639157) (lf 963880277192015900) (lf 12416639157) (lf 12416639157)) (node (lf 14430134467) (lf 1103475377126588436) (lf 14430134467) (lf 14430134467)) (node (lf 2105593) (lf 108861718052886) (lf 2105593) (lf 2105593)))) (node (node (node (lf 73735) (lf 3408183) (lf 96768163708966) (lf 73735)) (node (lf 8338730055520019054755) (lf 954873081225707592) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115691389089) (lf 1117004869854494772) (lf 106115691389089) (lf 106115691389089)) (node (lf 15101321423) (lf 1103509466953613406) (lf 15101321423) (lf 15101321423))) (node (node (lf 5435957261) (lf 3391859) (lf 7453376422963449479230) (lf 5435957261)) (node (lf 129204361715875) (lf 112160386809880) (lf 129204361715875) (lf 129204361715875)) (node (lf 127007486173379) (lf 9150566947541339553850) (lf 127007486173379) (lf 127007486173379)) (node (lf 131407143526599) (lf 5682272791614206427148) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 47832446984211) (lf 105562444922908) (lf 47832446984211) (lf 47832446984211)) (node (lf 12148170915) (lf 1117021360649863192) (lf 12148170915) (lf 12148170915)) (node (lf 990906280989720716) (lf 15705210964) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 8121147495) (lf 7453250299084138692628) (lf 8121147495) (lf 8121147495))) (node (node (lf 1279039888305586188) (lf 12080021515) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 136902151184537) (lf 1117009263874179100) (lf 136902151184537) (lf 136902151184537)) (node (lf 9003002017000365523092) (lf 1103489670912180246) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3178761) (lf 7453223280784909303834) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10268778629) (lf 3440961) (lf 122056931524646) (lf 10268778629)) (node (lf 10846928735012479320070) (lf 1671179) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1597507) (lf 7822257256844736544822) (lf 1597507) (lf 1597507)) (node (lf 123710025212113) (lf 82472499068936) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 14027202705) (lf 83571943604235) (lf 8560199086184591867974) (lf 14027202705)) (node (lf 103915728511117) (lf 11543969816) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535120437257) (lf 116561118134336) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500755017) (lf 7305631306099873546252) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 7895918115861830975622) (lf 15704580124) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 103916265447573) (lf 1008905279020367900) (lf 103916265447573) (lf 103916265447573)) (node (lf 16040714443) (lf 126458870415456) (lf 16040714443) (lf 16040714443)) (node (lf 2039929) (lf 127553281785876) (lf 2039929) (lf 2039929))) (node (node (lf 10671579287) (lf 981884783653765174) (lf 10671579287) (lf 10671579287)) (node (lf 102816351084699) (lf 819754099771097140) (lf 102816351084699) (lf 102816351084699)) (node (lf 1108007568553951430) (lf 1103486373316771876) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3195157) (lf 1044936278955327514) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 548869) (lf 3277079) (lf 7453376403172240179226) (lf 548869)) (node (lf 14966841503) (lf 12214919222) (lf 14966841503) (lf 14966841503)) (node (lf 855786745484361882) (lf 128655075672118) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 9076798001593970114710) (lf 1103503965503078436) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 7379382255801213173892) (lf 3162439) (lf 12349423658) (lf 7379382255801213173892)) (node (lf 15503515811) (lf 981901273039798283) (lf 15503515811) (lf 15503515811)) (node (lf 6644392003) (lf 918839889314185270) (lf 6644392003) (lf 6644392003)) (node (lf 123709890896033) (lf 7453178234893030866952) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1812127763) (lf 102263641554955) (lf 130855172161606) (lf 1812127763)) (node (lf 846771849111306380) (lf 8043591147639215128600) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128106595147973) (lf 9150548936441364922432) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257865) (lf 6272640659568023879692) (lf 15638257865) (lf 15638257865))) (node (node (lf 18143619768341) (lf 136348770959388) (lf 18143619768341) (lf 18143619768341)) (node (lf 9002857884217955877012) (lf 837769590141796380) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53331750412361) (lf 16644915320) (lf 53331750412361) (lf 53331750412361)) (node (lf 136905775456441) (lf 7305604289999667413014) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1335443) (lf 3522845) (lf 882806692772347936) (lf 1335443)) (node (lf 123708011454623) (lf 1035930177937129530) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691405495) (lf 15033794656) (lf 106115691405495) (lf 106115691405495)) (node (lf 999920078253801626) (lf 1103509463866605616) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 112711552868493) (lf 3359067) (lf 8560199074089963962416) (lf 112711552868493)) (node (lf 15637733513) (lf 14630871130) (lf 15637733513) (lf 15637733513)) (node (lf 117111747289283) (lf 119858981978166) (lf 117111747289283) (lf 117111747289283)) (node (lf 1053968771877191842) (lf 891813890416492552) (lf 1053968771877191842) (lf 1053968771877191842))) (node (node (lf 15944596496389) (lf 864774700399067160) (lf 15944596496389) (lf 15944596496389)) (node (lf 16040452267) (lf 1053947876122034200) (lf 16040452267) (lf 16040452267)) (node (lf 12175256455500754599946) (lf 8265123239698251857992) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 131407411994799) (lf 7674737324360576057356) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 720660063086346376) (lf 1409159) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 105015642742935) (lf 128655343173660) (lf 105015642742935) (lf 105015642742935)) (node (lf 1008921229187940496) (lf 1103509461182251016) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 17248936127) (lf 855785094336987158) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 10000343173) (lf 3211569) (lf 7453250307880231714852) (lf 10000343173)) (node (lf 3422871587) (lf 981890280943468608) (lf 3422871587) (lf 3422871587)) (node (lf 7084410014100092207262) (lf 918839889179967540) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 52232909938767) (lf 1103496271203270726) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 1302663) (lf 3391845) (lf 1044943977549987910) (lf 1302663)) (node (lf 1044936280432214152) (lf 1917067) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 56630687899719) (lf 1117004870257147962) (lf 56630687899719) (lf 56630687899719)) (node (lf 65427854647335) (lf 111059801817096) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 117110136283269) (lf 11543863324) (lf 117110136283269) (lf 117110136283269)) (node (lf 106114751766673) (lf 9150548914451132366872) (lf 106114751766673) (lf 106114751766673)) (node (lf 121510062301387) (lf 16644669560) (lf 121510062301387) (lf 121510062301387)) (node (lf 2023651) (lf 6051252713483388846100) (lf 2023651) (lf 2023651))) (node (node (lf 981871590588432522) (lf 112162266054667) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12416639129) (lf 13422362652) (lf 12416639129) (lf 12416639129)) (node (lf 1744981) (lf 1103490770289606676) (lf 1744981) (lf 1744981)) (node (lf 17248821441) (lf 8560226081394077073430) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1237127) (lf 3440955) (lf 999900283486847014) (lf 1237127)) (node (lf 11611185315) (lf 13422362631) (lf 11611185315) (lf 11611185315)) (node (lf 106115557171361) (lf 116560312827956) (lf 106115557171361) (lf 106115557171361)) (node (lf 14967070927) (lf 7453115184498247565320) (lf 14967070927) (lf 14967070927))) (node (node (lf 5436088337) (lf 3375481) (lf 127556100358206) (lf 5436088337)) (node (lf 8633913991695816810634) (lf 1035911484024258584) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 8486466154191170060422) (lf 15704997946) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407143297191) (lf 6125012663782550487052) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 84023517546408279848181766) (lf 13691346972) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12550824099) (lf 116559775957020) (lf 12550824099) (lf 12550824099)) (node (lf 5302214727) (lf 123159664394326) (lf 5302214727) (lf 5302214727)) (node (lf 7986667575) (lf 891813891221798932) (lf 7986667575) (lf 7986667575))) (node (node (lf 6375612447) (lf 837769595577647158) (lf 6375612447) (lf 6375612447)) (node (lf 1414164371814629418) (lf 1008926169741606940) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 47834326425623) (lf 1103489671180615706) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326217) (lf 8191102050933888303130) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424537) (lf 127553684439066) (lf 77978150488493595035746308)) (node (lf 53328528793625) (lf 864793392096739386) (lf 53328528793625) (lf 53328528793625)) (node (lf 12953559221) (lf 1116994973712973882) (lf 12953559221) (lf 12953559221)) (node (lf 1558297154224275530) (lf 1103490771497566246) (lf 1558297154224275530) (lf 1558297154224275530))) (node (node (lf 352267) (lf 3162443) (lf 7674737340853250474026) (lf 352267)) (node (lf 127005338427555) (lf 14228185172) (lf 127005338427555) (lf 127005338427555)) (node (lf 15235326147) (lf 8043681236124437119030) (lf 15235326147) (lf 15235326147)) (node (lf 1153045214564941984) (lf 87970057289736) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 10403094675) (lf 123154362793995) (lf 122059750096976) (lf 10403094675)) (node (lf 4228259887) (lf 98966247473176) (lf 4228259887) (lf 4228259887)) (node (lf 128106595147913) (lf 123158187999296) (lf 128106595147913) (lf 128106595147913)) (node (lf 131407411962027) (lf 7305676342096147333132) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1261025489527685140) (lf 100067101958198) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 34638307581975) (lf 954863182198259740) (lf 34638307581975) (lf 34638307581975)) (node (lf 114912858317001) (lf 1103466580228128776) (lf 114912858317001) (lf 114912858317001)) (node (lf 1153058410315284664) (lf 828750302432985110) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 1089541) (lf 3227941) (lf 12349341728) (lf 1089541)) (node (lf 123708011454609) (lf 12482723851) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115691372719) (lf 16644407416) (lf 106115691372719) (lf 106115691372719)) (node (lf 14832853205) (lf 134703731900490) (lf 14832853205) (lf 14832853205))) (node (node (lf 7527046280383705464964) (lf 3539291) (lf 130853695766576) (lf 7527046280383705464964)) (node (lf 12416491657) (lf 128657893941344) (lf 12416491657) (lf 12416491657)) (node (lf 117111747289221) (lf 9150593966940080570422) (lf 117111747289221) (lf 117111747289221)) (node (lf 6644342821) (lf 1044936277747367944) (lf 6644342821) (lf 6644342821))) (node (node (lf 29139004465157) (lf 954846692946640920) (lf 29139004465157) (lf 29139004465157)) (node (lf 8781505959783715651750) (lf 109961363914776) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 129206509478091) (lf 15705112648) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040911023) (lf 114358605185036) (lf 16040911023) (lf 16040911023))) (node (node (lf 828750302635262088) (lf 136350985707640) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 7010591510958326464662) (lf 954868679756480540) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5704933443) (lf 1103496267310956556) (lf 5704933443) (lf 5704933443)) (node (lf 16577716415) (lf 1044936278686892054) (lf 16577716415) (lf 16577716415)))) (node (node (node (lf 11074117765) (lf 3326257) (lf 7674737337554715590692) (lf 11074117765)) (node (lf 12013838499) (lf 1008911876090232843) (lf 12013838499) (lf 12013838499)) (node (lf 175926223028256) (lf 8486367063997741006900) (lf 175926223028256) (lf 175926223028256)) (node (lf 123710025195735) (lf 1103509465611436106) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 1695903) (lf 3228009) (lf 13960151120) (lf 1695903)) (node (lf 1342104577880973322) (lf 16643981323) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 113812943986883) (lf 9150539925943575281722) (lf 113812943986883) (lf 113812943986883)) (node (lf 131407277777123) (lf 127552476479496) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 7822230218758660702340) (lf 100064618266652) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3691421747) (lf 8486511163792654336024) (lf 3691421747) (lf 3691421747)) (node (lf 121510062301381) (lf 8265123246295321624660) (lf 121510062301381) (lf 121510062301381)) (node (lf 1859763) (lf 7453205263087864905748) (lf 1859763) (lf 1859763))) (node (node (lf 18143888236565) (lf 963869282075574283) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115288703129) (lf 15705145372) (lf 106115288703129) (lf 106115288703129)) (node (lf 186922681532436) (lf 1103509461987557396) (lf 186922681532436) (lf 186922681532436)) (node (lf 3227907) (lf 6272613645666841002010) (lf 3227907) (lf 3227907)))) (node (node (node (lf 40133852209157) (lf 3211583) (lf 7305793449980110340134) (lf 40133852209157)) (node (lf 12148056197) (lf 1117002667811340360) (lf 12148056197) (lf 12148056197)) (node (lf 141300197630113) (lf 9150566944242804670516) (lf 141300197630113) (lf 141300197630113)) (node (lf 8265145767599913156766) (lf 8559955857719852957704) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 11879456909) (lf 3473785) (lf 8560181070686570725444) (lf 11879456909)) (node (lf 103915728511147) (lf 810742501127651352) (lf 103915728511147) (lf 103915728511147)) (node (lf 44535120453701) (lf 109964048269376) (lf 44535120453701) (lf 44535120453701)) (node (lf 8781695141208057757862) (lf 7305604284502109274124) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 118207768879251) (lf 117653515763723) (lf 118207768879251) (lf 118207768879251)) (node (lf 29140480991253) (lf 819754091852234780) (lf 29140480991253) (lf 29140480991253)) (node (lf 7449731143) (lf 136353804124246) (lf 7449731143) (lf 7449731143)) (node (lf 16712130743) (lf 1044936278552674324) (lf 16712130743) (lf 16712130743))) (node (node (lf 4228112407) (lf 112162400952374) (lf 4228112407) (lf 4228112407)) (node (lf 105016045559979) (lf 128657893621788) (lf 105016045559979) (lf 105016045559979)) (node (lf 12618104419007622332438) (lf 134702523744288) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3260685) (lf 7305703371390492999706) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1335429) (lf 3195163) (lf 8191093047033168429088) (lf 1335429)) (node (lf 53330676293661) (lf 954865384644313146) (lf 53330676293661) (lf 53330676293661)) (node (lf 1564735) (lf 13423181896) (lf 1564735) (lf 1564735)) (node (lf 122610379350219) (lf 134702523826218) (lf 122610379350219) (lf 122610379350219))) (node (node (lf 1400971) (lf 3375445) (lf 891813893100847152) (lf 1400971)) (node (lf 12416508069) (lf 1008923970718318603) (lf 12416508069) (lf 12416508069)) (node (lf 14161633475) (lf 8043735279319965663286) (lf 14161633475) (lf 14161633475)) (node (lf 1859683) (lf 7305658325498614562824) (lf 1859683) (lf 1859683))) (node (node (lf 12013723795) (lf 83564762955787) (lf 130857453863016) (lf 12013723795)) (node (lf 4228243495) (lf 7084387477402337886232) (lf 4228243495) (lf 4228243495)) (node (lf 1044949476249747652) (lf 136352327729216) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 130857656139946) (lf 96766418878476) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 84122774184073) (lf 13691617291) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107957911) (lf 12214255644) (lf 101717107957911) (lf 101717107957911)) (node (lf 114912724066449) (lf 1103478674856214536) (lf 114912724066449) (lf 114912724066449)) (node (lf 2105565) (lf 87970996813846) (lf 2105565) (lf 2105565)))) (node (node (node (lf 4630585349) (lf 3227943) (lf 108862389141536) (lf 4630585349)) (node (lf 1008911880453079184) (lf 1116994970222805003) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12953575583) (lf 9150404814656219037748) (lf 12953575583) (lf 12953575583)) (node (lf 14832804045) (lf 134705745166440) (lf 14832804045) (lf 14832804045))) (node (node (lf 1187979) (lf 3318163) (lf 999903583229689918) (lf 1187979)) (node (lf 15637881009) (lf 15435874311) (lf 15637881009) (lf 15637881009)) (node (lf 954873085387358340) (lf 7822284280641524072506) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 565285) (lf 7305793433487435923464) (lf 565285) (lf 565285))) (node (node (lf 83418980732527781374738436) (lf 981868287690473483) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1369129474381430800) (lf 8265096191712208519192) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 120410416439491) (lf 1117009269511618644) (lf 120410416439491) (lf 120410416439491)) (node (lf 811091) (lf 82473304375316) (lf 811091) (lf 811091))) (node (node (lf 50031738724379) (lf 837768495797583924) (lf 50031738724379) (lf 50031738724379)) (node (lf 9076653869361651826838) (lf 128655745875996) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14295916739) (lf 1103469879568367636) (lf 14295916739) (lf 14295916739)) (node (lf 140753998954686) (lf 8560172038198548529174) (lf 140753998954686) (lf 140753998954686)))) (node (node (node (lf 13221798021) (lf 3506485) (lf 122056797306916) (lf 13221798021)) (node (lf 15235080355) (lf 1116998269764829248) (lf 15235080355) (lf 15235080355)) (node (lf 106115691421881) (lf 109963242962996) (lf 106115691421881) (lf 106115691421881)) (node (lf 123710025162959) (lf 16443490398) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 1140957193) (lf 3309935) (lf 1044957171689521246) (lf 1140957193)) (node (lf 102815948431523) (lf 837753097467166744) (lf 102815948431523) (lf 102815948431523)) (node (lf 127007486189767) (lf 8265123232001670463546) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407277777063) (lf 828743704692031500) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 30238247673875) (lf 102258473926667) (lf 30238247673875) (lf 30238247673875)) (node (lf 3959873587) (lf 1053968766843273240) (lf 3959873587) (lf 3959873587)) (node (lf 936861435992506508) (lf 123159530176596) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2007253) (lf 90169885884436) (lf 2007253) (lf 2007253))) (node (node (lf 1279039888305635348) (lf 1035926879402246196) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 136901614280857) (lf 1035944469373550620) (lf 136901614280857) (lf 136901614280857)) (node (lf 1098999269653364932) (lf 1103473178237517846) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3514795) (lf 7453205266386399789082) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9740205138888510980100) (lf 3350935) (lf 108862791794726) (lf 9740205138888510980100)) (node (lf 30239724199971) (lf 119860458373131) (lf 30239724199971) (lf 30239724199971)) (node (lf 9445602264933595480224) (lf 15704948788) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 193520556818464) (lf 6493929528659879837704) (lf 193520556818464) (lf 193520556818464))) (node (node (lf 14026940553) (lf 3219847) (lf 127556503011396) (lf 14026940553)) (node (lf 103915460059277) (lf 981879286968041496) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535120453641) (lf 7896161332227578953792) (lf 44535120453641) (lf 44535120453641)) (node (lf 1908841) (lf 6051252709085342334988) (lf 1908841) (lf 1908841))) (node (node (lf 118209782145171) (lf 123154362794012) (lf 118209782145171) (lf 118209782145171)) (node (lf 169328347742228) (lf 954862082686615580) (lf 169328347742228) (lf 169328347742228)) (node (lf 16040730831) (lf 15705260122) (lf 16040730831) (lf 16040730831)) (node (lf 16577781975) (lf 8560181044298291658772) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805829783) (lf 963870384875814966) (lf 10805829783) (lf 10805829783)) (node (lf 105015911276715) (lf 15435874332) (lf 105015911276715) (lf 105015911276715)) (node (lf 118211661586583) (lf 1103473179177041956) (lf 118211661586583) (lf 118211661586583)) (node (lf 3244303) (lf 891813891624452122) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1597575) (lf 3375389) (lf 93469226123296) (lf 1597575)) (node (lf 87046200935750735069642768) (lf 981886982408585274) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 35738356211759) (lf 128657088938068) (lf 35738356211759) (lf 35738356211759)) (node (lf 122610245066907) (lf 134702523875376) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 9887580933094851559428) (lf 3539285) (lf 104465416306736) (lf 9887580933094851559428)) (node (lf 11879637129) (lf 1117010364392734806) (lf 11879637129) (lf 11879637129)) (node (lf 5704851525) (lf 9150539923744552026166) (lf 5704851525) (lf 5704851525)) (node (lf 15504007363) (lf 93467615510536) (lf 15504007363) (lf 15504007363))) (node (node (lf 7748434236364146507923) (lf 819738704125280280) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819243183) (lf 102264782405656) (lf 12819243183) (lf 12819243183)) (node (lf 1044949476249747592) (lf 116561655005256) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1957999) (lf 1044936278015803404) (lf 1957999) (lf 1957999))) (node (node (lf 88520954912905) (lf 116559776407636) (lf 88520954912905) (lf 88520954912905)) (node (lf 135802102669479) (lf 954865381221548060) (lf 135802102669479) (lf 135802102669479)) (node (lf 8265082710607389065360) (lf 1103490769484300296) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1810621) (lf 91269531746326) (lf 1810621) (lf 1810621)))) (node (node (node (lf 2483200005) (lf 3195179) (lf 122056528871456) (lf 2483200005)) (node (lf 2617548835) (lf 954868683179196480) (lf 2617548835) (lf 2617548835)) (node (lf 12819325103) (lf 8264979113515059462196) (lf 12819325103) (lf 12819325103)) (node (lf 53332690034767) (lf 1103490773510832196) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 1695889) (lf 3440993) (lf 13154844740) (lf 1695889)) (node (lf 1044936280432230564) (lf 1117019160485757030) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 47833655337027) (lf 109963645616186) (lf 47833655337027) (lf 47833655337027)) (node (lf 61029942616103) (lf 7674737322161552801800) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 117110136283283) (lf 10201653272) (lf 117110136283283) (lf 117110136283283)) (node (lf 106114751783085) (lf 9150539907251877609496) (lf 106114751783085) (lf 106114751783085)) (node (lf 8634004080183119200394) (lf 15034056800) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2023669) (lf 828747003763834900) (lf 2023669) (lf 2023669))) (node (node (lf 102815008776339) (lf 864790088797028363) (lf 102815008776339) (lf 102815008776339)) (node (lf 101717107974297) (lf 981894675969933340) (lf 101717107974297) (lf 101717107974297)) (node (lf 14430134419) (lf 1103478675661520916) (lf 14430134419) (lf 14430134419)) (node (lf 2105569) (lf 8191246163922941165590) (lf 2105569) (lf 2105569)))) (node (node (node (lf 188423) (lf 3424567) (lf 855785095410728998) (lf 188423)) (node (lf 1351717) (lf 963880280480464968) (lf 1351717) (lf 1351717)) (node (lf 141300197744825) (lf 8043735278220454035508) (lf 141300197744825) (lf 141300197744825)) (node (lf 15101321375) (lf 1103512766159634536) (lf 15101321375) (lf 15101321375))) (node (node (lf 2214731785) (lf 3424627) (lf 7674737351848366751806) (lf 2214731785)) (node (lf 129205167055019) (lf 954846689523630104) (lf 129205167055019) (lf 129205167055019)) (node (lf 127008023044291) (lf 1053965470590042170) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407143526567) (lf 5903633720499123699724) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 47832447049751) (lf 109960223064092) (lf 47832447049751) (lf 47832447049751)) (node (lf 12148170899) (lf 136349643374616) (lf 12148170899) (lf 12148170899)) (node (lf 5436465227) (lf 136353669906516) (lf 5436465227) (lf 5436465227)) (node (lf 8121147479) (lf 93468420816916) (lf 8121147479) (lf 8121147479))) (node (node (lf 1302559) (lf 12080734260) (lf 1302559) (lf 1302559)) (node (lf 16711622809) (lf 1008923970718318620) (lf 16711622809) (lf 16711622809)) (node (lf 1098999269653250196) (lf 1103490770423824406) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3211529) (lf 6272640667264605274138) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13490004101) (lf 3506497) (lf 127554489745446) (lf 13490004101)) (node (lf 10847144907794593103878) (lf 1671307) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4765294659) (lf 8264979114614571089974) (lf 4765294659) (lf 4765294659)) (node (lf 123710025212065) (lf 8559964864919107715080) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 7674638256168252833928) (lf 9059926027) (lf 114362497499206) (lf 7674638256168252833928)) (node (lf 103915460010125) (lf 1116987275789402136) (lf 103915460010125) (lf 103915460010125)) (node (lf 57729259970569) (lf 9150539929242110165056) (lf 57729259970569) (lf 57729259970569)) (node (lf 8121032777) (lf 87970325725196) (lf 8121032777) (lf 8121032777))) (node (node (lf 7896026202252887867526) (lf 15703703563) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101716973625493) (lf 1035926877187244060) (lf 101716973625493) (lf 101716973625493)) (node (lf 14966972615) (lf 15705309280) (lf 14966972615) (lf 14966972615)) (node (lf 206716307161192) (lf 5903651740395191353366) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 12819095707) (lf 1008906381149601846) (lf 12819095707) (lf 12819095707)) (node (lf 855787295844221098) (lf 112162267037748) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 999917328870719638) (lf 1103489671851704356) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3227925) (lf 104463939911706) (lf 3227925) (lf 3227925)))))))
set_option maxRecDepth 524288 in
private def p39640 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x237439e523380ba48ca942c3e508414a0e3f08848a503062c06f807b80ba01ea919c03500e548560c580df061a20ee02e9233116e20ec13e800b000a4852919c05d0fca202491948738ff223544394819820e07a404783e5071e06e493b88051031485e00780b5242e1f32421c8b71085486604b9218a4ff043492c5239a47202d23fac7f501691ff6019805d01be073c03a87fd026949f65c08454a4f7494410e409d80ba035c04e807524f31f843f65277820e0582165c3e5059549d62d8863d0c21490604782ca90cb23e443247f1908622dc3f84c65812603bc17d9240970323ac43e4b0da4e62c34632812b170149ce9398129025a2f62939cb3b02622ba2938c473034211da937c5ad23ed1f5e3eb889ca4db169c33b48a991f222a28e6c8051081218e8e6886291d723b447547fb8ff602d244cc8f9113149ae0c38372a4d30d441b94879889a21e44315267852a0ec2932d1eb06e1498e1a88370a4c311ec92fc0ed24451ff63fe88f70fbd49761a883e910c623ec4738780a4b715dc069522581d64892900c0bb0182480292cc06704060e6c0bd5257834611740798230a49b0d449265255859a02d490b883e907b23d441e525391ca20da928c8290fc323943f0524580c24912927c05f016a489c0b4524d86e246fc1f4524b91f6218a924d1eb0f01491e41f88470669458e0239162a48b00cc039524386a247b68f687808fd723dc3f55205a40a0cd2920c04f015548d60478061048a48d41668835247f23dc41f523d80c248d291dc1e103a202d404f92398fe623d43f4523781b60cd2912c093008a02aa3e8c7f701691f2e05a87f30fee1f2c3e887dd1112489403b488b907622dc4455235848a09fa919c07300060582918c09d245f0ccc916c7eb108f23dc423522b813248a62b880d2909b213405a480591ca2012913c80511ca1fda426c7f922c205823e9c7d31099489600384caa447024c900480191ea2002910c05f006a037c0c5921180e6480e05a92030fb9206e46a881a90674844419521f83d2058290ec3290769486e47a8832902f23dc40b5219849a0baa443c8f5110d485e47b87f4839302540e44839821a05ea403c80711aa20e290ac16100e6484e400921191ea1f72907c8f70ff9455604c9154a41b1f4c41d520b907602d43e987fa839b02540e65209848a09f20e6c1150399481e1999205816a2114901c8f50fe5480602680aaa3ff02540e651fd8ef60f0c0ba8363076521863ab84a90c6e175a3ecc7d910c146fe8df8862a3f71d5c3c751f984aa095c3a947038eaa1c0c3c551f78b9647d644e87830faf1f5c47851cb810206b2453c2130ced1f6e8e587db10c6229c1f4873b0c2147ce0ba83b4a3e306dc0eb51ef913a0d443eb885706e546968d28862a3db0dcc8f5c8e910a723e442951e991d21e0a8f0c75923c11f5647587d510fa1132450c8a10fb6239c3c151e7866211328f2c5ab0b95478e3b184c70bd547861ac8382a3bf04841b951dd8fae230433b51db8e760dca8ecc251005921e63ed8878a3af226c2e551d591821f5c8e9c87f089d47462d68610a39f086422751cd8fb6472e43c844ea393113c1c991c790f2216e47d885aa38b1d541ad83d70705470e10b844ea38316c430851bd881646f242ac855089e1f5443e51bf91f621428dec3d3236d46ee1a78372a373021428f51b78eae0d6c0a28382a36b18c43d051b382b60e4a46fc8df0e7946c6411889b91da226a8d7c8a711f6207a8d6c7690f6946ae07d847a90231f5c40851a9912e469e47d88a6a34b23ec47351a38faa217c1c951a1912e467e47d88a0a33b1004201836705c9466e8ca8752a333208c8cbc8ed10a9465601380290d4d464e12d832705c946463b3815b0bd9463e19282e2a31b0c8c172518b8c6214d42aa51898efe19d42d3c8eb11da22fa2cec59d017e169a8c3c5ab0b914616127824d0809460e2008405012e093419282e4a30310b4200517f86f604440a45137892244da8bec0990af212442a1517b8eb20f342078380a2f31b443a951779a8e45d637c8d40a2e73b2427a8ec080030014000830d04fe45c619a883311ea21128b7c40d080945b605d80bf0cde1dcc301486d8ed21e42211c57f040a17e43374337861e0cdc211884511ea21b28b5c7c122d310443d05167817e033c119516580d613943bb84e2a2c70194079819f010d458646a8806a2bf13948aec6d10db21d4a8adc40b06b60e028acc0c5019600b2128c24f04a21d4a2ffc7770bfe01ac2bc84e4a2af01ac2bc84e2a2ab15ec2a145c5822617128a9c6350ab145463a3874d0c01453e0fd866e8f271f143c9514d81e607dc0cd8232916323d4458514b832a4526086814aa28f18d42ae423b8172031c11b4235847602ec11a5145982a103465e51438eaa1e4a8a0c7550ed21e3a89fc0cd046d44f6234913b81f20d2a89cc7690ee21c2a89bc0990af214f2302c6050e9217fa344c6890d0e1e8289ac6810cfa1e82899c6010bfe1ddc898512f8132122c89751318ae601ac282848909c944b62b9912c8a27019407b8513010d44be2a285710a7944b628685a4a257094c17148c791f2231a894c7510e920f1c14683b4a24f164c2cd80d2a24b1d7c3c15123823a071a890c7610f05447e2db85b9005944761ab841907cd446e12983230525446631e85b10c1d) (ReplayFast.packedGroup 6 0x4cd63538752a6670c7c1a553318eea1eca997c6590d150e861cb83a1265b12542498752906713e43608079106609fa403c38f10e6201c13e532b911609fa404c26510622022234c46f08d21e82994c57309c94c9e2d985d6a64b16b43075323847e48cc419827ca6430d641c0531f8afe13aa98ec50709c94c6e033820301a54c663418238a62f1dcc3df86590f6d4c560cc8148a62708140bd531186420d2a954c06725514c3e06b803100e54c363418236a6171f043da5309840e111a983c6370f414c1621580d2a6070c7c10392a2a603052c0a9811107014bfe34e871aa5fb16cc43052fb88fe132297cc10d03054ae6101806725714bde24784b68fff1ffc3f652e18b5a4b8297ad251043d4bce2bf84e2a5e30d441f352efa4c646fc1f352ed8c6e1762975c57309c54ba6078855301594b9e10581a688bf117c3d052e5891212ca971c02b0969224e4478892a5c321ac39e52df8f521e82964d2c9088d4b7638d86a504e54b6e24484eaa5b30f8c2235235806248d296bc25104e54b564198890a5a7160424484e4a47303841859238a5a31d643aa83e0a59f1f3442852cd8ed21e2a965c4470ee64b2619687b2a58f15cc27552c581a2111a961c7730f654b0610192bf821a05ea95ec7a70e31491e185924705994ac62448507096d4a9602780ed05fe02aa949c027022e0e0c13948a5914a236a947c7e100e54a1e0f081cf00664ad292ec0f10aa202ba91dc489096d48e61208035246b0b349488072a4634a4403b448f891e12343a9521f80e6484c90f52218f7a450290ac7bf0ee619643d9520b90b6214247dc0db007623ea8afc0fb0b3d0ede34485a4875f0ebc3a583b69117222c265464783e6191a47dc08b246123e6045923891ef018490548f58ec24972476c0d924752396035915e8f970c343e548e383c648822ffc5ff0c010b2e04782ca8ffb04143fe409d81160272436c75510d923860f192b091bf01ac95248d983c6485246bc561251d2356045929291a70c4c91a407780ba01da039c05d00e501e602e807880eb017403a41b9811a06e213ec06104f9028604580a0859b023c16641bb811a06ea0dec08d0379132e03184ca8a53024429444c980c61322266c06309990a06030828082d3017c0b4416380be058a0b2c05f02c9059e02f816682c3017c0b045278122149a04fc08b013d0b3e04782ce90df1d5443748cf91da237a451c8ed1145217e476885e901f23b4407482191f22082461c8e5119d20be472882e8fff23943ff488f91ea4a1a3e4c8f50f91220e47a888e9103220c440486b910621aa42cc88310b1209e44188269027220c40948c191862302456c8c31159229646188a4913b230c44e482591862092465c8d911951f3647d87cc919323ec464487790ee234a45cc8771171225643b8894910b21dc44248b7916e235a468c8b711a120c645b8830916b235445a482b91aa20aa007c8f7001d20b647b882c8e7b238c39e48db91c21cf23e6c8db0e79003e3e6800e8f931f2400752b581be017495a489180c2224290fc10700be487a92bc1f924ad47ee3b58702a38b1db48fd51b7881647128c9c40b236d463e04b9192a31b025c8c6517f812e463a896c05322fd1e4e3aa879281ef03dc896453d813214f2057c093015d0e163ac8384870f1d641c3453f813214fa149c06905250bae04b82ea85c7025c17142e5812e0b92173c09705cd44ae04b912a85d3025c174478b8eaa1e2a2ecc7570bb1139603584e482f7019c0bd418180ce06020c1c0670305021e0328086815b024c05640ab812602aa0bfc06702fd05f6033817c8bbf1d5c2ef45db8eae176a2ebc7570bad17763ab85dc87071d641c143898eb20e221c0c75907011e363aa878c8f231d543c8478f8eaa1e3a891c0952245071e04a81c6838b02540e241cb812a072a273c06b09cd13a603584e889c701ac271527f833249fa8adc75922b5455e2489156a23701a488d52bb8f7e1e8295cc32d24b54ade03381f7033a05ea95ad27b00e520e60fb8067032a20e2959c6a300594a162a885a0865f1cac197524581c249120cdc06703ee066c0bd527788260c02437c76d0f15211e18780e508960cca41fc847107d0b4604681eb07ca0c5c122838f05a220fc47b886f084921ce0f58061071e49da323c64702d2202443a84248c8f191c439842489d701ac275520981f6168243ac8b710e921c618b806103d64a1423c9208906f1e5c3cf847288f320dc472887088e311e43cc8470907707bc41d481591ea2052958c103030e0582957c02909714ab634785a4a557043c01652a983ee034a953c16d023d1fe626c86028a27012c289427f80c209fa05ac7f9016920660308818a54b03f42b980d2a54703f4950c57501a51f3e00787cf0fd948e691c80a0a53f0d04069529d910e1f7294dc2b70dd94a5e1e383b0a44f128c28d489186264822444c8f71121150604c85408fef02d491381628fe702d43f987f711ea23943ee8889252e13222a1c0990a854a66034831d01a54a5e0038076a52b0e3c41d528ba516150a949c03101414a463f08840a51b157c02e848325194a3e02e928d89ee132a3e5c0e10ada1b043e548939126162a945c01f01a51f3e47287cea51302d43f988f50fba01da3e5c4f900ba1f2a943c7f30169482e905827e90e721cc05a48dd91f2)) (q (ReplayFast.packedGroup 6 0x217c43e844d06620c144a349758182030c2238a13004205ec0c180b70132024c4ba89fd268608dc5258199287602547fa4a4b8126025476c8f4093fb50dc52549758ec20d5c4a6c15528b11f6606080210306515c5098155129a1f644fe897506ae3bec20b94609df73bec788946f28cd3c46049809707ca3c440e98f5e9df7024c7ff8f7103a63c8a76cced91e9a074c77d4fff812a3ffa525ca1312ea27f43b0835702aa030c0608093088e292c20c944f07263b641f4885d90ca21723ecc0c10042060c4a68a130186518c22387d9262e030405b823728d51f663b0835702aa51a44ae84190fb151a601081b728da519a7a0cf411fa5518e010894d14260554049809528d24adca1a9462a8df0084a36d2b72889518ea318952a8d32534509946928d7254c0db9466a8d30304010817b02aa0f64a31546781260254a2a8f44a8c7518c20b9450a8cb024c04a8fd11dd6075479f546386ae51863b087d987261e0c3ec88f2a8bf0aac23d5459836e468e1f491a310cd4e8e3ac93a2a8ab3f640ea8ef2929b03040108a1302f605540618121033220e4a2c9455082e111c3e0945f028a51849059449129951868b58990a8bf5164010801327460542a2ec6590d1d516e2d28558a86f20e401080c102f606640c189fd286e25d2a2cc02100261d643ab8150a86f50dc5255457813202542dd8628a8ab0304010817b033251445095453806201d493c88d4a4171d841ab837324160e4aa28c097012a3fec84383e52169513e3b0835708324722509ca1312b151363eb85caa88f0dcc42c88f3224150f63b6878e9427284ca1e87c1142650f4a238993279f10449e7544b8f3e11eaa24c093012a3fec78e81d1205d511e5098839288b024c04a9434a8871db43e2878e94270084060817b07b2284a7a0cf4103aa3bb276cc1cf03a23b62512c1d31dfd284e50980c10186111c0108183262e289410b943d02f606640ce80951fb2024c77f81d31ea151063b687bd0f1d50f650989e7004203040c180c3088e50f4a1b543f8b76198c315543d818200840c180c3088e02dc98b8236a8733fd478c81d31ec950de049943728761064a1c543b9e3207448125439a62e289410b902ea86f02547e88ff5042e106498b8a24a86b3dac7fd81d31e3950ce9098160a86305d42d985d70c02180c2bf931c84b3096412d8752a85f4464a16c63d115222f433b542b81fa168aa14c061047e1f2298ec4892639509e08387f6a84b14fc2a194238c624f0aa10c0db01ca398aa0fc23f04c950760a08388a83707fc1fd81c4a83303e4a0bc1f901a5505607c941383f6034aa08c58109d1503e2b985a0a81b0c6c176940b849a0b8a9f8d03721c24294a0581f927e1425e8149097216207e418f8461088d502e235845d213950260248086a80f1bfc69654058f7e1a2aa01c4d100594fee03393faa803446c16053ffa7da034c04a8404a7fb4e0c89053fb80d618129fcc5810f65490627e8fb49e0f0c2c1868f068fe3027c3f89240a7ef1f0c3d053f58cb218029f9c1e9020e06e29f8c31f088d4fbe94787eca7db025c19280d2a7d71c5c8be53e98cfe08da3fbc05f0fed4a469489240a7cf091492053e580ae00b29f1c24124814f863df87b2a7bf1a7c3bc8752a7bb0d1c20880a7060920fe1858333107e49029edc30b04820b3235ec56f0d7a132a9ecc1fd022a060a9ebc57f09d112ee2bc84baa7ab07fc1fd8325088d4f4e8cb887ca7a3109c1b083fea79f0d0c23d53cd84d60e029e5c145079e0e0a9e4c7c50f414f1e31987a0a78b18cc2eb53c38b7618920a9c10f038905360a9801502994f062da8860a77f16d42eb53bd81e2168a9ddc7c507ba1e3a25dc49109c912c62588019097502be07880aea77318bc2da85d8a76f14d49a153b586b610129d9c5b50bb94ec61e78388a75f05d49d6c77b0c0d4eae3bd83b2a75316cc2ed53a7810a06ba9d2c5b30bb14e8e20787a0a7430d641c2539f881e0e0a9cec867232e49a29cdc77b02ea0eca9ccc2db22dd4e5e31d8624a72b18c429a8622a7271dec0ba8600a723021429051d7811a02449b385ad23ae22aa9c7c8bd117e226447585cb0e661e0a9c6c37327171cd43c153898b6a188a9c3c40d0f414e163af878327072e04227538191d644829bfc32d0e614df609881daa6f7105c2275379a496207a9bbc2db0e2d4dd616d83fea6e70d441f65371868611ca9b7c08d01164db610b81d8a6d749d4455936991d61e0a9b3c5ad0c294d963b987baa6c702442b5888ea6c3024c07680d2a6bf1e7c2aa535d8c6218a29adc051015915062a085430916451a986c0fb26194d6624184f909964d5e94e8076a54307ec07d92a0a6ab20043f45353806e038427f8076a6a31a7438a534f81b600f405050a189e642829a6c04501594d2e04a865d0ca6034c9a4c01b038d198633093478b76188a9a2c1fd022a071295ac61f22451a4e34987970d1948e608d835b0389224622581e5256916be1e38182871b07bc1c78160827348e4189824500ba023c019924502061f743ef87c9243620f49078891247a49043b2838d071e1a6c92683e90272219c2d788cea46b0384189824524694d0e2dd862d0c9e188a9a0c10f267f07d40e252f3891217e4979533d838a072408e8622a67700d403b52b38d4a4aca99cc6c311b94cde36e86e30ea5) (q (ReplayFast.packedGroup 6 0x47228e3d1c7089d52be3a6875104b952b61b094ab881a1002a54c23f294f0c6413f54a5899602cc13f4045808a03ac04354a38032007c012802b223e176aa50d15909c9527e2c084e490871a7438e481d8e4a1a74375481b8a9a1fc6245853c8fdf1dd43da461f8c3e47fa165c3e5059606e4001800b0fe10b2e40e881b10861fbc1658005013d1fc618587f082d307a40838168a93b017c0f887faa93303b405554978b7a524624c8752a91b02e405b848b00aa00b20cac19502f91986318852d0cc1234e36288d2a9174e0c3c248ad8eba522c90a88ad291a33943918ce6a91b522c98b8761087a2e5c3ad948b0ec21d7498b9215115a1964a469491074610f464e87bf065a28242208a0719621cb40698c8b082e1ccc64985990d22082c1158b130256113c2e5889b10f9524631a8cc5087a5242a46ca4b085a320a456c75d29322fdca459317242a0cb43ae9499157a1d84a4884451572360c39480d3291a35d420b86590f7e1cd439981b707d221a445686150a465274a4b8d40a93b1d7431a8d40a933522c98b87610eba4854a488445291a105c39a87330e5a1c8c6bb8bf9036e0fa443488ad0c2a5264a4dc6351a8552662919317242a0cb45618ac701a619643df8d43292f1664348936122a5525611785990d21524e07d868ea91b0f8ca4586590eb618b42dd948d2785524665887231965523e2be870d093214faa46c65926874d1430043a38cb2485498b87bf116e51749a1868b10720e8c2d987570bfa175c89886dd0ea5522e3df875d0ebe1d6c6b5948b1ac2194ca46548b8eba1d7c6b5876119461cd4399948f082e10f4a48863b2916334aa48c7bf0eb65236a4687b2a917522c1f49481a90221a2a47c75f0eb61d746b587bf0f6a52363918d6ca91706dc5f153d188124f42a44c06700ca08b40d35487922a24bc098891ca90b52144a4812d12d1521609581291391520e033817d0042034aa40c8ad0c2151fe308947da35e0762a3dc4090f4151e63b887b2a8ef16cc3bd8752a2d31f1c8b452c78a3a4b1c29054758ede0f243c754738ef618027fac7330e6a3fd2525c7750866292aa38c5bb0c4612ec303546f8b6a1a0c3129341277151b60fc93eca8d714d42ad54698ef617f2a33c35f027e0e1aa32c3d3010a06aa957c015255d518e04c809725fd516e3b594598f8a1e32a2bc6970126025c1a1945184d60c0aa27c26b07111a5e34b8992923704ac8f246978d2e246c4d75449881e0e02a22c7c52281246e3e2891b2281510606280b70132024ca2d53438b6619643b986009ddb08b423d4ed78b2a1a524d1c0850359267e04c8093004a004ca20499191b622742e44947810a1c1c26c851c8d2f26444a3899f06ae1d8434b498d9e963cfc0e88ed6929b18b49a146978132025c3c188e91332253446e86970e3626924a6c099012a16a42d6935d1345251e48d8a13134602544a381b71ff52496474885324d1246e1ed894d124a254c4c883cd131a0f6448d83571dda251aa20c55b0ab2165425b543f826250ee1b9943990b223cc3c15437a71e19da492c3db124a25329acc34f02520dca4f3c3d9079a0522492c92513cd1fe63bb87f8924b0f641e6892513760d3c4ac8eed8252511a45bc63327491c8639088b70ff53b567a381d11da93b7676e8ee7071e3bb29a1c099012a194c313520b8b5a172a509c099012a18bc50951b38ece46ca8d1c857113a47928d0c76702b604ac2f691a10b953ffe2d6812d1feb172c7afc3731e9b216444f4ac18126025c1824a138b6a18a24bac093012e0c1a4a6c9af0126025c7a689af0822024c04b87d985520c120cdc0c1004205ec4ba83d912ea0304509819b0fb21f040108183136a1dcca218987141a2aac1ab81b707d221a4456894d0e661d943088ac10c761ecc3918ac8929b284c3ec819b018200840c189752886261c5068357136a25345554f4d86860c0a525c7c10f6d25d63ec819b14260084060817b0306030c2238a4b12ea0f7c4c34f418d9e1d4a525d441130e02544da8aab036e3fd24fec41313f925d60ce819914951f660cd8a13004203040bd81830fb225d4791c7bd132b0f7ca1e4975941a106452c47d98f820304010818302f6066c3ec8ad092a7104404980971db11f661ee943c8337284c01080c103061f640cd895312ea26540db89b51345265606080210306254c20b80c3016e025498b8f23069608dc7f98fd908962652791c0c10042105c0bd89eb07b25112788c56726b125d63ec819b082e284c04b80930f3e0c1c18282a928a1257604b80930f3e3b624a9c79f0126025c4a984191e2225720cdc7d912ea066c3cf8093012e3c4676c894683370084060817b0336066441c94489df70d5c3b091a2936b026404a943e83371f644ba8a13136a3bec3cf8021018205ec0aa80990126025c1ec819b08c22b1c38d874f0706277c9059465039e074c77c419b804203040bd83d90f3e1e5c06180990126004c04b8023060a11ec563819b0e361a743a7829307064b7415e4efb8f3e024c04b89911db30d0c18249b5804203040bd89b513d71e7c3cb8199107211d24dac02114964adc0498095287125d63ec8a1312ea26d44f549fd84d60c1a4dac79f0126025c4c88305060e0cc412f844d10f6214c931826b136925d63ec879f14260554049809706ae1d844ba895d0726) (ReplayFast.packedGroup 6 0x2a24a6b801b002244d41be9505081a545e0a4898907be0f1c4d6898f2a271d84a83d2492375509e1899426aa0b13b4a5f8a8929ae44d42a88a890492535c15b82b10d0213b4a82837d003600441ef8148aa0b44e4385837d0192031c00d8011003a052420a83c70606111c17587230f6953f60328ea0a97f007c0088757096d52ee00f80110a9e17542595439803600443ac8757029d2abe3ba94be955b50e49344a89a9fa534c0358069151252ec55695070ee21bd43918aaea977131ca894a89a9fa13b406580b900ca545c5448ebb09de5412544d4d3127a2acc54480652a2e13b4035849d297245cca5d5517a9a624f455994fd09e613e454494bba9761e12a7ed4d3127a2acc487824900d6019c03294fd2a221bfc8828ec1218a440c7de82b101c6414415b90a5061a53b481b944503c6238c94a856521c21ec488354ed818e02e4a76551591d2214c8dd5513a9d62a52a88c06b00d241daa5ed0ff0a024412a5dc8e91132173a124c06b1eea542c276824929723dee27b8f78849313b4a8584f309ee09247bd8f7900d601a403380650cfa1a0c7b98f591e6e3d440d3818b297624442ec87490e9a1d4437a87b11ee20ee4a5e550f819602e42d04e7583a239d2124cf7b116e193c7bc806500ce007c00886831ee63cdc7a881a70966062c2a887211db63d140e88914848f092412387ccaa1b1dfc3e688e6aa17019473652e780ca019c97355098fae1dfaa83c69d155d534e338820f29a6541a75cc4f11d71541e27680cb01720194a82c5a51d9123b601d88ecaa071d343a386028d8f006c008814a82af261410b8a5682130c3402d87f50ff652c4007920d0d8e1b0c084810b04fa1f340ab88e70efe2502a80c4c504fd53e618b9294a9d30adc85454d3a9f253a410784ed019602e403494d30b4a41ec1589055006a08fc15b90a901c20c34a7f807326461f74889921b04fd53fe0338fc5018e02e40c2818b046640f2a7ec4ed019602e403594fca9f3083c27680cb017201aca7c94fd8b4a43faa7dc3d302a153e627c820f09da032c05c85a522211bce42983768ddf1bcc3a386eea9ef18dc9d254e9841e13b406580b929d153d686284f921a953ce7d6818b205d53a62d290cea86713cc85e53ef89da52e2488c01f002212da107c06b041e24448624e7580624fbc04f413783aa04da488c9111cea083ca1994e89fab53cc7ea81d31df953ce0ea81cf1ddd53a627e84ed0196031c035801f002253a487594f18cde4ee425b5433818e02e4a1994ed834208caa19c9110a02083c2c4893d00d653b481b94331cea032c06394e90cde083c0358a7b0c6240dc72487a10f82260410b8a50a86701ac0338fbd06fa50cc4748785130a085c52b8411135953be39d87350bd550ce0f181850242214ca77837706e648cc1a78355286553be4a48217137a10444c454ed9222511449f54e580d63dd29a4c18b1e6d39de29a87149ceb244427e820f09da01ac00f801121d653ac25b4911841e161e032806b1d81083e27b80651d564d2449e8acd09ea1e14479888109ee161c2c4820f122201a4033806500b639f474c83d9056e0f1c5288ea1140e0c341c7920503c6113a107d349127a2b3427a878511e2204448884f70b0e162427680c7017201a4032893f041e3a6438582b705621aec7508e93061a08fc47b81ef03c63acc7478e7388ba08e2107c06900ce019473a8191041e1c2c15b82b10d7639dc739823f29614d2627a84f700ca3b3a768d26d0f09149e24185268e43031c9a4431980d2019474c805b1da2539418c8720a9d71dcca6f492590a60dc23ffc9250f0904de04f87ff026d533651d8ea6a98f21549345459879221b285dc06700ca53320abc15902ae485a51dc4f709fa42ea1e2c76f078a516249ed4d9127a28eca74922107b60f24a6354e980d6019476684f72205531e06380b904721614a75806b00ce019400f80110ed21ef43c58705127e5384a228e7d1d823a3c27794c71d76056c1c784b71d6653a43d894e515315116035806709ee3ef40c59036947724f42c294eb29b2031c05c806700ca006c008892b288a0f6c1ea83c9047228ec4f68f971d1e056c0c4876914be3d44a6f814ea9d701ac03287090a3d53a63b694dea9cf4b3c1b8493da4420f7c49e54e580d6019476886c51d814a0e9418334a22701ac0338fc521fe0e3c36290e50f62444a49ec7690f7a1e2ca6d92210196031c05c806b00d2019c03282390e120adc15887050b4a3b247e2907b21fe415481e90a9031628ec18688fd127a131447154e39f363a4c0c59014a9c301a403380651d323e7c0c5901aa9bf01ac03394dd8b66180aa6dc3db244153661ef9220a9af019476654d58e1252e2a69c0cb017216948875445a9a2061406380b900ce3eb40c5902f288a08e2a68c0651d555336a6594cd1cd6019c03294cf830e39e2a66c0672996019474554cba996062c0c68f34a9973d2c0c48f8ea993032c05c91b50b3d531e4ff821913d15316429837294c70cc41604a3b94c624ac10c8a3aa90f24749318920a90b5214a4354c38cde1edaa60c8c10cf152fe0348067087a0d841dc54bd871e247aa5dc93d1256131c49951e380d2019c1ac83b4914b1d8c45291e2a973032c05c85a4a96f01a40338433075d52d609691e4a9671dec99654b1861a23da8e4c1e903d6)))) (q (q (ReplayFast.packedGroup 6 0x3eb48328f1d210e3fec0f885e90116035ca134e798f3218ec27680cb017239e2732c7990c7613b406580b91cca39e673392ac9ccb1e6431d93fb09da032c06480b900d6019c032801b00223a9c73c85e90b4a1a3c89e896d082610340a8946f2682286c54981b71d0520660ac806510323aac53184ed019602e403585a5218a2a26531863b27f613b4033806509e63a147d685e90d1206b4a79893294c701aca6890c511ef13dc8674819903211921bec24906f920660ac881909da032c05c87bf0b4923b687584ff2209206631d84ed019602e403587a1287252fc0d088ed0d1e169440c48d389e613e487b48198d0213dc27990f08d03391c27e8e3e8a0718ec9fd806700ca3a3c7648e7d0ce617a454a446586620adc1be82491d290df6035806522e63b3a124c4f709f244420acc4ed29a6092454486810a0613dc27984f906fa05642329111056e433a232c4ed09ee13cc1be8e8509f21efc06480b900ce019400d80110f42206423281ad11a60d2c207814891a7006c00884130291119606480c70172019c23282a9056e41648208fcb006a037c0c581e300e61f8c415821f0696103417e81531e660744807467da17e0adc87b437d9cca43d433e90f082b31a0428184f704922a243df8e9702b2433c733869482b3092454486810a063a5c27987bf0192031c034806710321a3c0ac9033217e3ed483890a101be062c0f188d9061a4a541c590db08ae111c3d883f107de43e4802908b0ade1b14046824511ed05661248a890d021efc2818e9710321a3c27c80c9018e01ac034806702b253d4820907f1f9642b406f818b03c6236418692950716439c22b84470f620fbc88b88d3212905661248a890d02140c74b881909f201a4033801b002205647cb8fad1f4a3e7c1be82b1061a3e6ca8b806700d23e7c11f80df018e016c00d8011081a054c0a48f8b030a02340f092330fba486ca80888e82b3092454486811032534c27680c7003e00440ac909b20420df415880df0316078c82492330fba1f8c41e882b043e08842248a63081a054c7f984b503a2154478b4a6380d2417453184151e2e0f8c0e88ff307ea420c18993e282b3092454486811032534c03480e102b2419480d94e10562078c822803500e61f8c415821f04421124225906d1e0a10341f88a631fca07447854f058192031c0348153088e3f941c5921e90331a0c73390d282b31a0428188190a8a1544782815901223cb2782c30d0a8a056478e8eff1e5a0ac42b388e31e09056618680e100ce016c01880a10fda1f84929807329e6062c1589015047e24040ac827c9d2f13b427992bb1d0b52fc721450384922a2434087bf0a0601ac27690c521fe392427e90eb1cca3a12281ca890d023a5c3df806b00d2019c33e8683218a3ef483b90371c92037c0c581e30a0644143d08f07214a0c3494a90e10f621bbc88386bf15713c1e03584650552414401a806b00d241dc06480b900e61f7490d834b05de424437d888d862648f2281c68100ce01ac7de8a891d2e1a0c81b818b01be4314a69850321d600dc039806700d63ef4341903703c6062c06f806920ee032c06480c70172016c00f87dd0fc620ac10f8221056e4294186844b21c21ec4329934b220e402c9b181d121f63ca42a4853c8a071bdc033806b1f7a2a243408e970d0640dc0c580df00d241dc8628585093a0ac42819051111a00d411f923310a61f7c41682b7214a23648dd82649d631deca184e9f8e464d4274ec0df0062487a74bc06b22053a5603594bd056e4292746d0d3222a0adc85546819512092403580650d023b04a68806509da369476484ef1d7639943df8e858d2a1e84733c1a1003600441be81489ccb007c00885d51cc718d4259468180ca3aac27680cb01721a042d04e61881a071240cc4ed2a1d1a06544824929ae1a0c33e80c9018e01ac034806700ca016c00d80110d0220644768ec11cfa3a647478e931d76078c02184f11d9e0adc750830d01ca44d41be89011cd215245318ec7029245a420680910ace0f1c903844708963aca480c30d047e2402531c0b9002202aa480c8f9014213143f6925304fd23b60328da4903301946d28683226a399c1bf80c9018e006c008801d02a205249e28185078e4ad413982f3081a0bfc223806900ce019440c468195120924a6b868309da031c008801d0a8a1544a5f913506fa1a044768a6304e60bcc20681531201298e00d80110291240603280c9018e01a40338185078e111c40cce7d1d323a3c7348e891d3e206475948ed84922a24a6b85450aa213b4a5f8681226a0df434180c9018e02e400d80111202298c0a994fd06960bbc0a480c9018e01a4032805b030a0f1c2238e611d323a3c7638e691d263a244768eb29cc301ac034806700ca39ec74b8e8d1cca3a1474e8eb11033074440c48ed862e23b2531c0c9017210341a594fc9203398c034806514c523b6048856711d91a0634186810cfa51ec73089011ccf0dfc00d801107b20522730c0651cc1398e27694bf0aa2151454494d70d061a0433e806505625414a3d89011cc344d42328ea092031124198890108220c22480c0652842032400e82e3120239847318e93007648bc0504e6380d20194186830b1d293986032942100d601a4033805b1cca398c7338e611e0e078c2b39206aa0b092437b84ed297e) (q (ReplayFast.packedGroup 6 0x13f428088a102723ea47ce8ee11f663f04056854d056e3ee47d189770122157c92287dd0fca223c3e9820d066504e600d80c70212161c27e8501114207140ea81b900d602e4034801102724184784906f20f202b405582b70a9a416c83980910abe1a0474a83fb208641ac18788e28d030adc15883008273078c084801b0b0e13f428088a1039e07540c680df00d61a0478d8f2b056e3c544bb92951e42506c09c8f0e905318c42ac4681818e006c0e381b903ce161c08480b9002202b4055868118ca0bc4531850109fa01ac48789d50a9a0adc47a90532126024441449d58a0213f403582b721dd243e03585630abe23d42a6862121d923d603582b721f91a064ea89770172004405680c70036071c31884fd00d61534310868121da1e84339856311ea1efc48749d592ee031c00d81e3038a063406f806b13aa23d42af90fa93ab023c048908d07f64a5486e497780d6006c186831706264274a0d908091eb078c0c680df0066016c90848a1839e063406f806b017201a4033805b00223f547f18ff71f0e400c80680ad03c6153480382b70122157c7f78873a48a0c3490141b983ce1e643cf8695037120a618988e28f131d7c45085ea8373079c2c38109031a037c01980c9018e01ac0348f0712ee06e404d81d51052398448a820f20ea40241ec83c700e6487c3ee838f102a437c96c93f28373079c78389770b0e04240c680df00660324063806b00d2019c02d80730fba1f8c400881510563ae40dc90751f76402447081cf27e64a1c439838b07c6112422390de8373161c084818d01be00cc03987dd102a01ac0338501041e24e41ec83d3078e0f7c52689d513fe2acc1a787891f0e51840f08105039e10640dc4789831a037c01980730fba200405c806b00d2004408181e30f12073c0558fe3081a0e3447a8a229d73079c78389770b0e04240c680df00d620a47ea8f2703c6083c10f49778b0e04240c680df00d601a44bb882903c63ae47938f090a02083c7958939056e3c5446c838b07b20fc418692951e410fc606480c707e2111a783c1e70b0e04240c6812100d6019c03290c3034a083c49c4eb9821207544bb882903c6161c0c680df0066031c0358069003639841079075038a0fd41f8908f21be0c4c94a4e6183c6037c3c44829821201ac0338fbb1dc2083c4144977818e02e400d80111cc202aa414c1d512ed079e27680cb017201ac033882903c607840f38f871f7e1c8432985a4905313b406580b90b4a161c084818d01be00cc75c928f10513ae633885870212063406f821f0212161c75c81d500d63ca275cc18d00d602e400880ad0aa243ac05c8011015a154431a812100ce01940d385df093e24ba107c673041d39d60ea8e749d2b02e400882f5015539e60478245001d39d606c809e9ccf1dec1dc4e63a7f62a7a544c0c700360fc40e24137803e00443198e62807300e406c8136920318dc2d985dc903313d475c478983161b1e97a80728d1b08fc13e459f8fae1e1217ec89f10b20dda0acc7510e96181a084c15905fa0424276806b00ca3dac75590c52976130627990be82b30424276801f003600440ac86350c6612cc260815107a6052a0acc2fd021213b406580b90b3e153c0ac84c180d601947368f7509e63dca0acc10909da0bf406580b90b3e1e5c3cd879f29921c842a986370a9e16140ac863b27f6019c032801b002253b43638151030a0f5c1e784c10d1a17a473e84f31f691a3654a8a8312da2a7c521938f0a07085c33d44c180d6019476090371e52402c06f8e7485fb04240ac863b00d6006c0088a6310320bf4a7684c10b0e43fc81b84fd288a19cc87589390baa53ea260c63b05fa53b41be863b27f601a4033850309ee41ec7e2903d03163c14a7442fd8036004434986330342052a084c1590c764fec034806700ca0bf44808a63103204242c3856d06fa3a847648e7d1d3203a418685e912160ac4a4e8e93241a08fc13e838f1d66501406380b90a060684739410994c6042403594bd2a2218ec03390ff214a3ef42b1830d0562414426094ed206e19cc48788e28983031c05c868b0d1a1f1c0d082308213298c31d93fb00d2019c2b6824909f213dc83d8fc521520ac40f885e901c23c1482a890b030a01bc11f94ff29621a2c26087890211240617e81590c7613b406580b900ce016c74a8a8927de39e427984f91d0a3c1c7858f371f4a3ed47e58e6701c20ac43448f9b0b423e5c01a855103ce24047714f0b82b239e42f4863b27f62a72783c63b27f601a40338f9f0bd22a7273cc15915124fbc31d806b1eea392473c4f058ada016c0f885e91216000e070830d111e1fdc3ee800300e52a2627680cb0172169474a806b05fa056431d93fb00d2019c032805b218a3eb4832909b0ada2a240f885e9061a03843cc890b0d1e223c15e87e9254a235478e4e9580ca3aac74a93ee9d2f01946d292ba9d2b05640328da50c76542c73cd2bb1ccf1e64733868e9ccb1f1c3d084670d1d0bf603282fd1cda0bf4a7284f91efa0adc7b5481980d6542c232cf7b1ee90bf60ac881905fa119453142fd8f3a1e64198863b09da032c06480c7017201ac03480671cca39e42d2868f041611a489e823105de103417c82fd030a4d0474a8fa920c2412c8428f1b1fee00d411f831301ae487c403838b212d3a5603480670ada) (ReplayFast.packedGroup 6 0x4240818277027201a402084f7031206e41be907b056e42a40709245061a1f74400921b05624154991823f04fe1304889910e837306e40848041031204e4081812100ce019423381a70ac20c6426186591265130e0848041031204e4032812100ce119c0d388fd09f213cc034805b0986202c838867d2066428406f81e310e5202e09c84c3098e06e4084810300820624032812100ce119c0d38561063223f427684f31d0a13e413b806900b60edc89a880b1dfe410480d80d7056e4084922830d0fba486c447815f0501202e032812100ce069c0c487f70e424ee4405892108165212405c0c700360f8c0e247f780ca048403381a7122a1b1e0ea81cf1de51926032812100ce069c063801b274651ec0e28921122a52149dc8935036e515218cc4ed027213cc084812121ea27541db83188ac318ec2f493fb1265119e23381b90d064fec0848041031204e427c84f300d241c487a867d1e0a4282233c109024206e4341867109da04e40208189020627541db831903e215b42f484c1101622e43254319827213e4084803304ee01a488a907d1e62442c746808b090649143ee94290562415a0dcc1090082062409c82770632119c31d85e927f606e4499446782720c6423380410212062427b810304ee0484034806700ca24f44a081a7041619e4462888127de0df483d83d914ae0adc85492450fba20041c6844e88cf2acc233893c863313b406580b90b4a0c62233c63b0bd24fec54a4319808204e427b84f309da43c418c94eb12210c6609c804109ee13cc8788109024213b406580c7003e004418c85e929e2443a18cc1090082062409c84f909ee04840338065152a24cc3c281a711e2082c460867a843f113c107c4170f6d06e61ef8a9e808304240818139024213b4033806508ce083c74781a703c606e42b084c30ace3b240b18ec7100627543f58ebb008224b473a85491cd106e6233806502120484033820f034e23f47478277027213b40dc821f1d9e13c475d83b71cd2075448a41b980ca04240908067034e3a3c09c84ed1d9213bc0dc8ebb127204dc3df8694843f078c03480651d32040c06580b900b60adc750830d01ca02d43fb882b0bd2535c2d280c9018e02e40328671043e073c9a58e88841f119c13b813902120194324837d1d9213bc2b08ebb120a0c644ff820f03de1b1c759420f8206019402d884d011602447348ec70a9a083a363c4ed00ca04e43248ec909de3aec363813703d23a245448e96863313b403281390c923b242778ebb0d8e04dc2b080691d32032406380b9071e3acc3df868b0f624d2c744808d144607a418c8ea0944704e43248277056e0df218cc0e906311b1e13b81390c920424081846700ca3b242b086c70475241603480651d320c3448249ff80ca03a4482c2b71d411b1e03480651d32016c235845d1d423acc18680e9071e07bc42688fd07862412324c4670272042427680cb0172169408180c70172019400d80110ce21a0c9fd8ecd03e215b42f484c1101622e44b686490c12071c74481d30c1a39a476385490159119e03282770272042406380b9030a061c74784671d7613bc7648231024227fc34385df0d8d27fe06380b90465119e0328109030e3a3c0c280c70172119c11949778e921d441dc446789da042413b8065030e3a3c6d2813712ee11b423387a092ef01940848185030e3a3c450c0c7017208c213bc10900ca09dc2c381891d55161e0338fac897f20140b1427780ca09dc75543b7819602e4942427784ee035c09c84f309da032c05c8a630b423c742a890be84ef0424019807314c60edc13b80671f5a019409c8109024213b403381ab29721a0c9fd90d30bd224ca13bc7dd10021f7c084803302720484276806900ce019402d81a511fa12fc8178fad20ca275447081e30206432c2b3848304ed12fe03281090242019c0d288fd0fba20043ef813909ee00cc034805b205a3eac83188e103c6040c0b184bf098609de13b800e898307c42f4816284ef09dc44743b7898204e603590c50272161c03583b71142429247dc7df00e5228627681390212161c03580e111f606244bb88a12a220c3492287dd0fca486c3e982b120a208fc13f86bb018e02e4199844904620f7c38548a180d602e400888a10159275600f80110a8a44bc259d3b9096525de47d818901c200cc0359511248a1f7c3f580a11e5123ee03580671f7920be11f830d11f6027c22487ed105e494ca0f827d06da0e2c1f0490f83e20582363c22d079a52121dbc3b7056e1b1a471c8e309fa13fc88048e3a1d2140487743b7856e11ac4718331041601ac27680c9018e02e4a5e83b70462061489e840d078e243a1dbc0cb01720eda487c06b00d2019c7de8f2927e241dc47ac0d703cd238e035820f056e2286a5e855111d91b1e276806b297e392c340c4ff1c7d083e05c8011015904e609c806b206d079e0f794f8827301ac03381e70272083c0f18fbc841f01ac87f85870212063406f80330d8e06e6338820e8273079c2c38109031a037c06380b900d601a4033801b002207540e7813920ea3eec793900903c602ac0e283e303723194178904f211e48cc11f8313252106e600d80c7038a0f8c033806b1f7601a483a90a312ee491494a87dd21be20f4a0d93e7211d04e608481d50b0e063406f806b017201a4033805b0022))) (q (ReplayFast.packedGroup 6 0x53a61b084069ac716ac6b154e5825a172aa70c49f0b91534e1a788dd23d151161469444a9a304b489a4f5f8e7e1d0437546fd9ebe173a364c4c70dfa1b22a64c1c1088218943a487b68d931b243c148c99192239a364c8ef11961b22a5fc6990eca4632a5ec34f0eca1f328f3c41723cd52ee3bc83b4a0eb41d48f254b5819a08c29f1d3e3224152c604d81dca94f3d7ca5a478d87921e32a4ec28d252d52463b487b2a81f1d74a075477869e0dc2a37c497292151ae0d8936ca8bb15f4069545588120d842138400a88b1de47635439826244d2027c04f015950c61988300a84f15c43455425851a1bc289acff5226911464138881042e10348b783ff0362105c9b6845101360cc4182542181e202b224cc4990d4d507e0988ff52695506e16389d5061150663a58f7aa81f1be43c05407887a4fde3ba87b6a7e7476c2e653f18eee1baa9f7c4910af214fa9f4c5170096147a77fceff0f6d4f9e1ff81ff038d4f8e1a79264a7974df49bc8f0aa14342849b353c9a36247929b1c6370a8a15c42eb85b70b6a150a9a6c7730ea54236208908c99031e14474885324d20dcc1a78c80a69743ec3c151eba3d61e12998c6ff18ad4c3637f8bc6a617150c2b8855ca5f3085c57452f58cee169e2d3877ea55702642eb85d909164aaa974c3c1075d4b66208909ca59f043c0a452cda6821a3a956c41927f94a563de902c94df01045375293836e4dca948c0290032053a947c02723fd4a1e1a78374a50b1cec30a527d8b2e034a922c75527ed48f62de802ca45f49f43c1521f825a49ba901c43d240548363df9478a40f1f043d952038eea1eea8d0c57d064e46828fbc7710de946b61a683b0a3430bac0158542a31f16fc016518d869e4b3c8dd51818e9a1d1c2fe5173876644f60fe8115038d44d63c1912b91d2214c44c9002a22f1cec2e5511381f61692887d2650f09442e42a91baa20f06c48275103842e077287ec2b5061143ee37988e8a1d304c487450f98b8a1d4a87ac02d06d227fe2df8752849309244ff50ef8b7e05dc9d650ed826204b456c50e9842e437286fc13121bb46ec9e98454a19703a44494b8188aa2e043c050858b56421245dd1a71175428e095926ea14346bc9be50838b56420a559cab3035942763aa93c8a12f033411c5093a6e646fc931509182624792847c49f230d42361a183088ac304c410b856123c9422e2ca868aa10b04c4841c75f23ed42062cb84ab0ab941e6a8a9120a0eb227c42c91baa0e7085c9fe506f97f604c46af506d83ea034a835d19723752b96096813115c9418e432911ca0b701044e142fd82620bf282bc04112bd0bf617e85cea0a7010452e504f842e075a825c7070ddd412604281a684a7094c19182eaa08b04c410b8f50a08702f405d82eb004e0712816c7690f6d40360878150a017085c68b500983ea08da803c26d061140161a28308a007476c2e542cb861e0b2a7fbc10d252520be2be882e9fe716ec9c94fef84024d2a403c317100d288e2c28a229cf300ec05048ed80c239e240cc4f91031234e46988ec9fcb18c4a354fe38c6651ba7eac75728ed3f0601a941e9f7f1be4a034fbb81fa503a7dcc1fb27d13ed618f94189f6716ac8d04fab8f7e51727d4c18d250d1ff60c687fc813b00c404e437d84020df218cc0ef0631267e31a899e832b07dc0ca43a38ee60e8a7d1c40f27953e760fd930c91c3017c47048d581ae23527bdc40923013a5e3e08e969d2b0d6c74a461f8402187a798c7bd25993cb63e1943c9e570f74a214f2784024ad2790c04d25d13c6e387918e9e2f1ef48d64f15864644aa787c04f04e53c2e046808f26e53c262c18f07864e034a77fc74b07fd3bce1058ee3868611da766c7d722493b1e1b083b09d731c144364e9788661fba74ac40b07fd3a363b9930a9d134cb49944e858e9e1bc273ac751076938fe1ad840b08012ace0c092f9035d2a562be83270e221cc2544c6632785298e3df87b6944b014c0a846c78d8e28947ec4a4d8c661762511c4f711c50926124917293ff3b3c124c2492979187e08e861e93af08fc18b827c93ab03ac9a64939808e04340cb814a921716d431249058402054a45cc753091e2246350802c90e71224975484d8daa527a417c71128491fde129918c8e434cc422346498d4614cc38a43f184960a4a1dbc2db06010c66178827780a202aa0f6c08d020e07a490b41b9809614540434139846645a411841378d32049637c950c82131b14a53404180ce13b409c8041037213dc7e294b900ce01a40208139021209dc0dc8f9f09da019427b8fc509e63ed427c8fcb056e3e941db8ee301ae37840198121026e04947e486830f7e44d40d38f97056207540c688911f3619243fb8fb1105e0f241f8412589da019c0dc84f31f6a019427b8fc5076e3b8c0908125034e3e5c0ea818d1229049627681b900ce13cc7da81371bc218ec73280c7017208c4033806903723e7c27c8fcb09e63ed41588f9b047e18ec9fd84ed09ee3f1415b8fa5061a0edc77180d7024227547e184830ace0244019805b030a49143ee888f024a07b49dc87211f1506e603380651cf9049602d921b04fe1aec263831912161f241e981250371202e31b85dc8cfb16b42e44561913222f433d44c3906a09fa233c6090cdd0df631081c686332a0c2638a8a8373273426389d68083) (q (ReplayFast.packedGroup 6 0x4dd2b3cc2db1d29422e31a908aacef061cb3b55318f8254c2ad7c7072b5d468638891a0876f10341db4e7981b639e27ddc50b1f753ee60768fb8ac33102cb0c4195821a06521d1c633074547263b787c32b35191e02f8646911707848e441098d8a222c084567783c6584219fc347067e034ab3ac6330d2959263df862d2c9159ce34f84e2ace31c143c553cd88264f32b37c7710e5e1ed2b36c7bf262e48547d58437086a15dc3cf80d301fa11eab35c13124d145063df9140acd3104c3d05667830659961af8382a3d31d7c8f456638cbe1a42b30c1f9065a1a2cb2fc0fb24b559768f8965ba33249a2b2cc7b5064e54bc201811b038d595e117964aa7074e0c3c0565586a2594e094943a8a5b14b431156518f7e4f1a8d8c5ad0256172c8d891f0ac9f11ccb26c3212829592e21b843501a559263298690aa631024a985647810a05d40d556459ed63aac0c48facac871c5c78a86f4ac83024c04c855aab73025404c862891a7234c75d95b91d9d58fe0bb9502ac7b05dc30196070c0158ee0bb83b4ac730ecc14b83b8abf357c4afc563782da0ed2b1ac779051a548ab19d6130c510b2e06d82caac630a741dc562f8e9e1d1c1d9562d850a097240bc8170fbd1b963728752ac571de4378562982e606b284bc0bd212d589e2de849aaaeb1decaba54cf86b24f7aa65d4cb1d16533c73549ff8eee27fab12c095012e1012947d28f05c5584e04c9612ac47081c200562188320fa2b0fc31b06421c5ab0ec31b05c5586e0fe817cac330d6c1c1561783fa04540bd561583fe47fab09c48b00594d26b078f51269239b2b08c10302c5583eb078e7d031a3e5ab07c18703123a3ab06c32505d5582e24b853cac130ed41d8820302f9215642a83708c17219446e860b07d1581e2bf84e4ab7313c47604d63ab72358c6a956058ef257c43a9560389125282b00c4892bed57fe1da95fd82321d4aafdc4f50a023a9aafcc77b13fd57de1ae835f005957c61b195f0a4bb014492e55f5840a06b2af9c0cf09c957c61b2802cabdf425487383e5201d000e0308002abdb1dec2df83650ea547ce3bd91f2abd705d41d755e98ea20ec2af3c1792759579608881130ea5578e05f80cf047157861b283b098ff0d441a78c7eabbf045c30155dd8d861f32982c1b107f2184c31d8efe885310a498255db8022007c032806b097214724d1c175078e268aaecd1530a8214ac8aa55d78b2a1a4aaeac603262617f2644cc89164e056c68155d38df231d2ae8c25f0579573e24484e6a51715f494555cd858a502415f46fb8df63612ae5c5ad0b563582ae4c7c72745571e0ad8facab8b1ab4a6955c3ab620e02ae0c41727f934062d685ab1a0156fe2169316a65f1efc99755bd87aa3cb2addc29b07691c0e3b58702914716c445147038f861c0a68dc49f1a3556e62d685b11a9954be21f952f07fd56de2cc859101a556d63bb875311231a7c44855638d42558aad9c4a70bb956c6134826f005956be3bc828d0d3e134c37855618ef65582ad6c5bd0d3e53e2ad5c5bd27bd56a609091e4ab4f157c90b55a58cd61ecaad1c0e906224812a69c76129a5568610c8e8f03123e5a451c7671145567e7a685ccaae755cc42848a382b6228a46dc767069e236aacec49f1a31228e4518610aa1f0d84a878ec6a9cf0d3ca73528b81324a2a467c34f0ece233aa2dc3db28b5566e1e5878eab33127c33e5597864e3c5aacad1cf27a74f4c1b9559390a62032ac8c3d510db1c24436502d8f7a3c5c2c1902c9147228c2f6546f8afa51bc2a1527d8b1e49f2ac7c7091e615636384886eab1718f433b5589869e3ffaac3c12d0df94dae3af936aab0b131c88255838b0619baac0c11902fd55fe3b887b4aafb033c2d1557b8b7a4d32abcc04114d155de2de84d1093555d62de8752aae7469c3085571843219daab7c7c507a2450aab6c417252955ae2d8863d2321529e14b86f091df04b4a5348cb91de232c36555698b0a18ec33a5567825a482aaa9c7772aa5559626c851eaac70a1c3785561878e47caaafc3c32735557626c93f0aab71844aacc63b0f6d555e3bc9552aaab1d2c3da555389b21bc2aa8c3d9035d553e10c8454a3eb1dcca944e678ec247d433e447982ea399a210c479084155361a78761072144ce41c9132aa9735cc2d68d58aa930104495554780ca06b2aa2d53307fd20ee7d690651d56426c7b590b5062e0e3c0c480e11075550e1ec81acaa8316c48c8553f88ea0aa423b553d8802100c04b9532aa77025404b8402aa73160c8a755378b664d32a9ac0bf0cdd54ce1b3836900595066a0c9528aa6310b423a530ba616156aa97c3270f6954b6068866eaa570ffc78d8752aa531f0421687b6aa4f122c29f51dba3b618428efc5a90e76477aa4ec779293954961b48752aa471bc437695218b02138aa8fc1212875477e8ef85dca8b71c14a2d551d86c210f4200551b86c210f41ff48b98ee222e29dfc62f277d228e45188aaa9231ef4a4855198dfe34ba8f5d1eb06ed301e10b867695f7301c9ac8afaaa2f084c0eb55158ef21a843a95511809a03bc055550f8fee0ffaa85c4050802541619282e4aa030d847ea4b81842e2e02a7fc74f07fd53f69368782a9f7015425a54f98eee1d4aa7ac3c72889474e41291d2a9e71de445c54f18c5e16d4a76c05700a617723eac7d50f01) (ReplayFast.packedGroup 6 0x1132236c075018e02e403390d329ae3f240c5903f047211b422e87b6848f1a749bb4157a332075a03ac075048e19e449e89e10d36178c49e875b0ee22afc3ba8a0b069e24f4558806900ce055c11d8f970cee406c2f393391179178e1238679127a01d42f1469b848e19e449e8773153d19e6123863b0cf21da473146798ed2091c558807500ce19e42f4815704763e5a33cc075048e178e558806b02ae08ec81b427980d6019c86285e91f59091e03a8279137a091c31d875b0bc64fec521877513d21e0c4748899069e4f8ca1d81210bca4ee451f45e58d6e461a2f1c63b156201ac0338a470c7a181452143958832121213cc3951562086410b8915156209e43ad8395042e178c1a7943b02424b9a2f1c775129d107e03580670c0a27da1cac2470eb62ac43c188f31102115447888c10cf603a402d844f061e07cc2b188e910420e540208892872b4dbc47f4279848e2ac43ad805b12061dd482d89b109da448447888f3118222043b989cd0c8a190c13c841f1292085c33d90cb245d09e68e18948848f1dd4123421b91e6220447888c1043619e40748454848f2ac43ad878311e2230413c8c0712922ac43ad827900ea091c3c188f11182301c03380650476253c0d3834f2a3d09e603a8a50848f1dd43ad8ab100ea1e0c47888c10172031c11c8247124e301c48a42478efa0f8400d8011029242ea084c56f047e042210ec5230e29042e432848480eb042c4ed96990ee61cfc55880cb018e1f0403a866f0f5e08743ad87750f0623c446088e910a61cfc3a480b9002209e49ae86310a6a45ac055897d0cee281412391ba84f31e0c47888c1017200440568677140e0d3ca1d824712c5087630c968c80eb5a6455889db0ee6042c13c80750eb61e0c47888c10e92031c00d81c50c4a18bc33b820b0eb61dd43c188e9113208744fb9091129e50fc4f9421d869e006c008815100ce0194a1d9695290901d63ad87750f0623a445480b90022087420880ab00ea27dc4fc89e3129e07b60db927480eb01043ad878311e2230433b867501ce031c00d91ff11ce467c224834f27c650ec01f81ed082e0794123897112da16c42f69191071e01d2123c06900ce073c0ea8edc83db0d3c3ad87710eea1e0c473885b072650ec02080c7003647fc47888c111d22194429844900ca0e54935867501ce07b43d68f251d6a40040e9809c843b1d6c3b887750f0623c446088e710b623a443288530892178c20b87ad0cea19dc073839503da22a4432874713ee278c88c92f10a460b2438e8a0483db01048cf885b11522194429805b069e0e441c9821d1532289c2d8911924ea49a493192f10bd6091c2418567007e0c4c0f6421d8bca062c0f188a910a601ec3ee87e3100220ac10e91bb039e49d4b0845e580d6019476186c51da50e562248065152627e450f834f24d212141c98fa902b60e5475645e3803a03242f182e30f821ee43ad87710eea1e0c47888c111ce467c4748853019619dc105847507b21cc42f28a1b1242278caa08a1e8bcb1d1c39f80cb003e49a43d0871b0a7a18dca4245e38f821d6c3c188f11182178a03ac06900ca3a6c7f38075039e49ea2f1cef30ced09e6063801b283209e40e3439587b224d213cc77513b65a643b9875b0f9218bc318878311d2214c44c8a7104f227dc097896c84f3479409889628217276c55896990ee60e5454e875b0ee21dd43c188e91132214c2f2863d0f8218ec0858a03154609e4513968f24c62a2ca6986af230d09e63ba877114061f24317897b151604be09891ba82171d6c3ba878311d2219442985e50bd218f43e687c10c761cfc085869b025e178cb4789f3142e0d3c0ae926924c600fc13c45e38eb6178c1a8869911b904be063801b2832071c42987750eb61f2431789f312d20d3c0ae91bb025e09e23e4c7c10e7e51ea34dc90d12123c2c317947b120d042e44c91e5021604c44a788ff02661d6c1a7827980820614035806500b60f648308ea704f201e446e87dd0d361f22085c10b0206172a53ac86114e91f363ba875b0e921e0c474885311321f34aee969d123e253c8489652ad3b056c020892b23765214430892cabbb27dc499896d26570d3cb2947cd8eea1d6c3a580c70036071c7bd85e306a21f34499965312d91f3631e89f90d8718f40ad89348bc7286c31e8a1e890b0d441f443958ee62a743ba87710c76276c55896990eb618f432185e314062a8c1a7912528c2239c42d8395090a16acb4e8a8a890b0c5c8cf80410bde091c3e684852655178e558863d2d32276c3ad85e30f06239c42d919f0bde57741a783950d86534aaeec75b0eea1e0c473919f0bde23a444c806900ce27e48488f9f0eb65772848c7c10eea1cfc1a889e30812253c3d0862f212227ca2f1c06b00ce178c7de569d8f825a3e39f87492d1d5a6e43089c4ad331da45665697953e2a44033801b002225040a7815b025a3cda928c0df043a494403a569587b20692b49c5850a3143ce27990f2ad23032c05c806b00ca21842d1851ead1f18bc312968d818e006ca3d81c4ad1718dc2eb56898262173ab43c06b00ce180ab42c77300d6019c2dd9684a0cf1dec83356858cc6181a833c3bd23c54186035806920c217a483356838312061c748568186a21f32b3fc23b034d59f631787a0a89b51343bf567b86ae10641c85375881a))))) (q (q (q (ReplayFast.packedGroup 6 0x57e401655d18b065932ad0c5b527291e363b7878caae31dcc33687b6aadb0804b1155598ee21c8c37654f3abe253caaa6c5bb2c1539ee02e805f00c639eaaa0c5b30ef605d430155278eae59f28c4c75f0c7a4622a8fc62d038d535e3cf8304a0c316cc9d285d700aa4182a6ac5b32725530645b8633251301542eb437d85b6100c1ff874f02360df438d484ba982212c94440af8a92013405754d3821e044c3125321877a4c82a67c097064e597aa60c1d52511524e3a495e8a90f035c03b543f8e62160c3db5427864e0baa9dec57309d121e688e841910f14ce63e0964b0f6d4c8e31b85dea62b1cec2f752e7a9261a2a7a2cedb1e8a07447a852899df2073c775484b83a63f42415c82b109549ee755818b1f5949ae7d2818b1d4149460138148a453009425a5217abca05228eec72705ba1c5a8c8d3a30291452e12c82e2a1a707fc1fd933c8fe315ec3f850bb8c12071a848c5710b413e160f28f84a0fb14144395061821a4c5281fc4830ace132a80dc0bb019e1682800c8b70f8e18cc0d7868f034e17641e182051fcf04640c14fc98ae2549a779c0151de53ea61ab83e89f3f300c9348c0c9f3708040e24f25840a0602774c08f011a3ba241fc241107d130e18984c29de700a425a4edd805600a41b5848e9da715d42d04ecd8a8a16825f6c70900892ed65f68ae704322ed2761c7c30d292ec608a961a964b06040bf80bb002a021a570c579092213aa476c8ed0432085c57048ed964a084c5d844c391da130a366c6f90d993ad602282bc9d5b14d49ae4ea78c5a194c3124e9b833239ce086817e9cc7080c0c04c0b825a5312328c651284e188a551d19923e12a663178a88952708b432c966d0d252a2e0ba81ac94e305141c44a5781c24a0c03b4a479d9a461a521c6b327c528fe9318c0a944f577c3a94a1f80ae09ca50bc7c310dd283e37b8f3093f357dc016813b070527a6205838692fb1a7c26f86f092170efc3ba8359081e242c48687c108663e8c02983b3229611d24bdc7730f66198c4b8c57b0a7925b63a8874b0c0125a63ac94ce92c718dc2ae494f86620b1249ec2c925e124d6111843108e1249e207890a922716fc301490d87764782485c3bb2641242602b9612920f15249de49038f861e2a47fc63b2ada113a427c6c50d7e431a3f1c1f5012a03ec91447cb846608c431a84688d8707d40e2801b26c119e602e92888ceb1b6c98e467381d20cd42c585eb912a213a191c0970646034a2f1c567090613220ddc10503c206ea231c2e705c6096c38a445988c611643d0448781e215c42a480ad003214f2121c3c3296d042e085887a843718bc485415d866257420a7c20b08c204ceaac867680b72a7403a821b00b624f43de8f31244218ec3db8133127a010455886790ce6053c0ad87091255053e03394d51f8904ce06380b91ce5016e10d815d069e1d9c020805b14de24acb29895e80b72ac410d807500d60194099815b1282449447888c10486016c0a785e30a3e55a4a9442439562086c0ad838b018e02e411c83e1124e40bc10b8914829f086c099815b128201d403487c100b6178c21687b5029e41941c790b4829f032c06482b10e0e0adc39883b7123104ce10d838b008201a403380651cfa3e7c7d683e1089204cc15882b71f363e9401a830d01c201dc3f287d3066504ce10d838b00ce3eb41f087c100d23e7c0328e7d00d63ef40ae834f00ea2ac47e581330f6e3f2420b845b0c8a3e94a3089130f9504ce03580650a3e161410d838b00ce3eb41f084491cfa05741a7876700822ac406580c70036004431d866f0486053cb4b8f3728c2121c49794fd026604c40f29250890f4d24892820b298223c2121c5b52d21057610d8767071601d4033905b123a056c7d6958f13c20f8489288e710b6467c3f1863b232216a42d5969b1391039e8d1926880b7086c0ae815f0f822ac489288f11182239c8cf885b11d222a44328853123a0d3c47e876700ea032c063805b0cde1b0c49a87b72a5216c488c84171242521c33a867711ba17ac2b384872a9a4bc4357824301ce0c4c01f92168fc71f043db9529082e26dc1ab83928f9b105caac47c981c201da2f3c63b0ced086e55880cb018e02e410d863b0cde24f42f382390f92247c55785e28f93019c032801b0022583c9a4814f0b6a1f2455787cd2d36416a3e6c7cd14ae28d410c926923ba215a3e6d1250d5e23c44609571141d1f261f089e9043240ba2f3c21b0c7624f45588279123e282c89288f11182229c4a745e3923a25042f1892084f30f04a5b421b843609e42f3469b8e12516213ccab1018e02e434d82791362292c4de8239043219e234dc0750d3654a452589e28d37031c05c806700ca006c008823902924d2233cc06b00ce1f2213ccab104f201d406380b900d6019c03286790d3608e4b0786af14ae08643e4cf970bd240da357c75f15591a6e03380650f82292c3db8a0b08ba1d7cb078aac8cf34a5420b867907b60f244f4467986a22ac406380b900ce01942249595047256822f3cab1043618f4020891d123e24ac49a8aaf1242178cac789408bc71d7c8928aad11d2048442988992772498c2f2892e88db12a4496421b9562031c05c893d08da250448e891f224a292c55788e911e608e4493892110a6220410d926300d2019ca6b907d1f9240fc46c93230836) (q (ReplayFast.packedGroup 6 0x134a10579b821e07d40e35593809a02b27dfc129031e564c8dd48bba65a139a307c6771176183a40dc71b060e15f440d46fb9f7e1bfc37d42e980560b8c17483270c9140ce80a86b520655e6616d840d060d5e5ea8f92baaf2b109ca2a811507820ecabc9c41904224e0abc8c5b30b6e58d23c8c76f0f215e3e20995f7070d5e36257880aa763103c9d8490d881e249c029890caf170d641df814107095e261ac83bf273553ce2d993a52a82175c0a1813d09be53ca1f3c2c907cd5e1e108948aaf0b1364825c28d20955e0e3c2818f102223c2b5bc7990f3e5adabc0c69f09be1baabbfc053009206aabbec359077e47cabbdd0b921120f947fe5321882609ac99051a186060c243cf840d23421562933c40f06b2249c1dd926708e55de62ae85590916150abbbc22b0d255dd62199316aee722b46b857718cda579abb7c02900320522bb6c12b025a2df2bb5d76b025604b45c1576b97b604a46334c5faed62f4c0948c5eaed704ac0968b7aa8bb0264034832b28b9504e04c857b28255da65fd812918f15d9e2ca9146aecb1d243a883b2aec75c9427e8ec0aec31a7438548d58fd2235293dd27b205d5d7e09891ef0b9d5d7631896698eb259a28f4c4a92645302e1a78c0b23d15d6e16d871aaeb300b435282e12eaf14d438d575584e2051c1c357538f2e5d462aa855b2e9f03c4055528f83ea4a3cb0c974d821e071aa0bc74f0e8e0ec2447c56303e6223a919c32d282d14a6207890c890312042944fbf9f7e34c2909c52f26a127a61ad89e882c3058490992328d7f1afc446483190621f92ba5c3c708e10e9612a83a505255d2636a870aae4f1224b9346bd89f21af292dc0fd24b55d1e9ea87c128f109f63e4800504f95d161c7827c8dcb1b8437487528dbf1b7c3725743a9561fdc20357418f5a1c3c3a9573f8f661d1c38a525b8642496ab9ec019010d275e1c789d6ae771efc347573984b20baab9bc69d0e221bb2b9ac58109d55cce1018182abfb045cafe573180ca03d406953e5891e4f92b97c20502f95cb601a972a8017002c13e572b81c601da30ec57b0c395ca60b883b29f9315147e44f41a73a1212369c6d31e815c9e283884cae4b5c9475d84f721e15c9627784f31d915c8e1c091e100a6052ab90c5b30c011b36a0788c90d992636425898cae3f0fc416346cd8d321b328b7c40d22dd2d8667f8bbb0262314a57ad5f127552bbe5778af516ce04b45b04af5825204ac6004aef95ea2b4c0988aeeae3b212c7a5571b80ae12e2a29c0d728a55c660268150ad7b01443ab96bcae2f01540a856bd89165af2403c23f100d05ae0b5811eae2b0c54449571380a25ac2b88c1c11c7d132600684c8a2df45bc0ff83feae1f0894349570dac1614f4b6f8752a2bf1a1c8af570b844a1a3ab84cae717ae04b45bf5707840218640e4570582360712b81d3a302995c06ad883849d3b062c74e4ebd89ee13bc75e56ff805612dab7ec21723e15bee2d994f8a9cf1d84a7345af835e16bc0d356f9851a0b128d2c099012e025420184070f3e1d443144abd8b5a04ac2e54a0f9e8e2af45074f45a242469488e49fd8126025c4fe46c78d8e3d1241fcf691eaa3d847ad80e9107d2af637c8abcadef024c04b8799060d5bd62049624a8af4ed4a2b4f47a8c62b1a421c099012e210a79ec74b0e9e1baa507ca0f15a1238e37b84f911c53b5676a8f3c9def3bdc7e681d31e8d5bce04b809506c245bab78c0c3016e0d2ab77ced9085a0d0c34b56ed8186030434b84469d0b1d2c74254e9812e025421e94e8add7026404b871aadd31e5c43756e78ef25b9276cc093012e5b8c34b84111db15b8e04b80952dc54dc62089370adcb0a34378874f07615b8e2048402a76b025c04a840b2769586e3b8869d2c355b862dd862aadbf00ac014836aa6bb103ca334f9b805217049ae8f9b0c455b7616d840d076e5b6e18380ef01595b66209826b06015b5e33192c282470d540918372adab1c1c8ab56d38e821cfc3aa870b05421bd2b64cda72d92394ab68c32d0e2d49e693c88d4ad9f1d543ab87592d4731e4b518d5ead9b03cca0456c389ee13f4b6156cb8a5e1c52a12c7410e7e1364a1256c3ad86392ab64c4f71c95249646389250e721ae2b63c4d50c055b1607180e11c45492694c86eca1231d8492494768a9315240789090ad87391402b96b0ad8308fcb5fc30d04fd347668e813117815af62a684b8ad43147428f96a12d7715449ad56b98f361e54b5bc2252d6b196c34756b38e8a1e740619625088d4e0e3b09382ad631d5c91d56af8eaa1d5c6af56ad87820ec2b55c73f0e8607ec0fb8600ac8f0f1cb2356a98eae5a9e37c8d5aad4b1cfc3a184d50bfa15d428f56878e7e1d0cb4356a3825a2d7ab50c0f101d6147ab4fc79b0f2a166c210c22b0d290a0618b838f08420a02b4ec77907715a6e34e8716ac9f292cae88e96a05b10b481692951e2e10243e0964ead330ff4793952aac9f593ca9856978d3a5a563918716ad230c048f38e94a863106488e844d059250c2977c35125dd187624b861d0a855a3eaf2802cad1b1d5c1d883b5040657fc7ea817cacfb1f04208843326e159b62168472acbf4d744828622ac9b1a74b11c4d90e461c1c9f8561b8e461baab08c7051e614b8e00b92e2ac1f06dc92655f98e463a5aaf4c0f30465577e09093a4abbb) (ReplayFast.packedGroup 6 0x207c8cb91a723b561560db81292cb6075ac29d2e704621a3ac28c4110f3e1e6432c92e70d1e08c4c27c1f92ae14e36227887b10fa214c475938cb09b03b4118538ba41606dc44b889d249623c49c583e8a3df47bc9054157a4d208440ab584b8242591ac24c11f1121611e8fc8478b08b0cc41815843882e0eca06cc0d901414d569aa80a0a337037c0f34fe988323ea27efd33118f13f3e3cf87990cc62a243b987b70dba60ca7cccf532d063e627c0d705233607122ffc5bb0bfd3a067f48fcf1fbe3e0446c8e80b0830e5c301583f879250f2c16c49f2ebd4eb63ce86e507711b763bd85bb0f3e1e743cc86632dae2a243db982d0886188c2be93450e1a1b749d6583dacb609eac1dc13115b160e610c821117452c6658c8b9f025a2b5a58cc13102522c62c1bcccd175204c462045ff8bfe188a835d06b10454d0e2dd866326862a2236ec6dd0e6160d60548148b06707fc96458318542094c181582f8eda47148308602a087410c18154df80ea537a5f7d2f91a1a2fbc1088b50a7872d4c594821715d5402e6c0900b17f52f0656d8bad04322f022ffc5bb27864d142ff582d8b76198c54487730f6e4d340ff9704b057198c2dd879f081a1e749e1934522a225b49a653438ee64d0a9cbc1b1272d5ce63a587450ea25ce29fcc66b27f1609e3a7874b0ea2096412994270dd946763a8806b06ce4674bca8a4ca33b0d9c3a8806b2f2a54cc2ed93b9304e4672c14c56b0c51609e3a787513012455ca908714a33b0da41b0875100aa12b402b804b00a21764271879f01a202fc0678183038e06ac0d3823708d61174184919cafe3046c0e55795827a050c016519daa7646727e4c62f1f915d1607d97f0adf70d94bca527f821a49fa8e5c3d923953af618b974489eb13d475e54258eae5bea7cdc707284914c62988f9a86fb10341be582581c201ea98cc1fb2631400611690008ca318b432842cb83d60b2a293c5670a4d5cb6280972c91771d0445d40d781fa035abbbc59b2eed1e461e58790af4f0194bd3582387be3ae2bc0c7772f015d562099754af6303f498855b38c6e56cab59c0c12d6559f61e0967caab31a74aac51dd8d424772b57d6a92d5d521e018948692fb1ddc4be49078ae2241a0ddc1cf03750c8e0348322926b0f0c49a54958c6a5252a60c7bf2f614e2631793889dd3022c77441fd8b6653020e6c1fd03995aee07896baa60b18cc2ef43f387e64c12b2cc43f2cb157fe1b295feab471594ad146c98ebe1b2209bc75d026d60860708f109fef00547fb4ed78c6a3b5aa64c669299154561b19514a92b1f1ca4a5081814a4202c0fc48909261772439d15710e61562783c7150e361604783571fae3e0b12c0ec0ed26b5476602991d8b03705240a68055277d20161118470871b0eb4996400b900a494c005838cae4b0144245854d09693b362b88ecca423036c90251558c42455273ac7491ce943aeb92921121d55336a6690c2b03318cc3e1868a91771d1c3a788baafab1f14bea52f9a5f2084c10c8bb6a5f34be459358178832600ac0ac3d92a61604e1e097caaf07056cbc157cb8f825f2ac08c63b25e949b69369124b01f1c1c290580d8a424b6c28f580b8afe46e2c04c143095a176ac03c29104b960161ef9140b0070d5c8d9580182fa043408c8a4cafff12942eb57fd85120a3439857fb8c6a4aea8b9c7752a3a0d8421e9172aff30a349744fc9a77e3f249c457f78e0a21babfac6330d155fce20c8fa9039e4ff2bf8c57724655fbe98b9233242944ce89993c4afdb04ac84157eb867e11dabb1c4430fdd58ce05395d8a4235d8c87f44cd8ea20d841b181c52c6509ee09881d681af15dc2d2400d81ae00c403987dd1002221c045805d03e215b426085e9242200340b3827b09995fa61b0811b267d5f9e41a87eb1cf10efe1df89f902824782bf2c5350f2e1c6c38c874d0f4a188ab9fc0d30cce1ca4bf287972e7d5f963138623267a1d243a6952924061eec9ea871cafc714d4b2f85c3029601540268fe4a4ab023c92a57e1878e0ef40a651338d1644cc34757df81f208e2beec603021a57527dfc15b1f7d5f6e170825c86eb0d441ba57d9857a5f5e19482928987091426157d5881e0f44be857d3836e084420c91f126f23ea2be8c3810e961e3abe7c1b71f515f362199266af975eb43db57c9885a5eb4a9457c7882e3ea2be2c2292f710f9e20b83e6acdb1f04204966caf870d5c46e4ff38cc63fcabe0c6632f7f16ec9ca57bd8d5a237267fd7570e9a3ab20c8c05f00ba0642591ccff16465eee1e5943caa4700aca91559dab3a34d2bdcc34908f551362d5875f28995edebb786a7232a005c0a4473d8d321d8c39e57b58b6a14d4b2f85dcaf6714d4b2f47cb81f21f2abd8c7710cba5ebe39687b2a80751cca34817728055eb63e0847508e657443da560180d658022b5c1c50396080431144818ad61202bd5c055252212dab84d32d09c552d600b80270295318e05e94b49673015497b478d8e0a1e32585d709167204ac0988b0a96732ce40948c62af530f3ca2457a781e651b29abc7710f6d4b2696487b6a4ff3a6c0cc927f2ae205ea2f1c4f326ae178abd2c05d061a4842bd1c0b7018208dabd0c28523e548f6089923ca39708a48e5579f8cae1a4c2b98604ae030f4c31981450bb21d442db85b92e015e761ea93cca843))) (q (ReplayFast.packedGroup 6 0x47c20aad82b082631b417f95e70826104408e840d0f3206dc399821710960554624920b235247420aac79908221034209811d2bce0bfcc158733042e06dc3cf85b3274a04f40e581550ee61b3430190611ff51b363ce85b30ee6104420989c105fe1e7c9d289bd0bae105c0b2840d1dba5e5412c87990f6e1ed4619982b027a072c99784bd08465c9c404874f0d9a313cb4a8c768d9b1d8437c86cd071e3e32404c7530d4a31da0b2c1430b661decaa0986709121d3cc23979482ab16cc3cf82ff0bae4e940a18411082627044de95e7036e1e743b981550c061224bca91f902ca30ccaf8956082cb104420995e7036e1d847d4886711d61e04404816482ab05540ba8efb1865212e10b863b0ee61edc20b938b189216cca6a860102e64b2a399c1b723e2208c40f8827104a226c92588c510fe482c3998c490cee18eca6a8c330ee65f1c3db4809a5fa311a17fd5e7265e60ac2098411023a10343cc82ff16022c1c5848b03036e085c8278827104a231443f8733889e105c3b9859f8f6e0fa631d8c0685ff59dc997841318e2579c08e82ff082660ac63642ff842606dc8f88823103e209c475880f234e492c46287830f0a06440c988a70cf61ccc39a850101c6190431f861507d20fb40489714859b16cc9d2932730121294c3397952be2095c8f941658826104437f8c44826b21941f3411da4520e44997982b08262e245b8840d08224eb408e8135046a31840b2986f1fb2084c10b8b0282cb104c17f4135a75a0594105813482cb48a4206982b023a104c5c4841116e204840b283c71ff650d40db82f718960b3484383e5291504760e5811d00522eb2166c6ff18a905965c48413265e48a43bd841116e62df49869844826b1034c159229078e4e6c0ba81851712104c9d68391059a178409a816505ff2ddc5ba8b7b0b5a167a0b2c84b039e0bdc17f8f831fd63f6c0818165007e09044044135a45205d409083c7034a1034c15939b030a104c5c4841116e20b342f08f8f1fa2040c0b28803241e04d420b9011036e312c62a86ff291540465c4841308222dcc986948a826b3e3c0818fd1024240941d783e50532407480882f7007e5c7409a539bafe207240ff939aa75b4eb42098b890722319a9d6cb89275a5db42098b0eaedb2e2409595e788262e0a630cc612eda2c229d6d84b2453104c5c482cd18692eb63bd97f1039244f406782012bce07fc9d684e4972b57c401686a51fa92e4e009922897132e4c1668121305610445ca8131025a2ecc5c48ad90b5a167cb238bac972b0e442088cfd17272e5409082cd0f3e4e940988c9d172a04845c9879f274a04c4094964716792e563cf812117264e941669875172a591c5c758758ee64cbc3cf8121274a2dc45ca879917aa2b7c10c910f308a214c3599262a21f22f443d8219221e473a5cac12d17262dc41a882cd024261dc2d69875172a591c09b8ae6972b16b409b8b94b0ef60ac16681211722591c571587597261c1c26c961b17f1167e37f859f29c12e4e5c9813130562fa45c9813116e20d44986987087cf1e6439187ef07ce5a6a5c9c79f02424e945c98bdab08b1e1447888c10f32522c887c7cd0ced2e4ec15879f02424e945c98d509a3b23040994b9396e22e4c3cf8121274a06dc68e86ff1a3d347610b83510f0a443c47488f304be2084432888126da0fb422a809b30892e4e3cf8121274a2dc4997982b172634746a781b717a93476997879f02424e9468e982b16e20d440988be70dfe61c63c288e9113219f435b910e97274cbcc158b71059a1e64c3b841730ea04c45c98be70ef616b43db863b0c2222ac4759870b0eb1e7c09093a530e961de926848510ce23ac3598784b0eb4cbc6ab585781ba615a085c10b089d61c6986878496e304843cf93a516e159de206841318812dc62068413306d0b36c3a879f0822103420982cd28c24cbc3cc8b71026259dc61f4b71b05610342098ba130e22dc2c3ac79f081a0b340909875274a2e7ac3ac79f0822103420982cd28c204849978799274a332cb3bc217071644849fe88f1082e2304ab88773180e18ec964546182422e6c61c8131274a32da166d82b08220b3420994612cee2ecc5b998718b5a57149f1567782623142a30c411059a33f41c8c79f2bbd0c4e5dc8c5102522ca2166c3570ec2178420c912127fa518447488e72cee219442d8803223a0e4491f824586260914166532f881a10443cf8799265e61c2c39c57d0a7961c63b986590f6e3eacc28c1f92591533e0498302a65f6144b5b81750ef61e7c3cc86590f6e48549978fab08864b9c9fd93930c0a4544a678581245661c2c22c2c9308961c638d91290e6161be0db8c5eb0db00840a4586b805200640a8411f82ee047ac34c79f0f3a03cc09c585b8022006c032985ab0cf57b47ea814930ce57c2a81d6072a05619e2449540b0cb1a3c0ce81f730a560f60db81313079618e393935099db56346765573836e55cc9345861836e16b4a40d4811f5131ee63d812f1871617e05484ab2ecd617689b960b0c052c8e5918c531a162d848f74af5818657c457a52b180ae4ac2c2dc1510355487632c92ca90571bec86a433384ce09b401642cb83a60b2a110c0e5066620ac1104af58ef6487457a4fb183d607a47d84c5f98be2cd40988b06b0b316cc9e258578abe23e28edc1d71046) (q (ReplayFast.packedGroup 6 0x8d47a8403db0564cbc3cc879d0f3e103420981550fb6083c0b28411007a2f9c6a78cd72b1a60b4693403d8f321e743cf87db007a26545d18ccb026208d40a68b1b04223d2c1e48c7f12ce0dca01ec799007a2f548f7899515c900f63cc81b7007a03640948995166d03663cc8b3519325eec0ab8b36807b06dc2f085ad026260f4b35820d10a2215c8d38825113a4d9c308937d0b9a15a401e80d90c9622c43f4420fa65e1044687982b082205940aa811d082610343cf879d0f32083c6858bb319721f6c67c982d19d9083e08e84111a2e083c3cc879d0f3e103420981550fb6104467e420f82ca0474c158413081a10441078215228a06dc5dd42158822103420981650f321e7c10a899521da47ba10ac5e128c2482c44f8899102622f410a8b172b122c0a10ad7bb1479083e3cc820f287a16b42e39145177629545b082ff241612149b98897113e0c548d3882710b2184413d83750c7e190410a824124a9083e2e385e10f3e1e64107880d117a21bc1c58b03030a5eec591914496072c0c44f882710b243b493483771736255458b4b03aace60ec905486f8b8e28f41a891ef1ffe21bc5b04a3d9736518463d89679e9a482a437c13107be2b62107c5ad0b8e219444c88a9241618445b094610c761db4107848482cb0554997982b08261034208879f0f3a1e640b287db10de31246258b73189a30e44b089951605258610991b090df1e643ce879f081a104c0aa81650fb64cbcc1595e7188231c46368c67042e06dc43791b1161d21bebdd886318691f6e43789672f761db42d99327305e1f6c76e896092cf16cc9d29327305e1f6cbb789618a0e581a3edc76d0b6625821c8c79f2ef1059608e841318f1055620987990eee05940aa863b07221eca0aac413023a259c206816518860554c158c6f036e1044629932f18e6085c51e87da960f08040e44a3d8eee1e6420b87b507231c8c63b42ff90ce226c9054165882204744b38d17265e04744b381550eee10343cf879907222c1c2d98a3d19c628d451c821705fe32148dd90dd10ae0cc45bd8825164207749d2809b02ca175a17fc967023a103451e8b07146a28e417f8b21265e338c1c8879916f60dcc1a694250d3a33a25bdc77716ef214c8874a3d823a60ac4b38d7b02aa60ac997811d12ce0e445838a3d16e3596cb7e4a3d95622ad46b981b7166a32bc17f8a3c966b46ec8df8fe8960f0e44997811d3056259c0aa8777160e2c262068cea960f1e64934885110ae469c9258825160206dc6bd4b01890a413c20b8d732a96556a1c8c11d12ce055409883911abd2b769d28d58947b49a442b882523e208445a94961a38a418430048638832218c7f4478d86a22cd46a78c97083256520aac11d30561e640aa97f717d5055608e8bfb0f321e340aa42ff8f3e1e74a79415588262e0c3cc8411081a4cbc08e82ff12c21e7c0aa896717562e64576835108325624aca95df17b9259e3cc97f692c31ddcb388bf28fff04b48f742ff823a608c5fd4155afee2eea08ec13302aa0bfc08e86ff0ffd0f9e2d983e68bcf1dcc24493f909c90f9e2eb954112b25352099c15505fe0474997982b082610443cf879d0f320f9c51e926910ae23045838b090266258499393a529be4bf425685b3171a259c556814915ba009c10c85e728052ab6a6f92fd094a12b409e8b951a8525862d9926910a621ec82b896117162ab48e78b0115b52ab63bd896120ae49a442b88c1082e1edc31d8aad0cee1d745e094f3178504ce934885310f6215c46088250f32085c8e196fd082e2dc4647877b02652dc697e8d3a961304740aa83e7147a60ac89a82ff24d2215c4128bdb2dfa354251ec155023a104489a8cef19fa055408e82ff24d22164479932f0822104c3cf879d264e12b49d292fd29be2c1c643940f147a33cc678869d30cd2c1e1a89446859b537c99382cd2a825e8c2848a8a96035504a6a884b0bae1224a8a9606945705d41e393aa87cf4cbc2088d0f02aa0bfc08e932f24d22164479940f1afa055408e82ff24d22144925932f30562fc41f381b71ae10f9e1a88395195a0f9c6bf49c183ba26ee18788099cf248b491b42ff881a4cbc67089bb101204740aa840d226a0bfc5cf49bb901210340aa811d082244d465b49598912581a4aac2130326063c0eb81dd0cf6038c01a935502d12026208840d101232ea425c5b3274a5504bca84890bad2026206932f02aa04743cf879d0f3220244aa89590b66212cc1c8ad7274a04f40a185d7137623a44298373069a0d3cada8b870ef65354aa0848f2c0e2e544ded2fd1a8526ee4aa89590f0644843ae8b8729e62e92425d38d082e212ca1d83730eb6347442b484b8e6a0d3c3c18b8711e21dec68e480982aa047417fc21705fe1154917887b0e6a531217fc217271a105c3cc82ff0d664d2c1bb875b0e66215a17fc217271a0c3c206878523d623a447888211182075c0ee8c070cf607ac01d80db0ac628ac47c421f83ba026c3b98165827a104c206879d1dba4764bca82590605055608e932f3056104c20684110f3e1e743cc95e705fe055461f8c39187a087c61d85b3274a175c10b8165089e4ff443f8c3111820fa4a6a4165937626dc20b81651862448447887730e671edc46083e8843f085c905938f180e227c31d88810ee6087a0aac413265e055463846cda3a6) (ReplayFast.packedGroup 6 0x350c58bc7150e360c9c8a54a23864a5ce227aca2309ea3b1258ac35d1f45217e42f967a96131dbcacd4b038ee6179c3014a2b86ca28aa0eac1d51da92c06129830095cf54646c34ae5812a41b20eacef703aa073c7724add8f2a1e6c34549a58f2a1e7423d45fb8f321a3a12bc5792a9a455a12ac2a304aa095c146804b0a12122412a82572d6217ec27180cf0306045c7f386e48bf7142414f825504ae1224025829900ca13844d28ae5010e02ec95f42578a12012cb5884892b9e13942fd85f701a202fc043817523f20a4a12ac50900965ac42448add15ce573c27280d10526095412b95372dfd2b9e573850915ba0a7c02596b109120a6403286e70dd212dc4d280c501a202fc067857f09c20a1c88f86e5223e5e548ce8a4d0352176456f8837046d269624484b70dd21b9cb5884e30b662b9409e91f9005a025c049884306062692573c50900965ac42448087016e02fc8b284e509c61b84143841d15cb12dca7b84b495c700f41844adfa40e111a56ec50900962b74043804b0a120a14244828d2942573c2df960727252b76244850900965ac403280b7017e57c427284e305221b8451b4ab59a12343c31e8d04955b022c0488ef094ab10341ff4a3da23e177251bd5752bb928cebca85da916316c467c4497916219ba1dfc099092e0efa4b4c7bf2cdd259e3a989058b8624124aac7f90b7a463a482c5c1005923e665a8d17083233aa24bc49712d123563a6984891631efc3da48a5879e11c244bc62d0f8616ec796876d0c9e6194300486f8d2a07ec34548178f7e298cb30868e901f21842548595211616dc98f85188c375d6c2be937683d71d549bb975b05b64e641ff916f0f4e1e8430d876922461d4a0ddccef178e085c695400b871e211c187800b109101ce0dd881700e5078e35282d90e2d07860f081e903c607bc7e941e1901e07840f58f90901f3e147bf480d881a0b6c18247db8826513a3c6c0971e110fe60ff83f92e09000618680e10002295a323c0e125064d4a30fc0bb019e1692307c6a30d4a5e52305d85d12e205d435194970e2e0fdcb86459fa31655a49ca45698eae4c1a292c42d08120ffa030d50322a1017e02f80611f41107603280472d1d0e9e1d397d6877716ec30043558df61c2c86a4353810a1c2a166d76b15d604c4587427b840605ea13bc7b52ba21eda10fd7052fe2031c31885312bed01ce01980df031a01ca10ac0fd0b49083e525843307765eb2106c61f120a5c1c2ec41b38ab209dc2aa416785b21a94b16416585b209720abc4432cdd0556b8486f4823b16e40a440db8b6218f445240d986ca4a9a037c2d90d4a097201ec03d023a2fec997811d305600f4107816502aa104c206806f19c61e7c06c8d5901b6048456e40db9ae606dc55a8b3524d232bc42b882523e208440ab8b5481b335cc0db87990b8e04c4b358b3510a2215c65791a7249620943bd8b0080df60ac01e811d1af601bc0db803d023a2c22037c16500de04c41078217023a60ac01e840d04f6208c8cb889b241659ac66e406f841e085c08e982b007a0594206806f1aa6333c0db8241081a60ac08e803d167e10441078ccf01b20f1c9cd81750716059499785e10f32042c7e88f83083a613c11b80f301da059c7418eeb1002235206cc863193d01be107811d305600f40b28155081a1e7c3cc806f01b206cc06d93a525fa048469e81b7166a32520d9c35102520904aca84191951036e10b80db036e32a49d284190242531a06dc5b3042e4e940908b35162a1dcc09e85d70396179c30188391fb10366037820f265e0474c15803d02ca055420984110f3e1e743bd80d901b62d340b4d5df16e1036e3cc812916ee49a206cc3c701b101bec15840d007a047466e820f02ca17843cc820d164201bc39d834f06a60d54642877b02522ddc1bb80db042a21fa06dc129042e2ddc1bb8a33146e473c22a8417061e167c45e88bf1042203c0eb81dd031e06cc06d803b02d2493c32388030c1e1494007421590222094460895480df04a4519821706e6565442b885310222094460887b03ae077422a81b301b60c3c10a8cc1180e064c31f806f11f1085697e8cc6841b103401e811d147216cc0b28155265e104c3cf93a50bae08341a78c85155a0f9a106c79f274a04842d985d7081a00f408e8a39146a083c10b932f02ca0554209815706e6321442b90dd104a0cc410f41578b660f9c9d28aad0bad036616683e6807b083c0b28155265e104c20684110f3e1e743cc87db007a03640ab82170eda1e644ca8235029a08340948f4b079208541208c7d05ff2ddc8dd424182522dc210ac14d046a4112106c799132a083409885ad0b96227c41396fd163d08364ca8b3c82af036401e932f0f321e743cf840d082605543ed876d041e0594208958d132a08d40a68157041a2b7c5738adb0b5a566444b8699297908361a782191ffe2f5c5cf87650832443c8e7885510fe230433b86ad0c15055e5ed8aeb1ffe0d445c38ad716320f2410c8f4a81b3083c01e982b265e1e643ce879f081a104c0aa87db02ca104406c8ba106a22f4c4ca8235029a2b8c10c812d2b2a3d2c20c83c9172103663cc879d0f3e103420981550fb6083c0b2932f305603646648799132a60fc62f878c81b3104c3cc879d0f3e10340aa87db132a05340b28131007a083c10b8411265e)))) (q (q (ReplayFast.packedGroup 6 0x214c44c91bb262e47944e6423980d6019428f85952bb505764c0813113b50326503800302ba0f7c0018a51130a032411c820b07a6437c4f04239800608e41e989e08473171c0338065003600441b68151034d03264c286bb0b8e000c03380650036004419889ad07a605444f081312376215c429882510f6069c52889850196032406380b9041608dc0ee81d7089e1efc04d81b1082e106451a880d29561cc4aaa415d8b8e000c035806700ca006c008815d157e0f4c38395db02a2147c2ca967e838b1efcabf415d87be000a006c26b0579000e0ae806b00ca2e8c00681c5000614642ca892c80072e8c006815d000611b449741c59746000c006892f29d621b45d1800d12822ac4499912511e223043af8a51122a085c47e8c06801b08e40ae806b00d2019c229800d038a39d4aa08a74838b0714229800d0b0e0194033815d035a2c54090841f166e08ea20fc06b00ce019497e94dd0c0a1d6c7ce841f0a3d161e0ae8b15028a273497e89c4801b114c0e2800315062e34006445380ca019c0d6820b162a048452881c5018e01a443e8453028a25242c388d913620ebc73a8aaf082e054c4db8ea70d9a274246cc20b14a257045d24453800627245be89f3175a1d64105815d14a203240638417088e4e0c20586f708a521f60e2875f00ca019c0d68b1502420db411d985a883f1bdc8f6834f13dd08ee528820b00d2019c11d83af0eea105c1da844f069a4f4a11dc23b02ba107c03580650a3212a44f7441f82ba16544f7423b94a2082c4a741c5800621b4033806515222c540d681450416278411d81c51416107c20b8baa883f0484528886d2216282a0e2c985028a278409080c700d2019c73a8aaf02a628d4753926915462aa2001cba302ba21b4528806b00ce01945d9800313c225040e2841f162a06b4090820b10fa16b42d58aa9153e193c302487d889e01ac032887b1132173424e85190b2a2a0220fc86d00062e8c4a08239847628520e2c759018e01a40338417075e282c20c8a352c32102c71f812103625d344c29685153e071455893c9209d0716063801b2f2d000e5d98ba314a2031c03480670036000c5588239123a1d640e28417075e247c20c892108165e5c71f41c59562171c063806900ce019400d801116f624cc892938511d223cc43288991102052c48a96191242071422691e5039e3a0c7f48fe111b23e0a11cc0031562171c58a81210472420c006cb151782019403381ad14a2031c035801b001a105c43e8605083e106450d87bf14c61ee49ab8e3f1d2a1d24a8f974d152a188a43ec41714a2032405c887d13ee106450d8fef1c7d21f620b9316801b082c5d1815d14a201ac034806700ca2f5c7d390b120be3a8c43e86f72d42147c78c8f9d001a42da43ec44f10fa23ac5ea4bd794a2082c227887d11d61d640ae80c9018e111c20584530dee2f563c09383166e196420f445380d60194344851e8473171c5be8bc080072ecc5d180030472082c50a8b7d123908e633880c70172114c11c902e88a7019c0348003075e105c3388bb314a2114c5ea91e30eb623f4a7e4bd5a70a2732001c67117ba000c2298b3717ae23f65d18a5100d601a4033806504763e3c81490191d163c14917445380d6019c3028b150c760484a1b400397ba2f543388a511746031c05c806b00d2019c03288fd0472247c7c7902920323a2c3b09121071e53f4479856d03e22204001845297bb29445d1820b042e285448a4bd597662e8c06480c700ce019489285ab11d222642e5812117aa082c0d2891d123e58647d6844717492f5689288e91132461c24e88f11182057403580652d2619ea5d9c06700ca2ecc09081ab17a92f5e59b94fc97ab0db42e394849787037c070922e976744d45d94bc180ce616a5d9c86d17460db42e3806730b625024a7c06900ca253a5d1c06700ca49ec06380b9030a08c25d0c06700ca59120aec15d17812856033954682bb031c05c815d046122863a8838282bb031c05c823700ce01a40ae83af082e082c528886d14de01045c68bc282bb2284829820b10da29bc0208a5113da08ec020912102ba4ff4474905b082e106444c8a15262e5864ad48a5e9143082c02088a113da2ecc58a48a19142127403480671cea4f1411d48a194a221b4537804100d601a40338ba3075e105c5e0820b11422e84aa08bc29743007c0088ba0914322845e04bd38ef653725e1d38514bd2f060338065035a49ecaa44bb3824221b4537876114a201a4032814520b6253e1a791ed21ba1bdc4a7415d8ec21e0c474885300d201941a7837102ba48ba5d1c0411746414ca758a5f13da294406480c700ce01945d68417088e161c0ad9549232606ac0d6905b0242082c8854bad80ce2eae7d68ba5a16a01a41c790649747007c00885c7174312dc85f4b9b8dee5422436c86d2af12e46090920a971b019c0348e7500d619649d74b898f7a5eea5c3ce7109e63e525bec77523c5232e34c88ca96f719649fd4b7780d601a45b9c69d0e4647da5b8c0692ab22b0a5b0c2e108092d562da9122969b1024216953b2f912cfe1ec8b14966f1d7c3b089f6964745fc38b4b21ac965f2a58dc3d92f8913d627a8ecb21e64402484c145079e242458ac06500ce06aa484c14527623e8c3a885db0bb218dc1e7919306be2c543ab89090fb61d3c3a587511633) (q (ReplayFast.packedGroup 6 0x447c00fc4a72d1500760708160803703f494c4011821a05f2006d5fd02f9000e001800d07b64884006c003001a0d0c00e89190006007c1e6806700ca49ec00e801b0022007c00183cd1742052c06380b911d608ca00fc011003600740a4800d00060d0c00f891880b711fc250404188fe042200fc00300ce0194b22846b269100760a78ab1003e2b3400e86f7001a000c0338065056e0d0c156804100d623c44608069034a4ec403a805a80d3048403588e910a6004405c80ab030a000c034806700ca266c0a28243166e09e411c842d216a41947558fad11ea3c7213cd243131108e64f191bb136d0106006801d055a0adc0a7801f159a1bdc03588f1118223a444c85c7000608e409093b1008108e68f28a9c829f169c43e406b8006090c47e401f8006019c032801f045a550a00fc00307b22ac4566801d0dee01ac033801f029e2854302820b3021053e83387610eba2454501401fa9d62f0200ec00d000601ac0338065003e004400e8759079e24240d6814f096e234c534414f800601ac032851f0a3a576c2a78468803b0034001806900ca004400e834307b209cc16140cb879e103c3e3822d08e9016e3e0814e8083000c3e080751562053c477400d84f20034001806900ca0f64162400d84f2010400682390eb602e402d968700d6019428e80690582032c2d1801d0a9e1a223adc06b00ca147400f80110b2a12e403580650a3a01a4160801d0eae18cc344c903143d010613c800d000601a403282c1058a097c1e0804114de248482d45a787b2000a13ccacd0dee0034001806900ca169c12f82790d12521415e89330782247c4ed806504be01a415e800307821e0447488532376281a344c00300ce0f64c2d42798b4e097c006823904f21a240348065127e0af213cc01b002209e22d3c00d0472006c00885a70eb609e60a494eb00b618cc13c85110bbd1d6e2d3800d0472000c06580b900d20194008801d0d1224fc15e887d04e610443e085690b451a2659f80028b4f0034008801b02a2000c2d383d9056252147ab45a78022006c0a8806700ca616cb229485123a44d4497400d84720034001840f079a1f1c23d87590d11003600183cd001a08e44d68ab112561bdc00183cd081e1614a5c875b0b4e19ec105892d8f8211ea488c6352b9123ae3e38633274508e64758acd1222000c035806900ca146428f849d079a0af412f875b0472000c1e6800d0dee266c3bf88e9118e22642e487370d711d6e3ad91e3123d24ae001806900ca0f34162491f8ec21d743838a0291d7276c475891f000659f4503491f8006247c1e0898e923f01a40328011003a09cc15e48eb959a23ac4884903a2d6000a475c761123e23a44298981069e0dc49ac812f2376097c090892b23d224b4a75806700ca23ac0d58075120524ae001806900ca24bc1ec82bc923f01ac03287810dee147a488c911123e25045378279916e019400190010c66252400180412a92416c52f892b04f227b2495c75f008224aa4a4d5c900052506488891f0c66000c3e3801b00221a541169190927f000c00d801113cd247e48f8a6f0082000c1e089ed0ec20f64aa483cd20b624ae995895e923f2444a75891f1222000c035806700ca007c0088b1500b65914207838312561d4487585d90c6e12d248fca6f1222000c034806500820af412f891f138652dc490d3e313d9247e06380b900ce01940a2823324f624aa488ca6f126624840908911008201a40328a5d14be0b143af8b9b23c924465378933124204840348065127e247c52e82c520ce1bdc48889ed0ec21dfc4748a5b14ca22648c5920b14c1247e0358065123d24fe00d801102a124ce001804120a60f641e083cd2a9227b44e187611816487c52f968514c124860338065035601ac03380652c8a24ac48fc91121d524565bb8a04847708ec1c3490380061f0406580c700ce01940d393b908ba530a47ecb370efd23be0338065003600440a881a500b5161e2c3838691d7522400148d98eae5942006c00300d201941a1800c90fb000c0338065045a06b2436c35b0a491b3631c87a08b0f1d4452645538c5e4eca236c9030e922932229d21b0fba1f2220fc091011a3e2211dc7510bb9000e0208003047629a43838ab884772dc455c800384763cc40018acc8477000c56687092af104ce1a788ee819308c434a4003800601040358065281e23a44798865110208ec064841f077a29a4503851d056e0ac45288ac3134e0edc209943114590326a0788f3110223a444c885301921274abc89db026629ec2548a8e826704b49f940c9808229a406480030efa0f8403580650a3a146415b82b114f61654099441f8df21a64a0788e9118e127435c825f11e622044748865000629441de8a071586269c2099431145a0b6cb48423b819224fa099c0c90082032c05c806b00d2019c55880750b46016cb43860327f61d441dc87a9082e08ec09983090aa61e8211dc0c914a2473c48c40c980060f1c02080c914d108e62548a7a819329ec11c800300ce01941e980c90dee069c0358065003600440a884a90a39032600183d307be281c064812113b6544c566423980060684064c0c923d229ea064c0c9151d05762f48fa48193000c1e98a070192171c008801b02a21d8452880c70172019c03281a7041608dc0ae82390dee1e049c188e9082e) (ReplayFast.packedGroup 6 0xc46a4b1580062d3240bc003102d28de0018a36877f000c1df4a33800628ca4aac00312a9183e001860e9097000c4254b0580062e5257ac00323b109de00182768667000c1994acd80065e52561c00315e92afe0018f06957b000cb9f4ab9800640b2558c0032fdd133600184cc955f000cba24aa980065f2a551c0032e012a7e00194f2953b000cbc74a938006504a548c003247922460018890951f000cada4a83800648aa540c00327c929ee001925a94eb000c9194a6f80065812534c00321e92996001929e94c3000cb274a5f80064ce252ec0032a890cfe001833e94b7000cb254a518006595a521c00315251f8e00187e293f3000c4fc4a358006584a214c003085128b600195f69437000cadb4a15800657c2505c00324f9281e00195b0940b000ca994a03800654f245cc003117127de00192aa93e7000ca3649ef800650524f6c00327d9279e00193fe93c7000c7da49e180064d824edc003254127460019302912f000c95140d38006034a409c003224d00b6001802c8c4f000c88f43d7887a4c5a0f5cd1f19de189c3de875504e207ac5e38c570262305c6978d19081a46d416d82471a52546c69685ad297e32420f5c3d70c4e09c4205835b276a2f1c6958813165e46dc09d81411a5e153c0f58c1690270d6c3de8d19182e34bcbae82db1a52114444f8abc87af189c3de875504e20f5c31a85cda70e305a1ebcbc704e2189c1eb8c5702621ef4258959d0b9a349432c9407112e3244694812f0b5a567a2e6cbc718ae04c42d585cd113e21648dd8c91239205347b943d787ae2cbc5e388132b7a3492409c12b0422102c8f2889f1026209c0eb81b1031e54740ad8c90939b04c40958b04923b000c3b4865912390f5e1eb914093931a8cabd49c597620eca313ccef0c4e34c24e1c6311511189e3138271178e06eca1c8c570816270c648951b182e0b6c69749c3a7fa105c60b96791a5d26b61ad83d32799189e68c86270cb248543b980030c6a29b440b46278c4e26b468c86311a62349469581bb117e34a24d8c217117f562c4d888be935b189c31a8d188c4f09c431389ad182e34bc6778d31178e06ec16d94392a36315c64895c11d2926de16d97e48c4f09c44d6862693631d7c9b449ad881a305a313c7bf0f4234943ac8d3118ae42145e345618ca64e521e5d1570de909c668f83cb1a3218c4138856125b2305a2b0cd1904e21ef43aa83cb0c4e34ac0dd8c1719de2f1c318975d0f42315c7e781311a4a47942b0889f0b0a209c69781dd0a6a026c2ac46279a3209c41e586310ed21282196d33d0c4d09c66988cbf0796347c13887c1065a18ec32986630cce19a46958d250b561d7c4c48c910eea10cc4d686fb134e0f0414691ac935b000c53692f50416305c20897ea93131d7c2d583571312269e35486b1132126263af85ab0efe23a444c97c30d56461a196c2711a320f2c3188c171a5e45ac3a1939484e332fc1e582710c76194c3318d250ebe2624648899b1a5606ec97a427187963464138875f1a4a5f046974271997e34641e5832d13123244138899b8dee1bec14695591a5d09c60018d1f079632fc68c8a6d0efe23a444c8c171a5e14d4be093951d3e34942d4874d0e1634b48c39757127e1adc16c8c5720b209c4482498999de10640dd93fc865b000c3df8cef14da266c648877504f2298c20b832d088a56dcb24820b2916262437d499ba24223a44328fe9223a06c41648cff1a5d26163ba8984931f1d2432847ff85d6509c19287b487bb1a74b2143cb9a3e0f2c3ff8d191a5232fc60b800314da1da43aa84112ff62f1c6958961165e3cac1ee8d252f9618f420b843330c232424c0c3d124410f2e68f87ff1a3232fc694898119de315c5e38131131e06dc59a8b2f19220f2c910498f842260f24c0cc171a521d5420997fb178e34ac4b08b2f07ae48824a0c3c924411ffe68f89411a32260469886fb141e1bdc65f8d29131e3f7c4cd80031a521dc43e0843314963a5c3ff89852dca5fe4b37872322fa4bcc21182052b6e4d7a4cdca431921263e00187710f82103c10783cd19225f2c20b8bc730c218ec4c4c0c71a5d26160018433302526066988003128232fc4c28d2914da315c4c08c910eea10cc52587ff2f5a104460b47ff87861ffc5974985997e103c6948a6d041e32444c0c76112bf16b43bf88e91132253ebe186ab0cf925263ba97cc9283347c6978d29197e34c467789410dee1bec3589559051a399c64849419a62305c2d6812519224c8462b835130e124fe1a88136824b04943b08d2d0f021c8cb4d88e90592418a499c28d2ab104963ae869906ae0492497d2190609083e0018775041d24ae89b87149243586c89b8e9e923f0f54910491d902e485248cc0f10b41245616d94ff2eb5240e48183fb1d59240e29a87b10e3123f69ca874d11dd23d609089e891df18c429a975721a6189a475cd1b1a4121f631686530e9a1d1c311870d04f11d6e00184b51d5a070cbac4689887a53d22d3c7530a9f000c95944a18006194c4a6881704f111a609d8242848f1c8c12342798ca64f82121c0032b8508e61f7871882c3000c13495b10d46259a0a7c23715650426a94873f081250640e181c12f2d031e391947881731ed43a38e7680eb0f64238406b8ca65cea034c6630c01019e8ea867a80cb000c0499719005a))) (q (ReplayFast.packedGroup 6 0x32e609f802c996f0f0450786f7045a02140d681711952204c9c891b90d264c7c26792da995310bc1a08074993f08bc1e0834908e132660dd879f0841166e4b487bf0b3510863df8bbd10261082250c62d0941166e3bc8a0f0dee0a34ad783c7010a325cb7c82c306660d2c89d8a070b3606bc9c886950baa289264bc3652c6d205e3df8816992b1cbc39680d2837710cc0dd4c91851a0ebc3bc83b12bc21bdcb728a0f2b5e136450a817d00fe033405d96f905860ccc1a54c8f884e0f04a224c87881226125e1c217245e1e0c75588f111e62f0c03d88c111021f7433d8c0723860c3c44741618eea10f40b091728bef17dc3a94c7f98fa56bc146877900fe020c50a83b1076a110c98d4c7d89ae1cb48254c4d86b214a4626810d076931eead7828d0ef2283c37b87c10866292c74b89852cde5b94bfc83b1292657842c1879f040a108c50a80d3305242049f74c73ac564cb4b1a4c61abfe582262fc28d2aad31568e580d2989f09bcbc54a37942a28da626ca07124d312e24e859e98935564623cf152d2d30f61e6961906b645ec134826f18161d645488c47151e1a7409f813b1879311e54894f8988b16f45474c3f845e5ee261ec35b081245ec1e6826f2306586461dc10f029530e6313801e986714ccba94c3187b22f22605c35b079a4f325f5c5b30c6644cc45b494f8b5a253a03ac22d00e90eee32783ba97cf18d434a4bdd8c6645a25ebc3cd0fb52f5609891ec97931f1c7764bc78c6a59a25e0c20901a52efe392872701a52076392881d0af24d421e5c3cb26a12ef632f970a976706dc9b54bada8fa18525d5c21925592e961098fbe966f0f649b841bb8eea0f0c5544125824a305c20881ba94d727841814a3da87e1ed24cdcb371479173658d8b20838318dc8b541bb824a1f040e085691a31049667781bb29b2266c62b8bc71a6204940e085cd0df6305c1238d2e8b9b305c20685cd1a5634bc16d82472a3634b4648875d14d64242210c42101a529ae12f8b8106620eda4cdc1bb024a46f40e041bb838204945358125133608d40dd8c171a5e091c37d8b2f8e1641024cdc1c10b9a04960928cee927f16cc5474125824a48841ef81c1127e266c65f8d2b165e2f1c62b82411a5216d431793b91a5e5ecc68c499b923e049249fc125038218cc5d2891f14da32fc5978bc718ae34a44e68211025206dc31d91da8c7f189c2ec41259a6218fc09281c1178e266c65f81bb127e34a454fc62f268524fe53681c1036e218c49f8c90933706ec6958bad1a4924fe49f86371a3124fe3ab8135953e0f9a092c1c10eae1efc31983a3174a32fc69888ad1a4a34a42d88c171a5e346495d966918ae266c1a88d2f0f02049449f88e9192204d46964817902e1eca4cdc6f70df653045d0463f83822eac65f8d31037634ac9568c91175a34944cd863e975b49b46978d190c7618f4ad08d28975707043df863307462f1c5d28d29197e34c46928b2f036e084489288e9182e2084b3481d70252315a5d2c6330f7e16d49dc8ea70ca64b320b0c1612a1d29ae3de8c171a3210342b445cd8eae1efc31985cc94cf00341d7463f8f0a23c447988c1110234bc68c97c114d6299c0dd8d2b1a5219dca4584550cf6190431f841b21952e863918ba097470cf41a280d297431924271961a973702f489f4b958f7207e43904b8d81c63c425c5c7710e461eea5bec1f703012dee05f80cf04612dde33580d296eb15dc2ab4b718f82118413b4b4d8a9e1c7259fc4332dda296a56dd61523fe197c5314abd8ee619acbd74ab99dba12d2530d26b204125a62218968939b1da440b949090db106410c91c7300520ae29a8e9e8d9f0a1ca5745f58e160f6e16182bf01ea021a138c74d2f2107ae15f9731058505563a6875102a9070613881eb085a5b8c0e083db157107060e08d1e863752d41c341c184e207ac21696e3081207045548771227220aa0e0c1eb07b20702140c42d0f8254a4ac187b4841f10b4b718409079e083c3b98aa8838309c40f581c1085a3a3414086fb0e4634ba140cb3f04e207ac0e08773162a47d42168e8d0f8255c4331866b2dc61024b2c80d30636053422483e3130a2ddc23b8bc7139a372c1408f7d256e17d438586cf2a490c6e21684090eb20d6c4368e3f227a071c793969922da009c014875306fa4cdc35341c19a620c6c13881eb167e10b4b718409157a59b4a988aa901f229843a5913904662dc47bd81c116992af613881eb1a320c6c0a6842d2dc610243e0844907c626145b88abd0c6253240c08281139a2dd45de8b8b18162b6a140cf7d1ee23cdc38582a503de1aec1408f58957b0c6c13881eb167e10b420487c1169a1c2c89c82b726ae1ed4a9c847686372cfc1388a3d03d5083e21696e308120d6c107886d1c7e0f3cbd493d92cda54c4b0c82ed2efe093418d8223045204ecbcd802d05ca14ec55e4a3d885a0f3451e966d2a625c441a4823296ef5b8c532c34914c92dc67ef8d251922302c5974b4d829a2dc44e68f7c967f07ac1388b4d04e207ac68c8b3f021256fc204814d16e227346e597fa96e32f245ba8bbd177e2b6c3af921e969b08b4c0a4b3f84e207ac59bca3d0213194c0844a3d885a38fc436835b079a59b4a9893cd06824a3a001c00314791e36001878c95cb000c5724b2180062c824b3c00312cd2416001890491ab) (q (ReplayFast.packedGroup 6 0x134c251890709353e9e6a18fa7185940768be8554a0330b5c12e46cf8d9e189a397c72f0dd940463e3822d1dad40063b884a09fff2754a004d7d8df235f27f3c6f917ed3f8613886f919613efe7df8c9c9fbf08b4aa84c3188220d0c6184fdb824247a24e8c9d12ba53f4e2ba857715bd3f46ae585c89f9f4c5c9bf92149f7f50e45cb4fb58ebe1d846514fa9835e04340d64fa7895218dc43091e9278216dc2dc983526153e8e1a78c828d9f0b5c3674fa184e232727cec27118ee1acc9f18cb29f2b0c3452b4f91895215727c7c4ad00a6177a7c6c6271f12052401684a500053e262ec97ff15993e1610187b69f0719b49614b01a2360c02501cb01058106fe2068029002a297450182d3037e034a7bfc77301a64c6c33686009ee7613cb144ca18eba32827b8c3f903fe3d460a983829e9b12b42528a2c9e6f16f4aea4f198ea20d7caea4f11840e080c302431b86ba0c6a784c4d70cdd3c1e10881dc99431d7c3b08ca09a37346c18046fd82621bf24e8c9d11ab53afe07683049d6f194c1fc8a62927f1d5c49f48e3808a0b0240cc8e310323adc27d8ebe9e0b57ec75484f921853bee2d98637003e2b349d2416b837e05aa77bd3170cb2525452d4ef18cfa31b2776c8f523c93b965548b2114a25ee276ad66b0262468a765c6ff02493b1e05e828b2b993a8e14c82af07693a16066952c9d0716c43c44e71ae6a4c7c3d94e67868a02041634d73888a5ca26b3c7290a793566af2814a9aa7108432e88169a9f08141dc4d31858e0e641604d2f8cc618bca384d2d8b7e2ed2695c6590d2134a633193469a4f189c2eb4d25884e11c24e8d43917ed117e23a868f13a21a5222bc45708bd3486a1591ab0b45347e5bd86909a3b2b842ab4bb58ef658f25a7cbb50422085c5a74d1b809e0c1268cceab1ed606348174237817e033c11b4d0ba32a579267cc775088a197c3db4cf38b565a02678d1952bd9229e3c188f3110223c44608219114e19ec917844f0ac603a40f9830f240933be31687a099db026c18246078b66181a671c21b0af6333a66ec195075d335ebdb921688c7118c38c4ccf8b6a18bc665d829021e18a2639cc73076933263138752997f05e41044cb98eae16d43a94cb7895a0162648c4ad19221482654c59b0059326602385dc992f1d5c3138a6e9923011c2ed4c878886034a63ec04d061110ee21c843b01a531ee01e830698e70d641cd817d021a0e0a4fbc59b13ed31360a38cb8978718dc5a985d90bae129c5664b538c6e16dc3138acd095e177a4e2c6a10e9a1a7c56685d8934f0d8476389c52e85203e37786ed0afe59ca2cdd2890bb10e3698d81ac86270d4412f926484e30c4c138877d0df61be43be838d1ab64bf48bb438d8df22fdca1c8c4c86271bfc09282710dee317c3a6828d09b23a14bc28f9b141e58fc63e872f2ee22a3c069807f27d2147407e8cbe84e31be43be8313115a09c437d838d196e313437c8b590f8e2fdc1e0965519ca109c9b88c2a871b1be41388c4d04e21be46898d6b071a2d6489288f3110223c44088313115a1bfc63d8bf6871b09c437c877d0df60c4c042838d1ab61df43df880f22ed0e3613886f9071a35aa138c2711992166c138828d0ef20c4c37b8b53134e0d641de83b1076a080cc004b538b3609c4667828d0ef2335c3ac8359077a4c841d883b50406003434e8c2c8b3709c418986ff0efa166c5e18fdf2642305a2cdc3c7051a1de464b8a0f0dee166c7ef875906b2313c4488c7284e3333c18988ad16a609c20e5c10f039509c6643827106261bfc5e1812484e3333c18986ff04e234942cd8b45115a2d4a643c6f7190d09c637f8313199e09c44568c9116a62ca2648cccf062622b437f86f7224a23c447988111102321c63dc129042231ea643c93316b531ee9a5922f089e064c131830f14ad09c61468779141e1bdc1e38c970b36421468f8271149a4f140a188912c6a1224b154bc39952283ca608c98934f24cc63b46b18b5229321c6d12511d2226435843138df20c4c6b5875f071a2d644d38b531899269e37c831317ed0e3637c83131ad62f0c6898c4d0df21df437d8085078e1d7c4d396a91ab60e3411182290df2283c37b8c7b058a0a2406983a59496160c74b438d810a0f1c37b81af035a050c09e8c87141e1bdc1448285074a00b4252838d0a39321e1628c7b868630aa4d3ca0f0b56269c6438ce497871be41898d7d0efa1bec6b58bf7010a0f1c3af86ff17853136ae9932118552f0e0c28ab715762f0a189c6ff062604925a9c12919c50c4e6658ccf0ef2283c14695af0626359c5a9875f18f60f046478c4d19c259546384c7b8ebe2d4c37f8d0f224a084447888f3245e2044440844f082e0c3c64883bd18e204a49a5819304c6295a189c31318f533266349321184531ee37b89331ad90c4e63d8ccf19961bfc37b831319ba4c846644cdd8ebe27644ee8b0f18a2084c892926d245e23c447986450c862304440867b089e03a4187889286271d7c37f836d19ba0c4c671c6b3269533763af8217224a48bc93688f111e6190c46088810cf6470c187867298f70f0463d4cd798ce5fb45874c7b991e1bdc4998c7a934f0d444d346b18d62461a667c6f712662fe263fcc7f0585332e3bc828d078e325c50795af0dee02141618333199324cc6164cc18cb2205a65fc0570581) (ReplayFast.packedGroup 6 0xe1c58e8a2921e655ac7a6855319b12d0e0c89783163a2d448838e3e95d306445749183174d2a6e65081910efe23a44108be116862a6c68197872f26105c6688e3f1d2a0d6c4f481b122360b5cbaa8121189a413c8ce84a5278a35928cec62705ae52ba876c77d06a93ad62d485d897eb0c04184911b1d691b2611a8bef205d17c68cf885b15d22fd45f0815b098e17c42f790ed0c761cdc20b86c90e3e1efc3dc5191a32230b25f8cbb904322fc28c8c18703221df4385919107c243528c9c4c7218d46460c3877d0e1606448c7823517de41028c7c41311b1124e27384930bad460e47a9782a1eb1d4487a446986b611a20dfc021037d05ae1b4816a9a571efc6954c3da76a30f25dec7bf1779266e107899a98bf1c1c62f4cc18ee6330259fc42d167d179e2f395ce96d713b45b5423b8e9608ea48ac40d122945f63e089488a6318c42984cf981f64c62556c7bf19f1288e0468aac87ef0fdc511481b8b6e56ca3f9c0630fe50ff640d871687e70ff41f944cd86ca133289dc6312fc5447e07097a49f5b0d64b914d0d819a59622f1c0370bc532ae3b0932a990318c4bda427d861a09f25b5c5012d852c363cc970295f718c4b2f4a5daa7629720c3c209030e05343be83e1161a3daa0c3c18718590e5657d8b6a830f08243be83e10322061c1ca8235205e1e14473885b25f235946558cdf1a1a605c5a84395830e3eb40c882090f0a3204473885b11d221943b88cb3223e44ec58e8b2715d22d240db8394a27704a45f08bb7302e2e9a7d6c20918ed32060c88c8118ed061e206913b030e1e5c831418784121df41f08235205e45f47b585d90b7205fc7d6818716b545f6104877d07c208d4817812118ee4be483c8caaa277103446c5121809a4c2a85bc0552601415e739817f06be4e7a5e0cc0b178105563a4815484131d64616841304d64c8410483d30fb604846a190572ff62fe468a8cb30ec2414c10b8d7ea0af0f4c9e687db135a09ac1a1927704a6288c15e819f08e11b3e3df93170cb24874101896c841330b4209826b0d9e0824605932120ad40160539004a0cf0064765c0a900aa4c2a65cd61722a11b3e6168d4304d608244f4835b276a104ca3381470d9e2244765801f189922e624d87490de10826616826b04121c1c45c83cd17ae0d0c65c905f809a011cc1882bc97830d0c5eb83cd028e32e245ccc2d11722f02783c7770e9e44ec5164eb786120c1c19e82ea997309ac93b8253197122e66a18637185a27f4135819111724c8c9df968b024216dc985809b0f0a23a44108b5b1a2a3c1c5fc4cc98ea20de48904cb9a79a09ac15e8045010e514405e9738841330b48338c2d04122f06990905e84771d4475b8ea6841330b41048d4313fa08ec3ed93cd028e1d4400f8a2c847727f431b841304d6519c3ac8bc10ee222e411d814706f2224449f95230e5d22e620994670eb2129c2578a2d1172174c54e4bc184d6094c14e92768e5f1dc46644209985a419c616841304d6519c99087590ee245f40bf8d430c6e59a4254823b2dee1efc0a3823511221cbc3a89827145a087c93b84d3068a3cf4378849b28ba1e943d382088e5f104c13594670c6e59a4b7b84a90476051c44887710eb232e43a981cb216e16dc143956326161cbc37684d7014e1e943d38bc0a2fb13642d995d4a2db1d442dc85b7140e0e128b2c08b24214516820844b21cd450633585cc99932244664513f83123f2a89dc4df0de944e61ac8779077a0a341da875902ee56ac503513384de01541c451278ea24486ad990f4a23f1efc2da86531d4e60cc531510b8f822af42e65101989a281c1c44f378052137c79b50f586ba3134bc68a2c8ffb403c7be90410ffa3b3a879cd0d1aca605c66f50ed82b64c548d950df888210fc4f34cf79a92056c59d48b1916233da86ed85114c527e61e98a2d13f1434e1e6840f0ea216e42db8242a19712b42528c4d2187189c52650b78c6e12a443091e92c8216dc626508b86860b1a810ce8d0cd6296a80cc6f919c93e765ed91e517c53b2e143901894072cf48f28b448e5f1dc4397419184e232cc845819120423e740c883d31d9602147f3908b1afa1d8437b8a032106085c9178331058e42c61358c2c94073e740c88ecb010a1bdc50149f993f2009c12145cd8f821dcc2e64a03881e30b44d6826b0686280a845cf9d1d96064450786f707a6350c6168595279a1f6c9c891b902825802830c085209540763df83cd1dc906465fc90611d961bdc80e8190a1071be4689501d8c66350c2ca84a92782407428b48a78b7229320c8c27119661d848418b5b1afe1e0c478881111d2208410981911a2a4dbc45350839f3a4184207906d8f82418a833c3cd081e1d64135834318164f34c138300a0c715a46a14ee58ee253047725061a0c23e741e6840f185a09ac5eb908d009a4c02830cf9d04e230b482fc41304d6415a82dc761114d415e5ad8d1517f20844659876120a604ac6ae50538f0648bc4748331104252c4184504b835a3ea4b99446987a6102c2349618a08b0f4c11680cb1566080caa150219f3a3b2c810808507a6283c37b8d43185a104c9e687db06ba05044fc84d3244d408676590211f3940b62ba857728f140961378141276140861e98759141e1bdc6a18c2d082609ac4d693cd0fb61d443a7835d06be609c0a0802d060e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12c475543bf881e11c445283cf077e426e8bf871a8757103c1e682ad17922604385826b04d240941e8859d0c3e0eaca31822913f22efc3244eaba1d6305a692d0cf218a13bc85f48f7a18a23dc755418983123b3a371c6e328210f3e1e78d25114941de29c8714a0e30c9c171490b881e242a834c7170e3202642a7505f89ea0492829d0411d9e062c7e54ebba1ee43c42808ebaa0a301546ac4e939d26415427b9050a05b015425b4fcf8dce504229bc5370c551b8ea9086e326593bb6a24835d1a913aa68f08ea89d333bb474c4fa79d3241dc27b907a9a47504424d4793879e348c3c943d1879a0f44ab78fa687a311241b683d0831306247be4fa795ce4352754d6670355242e3e0890b209611d21e8cea907a13e5e3ac837b02761b627a8c3cd21a92a6e87b8ecf11a613f49de91108313062454d4f1d805200640a54f05a6020e22776d07109e641da119c0bd019a08ca452c3cf2096229275ac759276a0d6c4b34ea98efa08243854d55881e3552752c40f20ae0d6460f46ef86820a5406984dd0dde035c1244e958a520d643bc8197076938fe3bc92969acb15cc10a4c7394f64bac37a4431881e0d643bc83b108620d643bc8c728757103c3ac81af035a2acc23d88a506f60eac1df92f72ea5355607a892c8db31b6499691592e11206616297d708e513d640c84f49a935f642394d2385665f5268cc5750d1d2c7658e8d190a0213ec7524d199d5e13f48604d0ba812021c0a38388987f1f1c61f4cf79e0a33da681d25f2f7202aa51dd4cd147650cc7544d018c6e103c869968b0bb2129c09f90f5048533ee11f97e72d7d33de75790d109ee431a66fc74f093533663a7869f0d423346626838299674f5ca089490976f2edc85f4b47968e35a41098be49937103c1e78bc90f8e4724be882ab208931fe3e0902d042a444c23d4a3b947613bc75243d187a231da60fc3810706014c8a44c1186421cc25d3d0c920d21b0486c43d19a2a2e9c1e84c0b879e249c1558a8a974f361c1e78ba70f252f660cf945e976f3aac27990c4974f103c1e793bb0e960e0c0a097d50f8a061458d979d055a0a6c15982690156426c93890651d563c7491a9505210d0f4668a83d11b0d2c768688ea909fe42f21e8c7c507a2103c8314989a16e0e221e8c7c507a2450c616840f06862f5c605826b20be4c02464c775094122464648780911721bcc2641b5810a16540da48418eea09e230ec4a90c3912fe9ef889114dd0916146870718fd073e19587b4836b4e4428c870715c215520c3c1b70849058e6598c2d1a8630440b184130eb25fea0b1cc11030e061468a8bb7163a058c3b081910f0223cc44088e710b623a444c88651312355466f835708323fa488e967b0726113c44581b5048a073c42091e5097d26260c882172706106467341638ec206443c088e710b623a44328bd9174e0d5c20c8fe9223a59ec4c483931116041c12291cd02c5253e44c894e976f2edc608cc77069e350c3b0819123da30445fc81311ab9304663b8191212218dc1a7876123da04843c088e90d5a3ad446e406b8c5a01aa034c5bb0ee601a25ead2391ea12f3e2d9968a978b0d3c5ea4bb7935a061a5d5c10509852dde6039397209d2d5e05484ab00b12cee206962516222b32596c4191fd2073c9c14b2795c21462458cd0111612c760a283d30fb52c461b382d7080a45bcba64ae98f7e12a430e85689237084c60846c984222fc2348c4df2ba90e563a48a62830f32cc0c381910ec21dfc47488531a2a1b241ca8c770412246c90a8fcf0cb21efc2bb8b7b0d2218d460c491b95d206443b0877f11d2226460f891b0b52172c5ad812b17f12ba62d983a3123706443b0877f11e6220447888c117de113c20b87591afe2ba45fc8c0706b63a5431d934d1e364d92364cd15030e00f4364820904d6246c5888b7b1f9d2c4690a8fcf0cb21efc2bb949b0d21246e5f7876115d2246c5fc46c9830e06443b0877f11d2214c3be83e118ee46ec0909273116e1b22574cb5b19ce2eac6bf4a299a16052a166c2cd2ed62cf248dc9e90242414a47ac73126c917c63a58f1909a228b22f6c66d16ed173e2798eae830f32cc6168b1104d6104c1048ca1030e06443bf88e911e6219444c8881164e17b451485f11a46127ca1885cf11ea33422f8c187162208242f68a29032232843bf88e9113217c48478b2c8be3061c58882090bda28a4135819119421dfc59388e710b623a444c981712362f142f88bef15d128a63be8191167633dc514870b153517b66b6818716220824135819119421dfc6ae88e9113216ac2f68b570d325f0c7768b1c8bdb061c588820904d60644650877f164e35742d588e7233e216c4748899302e246c0ad85ed0c762f3c574820b2bae2fba593c8e9113233ec5938d0312362eda514cb3b14523522588cc77030e336464d94d1162133660c8878511d2214c63b818724e646ea644d11b05792f8663189e096a30c741494b438422414a54dcfcb03023a6c59281f71efa3b3c0c69040945328a459295c69453571c0c08e7303ee346230ec595278a1e649af861d2fe9061e6598c2d030e3e9c8c84187882609aca33817f030e32248c7823517de3e5a0c3c187232209ac54d8413194206443bf88f31102239c8cf885b11d220848c78bef255a2ba45148121089e105c5a14a2993d2) (ReplayFast.packedGroup 6 0x1b4e76484ff222116062c0920685170f3414544ddad0639fa218d4a904fe0c3485743d19f8e13f47db43a98c4e176a145c28b1212103c1d48d0b069203cc49643a991420a2c20783d108620ea489984dd26ba249ca24915b058e515c1ae9601145a0494b0e83410692129c369824889bb0ea414582690dbe515c5c985291222137236fc3d1081e0a2c1d482690dd21b8c162913308622284484875921a61bbc351917d12163b1c536835b0dbe4d42536d40b0e351ba6899809909161bba371c99b051622841e883a906820d248be9457081e09a489986ef0912129c0148125281a33dc369d01b16990efe124812487530f4421888a10516103c1d4892728920e2416382c328ae1d441ae8125028e0d041a486ef05261b8c8ab85390a66168427a43a987a222841458909081e1d6413782690da60b141df890b0a520d64374813f0132153c8698753075220dc2eb490b858a2064b8f97d70f8e08ca374c2c50dd2009404980b7018a139c19385a109ea29b2374c529027e103c86986ef0a9e126c7e78714877f0f4436982c504d209bc45084310516242420796f91d8e515c86986ef0dc6455c29c853312160efa371c69d0eb2126c37286e91f9e0d6c8a5871c8da709a413783d111420a2c20783490da602648ab86ef0a7214cc2d0905e8da709a413783d108622284145840f22fa515c86986ef0d46126c3698bc113365872369c6a309361d649a8871b0dc60d6cb0e443184d6422a1e8c8a10516103c3ac83d122662cfcbb0843126ba249ca24915b28ae1d443a5835d1a0228d43858b1906864d4436b82bc88630a2c45083d1167e5d84207913312121d6413582690862515c37790d309161b4cb0c83830e962c5a369c40f07a244cc14588a1167e2424218945704d21bbc24590d30e161d641bd86d326a12cfe20783d105161f143c7874b0706175484e46d989ee3ca21e8c8a1051648841e889272892515c3a881250e1634049e2859d21d6455c59f43d1a4420a2c484840f0eb209ac137826908621c2ca2b86ef21a600a41e88d01278a0dec2ce86d91d552f068ab8c9a976f4ed434b48bb9476049245ccc6524c110c6385829b086122968758124914330b41458909178120162ce8248846708cc238479399ee0492377ca2d19a113762ea84a728823132215cb1d02490f4645085da864f18dc2ad428b85160f34207832707121d64a24874f07a21d2c49391631aaa515c1ae841d085614e4590442b88560f34193875928921d3c1e8874b22b61d4458b442b879a103c19383890516458c1a1892c864f0a2c1e6840f05560c9cb66892c864f0a2c135922507a20c9c60b43cf813214cc4fc43278f260acc19386fb079e12c4ace90f6879f0acc3c983270df6103c15583cd17920204135826900920eac21584b7091600a43518559079e1e5c41b832505c62f64b0c442ba22243dc2ab84ef22ae44121d5c5a5018a15dc32489f8864f103c15583cd17920acc040826b04d20a640248e9528ae27e4193859d09620eac8ab8d2487571a7445c84dd0756201455f43ab8852426a193c69d0a661924c31871b177e0b8c215880485170eac14583cd081e2294193892706360b1c377870a864f0f3414583d104de09a413583271176305a485c59d187e1682193c4b1096e122c32480290d461c6c193890a91770f4445288bb176e43aa45dd157282222ec38a4bb7879a22949de8bb6914b0eac14583cd07a2103c452944922b60e2416382bd0e964c0436d86d7009a42341ee48a585160f441e6826f04d209ac63988a5182d31ce34e84b709161c6c014986312170b8c0a59618914b2294135826904de0a2c1e8869d07560f34752875921d6455c4858b3f058a1ba45988d592c892cfe36a935092171a741e6840f0e36155cba9986305c6340cb0c48a5881e0f344528911187e12c42d08573176e0492452c40f079a31fa1d5c3cd05160f44207834306820eac493831b131251248ad83890e961d3cb0e93010032242c452829305865f543854a83967e1ca421b865d15bd2296a2b83410692049446990eb0542229463989112035242e8ab95210e390eae1e683ab06aa0ab414a955907a1229630f80d715064d421dfc4f5182d0eae156956e851740941d5892728ae5ea4516835d079a0f4420783bf058e0af437788a50452088c145870a8ddf1f14a2d8d48877f40941d5892728ae5ea4516835d06be1d3c1e6915b07a20d0c1a0961d079e1bbc1618293024a41141df90eb22ae1b9c38e46ef87a240941d597a90e9e0d7c1ae83cd22b60d0cb0e83cf124e515c51686ef024a1c2c82283bf21d6455c36a871c8ddf0eacbea43cf946a1c6a1d5d025079a0f4420783ab079e0b1437788a528ae08a411189f900520a2cb8f911b065641a2145cbbf05164d4429c80d28ddf103c1e682690dde5be47a846ef8f8a0f14a2d8818879f0eac81283cd07a2103c14a83cf121608b411184611d520dec71f945713f20efc092834904921bbcae786fb153538fe71f8f518df63d42485c3cd12152d362d08577150603145a64c9ba8221c721e7c26b079e305a4c0c0e300f50f3e1e88c9b081e40941d583c528ae27e41df83cd28b62c74ae78cf6877f167406b8648875709ac1349025079a0f44207829b055a2604bb0870b07560efc11482231d520dec0ca8f972976515c4fc8bbf0c92)) (q (ReplayFast.packedGroup 6 0xd04207945722b60d741a182e306922c84294cc2d08c31d3c3a58729240e15ec38e428b8af6481a0f5c2070c01032e3a5850b1e31012602480cb0516103c1e68c3f01ee24245e4822d05560a7c15c834118160e24a24893928ae25b4bcf865b03d503dea048087008e0e22024c3cd0196103c02489270a520aac33240498092032c20783430cca2f5a024c0cb08c20a641558049176e4894145840f0eb20acc34b961907061d443a5874f145a25f437080f71cfa12ec2ab8b188dc324b48a686028d2f032c23082ab081e19968b1892c8bff4cb430144618196103c1c49163125a2edca2480cb081e0e24023828b01ea021c0cb914112d90dee07085e284f74b4c12440cb8196249c145877b079a0d6413d837b08c20ed4125840f0a522f24486828d0bfe3eb432bc0291a5917fe3ac9859027e537424794a088c3103c1458bc9124e1dec1ac875902ee307c2d9985904a22a044888b9286f70a2c065877b04f61f1c1bd846124cd0dee065827b0f8e0f34145840f0eb24f1c545877b06b2249c2078c1f052a0ed2065c5ff04d617fc13d87c7079a0a2c2078bb701962f2423d82271c7e0dec1c187510e960d7c1ae86030f8e0f341458f2d081e281c26f865686f709ec0658bb70bfe014c20783cd17921f1c23d82271c7e0a2c796826915220dec32bc70b10310dee3bb837a81972edc32b828b079a09ec2078383187e0d042ff835f140e032c23082ad0cca244434b4665824a22dc36984b10c6a34aa065c74b0ea21f1c20780cb08ea089c0698e3f09b6180a32bc5ff176e09ec1e6865708c21994370891109611f1646981248dc309ec14583cd0bfe103c1568c3f1222049458e86978b4215dc90a4657855a0d04207827b079a30fc02987c70516032c23a8839044e034c32b8beb029600a425b81250c0a237c58e45ff84f60f341458697068617fa34bd45728921d2c3a8840f07121f1c23d8a8f10720dee1bd86028bff0f3413d85ff0d2e30b2332c7c71a02199234bc40f22b60d0461f94490e962a0a332c6331a4917fe1a083cd081e0e24a88915b28920d74b0e827b187e515c3a7874b0ea21f1c14584751072089c30180d309c2237c25d84db1cfa527c38e8557183109ee1e6828b288609ea215d463188909ee8be87c5085609ec2ff866509760f342078cd104d609a4137870b24765d4c40c466584f617fc34b87c5079a0a2c20784df0cca0e241c1835f140d1a5e04b8093276a1a5ca6b94408ccb0a2c3e285ff079a0dee3ac866500a60dec1348b4d0da21b841624665858e1b6c15e45ff8f8a10ac13d83cd081e359445285ff07120e0c632835f1cfa155c2488a068bff09ec21587c51aca22942ff8664914b004c04980992476155a332c4bb06820d0ca8888a504de48ec2ab861f11bd17fe3e2828b09c208543e2828b09c21ddc21583cd081e1d641a083490686049406995110bfe0e0459c82ad0da517fe1458c3d04f604943e284df0eee0f3420787590ea21d3c73e914b0aae1b4c36a93eb0c6219942ff4a8f881e3bb23e2c3cd28ae1f141aa47938e161e4a452c3cd19a20d045e047c585161ddc1e6840f0f8a09a413788a507061d441af910b2ba922963bb875906f62a44547813b2fb91f161458777079a103ca24875106be57548a085fc885709ec1e694571a0109ee1e6828b081e09ec49383590ef610ac3e28f2b238a0f1460f95ba885709ec1e688a506b20a2c3bd8759265a2434493840f264209a421594a12c0e16fc7fb9472914b09ec1e6842b0e1609ec990859d0492305a215c40f124e0d64145828d22725df4a5d8c1f167e0824568427b879a09eca21828a84f7167413d8341114a10ac6a2826f055a31fc0924b17962e1802215c27b28ae336420783cd1cfe09a413786ef09120ab42ce842a9cff229413d83411a8b0f345e0c70b17813366452859d077f1c2c1df4bc1a8920b0c1ae8292914b515c13d859d079a0a2c20788a509be33645e0828b068230f43bb83430eb20ab4368974928921d448a587170412351266cccd9284a0d7c1ae9100914b22942ce83cd096222ea452c40f28ae0a2c1e68cd9284a1ddc4848f1884f716741e6827b114a0494258870b163933461e6870b058d2296a2b827b0b3a0f34145840f114a0e241c1826f0962049451684df14752296a2b859d05161d64452805306f609a45488a8f027633445ec48a5879a0b1c15e86db0d2312c4452427b879a0a2c20789090d220e24134827b1cfd22868b3892c84f7103c1c4826f28ae0e0c51684df06be1d2c48488a105365e0455487b104f6181a450c40f07061d2c4848aa9145a0d7c13d88a08d2324241e68e9506ba0dec15e86911d4b5f5c11982928d233a540a39457145a1d2c09f828b0b6624243484e95827e051ca2b8909079a0a2c2078381127e09a473fc70b121539f689996009c7f20e4b32817a8db31b647974d55a13e3e9482e8a6103cd349634a868f01fa3b4a685cf7d227e3b3a681ccc9070d33463bb91792fb9326e7cc818d03163ce263fc24925ca1b4a165d0ad201e42548738f7d05963cca639c4e509e90f461e88e7e988b1a745a64bd98b3a2f0625886e8969b27fc622802c967f1a74a124b17819e4afa536c029096d22863a58f0709be1ec430346e98da60492371cfc5248239f236fcea1215213dc85246d39d761b4c27d84fd1d9d) (q (ReplayFast.packedGroup 6 0x83c0b18ab7154623ba5ebc74926823a9a551c7710e461a7490681c5188e485432f86ed0dea111c3839157064a4bfa477c20f156e2efc3be8bd711de2a8c0a2819b28ca0d525ebc163183615846068bc10f0623a46108c25129e302255bc20f02c62adc5eb8c1295bf3fa456f911c9817198c3b9934300d21e5c7c292c897d72e346094bd58b661d641bc813f028e153c9a6490d841e058c3ac840b2ff62ada1eec7710e464d4448696d507b92efe1de820f02c62efc1e988ef95fa304c5b6821117a91586329887d0ac223bc1ca4bd7971a2f5660692ad18112f063ae876119612efe3ac840b156e5fec60d4bbb8ee21c8c34e921521f12e1e35187710e464cb48fb829b0dd52d465a2944d16792ade1ad93b5156e102c5c38417080258640878243041e1d641ad89c92c32102c20b840103623ed460981210f0623a44108b6d209e309a168c40b276a051c1688c4c956f0d6c2058b87082e10041e99617041e08d45a88bbb13d20abc1588b4d15fa137437c8fe11fce35f455d8ab720b52eee1ad840b082e10040d8812115fa2db4613951718124e044114bb7889e2e365b68217184d2e1e5c38b5096d308445b44b8798122db48398c2696a3083c6094b4d85620a5caac4b2b8b5a5432591c63b27112bfe34e955c95bf0b240d88cfe84b72acc12d82e5aa160b94ba64ab3880a242cba643f996560fe45dd49638952258a172c0cd05ca242a033caff185208640334a8f8df230aa521c51724de1be46ba499b80aa0134bb3494982c6361a488d3491661243634e87171e2a1bb21a5c34b0581242e1ff81ff080924268078ecf1f96410479981d11cc1241625d92d30e2922e62098308914b0d6c9da869d04d60edc9bb82db068a45bc5df48a1861230ba437c3b7185d137664d84dd1cdd1b6636c8e688ccb590433246cd9e3a40b2064c86f01910d2eb0f834a8447088c86d4697abea2aca332d16d0bb91736a88834b01fa15722a5cb871f250e0e23083db070603da29cc75119bd0ba635182e90e3914de01a8b8c829f02fc067814e8a575b6c180452993aa322228bd6a71abd11d6137941c88c30b1c5a882c2881f127c69b43f98426084468843f18c6a49121e6d0e51d6613dc87043899e0e0a9cbc04383817a0a4a07ac0f506110b8e272949f0976034423142d1894e30cc2b4428bac2e4b0420042239d6613cc870420f8f82252402483cd28ae083c111808514864112111c22321620a2a111c759079a103ca2b820f187e40744cd828b04de088c5038269117228b41c182d10e8e09ac17187c1121a197439487b885a32aa45908d59086a10dc32e8adf23290a2e111899b079a103ca2b820f187e40743e08759071245ec3a5874f06ba2c8420e8d49068658742944223879a103ca2b820f187e00ac01480191172052c3ed83830e96145c616420f8516083c812840f28ae27e402487c11636242411183cd08c209ac05583f9094611d43a5877107060b4406883f085a31f0452d847306820b4223acaa9164210d421b8fd30a56155a1fcc0491212083c3e0840f163640944fc846100560f343ac86cd120a11d43b887730a6e033c5ea83f88a6f1f0458d80851a42296c23982ad301911d62078aa916423dc41fc44618f82103c02483cd0eb245ec3a8874b0e9e2aa45908f71099e0fe423086cc87f3199c29b43f1819e14ac33242d18f82296c0698c1108ea07ec3dc428b851609ac6168223a8ae1f042078049079a17341689025041e2c6c4fc86a30a2e1d2c9e6917b07e211cc111940d0e390fc601583f084471f0458d85170ee211d423982230682503415680d307f21ca434b45178d462c8425cc72920ed0b4616886f7051609bc13485cd28ae1f04024840f079a1d644cd85170e961d1c3b883830a72052c01488a112164b1ca0684b90e36152c3d048a18f82020c15588a114b611ca29cc40f0f82145c16880492b2215a43b8917687e31eb48bf853914b50b46145826b081e1f041e6826f0a2e1d2c1c1899b0ee21d1c13485cd20ae24440a5810f05a20b8e3d68b2285a3229423982e307e20ab41684911851609ac20787c10ad2306a377c53b199d14e629c869689d713ac28c4517879a103ca2b828b162a2aa47b8826b04d245fc28b83cd081e515c554828b04d609a458a917f04de1bbc35189108b9b515c20783cd0b9a2a3a58ec4d92c352c663b987292b4917363b98aa9086e10d458a91410b9a2b7e3948ade951f0f34024840f28ae1dcc1458b1515523dc4134826f150609ac8bf85178a2e33fc4b0cafd16da30346108c2712c23092545c74f0e3a28b2541c7590dde17c44e4492d89a61c1c79e466589461992488c71d1835243661f87c708e654fc1a0822701a522e602486332196434c2eb48a5868208ca41cccdd08e10f1638483c48e3b14cc38d46e184e230ba34bc6a30e391996ba98a0b1172155a28bc28b04d6306a24dcbfb1abe35ec6758b5f12c23602145c3cd081e51243a5892728ae19940248083051622845904461894614ac24d42d1a0fe42547e5900f05a2439a1fccae1091614e42d1851685170f348ad944906ba0d041a182e30eb2103c1c4874b0e9e249ca2b8665083a012403f80830ea24c047a68aa9086e2c841fc84cf08c2338c24d928b0515199602483cd2892249c1ae8665058e0af43838ea48ccb0f34a24874b124e) (ReplayFast.packedGroup 6 0x14c425c84a302fe034c29c81df0a1a00fc7f3901921060fb40db911d194d059600d820f2642058c20980f713fa09aca338cc9070e5d542a785a3053a05941da45a3803603dc107932102c627f4664975507a6104c13583092db20b6488d85a311c5052e1e987590036083c9908163082603dcbfd826b200a27f43be86f70e160adc15d83b706125b6404d80a905920b6416a85a30c561dcc332814b152204342f686008ccb104c1c38a9d0e9e14cc25195768c5708d42098ca10f0223a443285f5070e0d7c0bf934915d62c7c5948b132fe62d422facca10f0223a444c882102c6048489d85f52b96172a2fac66503ba2d443648cfc8b4718dc2548d2684772f0452141d580364c8413582bf22365b620e5c01b264209ac64496d881ef075400d841304d6072c1c0874f0fb6083c990816313fa03dc11d814113f212e45d1866d02e625b211dc20f00364c8413581cb03aa0cf407b841307020d74149834d22b61f1400d841304d60e041ae87db041e4c840b189fd0efa051c54185f481ef006c107932102c609ac20981cb0fb6075409083810e9e1d2c3a8915b13fa08ec07b8141028a27e425c8ba30c5645d42d1462b8a7618aa2d1cca10efe23a444c88211a7e34ec6628cf524165bf45e540f7841e006c990816304d6104c0e587db03aa0d14ac9830705920e041af835d0e9e1d2c1a6915b13fa1d642d18461008e03dc20e814b0dde3d34650878311d221943398fe720320fb40db8d3a8ce7430435b904c8b47075415c820f0476006c0e587db264239cc11a8529a4f62cc211dc01b03aa0d14209826b03960e041ae874f0e961f6c107932102c627f411d814113f212e45d1865f044a298c2948461010a1684b8745298572412a11dc75900364c84209965104d6072c1c0823b0fb60d741a68f05008e118437b85a283ab072c00d9321082609ac18485292db100fe83f805f20b23f2c7be90ad2222443411f830d007e040c07480912b4d072e00d820f2642058c13581d50396161eb6e804d2f31072e2c381cb07a6006c209826b06360754107932113fa1b1c3eb867306622f043c188f3110224323ebc77317821bdc15b8309009a052c548810d0c0218ec5988d3f19ea086497a41cb8b0e07541e9801b041e4c840b1841304d61d6433887bf19de49fc0e586c70ee6485498b872b088e02ecc27959311720c1c15a82b70e1e3564017917512111b1e00d93211942083c209858703aa04841e9826b22ea1e14474889916623e745a18cf48b0f006c990820f02c607544fe8bd50eb2104cb28826b028e14ac16c8c4d0dde0f4c650878311e2230436341d58b0e006c1358413070e0d344f49321041e07543e2cc0b22ea168e3c287d70b451aae3cb95708b472f0469d86ab0cfa34d20eac7c50b0e006c1358413070e0d7c4f483d3041e4c844fe87fd0ce60ad41a281d517b2148428e85730b4507563a7816304760754295871b0e2e00646b341d585e207523fec01b04d6104c1c3835f26420f4c0bf820f05762054107801b2642104c13586f7070e0f4c2c3834d13d208ec650878511d2239c44c885b0ffa1aae69d86ab165634d23fecb311fa2352c67e8c9d302e33323e2c587003609ac209838706be1d444f483d3041e4c840b189fd06da12c42768805056a0adc19e834526b60c1c42088ef046a45d43e296170ff924365988d3f2a9e33d2477c7bf262e2c647bf484182fe075440ac235122107560bf874b0f7e08ec56d88150f8a3f9c35981d4902b2dec4f98276900b006c1358413070e0d7c1e99321061227549ad981d017605ec48845878036161c1358413070e1d442ed47c589ba2cc2363cb311a7634fc363821317e11b1eac58d388b0f083c00d826b0efa4c84209838702c627f47a681250e9e24143858673056a161c402467380364c84209826b06123ffcb6c462b999619a43cb87b71ee218aa332cb8f173e3d145d745f7a6921b1c56a8ad7223a2b621dac14718723132137c51d0f8908263ba844305120ec20b0c3b512720af200dc81506b22efc3ac801b02c21de414682090d3a1d4cb46814528c645b2134c21916d105866168bbf00361df460d863702c209a433241618036306c31b881506b22efc3be8759028e04fc0a281612c8209a62548354838716d429a8afb277105863ba854f0ea65a3414286268037058440a8359177e1d643ba801b051a52ec10487230762080c34e86f50bee003200dc20f177e20540b081c304e21df460d8c0d0f0a23a41348961155a267c31a884104de4e844cd8055009a011c385855d05860b1c2c8801a84d3304c3c28c1b185a1584be086728387102c8b9951d03863eb20b0c815177e313c13496190276456c20593b506b21d640b0487d8b0a462a420cc1b115222644208c21184a4d9c33e8523093a5d4236ed74f0aa909a640a8359177e09a4146820923e60f72134c815177e09a436e8aad039230347fd884196da06dc61246dd902a09c43c288f31102083c6098c0d0ce65e2420b8bb684d330b440a82710f0a083c62782690dba304c606867391e6220447888c111d222646138b8d16da301ca45867b08aa308461186430836423c33946dd989e0d643ac86dd139226d44fc42698eea0d643ac8aad0ca621044a6887d0c5a0cb44b38a9504d258b240ac8ef121a306a0dec81503792a8e593855491df)))) (q (q (ReplayFast.packedGroup 6 0x34bc9a68b1115661a9c169932d0bda181a168d7c104af0b6c559421f8036361c065835b0312087c1c1826b135a5e649cc89e9015230ea10fc7590312032c20597fb06b6006c10791bd260e095c168821f05b626dc55942d1a76a27a440d880b0b72281a10fc75908164c1c1ad814705a25d4c1708535156503de3ba8d7281970fe40c4801b041e1d641c1932108264f341a689fd2ff6087c07b80cb08ea27e42988d851abe32d46bd842b0d321d9497040cb87f20e0c3ac841303125fec10f80f7279a0d743ed826b26423c144c480a9008e0c1c230870b0196155c2ae8a95081d03de54f80f6843f083c0c489fd082609ac990801b07560e1423a89f90a62087a1d5c20f26420eaa24dc635133e330210fcd851ade33ac6af8cb5085616ac10f442b97f633ac47c8cb52f9e35ea1c2c14523d218dc1c28751224e2934a20441d81a617b42228cbe84af12a4ae786fb04ad103ea5a8773041e1e5c3cf81cf1f061ed47828447063e011c15e4257846a04943858b2f04ae44121fcc1890eb20ed43b983f92f8218c433085bb1512198c7c081ff019a23d21fcc7590706104c0c497fb07a6006c1c3c49b041e0e0c209818913fa09ac1e983bd003633241c3812101b90ed610787590706104c0c497fb07a60ef41d5c01b02950e0e00d8c2e870302dc043437999c2343c20c8cac86a73384687962119590c8e14c83ae84b7103c47540f78fb604849e6841304d64c8400d820f244229c40a380f70be2096a149c08301fd09962be87b283130624910816484b70d641ae870b0705095e5a383f9098e2d3a11dc25b2a6e52d4172421f86ae21ac39e41cf85265f5c0e741df8cbe111a039d31300e507560fc87b683971e7c2fd41978e8e1e8c38a418987aa059600d8d46829733ac5af8d17196a35bc4368d8081bb2fec6758b5f01ba345a07bc987128628e45068a592fa62aaa06eccb52fa635ea04fc7170e321a8c29e4073a4b21eda02fcf250f6d00ee0e481ff04021eda00dc20f0eb2006c990826b0826058c4fe803b0e461dc434e969b1d3e078c16a807307021f6c02f90052ff6192429780d3145a10740548055028222e411a809f01ba13b4aae8e7324f612ac9e1903281bb04942d286d2813f3a7c297869d0ee21c8c38382a10b4a0f2c2ae87971f05017e00d841304d601cc1c08751041e4c840b1803b0ee21c8c12389fd013e556440e892128360d1494c8669171651e47b8805e813f006c107932102c600ec74f869d0ee21c8c1238707013e0a848fb83cb181644da04fc01b04d6083c9908163007627f43838125082601cc1c087db0e463a7c34e877106121524b92804d145a124437a82a7147501ce00d820f2642058c01d872303c61a743b889fd082609ac3ac80730c92027caac829d061202a454e95e50059027e039801b041e4c840b1803b0e46078c34e877113fa104c13587590e0e0adc15283cb061202a4783842a80e7006c107932102c600ec74f87232d361dc44fe826b007e5564b0d881d12421244039829d117101ce39181e30d3a1dc43ac807306f201344b340738e465a6c2098387153a1d4405183230cd22e2ca3c974700bf1e5c312403f9d3e1a743b887230e0e0a941e591f709be44dc12b897b0cc61e5c5c597470c4900ee00d820f2642058c4fe841304d61df43ac80f7200a5fec01f915b07021f6c1ae8073028227e41e78a8b043e11f488d814b05e2288c0b28461010a067c0cb86fb0756017c82c904120fe403c7998fcb222208fc01d80dd03a2027c08387ce82cb1c2c25185390a16155a0a5c073007e1df40e5835303a901ce00d841304d600fc1c0835d0e9e1d2c3ed80f7041e4c840b189fd0eb201cc0a58461008e107454593010a66129c17883268297006c039833d01ee104c135803f07021d2c3a887db0eb2083c99097fb200a27f43be86f70e160ae40a58f05131202a40b285ed0c02032c95f92c10d5615720b2c23502423284739877f24f623a444c8a02829703dc00d841304d600fc1c0835d0fb627f41da407381ee006c209826b007e0e043a887db26420c245fa81cb03aa02a428a968b260100fe0a587590036083c9908163082603dcbfd877d07a609ac80289fd06da08d401f87732f82059418d8189056a0a7419e85ed00e604841bc8f1d03be13b41af802f015208ec82c907f1d9e3ccc11f82651062521a11dc77d047512ae8208ecf1f963ccc0c5945286bf00b4548810d0c01077e0928b390da635944694073882627a41c3875106be5fc40398b570cc901ce37d95d520823b3c7be900f222a12ec039860d2219062600d841304d64c843b980f7200a083c0b189fd0eb20c24b6c80a922360b5416080870cca24e46ac85ed22a105965ea8d02807f083c3ac801b2642058c20980f72ff60f4c11a814b0efa27f4135836d1942059418d878311d2219401f82b5053a06240ef81211d363c7496384ab005a30ec0898ead148641047678fcb03162d420efc41313d20e1c1af817f16ae2a2c10f82c905e217da0c4c77d024a1bec54d9059208241fc76786cd006a3f0406f8189105a23ea01fc7590036083c9908163082603dcbfd877d07a632840a581650f0623a4432826b200a27f41db83092db2026c164911b05aa0b0401f81210bea44ec521403f8826058c18480a9010e0edc1c38a9d069a1d3c1af847d0a66) (q (ReplayFast.packedGroup 6 0x306cb3e81470dee064437f908d0cb604943eb89d5007e3a7c03389072d7a14820a3cc1b068610443e081cb0e4e052c1fe83d916362cdc23d84370ffa1cb455e94790cce051c6a143fd8b9a306cb3e8b3107fa324a393cc1b2cfa1df42e687270f0a23a442988148e4f0f6432d870b010a0d0c1ec82bd08222c0232dc4110686506a2e6c01b18b5145631d97f4839720140e544d988661dd452584131d2e0f0439582890a2a299a209c3c1051a5fe4af0972e839720740e5892718b62cc4a688d348397006c40e88050826072c3e382cd09b241e489a8fa089b30644ae98b0f18d2319c61a8b831f6618ec06344758e4648520e5c4130dfe049426c83d9045a072c04293a708ea251a26cc4130dfe04940c886f7029a0b348ba869d0eee2bfc26c87270de217343598f548b9b136450786f70f8e0a8c14e95651026089c32d8f110b9a1a3a209c413103b1a7c60d48159662324c9ac8bd08827104c402cc3118351ff64f98a6a882722b400d878111d2214c44c84128fb70e8c650441398b60b3420947d7868610448468fff0601072e00d822d010a072a2c9c3bd02f5072e7ef8fa9035a0544b8b80170026072c34b82050bf2146440983412fb201d20e5c22d010a06b47ef87c70d265ddc34781cb0b2627ac5e4834126351f3e1a483412dde034a3e2c5d90b36175c77981488f471efcb31474b8d4a5f6a2d2c6a10b491cf63ab95368e3b1e7c586460b8d461c7200fc5b7003d15ee2bd860a8e5f1f0477246ef80364b5a032c04d00c91b3e3ab86e48d9b240c47e46c7853660c22c3d5650dd10df616d837d1dfd071639181c487970b6cb6e83cb0b0e005400c85530d8e1d3c0e393988d8f5d6c30d853c8d572f442558d348d3f1d5c5ee46738cd62e8a172c2e50f19199668c8694876b01341da46618c5e2a7c3318d292a02523c901462b8b6628ca2d1c63307ce168a2fdc2852fb517de6a882c9252517d62d896808be734cc63b84ab17f117c61e390d48b9b1e7c23b45c59ff6421c43890b48b4b0d8cc0345398b664e942cd85388b4722dc0fe85b30a735dbc5da8148884f109cb0643afabc25cbc1d745318cc6292a28ac3c10e8e1d3c219820914791436116974a897710cc3ba8aa8841f2af410744b99de2319a255c1311fea44ac3bf44759f525c5a234cc21025e2db2215d1ed2a0e0d446414413a3760dcc88b8c9c881f319c9058c6c881704849dc43fd99562f421fccaf302522ffa1eac1b718d90f4e93c930e84430c3c2258220877b16fc1de43cf8f3e0c221e5d6dd00a25e621dec773144d06be0d781ab03ee060a1dac52b2b2602f417543ab817655f21c4c51b02490e1e16c83fc870b123c12143839416157218dc31b0ea50d7628e82d286b7008c01286a6865f1dd4066844514790c6e12e862685cb02eca9a42df8976527c38c42d3824a234c99486e885a3448c89e860085171a741e5426b887e0b7c1974245814e153411d8718838f45bc0e3424384a24cd211dc72b0e52034a107c5ed14bd05963b894792aba1ed437582071e11058612c87fe82971f0421a966e80cf1dc439180671d3d051e3e087710e463a7c06387b50af610dc337406780ce45aa0a0c1df02c504fe3a788d481bb07b465140cb80d62f5c25040678c2e481a00dc01b0196019c99083bd1d7230ba033c0cb0516019c3ac80cb01ba0d6c0a5813f2b5a102c3318141080a2a24b70882f28461e5c4bd4141829604fc3ac80dd06b616ec9a686631971019e06580dd029604fc00d8141028e03741ad840b15661d6406595ad02961dc49da801b041e08ec34e8b3f17761c8c1708a692bca41443a9804d048605842f980c726ca1e5c20b8d470aba30542c2806682c347dc15293f08297032c3b880dd06b6102c9da875907a626b4234847522b65864015869f170e3ad4172413f819604fc00d80dd028f22946c3413f8036361c00d80cb027e1a743918e77183904fe0a080cb0ee203741ad801b0eb204fc78e85c504d61d4a09fc01b0eb2032c06e93b508160d6c0a08147027e1cbc55982e11b0d050606e89e9003658640658b4d1b0d0376065828b01ba05040a59321003626bc06583590eb2083c1de828d297656ac0bb977d2642006c89c82430f3e05943bb828d02c2082412286cd0b9a351a0b2c147127d0506065814b01ba0ef4990801b274226bc89c40dd8036059416883831b0e03741e993cd0196104c0a581410e46518c74f89f9079e122c26f892d0712167445d42d181ba05940a0814b0196006c1078759242a4c5c36787bf0e464874ad68ac92d6e27e20b2c01b01ba0f4c16840dd8296083c605820f02ca048400d80dc85a31f6c617416582ca1f6c1c1416582ca052c1078c0a82cb006c0b283868297032c0a5828b87aa3ae20a5c0cb02960ed400d828b082611d46a38d87079e3a7a145c01b1b0e0f74065414b81961dc400d83b50eb2052c1ac828d0515052e0b2801b041e052a145cc6104d71a746c341df8f7e1c8cb4d80c7038a0b540ef421f80a23ada01fc723124200fcb4d4165803605943df8bc7185d032e48f80ca8313286c8a940cb81964c841c140cb843e1dcc065835b08164ed40c48759070609ac4d6900513d20a2c16882d306363c7451486a7015201549a68309060e16ec19e8ecb0bda1e5c51e87b30882279c54a8b7485a70b443b992fd0b66) (ReplayFast.packedGroup 6 0x9141ea840d05b6091c1bc860b1aea097c199836904ae47a43548d5b0b5a539a1eac24504821d2c0b2816301ba050437f8125141e2a3cb4b869d2c460b845b68c23210a32ac6108afd06a718dc5a98f88848b05940b180dd0282574c1238c02848305940b180dd02823f841238c0883831b342154141838209043b080dd0dfe049437b874b02ca058c12296971d3e1a7462495592c36588c1648535028209d425e835307aa11a488e885d2cf511a666d8cd3136233821eacf4517510d4e6828d09156a3a0a122c6f90efa420c7f38ce5048a35d40db8b35024204c48f48516848b4f04292424181ba1bfc09286f70e9605940b18b971fc2320c391869d1892588c73b81411946329c5d98cac8383037437b816502c61d2c5c18c350ec2574c6288c4104825564433827510bd03763a5816502c609141ea80dd2122097c1bc87610f0223a44299513024226ac23491e90c6e4e946118353038230921a9c81b0b6a154cbc6875a848b03743b0878111d2219428a83d52a2604c4848834f02ca1d2c12297bd02420d4c596983719b618dc3eb43539a1233f42d88637274a3412122c0dd0ec21e0447888c111d20f5484895130a2a05943a581630ac218c4432825f02620d3c3b086ad11ba16a49ca8ead2b7218ec334866703620d4c6038c13197633f45d1937319020b2412283028a2b0f5406e876102ca1e0484888e904c221943b08bb91752447420c93830faa0394923445184be0de21eac0dd0ec205943c088f311d222643a5816307aa2e0c28a89df18a2300c16d83790c161634638845106d20cca2c6cc03081a31b44ef86350f7e2364bfd837d0eee319c3a0843f024a428c30d8421161d14563668c0287ab059406e81630e962e0c3b0878111d22194120cc5118822b7c1ea8fe881bb30d412080dc86f3103416d97990152029c3058093140a297448590df047614bc38c424182ca2e5c3a58163191630242c6840d048e329c658940f11d223cc4298899110215ec28a8c9d024218dc46c8cad274a085c45f8ca281bb30d46048b97190628240b28c8b02c61d2c2c68ca701ba1d744568fb5196232b439194390482078c64e8efb162503766418b97036e1cb40b2874b0f0247b447488e7024204c442988651152327424286370d564e9406e83788b1b2e5c2b097c10a6a32b47da9439042e327459192f48a2b0dcc1bb834d04be1732214d7990b9a02a450241c18b6257120b2c01b0382064437f86f70e9610a420881250a2a1f042b485250e461a7473b81648a4b1be44e845158822112433886350f8e1a7c80885950f4205341668dc9068636fc074833b0bd61632214c74b038210a43a586f703221bfc09287c108562a3c0b2c7230d3a0592215c1910a6a3a7c54744298dfe04943e081910df2283c37b85610ffa149480885951892574c6ba8ce517ee35ac5ac85b11daa04a46ad85152ae5070600d84290eae1f6c0e0874a88531f6c214842b0d632fe4a1c8d5c885710443e087ef08561d847df442b88221f043c0842b11d20b34c1b885310ca498c12f8343166e1ac418044298fb6104463b87c108521fbe216837c88531f0421484110e96319c61a8c7118821d843c088e911e222644a788c118da5f048da8c690e86312c8c344298e9618d44cf91690e8a1d04214874b0ac21fba3fec7c716323bda3f7cc67186a22b4620895f18d91f6e3ed8c03185a1d2c3e087570c6e51ec3be8b6d0e5a30243b090912a0e1e04b2986ad024223a457e88dd10a647a49d283d923be04941ee8c232b9e30ac38591928a4b1f1c20486350f421cfc3a2842d1ef61494a9795290f6a08047f78711143608bc0c48555063211da3edcc03184212ac5b646cd8a6a5d6c48a874d0d9910a616d93750c364f7421447d78b624e94669477798da5664633474b8036316c01f825f27c6324a396c3511f451c9e1b3874a8d63105c49e466186c21732063c7bf018d0ed61da8eb68cb70a3435341698f7e1dd46a980bd018f2ab43ba823b0f661fbc32e8c86807f006c6a1865b0d6200fa033c7750e4624cc1468707051500fe6a1803f0e4e196c3ab80c718b62f440b487970c5e1dd401d8cf5198a34fc53f8d3b042e090445f965d166234e4090954102ea019c2d98b1927520364898931d160612246488b0482d3196c01f8cf50cc233140b48d3f1a7626c469c41699a7e05a469d4661818e196c1388cc50cc234fc53c8d39042e1d7c892926d170223a4a45863b0c8a190c410841b04364594a3547279a86196c35880c718b609c4456878111d2239c4298cc50d571aac93446b18796306a355d26302421ab435896808cb7006c06382710d56316a2e6d37523ce0eda2bdc131200511d634e8a6e886f1a7462f43fd8e0e24ca0efc24703bd031e063801b007e058c1fe8d3f19ea324c62d8bd1042e50e469a834f18361acc1e5843710a90ff6063801b18b600fc0b183fd19261d843c088f3110234fc60d86ab17a20f2c8e18437883233121fec03f19e9072e31d84171715031e00d80c718b600fc0b18bd107fa072c69a43fda10a11d469c41cb983600fc0b183cb0281031e3be91770036031c3ed878111d21f6c3be91771926316c6a0834f2a0e1a6409086b111b9031e3be91770036031a0a3cba3076d031e6498c5b115a2f445e28d3480cf1dc439180c726a215ec3da403f8396))) (q (ReplayFast.packedGroup 6 0x1934a6a91f1036e2c3c09380a126d9040e3df8c670f823144638879713b227745c18217030e1904634875f2fda44942d58a4724da48bc47488e711e223cc24e86430c8a22648cf88c11102172c281844f0b0a03a4187918b016a224c0b1916109de0e2c08146418f2e1f043df8c71030e2e0c62885bb2f8206440b1878511d223c441088c116ee3fcc166418798a22e0c10b89d913ba31b406e838b04e21e14a4588e911e223cc41088991182220425c8503180e115424e85850ac603a4320830f0aba1fec04d8875030e0762448d39518ed1cce10b948b0f0a105c39988f08bdf013496741698c6a05a2081c1030bdd1b2e3ae88910d95249eaa6892692d300ac00c827292cf574c63c496181c24f6c01a923092bf07e4af4494fac2e3c94ac08624928f4b54a4348e3a042238a427d065109e2e9a4a1c0bd0642492249ec3fb2c1924e631984b08967122c259913692671824897419f808e067c496c01b0291249e89b85fc8df31be45af4113829a052408985d6910b22143f394868acb15942c549218f7a1da4a4893090f6911ce6e787a0884f109c23943918f3e576468f83908f1b461cb448c688d931b249e1449793da1e3424b446588ca39b248fd06f18f1243e2d681312319243631b8002903b04a49ac8213103924261e093ce920715148978ecd25c612c4779948d27711b8e06e96a2874360643e1868b0c6a2b743498f3107424a5491092570d2109ee13d86d287431324426943d0eda00a42de8601033a07dc1d0817a87a30e2c0c2815b07a212f47de82bb16fa3a6c7609037031a3dd225ec4ed097a573c27393bd005205fc37143d1830a13b448184bd2b9e139c9de802902fe0f42481c1851f7a2df474d8b2520723ddc0c68ec491fb005c92848fb81ba32d247ac3c1102501d621980748f8f26344c140758f8e0f0447593712eea23d42868075012a025c04c8a0f0e36505c150977b132523d61e0801b075a025c0108099018205f4b17871a91df1c2c37d8f6e91d710241b096f51309238e3b9920691b304b48878853113223622bdc89910a615ea46fc1290426597246cc3730e76539246ad4c1155a25a4069438180260e023f8c7f1225e1a2a081c103121d232e3a3874f2c6258ba45dca05080d013e076804e8d1b0c3434648b98f3e43f2364cbf104261b24687421f80ae087a452c24d003609ca439d3990e9e5d6a438d157277a573c2aa48018b2a3e4210ac03d042a0c22264c6d52821130640088870bd215b426484c08a8f151c3d0483f83f207ec94a47d791da2d023adc72305151c7600a8a6c8d0f33e43438816897b13a427380bf2e79104e3fe84e6878b0ae41598308876718dc60d43af8e260c0a1d6c3ad029a0eb41e08f6b2cfa2bba1d6c3ad075e01fc1e08775097610cc25e879f1f1a0f141b2810d07650f163ab807f0c7e0a1426c85d8875f0eb41e283c10eea12ec74b843314961c7c1d7841304ea1d6c38e8f6b16165a8c3ae827111961dfa3adc3c10eea10cc52583af09761e7c25e83a52cfa0f141c5875b06922dc453282a104020814bb283b306ca3e3425685dd24461f5c1388faf20623abc7fe8e9d1e3d1f5eb3e8c2e8eb70f043ba843314960ebc144967d09761e7c1d2847103f6276c4f08f91183513663a4875a899b1e5ca2543f9807e351a1d6c3c10eea136474b843314960e9409283af082613a41d682a1053e035c67b43ad87821dd458a967d0866292c1d78f150512104c1d284e909761e7c3ce84bd024a13642248471229e07ec4ed95e91476287c1d6976507665fa42668055107e2bbcbc683f916c90eb65d883ad02fa33fc77946f591be1bd21d6c3ad0fad06e604381b9193120fe7b28f5b1e7e0f9441f4861aede528a42fcebf1a352176128869e90ab55042688acc90830ccc18147db8ef61f6a08fc365023d20c63188535305115e62bc8abe905f08445ef482d881a547240ed19903b92056a1692748b9b099c2e64813882212ea402c75106ca166c0a485d88ffb5dbcc0f47ef836e31ba1bac7ef06ea097c184830101360b240ee937925e11fbe42888572496209497881dd059233b23edc3652c750a4e05382928faf00348ca817c8fab5dbc40d4427860a0c2412684268cdf0e943378a4a82cf0d8c0b34777868630ba3b0d1e9133604723adc74d0ea231823a5d2ed096a176a30dc365021a186a396c36126e91b768ab88730ab51aae35180608d5316dc28b469f84b214aa12bc40d04ad099e1b0843d26e9059e13381668c9318dc36e832689b312ec3ce87c72eea10cc1d28aad193e1364069461b851a52ea03ac433074a2ab453280748bf7014c13945eb8a5e118a27ac70b09e917363ba843d134d163631a8cc08ac30d8cbd044eb817e165c275452d86c217ea08fc5bf023d0f9e2de802c87b70a344be83db142a14b4199407da5fa18dc1f3405980fa0162296c177297514963bd817522524fd2018c03114ad12de0098025096e590202cc0a9028612bc02c4517894e19242998d228a2b025ca6744bd804e0d8c1429608823b218408e91e888d31efc5f343878d4a0e1a215c273049a4b721eac5330059099675783d31e3d0916333852c84832a4c132409d9b4a02746d841c18c921c5c170802c82cb08ecb6540dd803603720a0c49d0d71037606e86ff024a05940a086f9141e058c3a581c10482) (q (ReplayFast.packedGroup 6 0x59a45fd8ce91af21aac5ae812918ed1aaeb2e8c768d17104411a86ab01da1a2a355c7990822318c5bd89e103f608d405486ab2d765fd2355c7990f3e59a42b0468bab264d6c98241f795ca1b0c07c9042832b07dc0ce8195114e05f2329c22b0b3259d2172c775081a547421e951b280e080417287b48ca3006c218464da4d23382320c62d0036259c0948fe717f518b637c8b5883ab1efc32f81d50f45188e38787308c2316ccbee426984d22b4c578821715f109a6134891b16c5181691087bd0c6e53dc2d9932724fe2c0a2ffd26319c1164e98b8659242a1e9cc2791810c0a2b742c945ef804e00845e1871c8b7b02fc062872911c5167e1f090d48b1b2754026814d023a01120facb7b03e90f8600d83e08ae309c43c045618226177a1bfc2b11d250a3e1bf828e8a7f5dbca7d452da74a1e5c8e244a1842e04c48f2889f1102209c42c8455089e440c4dd837688bf0e545d041558e8605520fac1f517c1116634e86aa88a71a9429642458c62091221fc3c70ac110c60818c78872b1c94909438388be11ea1aec23f08610cb6b208382865316f42ff4279826216b40db95730f9a3d02120c1292a2d04d63cb8134845f5ba49d2422d806a114c34641f187824dc20d5c43b0e59067e21e83612a564ad4a8e410b8ee65c82056d6df139101ae80080ad00d5032e6d38e4b09e63912056c0ad019602b400d862d0ca6534c0cf894d0f7e532425087490c463a9cc0d868b25ce06843f1843f0f7208b411d945d1f92289415e40ad919202b2084c27112ce04246c2812d0df104261388d5e815b02b40858653252a04243df87b914c61d2475381f5129a08ec4a4410b815a4c5c3298a630e923a9c9ec87bf0f7218b43118a9515c24a5400d82410212035411580fb01e603b41f0879309da5fd43718edb1ed23d6c7b08e6b1e6a3db47b3808b0ac60c2c0f885e90fe502b632987bf0c5a4b9c4a686530f7e18b411781f9082e042413c87491d4e4f5419680d1065210fc118921504f21d2475393d9036218b4329862315c21d1ca48824102121efc9dc933f005202b40d1868b0e2e058c29f8d850b2a1c2c42740ad8052005400d820b280a06ac1ca835d0e160ac42ca803f015a0c0c60a8c050216303a1cac545255d0cb613c8749129a1efc32880d2848325343df822d13c609044c782788483253432987bf0c5a08be557868a845b03e432987bf0c5a298c3dc87490642188c2be894d0ca62b9453a83951d4d042632987bf0c5a1a2c120865300d618b40848227065a1efc4a68a510f7208bc069872b14c61d24753933f005214fc00a93410e7e0c84a2e8a4b156208b44a785951cca021c41d42418ca6042431680cf048259242b8832c84831efc06780bf01a2194c084862d065a15f412087b90e7e11622c0c57f0b01140e76e94fa89df16d4312855329e24b3a25ccfe50b6a154c2f78eac886f23ac06e44258d06437208cc119005221342fe44218c0a25b436a8e88881f3c0477e85e91dbd0f4626383d085233554750428f80a605220f6c01f1951061e117822702965304069405f9cc6017a0b4c01b1869049e31a891c820705a41478c51020631a40938c67224a23a444c8c5b11e223045c1878d093a061c6388c7710fa140a0c3c10318d2049c633912511d22264847812517061e3424e816918b616548c58c7682d3040c634812718ce4494474889918b6037447888c11152277c636840f2b3204941668c7703da05a46384103820631c44ef858d18b5040e0c38103051f0374b3e8c0282073144ae98c5b01ba1dec08187331705061e0c386f703222c749984187824e1e1462d88e9113231dc0c3849d105612e20c3cc77024e319c3c288f1118223a444c8c5b030e538424f85a90b3e12e20c3cc7701ba10dc092412798b631dc09384ef003e0a42093c28f18e203742578187024e31d421080a9180510864ef91470b3223520c3c99b23d1049e34c80dd030e31b44ef828f18e2109463485b1115a09c4093429181ba061c63689df051e31c42128c690b6222b4138829118ea1a64210812798ae131c3bf88e911ce23748cf94ef0c76292c0934421884a18dc2ca91e915460214089429193be03741478c71084a18dc34e8c9723ba0a44308859523d21554089852f084118463bc875a89df03741478c7113be109425484a7095e13bc34e8c970ef20a443ad44ef98ae09c4634877d18ea139c3859584884b1d5cc2c81fd0b664bf425384750b450a3e06e818718da09c43c288e911e2300c45488c103da31a401e81030ad107b65c1958b03da085c62088eb18a1049e0938c50830f300c63b86cd0385049e5c1810313be18dc0938c71074631a40c3820b04222c3cb3a8bbd1dae007c035868f178616649758a1b18ae31b431d85b10f12131c63a8c95138a0a3c8fb4187830e1dd406e4187824e31c41d18c69115a2e0c081878311d223cc4548881089e105c3db863b0ca631b42d88611036e15a4620840d1805049e5c18103042e049c63492fd0ee6315c37f8732824f11240819125117e49b44798c6d0c7622042da844f272a105c9fb8162820727644ee87bf0f8231c4628810301ba0e2c138878511d223c44798821118222045c18217180e522c33d84550c7607cc187856301d21fec05a87f510ea22d43f58425024e18f463685b51121049e31d821718d2) (ReplayFast.packedGroup 6 0xd9495781470dde00f4b23825f0362006cb1c8ba3082e07d49a48293161e10ec9268b1e83eb07d411a91530e260c120a3c015004e00840bb85bf0ff2047c678877b0586006cb23869b028e08d49a4862d0d920b347a941478d36591c10093b703920bcc138814705ee0be69a48afc85ef072400d87cb076e2bbc7be42f384024edc0e482f30f9621ba179d34916bd0996284891284ab04ec08f877b0b7e05dc30096fb0a622c1a09dc13b0ef60d940bb85bf04aa006c0a685d50eae009c3008a1f2c7200f496f425584aa04ec00d814d095200fc34d8d4684ab0954132817706ca1decb1c42658036095409d814d1de61dec0148021002a009c1af8a1f007a1ea42b4425582760d9400d814d0baa14e459f861b04aa0ad42c68ae3185909561b2801b029a1d5c29c81770ef6244c2df802900420054013835f0afe0a341dc820722ba2cfc1608ba3185904ee013802100522b3438e83652ac209542df81770ef65b1c0108365052a04ecaaf8935085e315209dc1770042009c00a895504aa0a543bd89130a0e1e4428485bf2d8e1804179813b030a043c0908365143e0a5c51589a3051200f420b820704162784132827112ce2fec1bb88531b0e21ec9cc8375089e32f212ac3c704a90bce1e3825f04ab0d940bb93ab0fb600a400a8ac3004e00843bd891306be15fc33a8255040e3ea406980f9058d0bbe33189b500363bec27742eb88660f04b7342cf8b7a1dcc52f88e30e5617b2161c4d512260f9c30142bf906e257c26642a79b821e82127c5df009618fa0e3c24f049a071c8c2428b8bbe011c2b0425383f657a2124c50b1a3904ce5d281331aad07de0ea93a903e7094c1248ef325c607ca0eac1f703a9094e2d982532ba909be34e8f370b6653dc59f86370b3623f4af28a0506d507ce0f9960284a716fc01480150e9509262d993a90c06256430041f7aede053427296070b662c5a0f9c015003257cc0bd41d58c2205320dcc11713fd065634e86d51255056e12495cf0da504e608680612bc903ce0c2815b098e12f47de8e731ee902d62f78ef280df0654037916308221e6411a879f007a59a45bd80f3016a318c3ab883f252a04e44f08683016e062429f90ea832b1e643cf9669007a10445bd80f3016a20fc03784110f3208d43cf803d2cd22dec07980b503ee318c3ab813913c203ec07c92210eae1e643cf96692ede01ac79887690a7a451c02a81492bca0ac41d7406f88221e6411a879f007a59a45bd80f3016a07dc3ab8a4d27724c1423687490ea21e3c41f8139016e06543f884af0c4e0ac4152806e832b10443cf803d0f3259a45bd80f3016a08d45268c63107e2784b088757027203ec05b846d0e921e3c0fb82b730a661a40ca840d0b724cfc2db874d0e2a1c6c3d882d9005a0494a3a802f06fe073c7d3823f079a0c5c73d86df0db206e4bf38ebc83733f0c7c58fc51f62615a079c7fd09c502d60dc81f701e63a7c20882350ce2318c5bd803d0f3e1c2c37d81f322a60bdc4f080b503a907ce2088799046a1e7c3419853155a167a0dcc1f701e63a7c2088b7b241206e4b6683be83731e64208823500d610343cf9669041600fc5fd8b3318ba34f4c2a8cc681e7094c0dc80f3082207dc3cc82350ce2318c5bd879f2cd200f409287c503e61dd405a911b07c20bcc17782be83e707dc3cc841118c62dec11a840d04de1c445ca87b50d065e9c12440b58e8e1dd438b8b7d07c21eb43d586fb218e42e484490d71f5e018c18a808f0ada07cc2f4864b116622d491f80b5059e0354572977a84df1e643cf96690faa104411a809903ee318c5bd827704de0a2c0fc986914360922145c7990eae1ed438695e51499094e079809903ee1e642088c6316f608d43cf87490b6e16e4129826f04ef278c13b426f813221044f0854903a9094e2da960b0e92026416c87110c4e1ed425797a704dd06e6079961b03ed03ce208823503ee0b0c12980f30e160a340ef40f3807a10440fb871101e60bbc15e83e10e161de414540f38f3e03cc0dc82a70e920a2c38542c384a60b0c02282b906050b0e161825308220bac181879901da1e7c064823485d70adc10d42c38f32104411a879f0d06614c0fc86aa84a710443cc8235081a1e7cb3496cd04da0ac410d8fe3225e158210dc8f7024907de0fb8799082208d43cf821b149a16dc2dc8253019202dc1994253882208d43cc879f0d06614c0608332843707dc3cc841118c608d43cf966900a6158410d86830a26614c0fc861d0f321e7c20898532cd2014c0a4802105f22734355879f0f322734556935707c25c7a10dc7990f3e59a40fb841116f6086cbb78543254a08d48a98d4284371044035823483ef1e642088c6316f608d4206879f2cd207dc1298a13043619544f789e106064ee417580273035094e1298799082208d43cf96690ac24c148338d4284a71a2c3cc8411046a1e7c1c8868330a607e430e82530c3a1e643cf841130a60b0c06089cd0d574d5c38542c38f321e7c20898530a260b0c06089cd155a0f82129c7990f3e1044c2980c10a261034b3482530d8e0c0c14e901b095e205c3a48a4d0292009c355461d8c3a350a355caad26ae11821c8c68b0f32104411a8391007e1aacac78d868d5710443cc868b081a08d41c8879f04161aac064876901f20c0c97187fe8d571e6401f840d0f3e))))) (q (q (q (ReplayFast.packedGroup 6 0x90c24a825109320abc11a85e105520ac437d8bef20763a4481a903906f6408a024c11f009206b4034813501ea1dec2d987571faa0e14bdb806901ea00f42d985dd12021e5c027411f80d209b41468135028e0834010811f027604fc270866b21dd04fe3ab877b026a05dc1dc86370fb6115c0d69859046a01a42d9810f00424f7c128863700d203d417784432616029c20e411f826a3f543ab877b00d216cc1288147007a08341468177077218dc3ed802101ea177409f811f042a34a4b9287d8842b07fc01e951b039108360a38637026a06b449f9441125a22da027c90907820d0c0278426835b04d40d6820d2a8216cc3ab86e52ac10836a6a95410afe1d5ca5984e4835b55040ba8069026a03d43bd85b30eae1fe4268824280d304d407a877b0b661d5c0d68175042a08dc3fc8069041a10fc42a4215842a06b40ba81350ef600f42d987572752050c4ba852b065209645664237842a06b4a6a95410afe05d409a803d0b664b8c7798b9309122b3401696070d9e014402584790612278c0d34215835a05d42d992fd179e4bb42578214841b0d6c3a941ad835a07d607a89bc80d34bf409a80f50ef600f42d98757041a4ea47ea84ad00d225d449f81f4835b25040d6863707f106b62d981ad0bb1087e15b83b0823f1dec0bb811f127a0ee20b0c161087a1ed20d6c13501ea1dec01e85b30eae25d40d6821f002e006402683091d6e540435382370dca13841dc83450875087e09a80f50ef616cc3ab8fd5043e09948fc865a84cb087c0d6803d010e085411b8265026a3f5407a86a70b661d5c8ae98590dd235941604265835a04d47ea821f0d42018211bc1ad17a5087e09a81ad0ef61d5c19440df81be178a10ac03d12ea04d43bd85b30c0651cc2449607027716cc3ab813b097d06b60d68055003607f20d6c94101ea4efc10a81ad0c6e419a10ac177125907f609d814883eb1a9c12180170d3d06b601f8d86826b03d41ac836106c60d9409a8d430c6e59040d68efb0292240209ac1f5026a0d941ac81fd116e05244d185250b4507f61b1836501ea350c2d992fd0c6e51040f641f586c60d8407a803d043d04d607a836106c604d40a381ad807a16cc054978d00a63ada0a3c0f51a8504d601e8757026a4f1c0a3419f86e210c20a3c19f028e00f409a856906c203d411a8b9b046e5354b9c89ef10bd067e47a8147807a04d42b48a7e826b0d941ac8135116e1a14a6a8148826b00f409a8a15158211bcbd141358eae1e5c8b5879706c60094425823481eb006c0cf836306ca03d40a38135013200b42489541029104d60cf874f06c60d9407a8147007a16cc3ab871b012e00b409a85d509121e84a34874f0f4a1c5209ac147033e0d8c1b2874f0e36025c0168715003603d40fa96272aee137c26d821529aa212c3d8813502ea0f1c0fe95eb035a0a6c8af827b024904d610a819f0e9e1c6c04b814706c60d9401695770eae04d4bdd80f5003607d41fc4215828e067c1b2801b029203d20fec2af064507d60fa871b012e00b477d976e83eb02641ea414781ea0154029804d03fa051c97e8637064e15742978214828f03d402a814701ea014c1fc40f5a77203d40cf81f50e9e16ccbc691370e2a4ea402b9727007e08bc6a340f583ea09b407a42558e2e61cc38d40f583ea16ccbc6819f007e351c3bd85b3308214b2043c04501ea021a0fac19f06c61d3c3ab96eb146e07d4106c4a5275107d60cf83630752067c1b18365005a1d3c3bd85b3146a122438a93a50f2e60fc30183970e460d520f8c0e1061a45c4346419f833e3f54352877b007a16cc3ab93a925da4e943cb81f102ee07d401f94751a8d07d65408a0f15820aa415690d483e3067c2d992ed116e59f40f8823527523f543bd860308b2142448841f1833e3f540ba964708b106fe0a48053009a31ec389855b07f1067e3bd801b1faa1a94351819f037e00f40f8802d12ea0aa414a91f3029107c62d9805500a65a2c0a383f8837f00f42d9875715822b340df419f8b6604ec2eb8797033e10cc0f8419f82ee3f542d9947302761dec489857f0042067c465831f068a3dfa0dfcac12ede2bd463e8148833f009c01080290c5661640bb8365002a00f42d9968b2752043c7ea819f037e195c22c83db0b3a20b42c382af076906fe0cf83650b66175c7ea968b277e05dc3bd8913226e51cc2bf98592752051c0138021005218ac11a803d0eae1fe467881bf0e3207d410389ed01062cc48bb905283eb05dc1b2803d0ef60ee49d5963905460c247908520837f1ec438796390601067e1b285b302ee51cc3bd89130afe6164b458147004e0084014862b0eae2394287819f046a0a94294419f8fb60ac41fc4147a64e1e5cc1f40698ef605dc13282550b7e180409d811f00520054010802712260b0c28281470eae1e543cd92af00d245542ac81bf2932069c34a819e837f1e6c08f802922aa1564100817700421dec05380d3037e2c1c1dd9009034e4d245ad41bf887206fa034c1470f2a05dc3bd813b023e07d40348267007507d60a381770ef6244c283826502761d54b238afd0dc2342a0cfc23505f1051e0bb85bf0ff204ec08f877b0c0208046788147274a08343cb879f087a0df40cf87b4828f05dc2df87f90276047c6788015004e00840148a370ef6244c28385050586099412a86010402) (q (ReplayFast.packedGroup 6 0x234045816f023625cc4e9937d150d05be07f808d0116256c4df937d1481046e00d808d011605bc0bb81d90236084449841778036252c4b58117122d05bec028ace828f04840954139937e3c2c5084135826a2b3c07f801b00d6252c4df8c7126de085c412887f26f6051a09ac139159e03fc046808b02de05dc3de813514221034a938a4126fa04c4835413582de04d456787bd02ee04e43aa80ff011a02449b78217104620948cb887f237651dc0978455089e048412f8331082e4a549dc8a19081a4e1c18486190c2e3ee47eb413580d605dc0b7808d011605ec42b882526fa04d46ab417b80d646ec097840b1aad05de09c8acf0eaa01ac3de817b19c228042068177270d05ee56787bd0ed205bc09c875501fe05ec3179387142227949b78b091042443c58f417b959e1ef43b4816f027203fc0bd8a1113ca28649b781311046236444d892323ca5eec50e417b959e1ef43aa840d270e18c40bb89f082df04e456789570f7a1034a93816e82ef547430c940682df03fc4ad806b12f22b3c3de876912d6236448b94d9159d05667918ace82732b3c07f83e30272006c3de894b1e16219c8cb811102b225ac096891702de2544a3b8177181625ba0bbc5ab0d5a233a0b7cf0b10ce226c567808d011e5eec84985e512dd056609c801b02de252a09cc13902b2006c0358c7102df102c088415982720234045801b00d631c49e58d56827304e4046808f26de207c92583eb082e05620b1c01b139505665678147a6de209c462813b87d24a5209cc0ff011a022c4ad801b137e3c2c434882526fa290409ac40b03b504ae3199675260a2934b5d912f0d1e3c9c511411fa16640ac225909881df1b1477740eb8112034c1c5808d011e3ba47f589e101d603bc1cd83991d01046e046808b26fa076c0958b0e822f04b48eb4111a73a3c2a085c08d01224d9c88c8a8481ff536c56740b585b64af448a40ad83ae46bc8e040a3885e08ca034c01330d901863268c70805704ec0308b3f014601140278757028e02b401e802b15821a7439181e3005a06e408d8a99016a006c9a8811100d21dcc1379136816b5a5c16a872326a200f4b0d8b7302b20a6c4b890050bd901a60168757026a18aa030c03d027600ac5608757008a051c05687730b662a7c03080ff02c605bc5664061828e04ec0518045009e04e2015c045028e04ec3ab802b027e0e8c3b9801b009e00f42d9806102162a7c0b78069016a1cf408b836a816b5d8437d80b4822f008409d804f0e7a241408b811f02b104e63ab80ad0ee6006c2d981d50e9501a63ab85b3007a1dcc09d8061028e042c54f816f01460114056804f02c604e4034416f84a20e1a034c0ad00360dac03484592699058e0518757008a04ec0a380ad009e16cc3a5410b80c20cc4051802b0eae011409d8147015a04fc1d18773009e00f4391969710862cfc9a8869d03c60b2417682f1005a06e408d95e5021604d677d84b30779042e1f08235010e532c4c68b1f15b221e456a4061814601140a3813b0eae00ac056813f07461dcc027803d00c21cf407f87232d2e210c0f182ed05e200b431580870372046caf283e1046a532c480898d007e2bb207fc045009e0e8c09d813f028e1d5c056802b00c21cf40518773003600f42d98bcf2752217409c836a80c31a7435297610df602d4315819b00c102d61f082352062037480540a3828e04fc09d801b008a16cc3ab8017002600541b5934d014618dcbc684af1df606fa051c13f026a351a015c757027600f48b5895d059e0d1c01580a3200d00ae3ab80450276051c05685bd009e00f43e095270ad214f474f84e5003645ac4ae82cf068e04fc1d187730056167418289d5024a2ae427a40ad803602b2015c163027600f43ab916b12ba0b3c3e085692a4e00ac2de8147027e0e8c3b9804f008a14f40168e9f09ca042c05a80fe821716cc3ab87b12e82045c08540ff9d3e0d1c00d8715024a2ae407f8309010e03c427a40ff868e45ac17a816f02ee117407f41778f825d8440c416f855e0afa0b1c13b007a006c3ab916b12ba0b3c3e085690b7a051c1d18773009e011474695710f6e16743958723067e2aa423b885f0452094c4f0870f06121cf4158826d2dbe049455c8c72828f04ec16d824707461dcc0278045007a16cc3ab81470c6e15a4be083790c160944a768a5d05be510477d87a90c0e0b6c89e939908060da4220817a828f1d5c3b985b302760f2c12881470c5e2a644fb8d28828f04ec16d804f007a16cc04f87970bb2175c55994fb0e9e122cbad409f85b61dcc01e8b1906fa027c22087b105a2249c439413f807a1ef42b48045009e04fa09dc04f008a00f409d87bd0ad204fe79887bd0ee6006c4ca870503ed04ee0228d8702c600f4836413584da00fa08fc66d0ce503fe2ce80fe816b00a405a862a81bf1fbc621404f809e1ef4ac6404f808a4bf406f402b8056013a06fc0dd1a8d01a60b7913d005a28d4439819a809f1a9416c82548093071c016404583ea047c0d68069128204d407a877b0b661d5c0248fd504a2090c1c28499092a616411a804f00365edc3ea85dd0aa6037c1559409008a0acc7518299017a02fca6b913d0c4626344278bcc81bf178438582350df640c475790c7219a037c860404f809206b43ab85b30ef603d409a8069023e25041c298591faa) (ReplayFast.packedGroup 6 0x485450b839b08420e8207ac01b18da03bc07a8d51093e03fc6b8810d23922d2cac38351184a336c1e483d70b99043600d8c6d01fe35c407780f51aa2127c653834f2b0e60145a540ff8f7a006c63680ff0ed203d46a888d916962fa425089951ac103fea6d8d0881eb48841ef9221079203bc5a58f310dee48842768ca72c2235d469d860507a23582077c0ef015635ea077cd3b01de049400d8c6d184a03d46a8943917d103d600d8c6d19b600ac6b08fdb0d5d03be61280dd01d7099c6bb40b1a34200fa055d58f0249027eb5182710dc50246192809713e60e32047d52905021024ab6408dab1e0f82045c25b1b890226b4b8d84803b15a40a64009813e0024474810b0271002600d801d04be26a4004809f007e0de456240098272007412f808913520024432809f0ae21d7c0458f0b143200ac50e408b958a272c07a89ce803b022c004809f027200742b8408b93522b1413381388113022401f809e8113171c4d48ac506f2046c093401d90ca214c046808f0e6a0fb41b889b88013006c097800910ca3c2c51740098012045c4cb4009822e027c1b680ff158a022c0478009003a12bc254842b114a04e4b9282711e260ac4786401d81fe214c004825f06ee04841b8873b022e154c00e400981fe18dc562811710a6002425791df011214d400ec8a9011a024400e40898c6e214c25791df115202340488327009a154c00ec6151341002607f801f0112214c07f809f026a18dc08b88c7158a022c08f873901560b84004800302721274138801d1db60dbc35c401d8c6e022456280ab05c2000c313808d012204542a68f4306de3f72004c089158a04d405582e1005a0d3c00480b1011a0244090810f021a0ddc075925f244a54440778fd7083e3a1c7f8818b003903be3ab8ac50e2657943ba813881d7022456282e1005a043c56687570256112404f877d011a022c5118eeb0e221c4c1f08ef5192e5794a808abb073e2b840778ee681571ce4044814701d602ac774810f005a04fc09c40eb958a02240468091011e3fb438d810f0a9d02ae56280890a5e04e409f802d021e02ac9008407017a03aa0a3c7390c6e027c044814702b21534001813f01b90566048808f208e0dbc7ae41478116023c781836f1db504fe04f8271158a022401387270d4a16940e0827515761c7c365411f81fe2b14044811f0c4e114c09c411f81fe214c1b9812125d904560448ac505c200b42a6811f0eae04ac04f809107ea52641fd81150ad20c6409c8271027e1d1c1dc82a5214e438c225903a827f2b140cb8752823f04ac04680911ff252641fd8319023d04e606e809e826b1d441a683730242206cbc68a04822f04ac07f88f31102214c562808905b629f43058429158a10342b4863702560b6c12f837706e204841a6939926ea242c20b844d066220345aa85dd0a9a02d207fc865158a03fc08b8a7302722864366813482733c2c0b14135822e03fc4798881150e058c4548853011a024409a825f250a0dc208bc0ff11522084046809101164d9c09c811b0036045c9be897282730234410808b0036271c9be8964826b2b1404f812b06da049c33080dc82372b14366801b023604be081809e81ff267407f808d1042022c9be89448257027c06e809f0216294c47488650255046e4328821011a022c785811a824f22a4432808d0122045c0978f0b024d04be454886514323c2c08b412b813e1df421b8a2f1e161942093d3671441045e0468091022d046e9be8956822f272c9b389d2822305343ab9216821709c43c240ff8036262a04fc9a9159e024409a801b0f7a027c085813f01fe25cc4bc894b12de4464457886b1e16255c206856912c903fe567810b027e027c3de801b026a03fc0888117154229249b7881f24963c2c510840d0ad229da08bc0ff013e2b3c085813f011a022c08b8a4f148a18f42d8947f042653644944117813e2b3c085813f011a02440458117152e16c45d6821129b224ea08bc08d01224dbc10b881f104a469c43f88ff0c25044604680910116274c4df8c71139e085c2d88bac8217027c00d813501fe0234048808b0216274c4df894b18e2058c2d682171759042e04f8acf0f7a1da400d81350eaa03fc04680910116023c08b810b046a05340888a871aae2904498936f042e207409488df103e2eb479d8f491e9e27d450c91a70b520fcc16d946f02c104460938aa11492236449b410b822e027c56787bd026a03fc09597bb0236042c098812702222882095c117013e04d407f81590256042e5438d571482042c8d7936e82570234045937d024e208c4fd9197025d049e04680910116428208bc09f159e1ef409a8755011a02444b9896b26ce045c45588af122e465c4358f0b12ae4e1c31c811b12a251dc12f837912fd046e3de97bb05c9027e56787bd0ed2006c09a875501120234048808b013e18cc9c388170c76046c457861312e6274c5108f0b022221a4090882503b2082c095411b8036027c56787bd0eaa18cc9c3813501fe0234045882710d604e408d8f0b1fd2252c4d981d923920844587411b811a022c4ab81d903b6082c0a3409f959e1ef409a8089011a024408d8823103e465c8d3924b02de4d9c30a81630b623c2c5428a19024e027c546416f959e006c09a897313a62a1c7858131144246ec20689fb079245ca08dc01b026a))) (q (ReplayFast.packedGroup 6 0x3403a801b014a0f1c04080950026008404997a302a21f1a052c01b02060b3489a408182de1d3408588e911522264138814700ea1df40e083c701ee082404080a5048a03240e483550e9a13b450580ef0346482c054812101b2153a052c3c70e9a042c474889901a6045c2768a0b034603b4052810d0a9e3ab406c8b9101dd068e2ab8829093a19f40774117878e051c8764081878e082407b86a30e821d34291852f0a6a1c3406981c90102068c092870b09ca33dc8978116834713b4077920b264a048431d80d90f761c842d38797210105beb7581a303c614bc0da879d0036072c0df8ba3200a05bc18041bf821623a442981be83c71e74b75810b11d2214c00d8715036a072c11d9005037d072e3ca827102ea39640e2c2a51c6506d61e38e32834707043a985a9021623a444c85c90b96214c00d86b70206498cc1b4189842e522c0e58ed0828f055c0a3812501ba09c408588e9118e22640ed8189093e172439b86b904be00fc41580b88313076c08588e910ca1c8c34e8c211a6a2f6c1338717105617dc6664147828e055e00d86b118ed051e1fe80dc81cb0d9c5b040c98e5217aa006c0dd021623a400d800d18062db42bd8c2081630fbc0e2400d8192037400d8271021623a4133800d18b600fc12f885324c6051a006c0c9133e0374063800d0b3211a2006c01b00d61efc06e827100ea032413380e5133e031c2cc80a70382042c4748899228e2ab405e81890916055c20b87b50f6e1c4438680bf007627bc1158305016205343ce80570596003450a829b0771055e24e81a30416522c0ab41a38b322f9a0abccfd11621722072c49b01ba0324133803f0036042c474885318b6097c00d9263306e0dda064c01b01ba09c4064849b0be503266a180dd155a1efc03a81c1133e055c07281a330be078cbb184430656032494b81b509462852064c1c100ea0374556899f02ae078c3df80bd0c6a03220f1c6350f7e07d46a9865d1a3d068e07280dd133e055c31a8aad0f7e01d43be81c1024a078c0fa80bf034507d63df806b0e62034cb1987b283c703744cf81570efa04943df80e50c6a01d405e81a38e16056c34a835503460322072c0dd133e055c31a81e30f7e01ac0e0803b155a09c43be85950b22166450d88170e165d8c22184970d0657bc8738c112082079485680e5228a0cda0abd4c10f7e055c556806b11aa286c05385410311078e06e87bf00d6070420683d7087a0d844168d0d0f6a0564a1f41b58c6a06d20e0c77501ba07020edc01b020507060ed81e303821da46c341e38ed2351a0edc7690ee6358c0ed87711b0a1dd40f18cb51ade1a6446d889d20de47920f1c7691abd076e3b4801b18f107063a387491cee1eac9ca41a585ba41a20c3d4db00ea351a0b8c43119d6583c5fd414b9e1e17ec76d40b9895619f45f440a38f6e160c3da40758172006c0c38437014603740858a4b11d223c431d8853118201d4b3e83c1029602146018c0d184e49a433b81210416591c0d281710cdd052e06e967d030e052c08588e910a610dc00d81bf25fa12a431b9641075906fe6018c0d15de49a20a5c0dd021623a421b801b007e097c09fc85318b6498c66240a381ba06fc0a5843701721f043ba8433065e28f433780c3027e052c1d28e9718221f043ba8433147a06fc1e080a2837f052c3e0801b01ba1dd41d284331d2e5dd451e8c11018606fa0a5c1c1185a1f040a5935703f61044771414b985a10443b887c10f6a4d5c0a58437017259f41a18ed908ee325407689db125e02c20e3c7072aa5070621980dc830f03740c3877d07820d520dfc50d0759061e0df8723030e30b20dfc1870ee206fc3e087b5085a078a0c3c1db2982052c3b881bf01721f0420881f528f2485432f880f1e8e061c0e080d308f60a5c01f845f038e58ca0facf470e4610440ed94c10ee21f040c381c108ee1ec452d94951a85070619f83470381078e6248c2c83b703740df80b9149610ccbfc842305d506fe05c8449037e052c06e838b08663a5cafc86d725d20f04647967d227a419417385c4838f53040a587710b32286c0e0c65f14bd06fe3be870a8173006c05c80950046025c009895304e600fc67f8c2c8173071c0e086670efa1f0400d80b9082259f40fa95270dc502e600d81c1038e0484331877d01720eb49dc86e2817307040df8c1b017230b20e3c1c10cce076c0f181c7183607d61ec87c108222cdc58d87af1641078e0ed803f0036008c00982732cfa03720edc1db012a025c67f8ac683b7070433486670cc606fc53281c707b202e406e84331d2e5ff40ed40b987b2199c3348a650f8214d40f1822914b608ec05c41e38f824f3c23884350f62118a0edc8391ed5071e0e0866300360eb406e41c1949603720dfc42d234a10244c280dc837328fc60141ad8ee21d6a0d4d5e32551066e77081d11f0d065e3b18cf282f7106c08d41778bfe31c20bac775088a353c3db416f85aa034a0b1c213036e20520b0c5e107a10566146949d17625a720a3ccc309562e7209fc3a51d2e10cc1e1817523fa204caf5962f239641c4bfe945d0e350026004911e827300244474135801219e2097c0092b4504ae0049428801f0024007412780121f4208fc009249d046e0049204822f43042e790c6822b197424b410d82a64d140d440ff8ed21d5479693170cb2) (q (ReplayFast.packedGroup 6 0x4bac0148743012600942b98ba30e8a0bc48b7856b05f600dc3ab80190eb2054423e88710d76035c70c8dc51bce1b9c08284c31c19024e0368079012a455c3cd80c70dba5c4c2aa809b0125035e03680790f36025406386dd2e26455c3a087550e2a035c1508ae71c89035e03680790f36025406386dd2e2621c43a0873f0dda0adc71540c780f21d5c25880c7056e38ac03c812500da031c7dd82b709fa38c2063c75700f212c4065812480db035c15b8e2d01ae0adc03c812509ee38c403c812509e6035c15b806d004a5b4c53d901b018e0f4c71585511b55031e012818501fa031a06bce5900f2049427c8e48812701e404a809320fa049409f80cb9c8613fc72c4037806e00d46ff409381ae009403c81250f361e743ca80cb056e5b4c53d80932f61032e07c925d0196045e08b86811b3d045e27884f91b3903e66d98dad09f2362206bc2b9053e0ad406b873f0e821bc403c87550df638da06bc2b5053e0ae40128079012a1d0439f879d277a1bb4bd8872f01ad03b627f84fb1b45024e06b82270705009603c87570f3612dc4cc8095018a01e401284e30eae1e6c25b8a0f016e04943ce89750b420ab415596c880f31e7403c8a0f012603b40b7897481db26ac03c409380f2025c3a080990e36283c04984ed0eaa0a7415a82b71c26369c70e8db31592251c05cc38b01b901e609f87550eae1d6403c80b91c660ad407680f9029a027c6e540f98f361e743ca87570eb237d46d3818d029a11ca076ce590eaa2d7c13892d106862bf2063cd991bde1e6c3ce87950eae1d640c680c681731d0439f80f9017238dc07e811701da1aec26b8e2d0de23d7c14a829f0aee15f46fd8d991c6214dc71740ed817201e471b879b0f3a1e543aa87570eb203b208bc13b01a503f639f8795019e09da076c641018f053415340b981f201e43aa829d08d60f8407680c7017103b607c873f0e8a5f7c84b81a903f20ee205cc7550206361a03cc09500f2033c39f8795017203b48dc8a7b0f6503b639f879509ae133c73840b98aea602a03cc757001a01e4b4f80b90f2a1d540768ba3044a3b5c6a340ed8e7e1e5499993110f6901e63ab800d00f22e8c08640798e8a01e41e380f680f302e404284ed012a0cc43cd87550eae1d643a180ed053a0aa403c820703fe189407e800d01de045c6838ca518d635346b490e917c9045e3ab800d0eb21d54220873f0f2a18f46388d5719c209e45f940fd840e39743598e0680f3061439f879504ee1edc102820101fa01e46c98dd51bda466c6fb407980f236346c788071b2901e604a803500f21f7490d81171bc6375c18b823f106609fc6ef86bb0d6a4b6c6ee4117806a01e43ee921b13ae1acc70940fd9c7a1acc6fe40ed8e7e1e5413b8085012a418404a869701c71cfc3ca87b6817302e41ec8085030a1e7425d80cf06920d0c1a080950e7e1e5407680fd01c629ec44b87b281fb1cfc2c040e39b3213b471889810fce22543ee80e3019e38b428d80fd004e060c6ed8565098238e42c18e3481fb1d6450f846081db033c26b8c951ebd02e61ec83490e7e1e745904095812a1cfc3a280b901da5ab404a845b1c6503b605c828d01d902e604a80ed06820d2405c829d054238dc50780fc817305cc04a834101da1d0439f81c7024a045c06280cf09c2051c37882b70171045e04a87cf02ae05cc07687410dee554c09281170c3e39442808da482e70ad471940fd8e7e1e541074095812a03f43aa80dd185d025607680950f2a03f4b598173040e080c39f87430c0105ce55e8ba2812b05e419e80fd01da1d0439f8743056e0a7415482b525a225f43789553012a13845d196b90c3e05cc300812501da13843ab89ef0da640b40d34179867a0d14076879526ae17b4507809502df0ab471b40fd81fa05e4076873f0e8a1d0c14681eb2d3903f607687410e7e1d1407e80c301a20c7c18e821f128503f6076874501fa03e41469561046103f607e827102af38cc15b8e58828f1d0439f8a7b0de903f60768f9b0f361e543ab81470cca1a3c34a80fd0b4212dc44b41478eaa402c6f940ed81da04fe15b8e3282771cfc3ca831f06421ed208bc79b0f2a5aacb5a410d8eaa30ba076c75502061ddc076879b19821d5408180ed0eb2045c37d89672d5e04343aa873f0f2a360468b88d916be02147b996a5174630ba086c75506621cfc3ca810c822f38dc3aa875702060cc439f87950eb2357c218810d9b02345c46c8b5f078e32d48748bfa82071d5c00640ed8e82025c04c871b158d03267298da7024a5b2496984fd1c8902e66cc80a59c6213dc71640958f3a25d4b7840218042536c0068d86804335740068d87003631dc5fc8d151afe15ec10b887b117a113c20b813a801b055c00d800d01ba099c601802101ba003413394391841008606e800d04ce2db2006c0dd0036003401f825f021604fc474400d8042097c006801b012a040ca0f8ba8812b1df408588e910a6006c93184308103042c47488531806498c606400d821623a4429807500360034010825f02ee051c040402180ea051c006801b0042355c040ccfd021623cc44088e910a6208447382710206356c5ed8ccd0eba1a648e1821724c62e04b40830f101216a40ec81b1036e3ab46a840218efa042c474889910a609c400d80210ea20d341b288310206067c35b80b88043) (ReplayFast.packedGroup 6 0x26e04d8e09052e38da04dc311013613b427e8e452e2620246d9409b806a0c4452b40378016024c1438041000e1aec3ac80951c963d7cb64808b143e382401a87c90fba221c81f8e4f006e258470e40958e0e0a9405281248127001c04b408bad920e2203cc3091c125af401a87c91c9e4a749464041800e002c0128e271c46365c36d8e2109ee1c1c09240078082009400382971c3d010601280071b2e002c71185010d7637e4b9687e5051a234403c40378e221fda003cda50d76002c146803709da024c188808b052e01e401296c50d76233443b88870fce01dc99d80070082382c46b86e71c01022e04983110d763694005803709da38c40458e39119a21dc37388870fce38b4b95800711ad024e6d2800b006e0094b62808b1186212419a408b89da1aec3ab800d0e0101e606e87008083380c14b8e30806f1d5c09280ed09f214047238e4124761b9cb8980571caa36bc701802986222022005c00b006e00a470286b51c8500de04584ed0052283c00580250a0a00dc0208e051b4a389472480350f921f7444380951c9a120c04986bd13b6396c3d88078812b00943ce96bd0a8a0c2401f810c8127022c6d280251c4a002c70280350a0a392401b802930421aec04a40418dee1d0439f832b0dd60102045c0290dee002c01287410eaa049437d82c10116061404e80931c8615142a8809b0e2a1b9c07c83d31b49027601486f7001600943aa82c10df604943a087950eae12c446985730dce1684078809b0e2a12444bd9156813700943ce83090eaa0644617408b80521d5400587570eb2026c258803f013e0534045409b8016009401486f70eaa0b0437d828d024a1d5c3ac809d0dce045cbd586e30135027601487550df6049437b800b004a1d0439f879d0dd6027408683091b4a5c4c065409d8dee1d040c88da50e2a1514065409b9b8e13e46c540999b261ad46ce409580521bdc00580250e7e1e743ca87550eae0b1c00687b70732446c1808c2e80830a0c144806c806f00a437b800b006d00a66d2809509da00a40058e591c0a14442858e43008207147084041806a009471287c90fba221c724847f0fc2038402e873f0e860c34116804102560e2c72d81010f62395c2fe856d2e66049c97d815f1bc102566d2800b1c0a1d540058e590e161aec04a86db0daa00947128e5b1c220d7467d88351b6222242a497131c9a120472140959cb204940128757012a381204bcda700870a946cc40298052002c04b80430e0e3822021c0290086025c27686bb004a39646d28e251c92144401a80e11c8601dc23f87dd110e486c265856f1cb61b5c708823f2949025e02180290d76002c0128757024a381472c8da5012b389472484f31c8612c42a88db11c6633ec1528e10808700a472c873f0f2a1b543da40298e7e1e5401487b6806f009416040298e821cfc3ca8029012e0264061871b147900a672c800b005200dc3aa870b09da010c02980799b4a38ec6f980e100ee1f943e9884680a700947124043804a38943aa870b0a163924005802900a600de01b8d9d0086364a029c00b1c0a276c34187550e1613b401480531b62241c6d28e431c9a038403b85e30fba17844418e850c12149a029c7550e1613b473c87ed0fc2521c6d240298eaa3964288870a8017002c02b80791c660ac414b87550e7e1d0437881031b0a00a402986c11c91014e71982971c2100a671982b11cb1002e3ab800d00161d543ab8759123d002e06b81850136283c37b809509da38cc0128297001603ec0d0819d0a3a362c6df8dbb1b6a15cc070982503ce1f746e1921b14ea27cc6e886bf1b79002e719809b013a035c37b8095018e038c28e80290bf238ec14b81a700a60f1c1ec8759030a00943a2879d0eae4034200800b1c2204ec6ec8ddd1ba6112c07e413b8eaa0e3c7f088f88017009400540298dee1d643ab92c7005261ac09d400b9b2e36546c8800b1b1904ee82482050b5d038e07180c78136027404a80c70f6204ec37b87410a3a2b8438a81910eaa361a09dc09d0136025427687b10c761d54b57875912ce097c3a087950eae0ddc00696d710a203bc8d39325043a361a063c0d71c66027439f8743018e18040cc8dca818f035c719809b078e1bdc04a87570eb24b1c014973330d6069a04ec0251c4a369406b8e33012a13b404d80c709a60a5c09d81a100a61aec0c28a0f01c260943ee87e524361f4c09f81471c36093417a802d021e37cc04e8db103a237a20a3c30b066904fe029875904e608f4b5f8e1082771aec0c280250eb2362c6df8dc51b764d4c18687dd0fbe486c3f5888d04fe36f411e813b269e052a09dc2f507a63b6a063c6f7018d04166e386c11b7503f607093530fca1f4c19d40d781361d5c3ac80d7029a372a06bc7550eae1d6404f409b812a026c2858e588137025404d851c818f1d0439f94a681370ac471940959c660ac409280950196369a04ace43024a024e27f8da480f31d5c282923a80db1cfc3ca81ce804b00940b98da4804b01e404a879b0e821cfc03680c710e20094719829d2535009603c8125013613fc036809522ae1e6c06386dd2e26155497580290e86024c012857317461d14178916f0ad60bec01b875700321d640a8847d10e21aec3ce879509921b9c70984731bd62eac70e409b80da01e404a91570f36031c36e97130aaa)))) (q (q (ReplayFast.packedGroup 6 0x9c0148085078e4efc8f4813d0be2175c00f802517864c2c38387490e9a1d44142922315464a5c199858f01220972014c01b095218dc01480150ac100a600d91e90c6e12a40138149009a258c9b1855a804f004408588f1118223a442982710c6e12a4b20801b25fa009c2c285970b1e165401484b9075a00bc0058167035600cc00d84a90c6e01840bb812104be000c12780a9196d00ce8c488ed0cf500be00880270b2a161408588f1118218dc254964100364bf41d68beb0cf6309a013c027095218dc00d80290ac1009e97e84a90c6e1554299964112c600bc013807f154500be3a88a15009a202a013c00100364bf431b84a92c821c1c9c883ad0ef20a342aa97370d3a258c3a98c610b72009c18d807f210202a41a54027851e47a2008c69b00364bf40138637095200a401791e900661f542eb811d051620147c792c70022013415b82a502ea1e644504033804e4bf4033402f8c6e12a42ef80010036009c01487d525fa18dc2549641075a1a6c2e384ed0bae047414584d9005e01344cd828d201608d49638249204e40a477c8e8b110a016a014c6370952590404283c723d2183c0a18bc30bae007c012828502ce524c73a92230c92258c29792b901221c5a013c69b1b0d00462da85b70036004431b84a922420472012c4a925fa020c2cb980f09d50046000874d0e92006c31b80112102485a008c74d25fa18dc254801100360474026832d01a20a244bb89ed2da10046008817d0b721772011c6310017002c012401d893e0492005c00d0036007406e810b04e223a4005803f04be316442988c70de60dc4090873902824c12005c02300162a9c5e1400b80162d2a011c02301ba002c0138af702ce2d22013c01d000a35da005c0ef004a0074338977317d2009c094800b01ba1bfc085924311d223c441088530de6204409182630052084468440298326063c03881dd03ae02840f481bd0fd1009e00d8c6c803b002c00d801d1ae234246368be9154a336c10b80f51af650e46a88c2501ba042c02288f111e63584460888101de49b433d91c308aa1914321858902f5007607a801d194e02e46bd402581ea35ea00ec0eb1849002ea6d80751af5001e352802705c20d9c072975727cd00165e186a5004e005c31a87bf177a194c0b2823b034a034a000ce330002001415d8e050d663962002c2af000300940058da52d8a00a40928053000e000400282bd058a097c3839065006e00944d28def00861d643aa84310eae345c67e8b291a2604b43ae934a800b00043aa8759086200940058da52d8a00a402980070f3a1e543ab8e11061a007422483c107b211dc19c88fb082e21241a787e124a64cec03b800500665afc943876510a2216c1c99281029a36da00ec0530016001c0148da50002384418687550eb210c43ab804125a20e2c116801d0086345c67e8b29021604b487d401d8f3a1e543ab87591bda0ac46fa82712d9e36dc948801d0c8e5c6c6f840438eae00343aa879b0f2a2d7c10c86951b010106012800b1b4a5b1402980070052384401bc30d00d900060058da50052014c0038755008600dc22483c107b2117447d80252d8a01743cd879d0f2a0cec42488450fc24cec03b803300f20c3400080411b7237246e182b1071e04e42398db51b9a04142fc8b7c80f31d5c3ac814d1b7500de01b80071c2100de021802500163694b62802900a60c3419a88490fc2494c03d827d030a00da021c02500163694b62802900a6001c832830d008601b60c2928300f5010e3cd879d0f2a010415380331f2901063ab8759029900de1c592d0806300346af40299b4a002c72884ed00a6001c3ab84fd09ee14040188e131c1a383cb8992b12e4e36a46fb80291c2900c627b84fd00622dac1588e2b0eae4ac4716403180a613b400380250eaa0b043858e050d7613dc27e84ed2d8220d43f58e431cf23924b898db0800f009400580070eaa00c401b8e5300820a5c3ce87570eb2010c180911b078e04240a68dc88083002c0188e30806f0a94718403180820a940188025006e001c3aa87570eb201b488d8d31078e0e7403c81090d665f846dc4079804a002cb62805d1c4e382471e8de3006a0c3c0f7812f1cbe2a540648e4f09da157c09a406d804a1e74018830100871d540818c2e808300940188007006e002cb6282c70eaa1c2c6fd80251c3e13b499d87e7112a00d452b80b30b1500c601b80070016009414b80411c3e0a5c14d8e3702062dac12580252d8a01e4021806d05ea38a46d5830f006101e63aa879b0eb2287c787855d1a8d01b616487590eaa259c12f8417087a4bbc6754043852e0a6c71b875502063614b57875912ce0a24125825f1c2e0c2c0218417074e376c3aa869907161e6c3ce951b19d6498c9268851036207a408391a7032e35bc08f8a890abe158c99280ee8087385c3a0873f0e8a1e743ca875507fe58e47148ceb07ca379451e87b7039a188438d40418496001c0364037806e0a5c6cc4037800e010c6d381030eaa00946cb800b1b462b2c074879d058e0264617830906025af488d8da11a620e742af8d9b1b1a0c3c0f7811a800f001c04b800b006e1b6c04a4037804a002c01b8041000e1aec3ce8e530126397c3738e4b2d92022c71b829700f1024e3a0873f0e3e026c37540378082001c0058093006e1b6c3738e531cbe) (q (ReplayFast.packedGroup 6 0x28c4016854f0c4e014c28b400380b20f1c0c281670c6e01142e3838b103601f4861802d0c4e000c080816d01b2016c24e870b10e2249473390c71f5e098c1309009206223bc031803911c23c7c401854d001e120c866407d8c6e5baca20874d149901ee934812100fa5bac509874d00f501f640d802d142a189c0b680d903621dd4c21848480f7206c31b978d149a51040168a1501b203dc0e4406180ea076c1b680dd00760034022807904e21df403080b70182030c062946314260e04034823129061c2c00584dd00fa2c7a030c07500c2076c00680dd00f6005401d81670c6e042c474885324d2048431f407d801a037408588e910a6076c934926300760114473807d0d5a01dc5f1407d82521ab403b8b4480f7076c1b6800d0faa037401d8167021623a4429802d095e01ec9348121264501ee03a8061963e076c06e810b11e62204474882104e232ec5d4812904225e1c03086f280f30044006403b80ea00ec60940778ebe17d201dc03b0ce201da01dc03b181a01e40058c2d001a00ec0e18c1a80f3309c00680dd021623a44298271003600ec0408c2d1836300c4d58f9f0d5a0ba400883510242049403c8c2b05c61d7409b80db0b52308cbc6807d160a2bf48778219302101e6138818916d901de01d8c2700361054026801b01ba00fc12f810b11d2214c0dc803b8076006c06e810b11d2214c6018b6d18262bf40948377021623cc44088e9104209c4bc3821100c3018422a403b80ee308406e8c2d007600fca748453178500ee01d80dd18361a2406e83c7003625a4138877d002201f409284e718561c2c8c98c228077006c06e825f021623a403b8c0116ce00ec37940778b8e0032039c011183501c64e1800a80df04c47a0406b881a0132010d6f300d6103403780211aba1ef48314021ade601ac206806f07e2171c010406fade601ac6c3800d008a0d84416843d02b101ae1ca872d101a029c21d40618896270201bc635006d010e2e9902c804f601479886f72442009c021958f024a1c141e48c2b1812308c0b08afc8087563c90a86591e6248843b487c301fe01e4030811900e500ee60181311841009e013922105623cc2014d0eb0a320492013c02724420adc79840278ed214540138303079e2474014881700d6197c08a4029a4423cc415d9805079200a4ac781250e0a145401383cf123a27349eb90eb01f60a9474c8f250dee1da4a6d80d5017602f4035800b0f8619c4021840d0076111c11181e100ee2c7c0378071052101dea718a61047e0c5c73d8077066a046c42492532d823af4262819b0a95010e01383cf2489009e28a80430f3e18d4319830113aa4884798802707be1c2403f807b01e201e4348865927ad01fe80d865f00f101ee03d807f0cba52442bb869280ff034c4f69596804f1c0ca6084b112321c0c09294c11e6201ac3b490eb00f21b540ca86d10db6196478b815507ee009a03dc1873099010ec028515139a197432f8f3129b62474035876900361f0c5f680430d0e5aec24380f1092e02ac27685a10152044c910807b0792060203dc4ed269201ec5ad407183ca0882037c54b1fb20e3c0db8ad48087222c34a40299e624884a6d806b0ed21f0c04682b705620494021883f00e21094964865d0cfe318c490844713c201fc01491a100de12c203fc0430f86536c3b4883f00e24b2400d867f082a00a2038c043107e536c910808d024a1f0cb0885e7046203ec2c980790cfe01c4090804115fa302461580f3184501e61d0949080e31f0c02194db2442023400d96110bce20fc11880fb0b263cc415d812516f6318c4f086f700d6002c31d867f00822bf403c807100ed01e603c8c690db211940e988a317f901e65bc8b6f02c22dfa03bcbe3172e05845fb407182521192021c7c329b64884046801b2c223cc415d82a505620adc3b4806b00ee01e431a85510b3216443478fab0086197c79284970606105403882f880f718d438c871b04761d3452684b680e3006c02a807104d6000203cd4db2442023400d8f31057612c41d18ef302fe14fc48840778f862f9c49c8ec280e301a429f8a1b17cd00060008cd680db000428140618002108202ec0010a8d016e000847480a7000425f404d80025fea021c001257501060009386806f00048b440338002123a017c00122d500a600087a0804f00043a94011ab1e004200fc709258d004600880dd25fa009c0148b5f003e4f040058ceb17f636040b18d6e8053004406e8c2f000218dc25485d70b5247a40908145004e007c9e0800b00224bf48b580dd005e00a401b8033190a1d9c66a403797321d9c5f24033836e00cc6528caf191a18f410b80ac80671d9c59a8d06805f002c6388b8518a6310c61b8c6b01be106431e94808053000400f91e9024218dc254964106a645ac00880dd0bae16a40148c85231a33a434c82d9011100a69e0800b003e47a40a281210952004406e86370bae16a41a8837310a25a0435688f902e1009e01384a9278a1d340144027a3d218dc400804d0036047200fc01101ba4f0431b84a9004e175c3a88b5f003e47a459d8c2e80532ba4b758004804f006c0c287611b0e006c0c293c1002212a431b92fd004e17743a48751011e0f8480582352ed23d2a013c185278230bc1bc912d04ad009680b8fcd0c1a404a008c4a90c6e4bf4b20801104e2) (ReplayFast.packedGroup 6 0x319c64e87bd132a0b3417f8b3c802f00641668016803f1c240014019a9b6000a00bc01b046a1b240a68f4a802b002c73995810bb1002e001879700161e2c3a486372286005460d400b80061c240054013a59201cc96284668017002c00183df00060ecc3cb878f0e92004c2ea8b090c6e00ac3cf8ef3035e27541e240118e0a000a005c3b30016000c3cb80130e921e3c2db86330c6e00ac2ce8018801718cc31b85d117263bcc9718011005a1224005801f0566005a00fc00b0c6e3bcc5c985d100224b8c01684890c661e7c04380178b3a086a005c5d10022002a00ac0110026002e00185d50c6618dc01594db07be08d400a87090576002c4884015800618cc1ef83c90baa18dc01580150a26000ca6d823507560604488401580061e5c3c587470ed60054010851f301a02846a1401593aa0abc45c4013800600ac9e285d70bb65a2c3cb801b002a004c1ef8861002e00643c5876b00fe275445c401980061c2415d870509ce00a2009c00300361e5c3c791431d721dbc384801313aa0acc15c83ce802b000c3cb9421002a450c384859c802b000c00d879700560f7c4308017079e0ad415b8014802f000c15782b1002b1e2c3b5807e8027000ca6d802909ce13a40a7976e8023000c01580190b361e5c00891fb095a176c023801e8023000c2cd86330f2e005c0098015010a006401580230bb6011c00892eb09ce1c1401040238b3618cc00b8013002a02142ce80030b36015c02883cf00961e5c015802100460adc3c74023800600ac3b587872b9e086a010c0030f161dac041401180aa00362ce80288017000c31b8797096a3bcc0bf801b0ede00cc1cb878e800f003c00589032d1500160138003800600ac03a8011000a01e40068075000a000c008870b0df600ac31b887122090016002800300560162002c007004601d40028021007e018474f8523285e0262002c07500060084a318004800f001c0108003004600ac03383dd07c2077c0174007800601d4008802b000e0084018845f2d2e06b4152802f01620132018c007003601d400180110c6e00ac03c870b0df6104c02c800300ea004404d9104805f008c0454007804201d4031806b000618dc0089441081a0104015824701120de416d8007016a00bc566852f10160ccc2a6816b17460c12017c75112162d542024023800601d431b802f00c5003604d8058800701d40018021003610c40188063003a0124baf82fd08a200ea001c021003610c4018806300060164006803b04ce01ec83a88fa801b006c21880310006016403d80e68007000c47d80310042006c218800d2c9a01e434c80810091000e010805311d601dc0188063007600dc01e803f003610c4024966b10ae20940dd800300720904011808d00b5014e00d805300c600c40108431009215ec43d8091089e082c030859500d61a4c01d8095036e01ba048c049007a105c396803b009a0034030983c80fb024c00580910059003603e800c811708d4030902e80e7028c233405b8362011604c800a80570114015404fa9f6175a022c0450a5a0f7c02293a50f2e08bcac6870500b501163b68045009e536430880730f7a58442f34073a9b2013c00d876d008a4c9c0ea87972fed013e027807280b753dc9d4876d03e6011600d805b0f2e60fc022403380662182022c05b0c6e011202dd3a5012e4c9c1e494591d723ac40454045808a016a04bc04500c5024e04980970015028606780bf018a15e2015c02b00c5023e007808f0bb1027e2ba8466813b13dc092409b898e0492005c6290015026629a800a812f14ec00540958c9e002a049c5c1001502462e1800a811f18bc005408d8b76002a045c05503f9022635186a88087123402140858c6e07b2041c15b024902063b2890e80ff4b1c169407d8cc6002a001c00316bd01ee001891e80f3000c6c2407780062b4203ac0031a8d018e0018c2e80c3000c805405b8006307202cc0031add014e0018d168093000c5fd403f8006360201dc00319d500e600188df16bd00860018d86801f16d4005400daf7e002a001c00d0006331406e80030076099c6a1400d83b6000c06e803f0626042a001c00d001e00ec06e827100720124253807900060114092877d004235b4273870b2b0a360a024c03b001e03740858361000623cc440833100a60bc49e8804914a9014e01d800f01ba5bcc138810b11d2076c01c849d124a097c25784a7081a0c1c16b802d00a6103431b830705ae5bcc31f4053866200ec00780dd0216000c4798881021e5154a568049882e113468a40398c6e00ec007800301ba00e431b803b001e103406e96f30006076c08588e900a6097c37981211036154c405930b0b7202a402440538076003c20680dd2de60c2418080a905ae189cb454039881a00e4178951a80730c9c9b1855c801f000c67380dd021623a442981db24d2048400793b90019003e0ed80dd021623a442988e70016003c93180390d5a01da01cc0390006037401d80451ad900e606e810b11d2002c44c8079024a56640018d5c801f339c001c003007609b406e816700f20494138810b11d2076c12f8925093e1274379812110a6498c0078ccd14622432007c0dd04ce00ea001c0dd0076099c03a81db001a037401d804500f2042c474886510a609c43be816700c20f1c02c807b0006048409e8373069a))) (q (ReplayFast.packedGroup 5 0xec01c803518060edc63b40018076007c00280010036000c03480088003004401880670036000c0098005001e001c000810f259e42ec02a861f0051001e29f800c8003003c0018005006e004401880670002001c4998051009d001e025800b000e0104015800f0026000c0028037002200c40138015007200d403380290c3e02bc02e809f00320fbc010803f008a4052010c03700c600b461540198052187c04f804c8003002c0098003003623f400085b9008601942ad40018096002c00380410036004c001976f0022008c2cd8111000215a4010801900460044002802b0036004c001976f001e012c00580070082166c08880010bae15a401080370062009c00a8039006a019c019804f004a5aec022c037184601642078e790fd220f49ed901e8067001400180508043001c01087b104710086003804b11763c6c3da400f8036004c001976f11fa00440058023001e00cc2cd8001259e026403e4013800a00260158003004e005403380372692002c003804b00822bf2003c05300760124017803900de002c0138005008e012c015805b0012187c0a98013000d0026017806f0072012402d80670006002c01580570036011c01484af008600049678045008e00bc03780390092016c00d800300ce00ac02b8029095e04440008121000a00dc013804b00be004c06680610e1a0024028802080b7002c0138005008e012c015808f0bbe176400984af0e9a1d4406080cd0176033c30f862704ba01843988a9505b206ca024c02b004e011c025802f0006017c0338057000a006c024806d011e004c02d89108093002c0138005008e012c01585d70052003c1d5801280470124011406f854a008a02cd0a502ba42aa027c021207900fe01f8059009e20ba035c01d2b0d019e15d802280730ac40114035856e008a010ce8f013a40da00cc3ef00990026014801b1ef2008c01c97ab0056008c01d82b7000a008401c8ec920f644248548fc520aa43fc2b3803500320024589815f1689006601180391f8a062c01b903c802700640094003a9b2000a031c01904d1018600c89210005016e41f800280b300643eb40579966000a029d6110005014600c86c8809f0064476404da52a000a025c7bd000501263c38002808f1da4001403f8032341201ec01918a100ee7988002802f005c5ed403987be000a01bc019046900ce005800f009e023a018c00b0056573c249402fab1e000a016c0031966026c81b40178006006c0028027002e319c64e813329b22cf2013c9410005008e9108002802f005c0028d5680430f2400140178ce2006c6a5802100060f245c4801680430064001876d19fa) (q (ReplayFast.packedGroup 2 0x1bc01c800700123274096814d1ec63d5c73681f11eb10026003801f000a0d3c0358001002d001e000801f004e000c0028b3d16260d3c00e86fd15d50016003800518e1001e000803b00062c3c0088027005e00f410c800702d231d46338c410d321d9400e835710c621b44c88c5b036231a42d68070800f) (ReplayFast.packedGroup 0 0x6c01d8001004e000c0028067006a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39640 : (runProg 6 (evenMask 217) (s39640,get4 s39640 0) p39640).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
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
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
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
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h50 h54 h64 h78 h84 h108 h114 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u63 := (R u127 Z3211 127)
  have u53 := (R u62 (R u54 (R u50 Z2777 50) 54) 62)
  have u56 := (R u62 (R u54 (R u50 Z2783 50) 54) 62)
  have u38 := (R u62 (R u54 (R u50 Z2789 50) 54) 62)
  have u22 := (R u62 (R u54 (R u50 Z2790 50) 54) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s39640 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3422,Z7367,(R u1 Z3 1)⟩,⟨(R u71 Z746 71),Z4343,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1496 u125 125),(R Z5198 u22 22),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2238 u108 108),Z6374,(R Z2238 u108 108),(R Z2238 u108 108)⟩⟩,⟨⟨(R u84 Z184 84),Z3619,Z7636,(R u84 Z184 84)⟩,⟨(R Z942 u20 20),(R Z4546 u38 38),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u1 Z1666 1),(R Z5427 u53 53),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2488,Z6767,Z2488,Z2488⟩⟩,⟨⟨Z387,(R Z3907 u22 22),Z7825,Z387⟩,⟨(R Z1124 u118 118),Z4785,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1837,Z5617,Z1837,Z1837⟩,⟨(R (R Z2691 u20 20) u56 56),Z6943,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨Z544,(R (R (R Z4110 u56 56) u78 78) u120 120),Z544,Z544⟩,⟨Z1336,(R (R Z4948 u53 53) u78 78),Z1336,Z1336⟩,⟨(R u71 Z2022 71),(R (R Z5850 u56 56) u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7176,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3452,(R (R Z7440 u44 44) u108 108),(R u65 Z28 65)⟩,⟨Z783,Z4391,Z783,Z783⟩,⟨Z1574,(R (R (R Z5274 u22 22) u56 56) u120 120),Z1574,Z1574⟩,⟨Z2336,Z6506,Z2336,Z2336⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3716,(R (R Z7708 u44 44) u108 108),(R (R Z270 u22 22) u38 38)⟩,⟨(R u84 Z1003 84),Z4623,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R Z1734 u38 38),Z5476,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u121 Z2548 121),(R (R Z6835 u44 44) u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z440,Z3994,Z440,Z440⟩,⟨(R u71 Z1165 71),Z4824,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z1870 u108 108),Z5670,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R Z2850 u56 56) u63 63),Z7002,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨Z584,(R Z4223 u22 22),Z584,Z584⟩,⟨Z1377,(R Z4971 u78 78),Z1377,Z1377⟩,⟨(R Z2079 u120 120),Z6006,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z7225,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3521,(R (R Z7484 u44 44) u108 108),(R u1 Z44 1)⟩,⟨(R u1 Z817 1),Z4431,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u127 Z1595 127),(R (R Z5337 u56 56) u120 120),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2405,Z6610,Z2405,Z2405⟩⟩,⟨⟨(R u71 Z324 71),Z3762,(R Z7746 u28 28),(R u71 Z324 71)⟩,⟨(R u84 Z1019 84),Z4704,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1768,Z5530,Z1768,Z1768⟩,⟨Z2623,(R (R Z6865 u44 44) u108 108),Z2623,Z2623⟩⟩,⟨⟨Z480,Z4042,Z480,Z480⟩,⟨(R u84 Z1213 84),Z4869,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1921,(R (R (R Z5744 u38 38) u56 56) u120 120),Z1921,Z1921⟩,⟨(R u121 Z2951 121),Z7059,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z641,Z4264,Z641,Z641⟩,⟨(R u84 Z1425 84),(R Z4995 u78 78),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u121 Z2126 121),(R Z6130 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7276,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3579,(R Z7590 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u50 Z873 50),Z4482,(R u50 Z873 50),(R u50 Z873 50)⟩,⟨Z1640,Z5375,Z1640,Z1640⟩,⟨Z2438,Z6714,Z2438,Z2438⟩⟩,⟨⟨(R u7 Z340 7),Z3840,(R (R Z7778 u44 44) u108 108),(R u7 Z340 7)⟩,⟨Z1067,(R Z4742 u78 78),Z1067,Z1067⟩,⟨Z1808,(R (R Z5569 u56 56) u120 120),Z1808,Z1808⟩,⟨Z2655,Z6910,Z2655,Z2655⟩⟩,⟨⟨Z514,(R Z4076 u78 78),Z514,Z514⟩,⟨(R u121 Z1274 121),(R (R Z4921 u22 22) u78 78),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u7 Z1984 7),(R (R Z5793 u56 56) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3022 57),(R Z7118 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z707 7),Z4306,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1443,(R (R Z5025 u53 53) u78 78),Z1443,Z1443⟩,⟨Z2189,(R (R Z6218 u44 44) u108 108),Z2189,Z2189⟩,⟨Z3353,(R Z7322 u28 28),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3428,Z7378,(R u1 Z12 1)⟩,⟨Z754,(R (R Z4360 u56 56) u120 120),Z754,Z754⟩,⟨(R u126 Z1530 126),(R (R (R Z5219 u22 22) u56 56) u120 120),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2295,Z6394,Z2295,Z2295⟩⟩,⟨⟨Z194,Z3645,(R Z7650 u28 28),Z194⟩,⟨(R u84 Z948 84),Z4562,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u65 Z1689 65),(R Z5439 u53 53),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2500,(R (R Z6775 u44 44) u108 108),Z2500,Z2500⟩⟩,⟨⟨(R u1 Z401 1),Z3935,(R (R Z7833 u44 44) u108 108),(R u1 Z401 1)⟩,⟨(R Z1128 u118 118),Z4792,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1848,(R (R Z5629 u56 56) u120 120),Z1848,Z1848⟩,⟨(R u84 Z2712 84),Z6964,(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨Z548,(R Z4190 u22 22),Z548,Z548⟩,⟨Z1340,(R Z4953 u78 78),Z1340,Z1340⟩,⟨Z2048,Z5954,Z2048,Z2048⟩,⟨Z3115,Z7182,Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3471,(R Z7446 u28 28),(R u65 Z32 65)⟩,⟨Z801,(R Z4408 u53 53),Z801,Z801⟩,⟨Z1581,(R Z5296 u22 22),Z1581,Z1581⟩,⟨(R Z2346 u125 125),(R Z6534 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨Z292,Z3735,(R (R Z7723 u44 44) u108 108),Z292⟩,⟨(R u84 Z1007 84),Z4642,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1749,Z5486,Z1749,Z1749⟩,⟨(R u54 (R u50 Z2561 50) 54),(R Z6843 u28 28),(R u54 (R u50 Z2561 50) 54),(R u54 (R u50 Z2561 50) 54)⟩⟩,⟨⟨Z452,Z3999,Z452,Z452⟩,⟨(R u71 Z1172 71),(R (R Z4835 u56 56) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z1894 u38 38) u53 53),(R (R Z5684 u56 56) u120 120),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u127 Z2865 127),(R (R Z7018 u44 44) u108 108),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R Z595 u108 108),(R (R (R Z4243 u22 22) u56 56) u120 120),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1385,(R (R (R Z4976 u56 56) u78 78) u120 120),Z1385,Z1385⟩,⟨Z2083,Z6050,Z2083,Z2083⟩,⟨(R u127 Z3247 127),(R Z7250 u28 28),(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3547,(R (R Z7518 u44 44) u108 108),(R u65 Z64 65)⟩,⟨(R u1 Z827 1),Z4439,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1606,Z5342,Z1606,Z1606⟩,⟨Z2423,(R (R Z6638 u44 44) u108 108),Z2423,Z2423⟩⟩,⟨⟨(R u71 Z328 71),Z3784,(R Z7753 u28 28),(R u71 Z328 71)⟩,⟨Z1023,(R Z4716 u53 53),Z1023,Z1023⟩,⟨Z1787,Z5543,Z1787,Z1787⟩,⟨Z2634,(R (R Z6874 u44 44) u108 108),Z2634,Z2634⟩⟩,⟨⟨(R Z487 u78 78),(R Z4058 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u84 Z1225 84),(R Z4879 u53 53),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z1954,(R Z5757 u53 53),Z1954,Z1954⟩,⟨(R u121 Z2956 121),Z7070,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z649 u78 78),Z4274,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u84 Z1429 84),(R Z5000 u78 78),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6150,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3317,(R (R Z7287 u44 44) u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3595,(R Z7596 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z892 84),(R (R Z4502 u56 56) u120 120),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1646,(R (R Z5387 u56 56) u120 120),Z1646,Z1646⟩,⟨(R u127 Z2443 127),(R (R Z6727 u44 44) u108 108),(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨(R u7 Z344 7),Z3859,Z7798,(R u7 Z344 7)⟩,⟨Z1074,(R (R Z4747 u53 53) u78 78),Z1074,Z1074⟩,⟨Z1816,(R Z5582 u53 53),Z1816,Z1816⟩,⟨Z2659,Z6920,Z2659,Z2659⟩⟩,⟨⟨Z519,(R Z4082 u78 78),Z519,Z519⟩,⟨(R u121 Z1280 121),(R (R Z4930 u22 22) u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u7 Z1992 7),Z5800,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7132 u28 28),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u7 Z716 7),Z4318,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R (R Z5033 u56 56) u78 78) u120 120),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2207,(R (R Z6278 u44 44) u108 108),Z2207,Z2207⟩,⟨Z3372,Z7332,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3437,(R Z7401 u28 28),(R u65 Z19 65)⟩,⟨Z770,Z4371,Z770,Z770⟩,⟨(R u126 Z1541 126),(R Z5240 u22 22),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z6434 u44 44) u108 108),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3663,(R (R Z7669 u44 44) u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨Z958,Z4582,Z958,Z958⟩,⟨(R u65 Z1698 65),(R (R Z5451 u56 56) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2504,Z6791,Z2504,Z2504⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z3963 u56 56) u120 120),(R (R Z7844 u44 44) u108 108),(R u65 Z421 65)⟩,⟨(R u7 Z1139 7),(R Z4809 u53 53),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1856,Z5636,Z1856,Z1856⟩,⟨Z2761,(R (R Z6978 u44 44) u108 108),Z2761,Z2761⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4196 u22 22),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R Z1363 u28 28),(R Z4958 u78 78),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2058,Z5970,Z2058,Z2058⟩,⟨(R Z3121 u108 108),Z7193,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3495,(R Z7451 u28 28),(R u1 Z36 1)⟩,⟨(R Z805 u78 78),(R (R Z4412 u56 56) u120 120),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1585,Z5313,Z1585,Z1585⟩,⟨(R u126 Z2382 126),(R Z6550 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨(R u7 Z308 7),Z3750,(R Z7734 u28 28),(R u7 Z308 7)⟩,⟨(R u84 Z1011 84),(R (R Z4662 u56 56) u120 120),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R Z1759 u114 114),(R (R Z5500 u56 56) u120 120),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u54 (R u50 Z2572 50) 54),Z6849,(R u54 (R u50 Z2572 50) 54),(R u54 (R u50 Z2572 50) 54)⟩⟩,⟨⟨Z459,Z4011,Z459,Z459⟩,⟨Z1182,(R (R (R Z4856 u38 38) u56 56) u120 120),Z1182,Z1182⟩,⟨Z1902,(R (R Z5705 u56 56) u120 120),Z1902,Z1902⟩,⟨(R Z2874 u120 120),(R (R Z7031 u44 44) u108 108),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z599,Z4254,Z599,Z599⟩,⟨Z1389,(R Z4982 u78 78),Z1389,Z1389⟩,⟨(R u57 Z2095 57),(R (R Z6086 u44 44) u108 108),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u127 Z3257 127),(R (R Z7261 u44 44) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3563,(R (R Z7548 u44 44) u108 108),(R u65 Z68 65)⟩,⟨(R u65 Z847 65),(R (R Z4458 u56 56) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5349 u56 56) u120 120),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2429,(R (R Z6674 u44 44) u108 108),Z2429,Z2429⟩⟩,⟨⟨(R u71 Z332 71),Z3799,(R Z7761 u28 28),(R u71 Z332 71)⟩,⟨(R Z1049 u53 53),(R (R Z4724 u56 56) u120 120),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1793,(R Z5555 u53 53),Z1793,Z1793⟩,⟨Z2642,(R (R Z6880 u44 44) u108 108),Z2642,Z2642⟩⟩,⟨⟨(R Z491 u78 78),(R Z4063 u78 78),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u57 Z1242 57),(R Z4885 u53 53),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1963,(R (R Z5765 u56 56) u120 120),Z1963,Z1963⟩,⟨(R u121 Z2963 121),(R (R Z7078 u44 44) u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z654,Z4282,Z654,Z654⟩,⟨Z1433,(R (R (R (R Z5009 u38 38) u56 56) u78 78) u120 120),Z1433,Z1433⟩,⟨Z2167,Z6166,Z2167,Z2167⟩,⟨Z3322,(R Z7297 u28 28),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z159,Z3609,(R (R Z7608 u44 44) u108 108),Z159⟩,⟨Z907,(R Z4514 u38 38),Z907,Z907⟩,⟨Z1653,(R (R Z5400 u56 56) u120 120),Z1653,Z1653⟩,⟨Z2454,Z6749,Z2454,Z2454⟩⟩,⟨⟨(R u71 Z364 71),Z3863,(R (R Z7808 u44 44) u108 108),(R u71 Z364 71)⟩,⟨Z1105,(R Z4771 u22 22),Z1105,Z1105⟩,⟨Z1821,(R Z5603 u38 38),Z1821,Z1821⟩,⟨Z2663,Z6926,Z2663,Z2663⟩⟩,⟨⟨Z525,(R Z4090 u78 78),Z525,Z525⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z4938 u78 78),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u71 Z2007 71),(R (R Z5820 u56 56) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R (R Z7141 u44 44) u108 108),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4327 u38 38),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1476,(R (R (R Z5039 u56 56) u78 78) u120 120),Z1476,Z1476⟩,⟨(R Z2214 u44 44),Z6318,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3378,Z7347,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3445,(R Z7413 u28 28),(R u65 Z23 65)⟩,⟨Z777,Z4383,Z777,Z777⟩,⟨Z1554,(R (R (R Z5264 u22 22) u38 38) u53 53),Z1554,Z1554⟩,⟨Z2325,Z6462,Z2325,Z2325⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3708,(R Z7691 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z999 84),Z4602,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u65 Z1704 65),Z5466,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 (R u50 Z2509 50) 57),(R (R Z6814 u44 44) u108 108),(R u57 (R u50 Z2509 50) 57),(R u57 (R u50 Z2509 50) 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z3982 u22 22),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1148 7),Z4816,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z1866 u108 108),(R (R (R Z5660 u38 38) u56 56) u120 120),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z6992 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z575,(R (R Z4212 u22 22) u38 38),Z575,Z575⟩,⟨Z1372,(R Z4964 u78 78),Z1372,Z1372⟩,⟨Z2071,(R Z5990 u28 28),Z2071,Z2071⟩,⟨(R u126 Z3203 126),Z7200,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3503,Z7472,(R u1 Z40 1)⟩,⟨Z809,Z4416,Z809,Z809⟩,⟨Z1590,Z5327,Z1590,Z1590⟩,⟨(R Z2396 u78 78),(R Z6566 u28 28),(R Z2396 u78 78),(R Z2396 u78 78)⟩⟩,⟨⟨(R u71 Z319 71),Z3757,(R Z7739 u28 28),(R u71 Z319 71)⟩,⟨(R u84 Z1015 84),(R (R Z4698 u56 56) u120 120),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R Z1763 u114 114),Z5513,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R (R u50 Z2584 50) u58 58),Z6858,(R (R u50 Z2584 50) u58 58),(R (R u50 Z2584 50) u58 58)⟩⟩,⟨⟨Z464,Z4022,Z464,Z464⟩,⟨(R (R Z1207 u20 20) u56 56),Z4863,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z1909,(R (R (R Z5722 u38 38) u56 56) u120 120),Z1909,Z1909⟩,⟨(R u57 Z2946 57),Z7051,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z620,Z4259,Z620,Z620⟩,⟨Z1393,(R (R (R Z4988 u56 56) u78 78) u120 120),Z1393,Z1393⟩,⟨(R u121 Z2119 121),Z6114,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u127 (R Z3261 u125 125) 127),Z7272,(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩⟩,⟨⟨⟨Z87,Z3570,(R (R Z7562 u44 44) u108 108),Z87⟩,⟨(R u65 Z854 65),Z4464,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1635,(R Z5365 u38 38),Z1635,Z1635⟩,⟨(R u127 Z2433 127),(R (R Z6694 u44 44) u108 108),(R u127 Z2433 127),(R u127 Z2433 127)⟩⟩,⟨⟨(R u7 Z336 7),Z3830,(R Z7768 u28 28),(R u7 Z336 7)⟩,⟨Z1056,(R Z4738 u78 78),Z1056,Z1056⟩,⟨Z1799,(R Z5562 u53 53),Z1799,Z1799⟩,⟨Z2647,Z6892,Z2647,Z2647⟩⟩,⟨⟨Z499,(R Z4068 u78 78),Z499,Z499⟩,⟨(R u121 Z1265 121),(R (R Z4895 u56 56) u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z1974 u118 118),Z5772,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7103 u44 44) u108 108),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4301 u56 56) u120 120),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u84 Z1437 84),(R (R Z5017 u53 53) u78 78),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R Z2185 u108 108),Z6190,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3339,(R (R Z7303 u44 44) u108 108),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3614,Z7616,(R Z165 u20 20)⟩,⟨Z932,(R (R (R Z4541 u38 38) u56 56) u120 120),Z932,Z932⟩,⟨Z1657,(R (R Z5415 u56 56) u120 120),Z1657,Z1657⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6754 u28 28),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),Z3875,(R (R Z7814 u44 44) u108 108),(R u71 Z368 71)⟩,⟨Z1113,(R Z4777 u22 22),Z1113,Z1113⟩,⟨Z1828,Z5609,Z1828,Z1828⟩,⟨(R u50 Z2668 50),(R Z6936 u28 28),(R u50 Z2668 50),(R u50 Z2668 50)⟩⟩,⟨⟨Z538,(R Z4095 u78 78),Z538,Z538⟩,⟨Z1317,(R Z4943 u78 78),Z1317,Z1317⟩,⟨(R u71 Z2016 71),(R Z5833 u53 53),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3059 121),(R (R Z7163 u44 44) u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z739 71),Z4338,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1485,(R (R (R (R Z5051 u53 53) u56 56) u78 78) u120 120),Z1485,Z1485⟩,⟨Z2233,Z6358,Z2233,Z2233⟩,⟨Z3386,(R Z7356 u28 28),Z3386,Z3386⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3424,Z7370,(R u1 Z5 1)⟩,⟨(R u71 Z748 71),Z4350,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1497 u125 125),(R (R (R Z5205 u22 22) u56 56) u120 120),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2239 u108 108),Z6382,(R Z2239 u108 108),(R Z2239 u108 108)⟩⟩,⟨⟨(R u84 Z186 84),Z3620,(R (R Z7639 u44 44) u108 108),(R u84 Z186 84)⟩,⟨(R u84 Z944 84),Z4554,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u1 Z1672 1),(R (R Z5428 u56 56) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2489,(R Z6769 u28 28),Z2489,Z2489⟩⟩,⟨⟨(R u1 Z389 1),Z3911,(R (R Z7827 u44 44) u108 108),(R u1 Z389 1)⟩,⟨(R Z1125 u118 118),Z4786,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z1839 u44 44),(R Z5621 u53 53),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2700,Z6947,Z2700,Z2700⟩⟩,⟨⟨Z545,(R (R (R Z4112 u56 56) u78 78) u120 120),Z545,Z545⟩,⟨Z1337,(R (R (R Z4949 u56 56) u78 78) u120 120),Z1337,Z1337⟩,⟨(R u71 Z2023 71),(R (R (R Z5863 u53 53) u56 56) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7178 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3454,Z7442,(R u65 Z29 65)⟩,⟨Z790,Z4394,Z790,Z790⟩,⟨(R Z1577 u63 63),(R (R (R Z5282 u22 22) u56 56) u120 120),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R Z2342 u125 125),Z6514,(R Z2342 u125 125),(R Z2342 u125 125)⟩⟩,⟨⟨Z285,Z3719,Z7713,Z285⟩,⟨(R u84 Z1004 84),Z4630,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1739,(R (R Z5478 u56 56) u120 120),Z1739,Z1739⟩,⟨(R u121 Z2550 121),(R Z6839 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z446,Z3995,Z446,Z446⟩,⟨(R u71 Z1167 71),Z4828,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1871,(R Z5676 u53 53),Z1871,Z1871⟩,⟨(R u127 Z2862 127),(R (R Z7005 u44 44) u108 108),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z589,(R Z4224 u22 22),Z589,Z589⟩,⟨Z1379,(R Z4972 u78 78),Z1379,Z1379⟩,⟨(R Z2080 u120 120),Z6010,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u127 Z3242 127),Z7241,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3524,Z7494,(R u1 Z45 1)⟩,⟨(R u1 Z821 1),Z4434,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u127 Z1597 127),Z5338,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2406,(R (R Z6614 u44 44) u108 108),Z2406,Z2406⟩⟩,⟨⟨(R u71 Z325 71),Z3763,(R Z7749 u28 28),(R u71 Z325 71)⟩,⟨(R u84 Z1020 84),(R (R (R Z4710 u53 53) u56 56) u120 120),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1770,(R Z5532 u38 38),Z1770,Z1770⟩,⟨Z2629,Z6866,Z2629,Z2629⟩⟩,⟨⟨Z481,Z4044,Z481,Z481⟩,⟨(R u84 Z1219 84),(R Z4872 u53 53),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1923,(R (R (R (R Z5747 u38 38) u53 53) u56 56) u120 120),Z1923,Z1923⟩,⟨(R u121 Z2952 121),Z7062,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z644,Z4266,Z644,Z644⟩,⟨Z1426,(R Z4997 u78 78),Z1426,Z1426⟩,⟨(R u121 Z2128 121),Z6134,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3302 126),(R (R Z7279 u44 44) u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3589,(R Z7592 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u50 Z884 50),Z4486,(R u50 Z884 50),(R u50 Z884 50)⟩,⟨Z1642,Z5377,Z1642,Z1642⟩,⟨(R u127 Z2439 127),Z6716,(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨(R u7 Z341 7),Z3841,Z7785,(R u7 Z341 7)⟩,⟨Z1070,(R Z4743 u78 78),Z1070,Z1070⟩,⟨Z1813,Z5570,Z1813,Z1813⟩,⟨Z2656,(R (R Z6913 u44 44) u108 108),Z2656,Z2656⟩⟩,⟨⟨Z515,(R (R Z4078 u38 38) u78 78),Z515,Z515⟩,⟨(R u121 Z1276 121),(R (R Z4924 u22 22) u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u7 Z1986 7),Z5794,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3032 57),(R (R Z7124 u44 44) u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z710 7),Z4314,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1447,(R (R (R Z5026 u56 56) u78 78) u120 120),Z1447,Z1447⟩,⟨Z2200,Z6226,Z2200,Z2200⟩,⟨Z3355,Z7325,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3430,(R (R Z7379 u44 44) u108 108),(R u1 Z15 1)⟩,⟨Z758,Z4362,Z758,Z758⟩,⟨(R u126 Z1533 126),(R (R Z5224 u22 22) u38 38),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2308,Z6398,Z2308,Z2308⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3649,(R (R Z7663 u44 44) u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z950 84),Z4570,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u65 Z1692 65),(R (R Z5440 u56 56) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2501 u108 108),(R Z6783 u28 28),(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨(R u1 Z402 1),Z3939,(R (R Z7837 u44 44) u108 108),(R u1 Z402 1)⟩,⟨(R u7 Z1132 7),Z4794,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1850,Z5630,Z1850,Z1850⟩,⟨(R (R Z2713 u114 114) u120 120),(R (R Z6967 u44 44) u108 108),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨Z551,(R Z4191 u22 22),Z551,Z551⟩,⟨Z1341,(R Z4954 u78 78),Z1341,Z1341⟩,⟨(R (R Z2053 u38 38) u56 56),Z5958,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R Z3118 u108 108),(R (R Z7184 u44 44) u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3472,(R Z7447 u28 28),(R u65 Z33 65)⟩,⟨Z802,(R (R Z4409 u56 56) u120 120),Z802,Z802⟩,⟨Z1582,(R (R (R Z5304 u22 22) u56 56) u120 120),Z1582,Z1582⟩,⟨(R Z2347 u125 125),(R Z6538 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R Z294 u78 78),Z3737,(R (R Z7727 u44 44) u108 108),(R Z294 u78 78)⟩,⟨(R u84 Z1008 84),Z4644,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1751,(R Z5490 u53 53),Z1751,Z1751⟩,⟨(R u54 (R u50 Z2566 50) 54),(R (R (R Z6844 u28 28) u44 44) u108 108),(R u54 (R u50 Z2566 50) 54),(R u54 (R u50 Z2566 50) 54)⟩⟩,⟨⟨Z453,Z4002,Z453,Z453⟩,⟨(R u71 Z1174 71),Z4836,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1898,(R (R Z5690 u56 56) u120 120),Z1898,Z1898⟩,⟨(R u127 Z2866 127),Z7020,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R Z596 u108 108),(R (R (R Z4244 u22 22) u56 56) u120 120),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1386,(R Z4977 u78 78),Z1386,Z1386⟩,⟨(R u57 Z2086 57),(R Z6062 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u127 Z3254 127),(R Z7252 u28 28),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3548,(R Z7524 u28 28),(R u65 Z65 65)⟩,⟨(R u65 Z840 65),Z4440,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1614,Z5344,Z1614,Z1614⟩,⟨(R Z2426 u63 63),Z6646,(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨(R u71 Z329 71),Z3789,(R (R (R Z7755 u28 28) u44 44) u108 108),(R u71 Z329 71)⟩,⟨(R Z1044 u22 22),(R (R Z4721 u56 56) u120 120),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1788,Z5544,Z1788,Z1788⟩,⟨Z2635,Z6876,Z2635,Z2635⟩⟩,⟨⟨(R Z488 u78 78),(R Z4059 u78 78),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R Z1232 u120 120),(R (R Z4880 u56 56) u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z1955,(R (R Z5758 u56 56) u120 120),Z1955,Z1955⟩,⟨(R u121 Z2957 121),(R Z7072 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z650 u78 78),Z4275,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1430,(R (R Z5002 u38 38) u78 78),Z1430,Z1430⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R Z6154 u44 44) u108 108),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3318,(R (R Z7288 u44 44) u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3596,Z7598,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z901 84),(R (R Z4503 u56 56) u120 120),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1649,Z5388,Z1649,Z1649⟩,⟨(R u127 Z2444 127),(R Z6738 u28 28),(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨(R u71 Z361 71),Z3860,(R (R Z7799 u44 44) u108 108),(R u71 Z361 71)⟩,⟨Z1075,(R (R (R Z4748 u56 56) u78 78) u120 120),Z1075,Z1075⟩,⟨Z1817,(R (R Z5584 u56 56) u120 120),Z1817,Z1817⟩,⟨Z2660,(R Z6922 u28 28),Z2660,Z2660⟩⟩,⟨⟨Z520,(R Z4083 u78 78),Z520,Z520⟩,⟨Z1282,(R (R (R Z4933 u22 22) u53 53) u78 78),Z1282,Z1282⟩,⟨(R u7 Z1993 7),(R (R Z5808 u56 56) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3046 121),(R (R (R Z7133 u28 28) u44 44) u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z719 7),Z4320,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5034 u78 78),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2210 u44 44),Z6286,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3373,(R Z7333 u28 28),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3439,Z7405,(R u65 Z20 65)⟩,⟨Z771,Z4372,Z771,Z771⟩,⟨(R u126 Z1544 126),(R (R (R Z5244 u22 22) u56 56) u120 120),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6442,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3689,Z7671,(R u71 (R u65 Z221 65) 71)⟩,⟨Z969,Z4590,Z969,Z969⟩,⟨(R u65 Z1700 65),(R (R (R Z5461 u38 38) u56 56) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2505 u108 108),(R (R Z6802 u44 44) u108 108),(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨(R u65 Z422 65),Z3967,(R (R Z7845 u44 44) u108 108),(R u65 Z422 65)⟩,⟨(R u7 Z1141 7),(R (R Z4810 u56 56) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1857,(R (R Z5644 u56 56) u120 120),Z1857,Z1857⟩,⟨Z2764,Z6980,Z2764,Z2764⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4200 u22 22),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R Z1364 u28 28),(R Z4959 u78 78),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2061,Z5974,Z2061,Z2061⟩,⟨(R Z3123 u108 108),Z7194,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3498,(R (R Z7464 u44 44) u108 108),(R u1 Z37 1)⟩,⟨(R Z806 u78 78),Z4413,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u127 Z1586 127),Z5314,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u126 Z2386 126),(R (R (R Z6554 u28 28) u44 44) u108 108),(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨(R u7 Z316 7),Z3752,(R Z7735 u28 28),(R u7 Z316 7)⟩,⟨(R u84 Z1012 84),Z4666,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1760,(R (R (R Z5503 u53 53) u56 56) u120 120),Z1760,Z1760⟩,⟨(R u54 (R u50 Z2573 50) 54),(R (R Z6852 u44 44) u108 108),(R u54 (R u50 Z2573 50) 54),(R u54 (R u50 Z2573 50) 54)⟩⟩,⟨⟨Z460,Z4014,Z460,Z460⟩,⟨(R (R Z1203 u20 20) u22 22),(R Z4857 u38 38),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨Z1903,(R (R Z5713 u38 38) u53 53),Z1903,Z1903⟩,⟨(R u57 Z2940 57),(R (R Z7032 u44 44) u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z603,Z4255,Z603,Z603⟩,⟨Z1390,(R Z4983 u78 78),Z1390,Z1390⟩,⟨(R u121 Z2112 121),Z6094,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u127 (R Z3258 u125 125) 127),Z7265,(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3564,Z7550,(R u65 Z69 65)⟩,⟨(R u65 Z849 65),(R (R Z4459 u56 56) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5350,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u127 Z2430 127),Z6682,(R u127 Z2430 127),(R u127 Z2430 127)⟩⟩,⟨⟨(R u71 Z333 71),Z3800,(R (R (R Z7763 u28 28) u44 44) u108 108),(R u71 Z333 71)⟩,⟨Z1051,(R (R Z4734 u22 22) u78 78),Z1051,Z1051⟩,⟨Z1794,(R (R Z5556 u56 56) u120 120),Z1794,Z1794⟩,⟨Z2644,Z6882,Z2644,Z2644⟩⟩,⟨⟨(R Z492 u78 78),(R Z4064 u78 78),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u57 Z1244 57),(R (R Z4886 u56 56) u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z1965,Z5766,Z1965,Z1965⟩,⟨(R (R u121 Z2964 121) u125 125),Z7080,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z657,Z4283,Z657,Z657⟩,⟨(R u84 Z1434 84),(R Z5013 u78 78),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2171,Z6174,Z2171,Z2171⟩,⟨Z3326,Z7298,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3610,Z7612,(R Z162 u20 20)⟩,⟨(R Z915 u114 114),(R Z4515 u38 38),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1654,Z5401,Z1654,Z1654⟩,⟨Z2463,Z6750,Z2463,Z2463⟩⟩,⟨⟨(R u71 Z365 71),Z3864,Z7810,(R u71 Z365 71)⟩,⟨Z1107,(R (R Z4773 u22 22) u38 38),Z1107,Z1107⟩,⟨Z1822,(R (R Z5604 u38 38) u53 53),Z1822,Z1822⟩,⟨Z2664,(R (R Z6928 u44 44) u108 108),Z2664,Z2664⟩⟩,⟨⟨Z526,(R Z4091 u78 78),Z526,Z526⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z4939 u78 78),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u71 Z2010 71),Z5821,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u127 (R u121 Z3056 121) 127),(R (R Z7148 u44 44) u108 108),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u7 Z725 7),Z4330,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1479,(R Z5040 u78 78),Z1479,Z1479⟩,⟨Z2226,(R (R Z6334 u44 44) u108 108),Z2226,Z2226⟩,⟨Z3382,(R (R Z7349 u44 44) u108 108),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3446,(R (R Z7419 u44 44) u108 108),(R u65 Z25 65)⟩,⟨Z778,Z4386,Z778,Z778⟩,⟨Z1555,(R (R (R (R Z5265 u22 22) u38 38) u56 56) u120 120),Z1555,Z1555⟩,⟨Z2330,(R (R Z6478 u44 44) u108 108),Z2330,Z2330⟩⟩,⟨⟨Z247,Z3710,(R (R (R Z7693 u28 28) u44 44) u108 108),Z247⟩,⟨(R u84 Z1000 84),(R Z4608 u53 53),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1706,(R Z5469 u53 53),Z1706,Z1706⟩,⟨(R u57 Z2521 57),Z6815,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z3984 u22 22),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1158 71),Z4819,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1867,(R Z5661 u38 38),Z1867,Z1867⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z6994 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z577,(R Z4214 u22 22),Z577,Z577⟩,⟨Z1373,(R Z4966 u78 78),Z1373,Z1373⟩,⟨Z2074,Z5994,Z2074,Z2074⟩,⟨(R u126 Z3205 126),(R (R Z7211 u44 44) u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3505,Z7477,(R u1 Z41 1)⟩,⟨(R Z810 u78 78),Z4422,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1591,Z5330,Z1591,Z1591⟩,⟨Z2401,(R (R Z6586 u44 44) u108 108),Z2401,Z2401⟩⟩,⟨⟨(R u71 Z320 71),Z3758,(R Z7741 u28 28),(R u71 Z320 71)⟩,⟨(R u84 Z1016 84),(R (R Z4699 u56 56) u120 120),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1764 u114 114),(R (R Z5518 u56 56) u120 120),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2613,(R (R Z6859 u44 44) u108 108),Z2613,Z2613⟩⟩,⟨⟨Z469,Z4023,Z469,Z469⟩,⟨(R (R (R Z1208 u20 20) u22 22) u56 56),(R Z4864 u53 53),(R (R (R Z1208 u20 20) u22 22) u56 56),(R (R (R Z1208 u20 20) u22 22) u56 56)⟩,⟨Z1914,(R (R (R Z5729 u38 38) u56 56) u120 120),Z1914,Z1914⟩,⟨(R u57 Z2947 57),Z7053,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z621,Z4260,Z621,Z621⟩,⟨Z1421,(R Z4989 u78 78),Z1421,Z1421⟩,⟨(R u121 Z2121 121),Z6118,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7273,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨Z88,Z3572,Z7581,Z88⟩,⟨(R u65 Z856 65),(R Z4470 u38 38),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1637,(R (R (R Z5370 u38 38) u56 56) u120 120),Z1637,Z1637⟩,⟨Z2434,(R (R Z6698 u44 44) u108 108),Z2434,Z2434⟩⟩,⟨⟨(R u7 Z337 7),Z3833,(R (R Z7772 u44 44) u108 108),(R u7 Z337 7)⟩,⟨Z1058,(R Z4739 u78 78),Z1058,Z1058⟩,⟨Z1802,(R (R Z5563 u56 56) u120 120),Z1802,Z1802⟩,⟨Z2649,(R (R Z6897 u44 44) u108 108),Z2649,Z2649⟩⟩,⟨⟨Z503,(R Z4071 u78 78),Z503,Z503⟩,⟨(R u121 Z1268 121),(R (R (R Z4898 u53 53) u56 56) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z1975 u118 118),(R (R Z5780 u56 56) u120 120),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3018,(R Z7108 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4302 u56 56) u120 120),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u84 Z1438 84),(R (R (R Z5018 u56 56) u78 78) u120 120),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2186 u108 108),(R Z6194 u28 28),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3341,(R Z7310 u28 28),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3615,(R (R Z7623 u44 44) u108 108),(R Z166 u20 20)⟩,⟨Z935,(R (R (R Z4542 u38 38) u56 56) u120 120),Z935,Z935⟩,⟨Z1658,Z5418,Z1658,Z1658⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6757,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z369 71),Z3881,(R (R Z7819 u44 44) u108 108),(R u71 Z369 71)⟩,⟨Z1114,(R (R Z4780 u22 22) u53 53),Z1114,Z1114⟩,⟨Z1830,(R Z5613 u53 53),Z1830,Z1830⟩,⟨(R u50 Z2669 50),Z6937,(R u50 Z2669 50),(R u50 Z2669 50)⟩⟩,⟨⟨Z540,(R Z4102 u78 78),Z540,Z540⟩,⟨Z1322,(R Z4944 u78 78),Z1322,Z1322⟩,⟨(R u71 Z2018 71),(R (R Z5835 u56 56) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3060 121),(R (R Z7167 u44 44) u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z740 71),Z4339,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1487,(R (R (R Z5054 u56 56) u78 78) u120 120),Z1487,Z1487⟩,⟨Z2235,(R Z6362 u28 28),Z2235,Z2235⟩,⟨Z3388,(R (R (R Z7358 u28 28) u44 44) u108 108),Z3388,Z3388⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3425,(R (R Z7373 u44 44) u108 108),(R u1 Z6 1)⟩,⟨(R u71 Z749 71),(R Z4354 u53 53),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1498 u125 125),(R Z5206 u22 22),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2240 u108 108),(R (R Z6386 u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩⟩,⟨⟨(R u84 Z187 84),Z3641,(R Z7645 u28 28),(R u84 Z187 84)⟩,⟨(R u84 Z945 84),Z4555,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u1 Z1675 1),Z5429,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2490,Z6772,Z2490,Z2490⟩⟩,⟨⟨(R u1 Z392 1),Z3915,(R (R Z7828 u44 44) u108 108),(R u1 Z392 1)⟩,⟨(R Z1126 u118 118),Z4787,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1845,(R (R Z5622 u56 56) u120 120),Z1845,Z1845⟩,⟨(R u84 Z2701 84),(R (R Z6955 u44 44) u108 108),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z546,(R Z4114 u78 78),Z546,Z546⟩,⟨Z1338,(R Z4950 u78 78),Z1338,Z1338⟩,⟨Z2030,(R (R Z5866 u56 56) u120 120),Z2030,Z2030⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7179,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3456,(R Z7444 u28 28),(R u65 Z30 65)⟩,⟨Z791,Z4396,Z791,Z791⟩,⟨(R Z1579 u63 63),(R (R (R Z5289 u22 22) u56 56) u120 120),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2344 u125 125),(R (R Z6518 u44 44) u108 108),(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨Z286,Z3722,(R (R Z7714 u44 44) u108 108),Z286⟩,⟨(R u84 Z1005 84),(R (R Z4637 u56 56) u120 120),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1740,Z5479,Z1740,Z1740⟩,⟨(R u121 Z2551 121),(R Z6840 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z450,Z3996,Z450,Z450⟩,⟨(R u71 Z1169 71),Z4829,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1882,(R (R Z5677 u56 56) u120 120),Z1882,Z1882⟩,⟨Z2863,Z7006,Z2863,Z2863⟩⟩,⟨⟨Z593,(R (R Z4240 u22 22) u53 53),Z593,Z593⟩,⟨Z1381,(R Z4974 u78 78),Z1381,Z1381⟩,⟨(R Z2081 u120 120),(R (R Z6014 u44 44) u108 108),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u127 Z3245 127),(R (R Z7244 u44 44) u108 108),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3545,(R (R Z7497 u44 44) u108 108),(R u65 Z62 65)⟩,⟨(R u1 Z823 1),Z4435,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u127 Z1598 127),Z5340,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2408,Z6622,Z2408,Z2408⟩⟩,⟨⟨(R u71 Z326 71),Z3764,(R (R (R Z7750 u28 28) u44 44) u108 108),(R u71 Z326 71)⟩,⟨(R u84 Z1021 84),(R (R (R Z4711 u53 53) u56 56) u120 120),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1771,(R (R (R Z5539 u38 38) u56 56) u120 120),Z1771,Z1771⟩,⟨Z2632,Z6867,Z2632,Z2632⟩⟩,⟨⟨Z482,(R (R Z4055 u22 22) u78 78),Z482,Z482⟩,⟨(R u84 Z1220 84),(R (R Z4873 u56 56) u120 120),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1951,(R (R Z5748 u38 38) u53 53),Z1951,Z1951⟩,⟨(R u121 Z2953 121),(R (R Z7064 u44 44) u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4270 u38 38),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1427,(R (R Z4998 u53 53) u78 78),Z1427,Z1427⟩,⟨Z2131,Z6138,Z2131,Z2131⟩,⟨(R u126 Z3303 126),(R (R Z7283 u44 44) u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3591,(R (R (R Z7593 u28 28) u44 44) u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z885 u20 20) u22 22),(R Z4498 u53 53),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z1643,(R Z5378 u53 53),Z1643,Z1643⟩,⟨Z2440,Z6724,Z2440,Z2440⟩⟩,⟨⟨(R u7 Z342 7),Z3854,(R (R Z7787 u44 44) u108 108),(R u7 Z342 7)⟩,⟨Z1072,(R Z4744 u78 78),Z1072,Z1072⟩,⟨Z1814,(R (R Z5578 u56 56) u120 120),Z1814,Z1814⟩,⟨Z2657,Z6918,Z2657,Z2657⟩⟩,⟨⟨Z517,(R (R Z4079 u38 38) u78 78),Z517,Z517⟩,⟨(R u121 Z1277 121),(R (R (R Z4926 u22 22) u38 38) u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u7 Z1987 7),(R Z5798 u53 53),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3033 57),(R Z7128 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z713 7),Z4315,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1461,(R Z5027 u78 78),Z1461,Z1461⟩,⟨Z2202,(R Z6254 u28 28),Z2202,Z2202⟩,⟨Z3357,(R (R Z7328 u44 44) u108 108),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3433,Z7381,(R u1 Z16 1)⟩,⟨Z761,Z4364,Z761,Z761⟩,⟨(R u126 Z1535 126),(R (R (R Z5232 u22 22) u56 56) u120 120),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2310,Z6418,Z2310,Z2310⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3653,Z7667,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z952 84),(R Z4575 u53 53),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u65 Z1694 65),Z5441,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2502 u108 108),Z6786,(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨(R u65 Z415 65),Z3943,(R (R Z7838 u44 44) u108 108),(R u65 Z415 65)⟩,⟨(R u7 Z1135 7),(R Z4795 u53 53),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1851,(R Z5634 u53 53),Z1851,Z1851⟩,⟨Z2757,(R Z6972 u28 28),Z2757,Z2757⟩⟩,⟨⟨Z557,(R Z4192 u22 22),Z557,Z557⟩,⟨Z1355,(R (R Z4955 u38 38) u78 78),Z1355,Z1355⟩,⟨(R (R Z2056 u38 38) u56 56),Z5962,(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨Z3119,Z7186,Z3119,Z3119⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3489,(R Z7448 u28 28),(R u65 Z34 65)⟩,⟨Z803,(R (R Z4410 u56 56) u120 120),Z803,Z803⟩,⟨(R u127 Z1583 127),(R (R (R (R Z5307 u22 22) u53 53) u56 56) u120 120),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u126 Z2377 126),(R Z6542 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩⟩,⟨⟨(R Z295 u78 78),Z3739,(R (R Z7728 u44 44) u108 108),(R Z295 u78 78)⟩,⟨(R u84 Z1009 84),Z4654,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1753,(R (R Z5491 u56 56) u120 120),Z1753,Z1753⟩,⟨(R u54 (R u50 Z2567 50) 54),(R Z6845 u28 28),(R u54 (R u50 Z2567 50) 54),(R u54 (R u50 Z2567 50) 54)⟩⟩,⟨⟨Z456,(R Z4006 u38 38),Z456,Z456⟩,⟨(R u71 Z1175 71),(R Z4845 u53 53),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1899,(R (R Z5699 u56 56) u120 120),Z1899,Z1899⟩,⟨(R u127 Z2868 127),(R (R Z7023 u44 44) u108 108),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R Z597 u108 108),(R Z4246 u22 22),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1387,(R Z4979 u78 78),Z1387,Z1387⟩,⟨(R u57 Z2089 57),Z6074,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u127 Z3255 127),(R (R (R Z7253 u28 28) u44 44) u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3550,(R Z7529 u28 28),(R u65 Z66 65)⟩,⟨(R u65 Z843 65),Z4442,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5345,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2427 u63 63),(R (R Z6658 u44 44) u108 108),(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨(R u71 Z330 71),Z3793,(R Z7757 u28 28),(R u71 Z330 71)⟩,⟨(R (R Z1046 u22 22) u53 53),(R (R Z4722 u56 56) u120 120),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨Z1791,(R (R Z5548 u56 56) u120 120),Z1791,Z1791⟩,⟨Z2637,(R (R Z6878 u44 44) u108 108),Z2637,Z2637⟩⟩,⟨⟨(R Z489 u78 78),(R Z4060 u78 78),(R Z489 u78 78),(R Z489 u78 78)⟩,⟨Z1235,Z4881,Z1235,Z1235⟩,⟨Z1957,Z5759,Z1957,Z1957⟩,⟨(R u121 Z2961 121),Z7073,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z651,Z4278,Z651,Z651⟩,⟨(R u84 Z1431 84),(R (R Z5007 u38 38) u78 78),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6158,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3319,Z7293,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z141,Z3606,(R (R Z7601 u44 44) u108 108),Z141⟩,⟨(R u84 Z902 84),(R (R Z4504 u56 56) u120 120),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1651,(R (R Z5394 u56 56) u120 120),Z1651,Z1651⟩,⟨(R u127 Z2446 127),(R (R Z6744 u44 44) u108 108),(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨(R u71 Z362 71),Z3861,Z7800,(R u71 Z362 71)⟩,⟨Z1103,(R Z4749 u78 78),Z1103,Z1103⟩,⟨Z1818,Z5590,Z1818,Z1818⟩,⟨Z2661,Z6923,Z2661,Z2661⟩⟩,⟨⟨Z522,(R Z4086 u78 78),Z522,Z522⟩,⟨Z1288,(R (R (R (R Z4934 u22 22) u56 56) u78 78) u120 120),Z1288,Z1288⟩,⟨(R u7 Z1995 7),(R (R (R Z5811 u53 53) u56 56) u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3047 121),(R Z7134 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z720 7),Z4322,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5037 u78 78),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2212 u44 44),Z6294,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3375,Z7337,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3441,(R (R Z7407 u44 44) u108 108),(R u65 Z21 65)⟩,⟨Z773,Z4374,Z773,Z773⟩,⟨(R Z1547 u78 78),(R Z5245 u22 22),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6446,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3696,(R (R Z7683 u44 44) u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z997 84),Z4594,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u65 Z1701 65),(R Z5462 u38 38),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2506 u108 108),Z6806,(R Z2506 u108 108),(R Z2506 u108 108)⟩⟩,⟨⟨(R u65 Z424 65),(R Z3974 u78 78),(R (R Z7849 u44 44) u108 108),(R u65 Z424 65)⟩,⟨(R u7 Z1143 7),Z4811,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1860,(R (R (R Z5647 u53 53) u56 56) u120 120),Z1860,Z1860⟩,⟨(R (R Z2766 u118 118) u125 125),Z6985,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z573,(R Z4204 u22 22),Z573,Z573⟩,⟨(R Z1365 u28 28),(R Z4961 u78 78),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2067,Z5978,Z2067,Z2067⟩,⟨(R u126 Z3200 126),Z7195,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3500,Z7466,(R u1 Z38 1)⟩,⟨(R Z807 u78 78),Z4414,(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R u127 Z1588 127),(R (R Z5324 u56 56) u120 120),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u126 Z2388 126),(R Z6558 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨(R u7 Z317 7),Z3754,(R (R (R Z7737 u28 28) u44 44) u108 108),(R u7 Z317 7)⟩,⟨(R u84 Z1013 84),Z4668,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1761 u114 114),(R (R Z5506 u56 56) u120 120),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u50 Z2576 50),Z6853,(R u50 Z2576 50),(R u50 Z2576 50)⟩⟩,⟨⟨Z461,Z4018,Z461,Z461⟩,⟨(R (R (R Z1205 u20 20) u22 22) u56 56),Z4860,(R (R (R Z1205 u20 20) u22 22) u56 56),(R (R (R Z1205 u20 20) u22 22) u56 56)⟩,⟨Z1905,(R (R (R Z5714 u38 38) u56 56) u120 120),Z1905,Z1905⟩,⟨(R u57 Z2941 57),(R Z7043 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z605,Z4256,Z605,Z605⟩,⟨Z1391,(R Z4986 u78 78),Z1391,Z1391⟩,⟨(R u121 Z2115 121),Z6102,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u127 (R Z3259 u125 125) 127),(R (R Z7268 u44 44) u108 108),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3566,(R (R Z7557 u44 44) u108 108),(R u65 Z70 65)⟩,⟨(R u65 Z851 65),Z4461,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5355,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2431,Z6686,Z2431,Z2431⟩⟩,⟨⟨Z334,Z3823,(R (R (R Z7764 u28 28) u44 44) u108 108),Z334⟩,⟨Z1053,(R Z4736 u78 78),Z1053,Z1053⟩,⟨Z1796,Z5557,Z1796,Z1796⟩,⟨Z2645,Z6887,Z2645,Z2645⟩⟩,⟨⟨Z493,(R Z4066 u78 78),Z493,Z493⟩,⟨(R u57 Z1245 57),Z4887,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z1971 u118 118),(R Z5770 u53 53),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7085 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z663,Z4286,Z663,Z663⟩,⟨(R u84 Z1435 84),(R Z5014 u78 78),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2180,Z6178,Z2180,Z2180⟩,⟨Z3333,Z7300,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z163,Z3611,Z7613,Z163⟩,⟨Z917,(R Z4518 u38 38),Z917,Z917⟩,⟨Z1655,(R (R Z5409 u56 56) u120 120),Z1655,Z1655⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6751,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),Z3866,(R (R Z7812 u44 44) u108 108),(R u71 Z366 71)⟩,⟨Z1108,(R Z4774 u22 22),Z1108,Z1108⟩,⟨Z1824,(R (R (R Z5605 u38 38) u56 56) u120 120),Z1824,Z1824⟩,⟨Z2665,Z6931,Z2665,Z2665⟩⟩,⟨⟨Z529,(R Z4092 u78 78),Z529,Z529⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z4940 u78 78),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u71 Z2012 71),(R (R Z5829 u56 56) u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R (R Z7154 u44 44) u108 108),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u71 Z733 71),Z4331,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1481,(R (R Z5047 u53 53) u78 78),Z1481,Z1481⟩,⟨Z2228,Z6342,Z2228,Z2228⟩,⟨Z3384,(R Z7353 u28 28),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3447,(R Z7424 u28 28),(R u65 Z26 65)⟩,⟨Z779,Z4387,Z779,Z779⟩,⟨Z1556,(R (R Z5266 u22 22) u38 38),Z1556,Z1556⟩,⟨Z2332,Z6486,Z2332,Z2332⟩⟩,⟨⟨(R Z268 u22 22),Z3713,Z7698,(R Z268 u22 22)⟩,⟨(R u84 Z1001 84),(R (R Z4610 u56 56) u120 120),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1712,(R (R Z5470 u56 56) u120 120),Z1712,Z1712⟩,⟨(R u121 Z2544 121),Z6822,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u65 Z431 65),Z3986,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1161 71),(R Z4822 u53 53),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z1868 u108 108),Z5665,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2771 u125 125),(R (R (R Z6997 u28 28) u44 44) u108 108),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z578,(R Z4215 u22 22),Z578,Z578⟩,⟨Z1375,(R (R Z4968 u38 38) u78 78),Z1375,Z1375⟩,⟨(R Z2077 u120 120),Z5998,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3206 126),Z7220,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3517,(R (R Z7479 u44 44) u108 108),(R u1 Z42 1)⟩,⟨Z811,(R Z4428 u38 38),Z811,Z811⟩,⟨(R u127 Z1592 127),Z5332,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2402,Z6594,Z2402,Z2402⟩⟩,⟨⟨(R u71 Z321 71),Z3759,(R Z7743 u28 28),(R u71 Z321 71)⟩,⟨(R u84 Z1017 84),(R (R Z4700 u56 56) u120 120),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1765,Z5519,Z1765,Z1765⟩,⟨Z2619,Z6861,Z2619,Z2619⟩⟩,⟨⟨Z470,Z4030,Z470,Z470⟩,⟨(R u84 Z1209 84),(R (R Z4865 u56 56) u120 120),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z1919,(R Z5730 u38 38),Z1919,Z1919⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7054,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z625,Z4262,Z625,Z625⟩,⟨(R u84 Z1422 84),(R Z4993 u78 78),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u121 Z2123 121),Z6122,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R (R Z7274 u44 44) u108 108),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3574,(R (R Z7584 u44 44) u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨Z859,Z4474,Z859,Z859⟩,⟨Z1638,(R Z5371 u38 38),Z1638,Z1638⟩,⟨(R u127 Z2435 127),Z6702,(R u127 Z2435 127),(R u127 Z2435 127)⟩⟩,⟨⟨(R u7 Z338 7),Z3835,Z7776,(R u7 Z338 7)⟩,⟨Z1062,(R (R Z4740 u38 38) u78 78),Z1062,Z1062⟩,⟨Z1803,Z5564,Z1803,Z1803⟩,⟨Z2651,Z6901,Z2651,Z2651⟩⟩,⟨⟨Z509,(R Z4072 u78 78),Z509,Z509⟩,⟨(R u121 Z1270 121),(R Z4899 u53 53),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z1976 u118 118),(R (R (R Z5783 u53 53) u56 56) u120 120),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u57 Z3020 57),Z7112,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4303 u56 56) u120 120),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1439,(R Z5019 u78 78),Z1439,Z1439⟩,⟨Z2187,Z6202,Z2187,Z2187⟩,⟨Z3351,Z7314,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3616,(R (R Z7627 u44 44) u108 108),(R u84 Z181 84)⟩,⟨(R Z938 u20 20),(R (R (R Z4543 u38 38) u56 56) u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1659,Z5421,Z1659,Z1659⟩,⟨Z2482,(R (R Z6760 u44 44) u108 108),Z2482,Z2482⟩⟩,⟨⟨(R u71 Z370 71),Z3895,Z7821,(R u71 Z370 71)⟩,⟨Z1116,(R (R (R Z4781 u22 22) u56 56) u120 120),Z1116,Z1116⟩,⟨Z1831,(R (R Z5614 u56 56) u120 120),Z1831,Z1831⟩,⟨Z2674,Z6939,Z2674,Z2674⟩⟩,⟨⟨Z541,(R (R Z4106 u53 53) u78 78),Z541,Z541⟩,⟨Z1326,(R Z4945 u78 78),Z1326,Z1326⟩,⟨(R u71 Z2019 71),(R (R Z5844 u56 56) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3071,(R (R Z7168 u44 44) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z742 71),Z4340,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1490,(R Z5193 u22 22),Z1490,Z1490⟩,⟨(R Z2236 u108 108),Z6366,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3413,(R Z7360 u28 28),Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3427,Z7377,(R u1 Z7 1)⟩,⟨(R u71 Z751 71),(R (R Z4358 u56 56) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1499 u125 125),(R (R Z5218 u22 22) u53 53),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2241,Z6390,Z2241,Z2241⟩⟩,⟨⟨Z189,Z3642,(R (R (R Z7648 u28 28) u44 44) u108 108),Z189⟩,⟨(R u84 Z947 84),Z4559,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u1 Z1678 1),(R Z5432 u38 38),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2495,Z6773,Z2495,Z2495⟩⟩,⟨⟨(R u1 Z398 1),Z3919,(R (R Z7829 u44 44) u108 108),(R u1 Z398 1)⟩,⟨(R Z1127 u118 118),Z4791,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1847,Z5623,Z1847,Z1847⟩,⟨(R u84 Z2702 84),Z6959,(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨Z547,(R Z4116 u78 78),Z547,Z547⟩,⟨Z1339,(R Z4952 u78 78),Z1339,Z1339⟩,⟨Z2035,(R (R (R Z5869 u53 53) u56 56) u120 120),Z2035,Z2035⟩,⟨Z3106,Z7181,Z3106,Z3106⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3458,(R Z7445 u28 28),(R u65 Z31 65)⟩,⟨Z794,Z4402,Z794,Z794⟩,⟨Z1580,(R (R (R Z5295 u22 22) u56 56) u120 120),Z1580,Z1580⟩,⟨(R Z2345 u125 125),Z6526,(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨Z289,Z3733,Z7721,Z289⟩,⟨(R u84 Z1006 84),(R (R Z4640 u56 56) u120 120),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1743,(R (R Z5485 u56 56) u120 120),Z1743,Z1743⟩,⟨(R Z2556 u114 114),(R Z6841 u28 28),(R Z2556 u114 114),(R Z2556 u114 114)⟩⟩,⟨⟨Z451,Z3998,Z451,Z451⟩,⟨(R u71 Z1171 71),(R Z4834 u53 53),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z1893 u38 38),Z5680,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2864,Z7017,Z2864,Z2864⟩⟩,⟨⟨(R Z594 u108 108),(R (R (R Z4242 u22 22) u56 56) u120 120),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1384,(R (R Z4975 u53 53) u78 78),Z1384,Z1384⟩,⟨(R Z2082 u120 120),Z6022,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u127 Z3246 127),(R Z7248 u28 28),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3546,Z7506,(R u65 Z63 65)⟩,⟨(R u1 Z825 1),Z4438,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1600,(R Z5341 u38 38),Z1600,Z1600⟩,⟨Z2412,Z6634,Z2412,Z2412⟩⟩,⟨⟨(R u71 Z327 71),Z3776,(R Z7752 u28 28),(R u71 Z327 71)⟩,⟨(R u84 Z1022 84),(R (R (R Z4712 u53 53) u56 56) u120 120),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1773,(R Z5540 u38 38),Z1773,Z1773⟩,⟨Z2633,(R (R Z6870 u44 44) u108 108),Z2633,Z2633⟩⟩,⟨⟨Z486,(R (R Z4056 u22 22) u78 78),Z486,Z486⟩,⟨Z1222,Z4874,Z1222,Z1222⟩,⟨Z1952,(R (R (R Z5750 u38 38) u56 56) u120 120),Z1952,Z1952⟩,⟨(R u121 Z2955 121),Z7068,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z647 u78 78),(R Z4271 u38 38),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u84 Z1428 84),(R (R (R Z4999 u56 56) u78 78) u120 120),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2136,Z6142,Z2136,Z2136⟩,⟨(R u126 Z3306 126),Z7285,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3593,(R Z7594 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z891 84),(R (R Z4501 u56 56) u120 120),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1644,(R (R Z5379 u56 56) u120 120),Z1644,Z1644⟩,⟨(R u127 Z2441 127),Z6725,(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨(R u7 Z343 7),Z3858,(R (R Z7792 u44 44) u108 108),(R u7 Z343 7)⟩,⟨Z1073,(R Z4746 u78 78),Z1073,Z1073⟩,⟨Z1815,(R (R (R Z5581 u53 53) u56 56) u120 120),Z1815,Z1815⟩,⟨Z2658,Z6919,Z2658,Z2658⟩⟩,⟨⟨Z518,(R (R Z4080 u38 38) u78 78),Z518,Z518⟩,⟨(R u121 Z1279 121),(R (R Z4927 u22 22) u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u7 Z1990 7),(R (R Z5799 u56 56) u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3034 57),(R Z7130 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z714 7),Z4316,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5029 u78 78),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2204,Z6262,Z2204,Z2204⟩,⟨Z3359,Z7329,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3434,(R (R Z7393 u44 44) u108 108),(R u1 Z18 1)⟩,⟨Z765,Z4370,Z765,Z765⟩,⟨(R u126 Z1539 126),(R Z5233 u22 22),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6422,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3661,Z7668,(R u7 (R u1 Z206 1) 7)⟩,⟨Z956,(R (R Z4578 u56 56) u120 120),Z956,Z956⟩,⟨(R u65 Z1695 65),Z5446,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2503 u108 108),(R (R Z6789 u44 44) u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨(R u65 Z418 65),Z3947,(R (R Z7843 u44 44) u108 108),(R u65 Z418 65)⟩,⟨(R u7 Z1137 7),(R (R Z4796 u56 56) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1854,(R (R Z5635 u56 56) u120 120),Z1854,Z1854⟩,⟨Z2758,Z6975,Z2758,Z2758⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4194 u22 22),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1358,(R Z4956 u78 78),Z1358,Z1358⟩,⟨Z2057,Z5966,Z2057,Z2057⟩,⟨(R Z3120 u108 108),(R Z7192 u28 28),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩⟩,⟨⟨⟨Z35,Z3491,(R (R (R Z7449 u28 28) u44 44) u108 108),Z35⟩,⟨Z804,(R (R Z4411 u56 56) u120 120),Z804,Z804⟩,⟨Z1584,(R (R (R Z5310 u22 22) u56 56) u120 120),Z1584,Z1584⟩,⟨(R u126 Z2380 126),(R Z6546 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨Z296,Z3741,(R (R Z7729 u44 44) u108 108),Z296⟩,⟨(R u84 Z1010 84),(R Z4658 u53 53),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1756,Z5492,Z1756,Z1756⟩,⟨(R u50 Z2570 50),(R Z6846 u28 28),(R u50 Z2570 50),(R u50 Z2570 50)⟩⟩,⟨⟨Z457,Z4010,Z457,Z457⟩,⟨Z1177,(R (R Z4846 u56 56) u120 120),Z1177,Z1177⟩,⟨Z1900,(R (R (R Z5702 u53 53) u56 56) u120 120),Z1900,Z1900⟩,⟨(R u127 Z2869 127),(R (R Z7027 u44 44) u108 108),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R Z598 u108 108),(R Z4248 u22 22),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1388,(R Z4981 u78 78),Z1388,Z1388⟩,⟨(R u57 Z2091 57),Z6082,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u127 Z3256 127),(R Z7255 u28 28),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3551,Z7547,(R u65 Z67 65)⟩,⟨(R u65 Z845 65),Z4443,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5347,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2428,Z6666,Z2428,Z2428⟩⟩,⟨⟨(R u71 Z331 71),Z3795,(R (R (R Z7759 u28 28) u44 44) u108 108),(R u71 Z331 71)⟩,⟨(R (R Z1047 u22 22) u53 53),(R (R Z4723 u56 56) u120 120),(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,⟨Z1792,Z5549,Z1792,Z1792⟩,⟨Z2640,(R (R Z6879 u44 44) u108 108),Z2640,Z2640⟩⟩,⟨⟨Z490,(R Z4062 u78 78),Z490,Z490⟩,⟨(R u57 Z1239 57),Z4884,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1961,Z5761,Z1961,Z1961⟩,⟨(R u121 Z2962 121),Z7076,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z653,Z4279,Z653,Z653⟩,⟨Z1432,(R (R (R Z5008 u38 38) u53 53) u78 78),Z1432,Z1432⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6162,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3321,Z7295,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z156,Z3608,Z7605,Z156⟩,⟨(R u84 Z904 84),Z4506,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1652,Z5395,Z1652,Z1652⟩,⟨Z2449,Z6746,Z2449,Z2449⟩⟩,⟨⟨(R u71 Z363 71),Z3862,Z7801,(R u71 Z363 71)⟩,⟨Z1104,(R Z4768 u22 22),Z1104,Z1104⟩,⟨Z1819,(R (R Z5595 u56 56) u120 120),Z1819,Z1819⟩,⟨Z2662,Z6925,Z2662,Z2662⟩⟩,⟨⟨Z523,(R Z4087 u78 78),Z523,Z523⟩,⟨Z1296,(R Z4937 u78 78),Z1296,Z1296⟩,⟨(R u7 Z1996 7),(R (R Z5814 u56 56) u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3048 121),(R Z7135 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4326 u38 38),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1475,(R (R Z5038 u53 53) u78 78),Z1475,Z1475⟩,⟨(R Z2213 u44 44),(R Z6310 u28 28),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3376,Z7346,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3443,Z7408,(R u65 Z22 65)⟩,⟨Z774,Z4382,Z774,Z774⟩,⟨Z1553,(R (R (R Z5255 u22 22) u56 56) u120 120),Z1553,Z1553⟩,⟨Z2323,(R Z6454 u28 28),Z2323,Z2323⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3707,(R Z7690 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z998 84),Z4595,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u65 Z1703 65),Z5465,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2507,Z6811,Z2507,Z2507⟩⟩,⟨⟨(R u65 Z427 65),(R Z3975 u78 78),(R (R Z7851 u44 44) u108 108),(R u65 Z427 65)⟩,⟨(R u7 Z1146 7),Z4813,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1865 u108 108),(R (R Z5650 u56 56) u120 120),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R Z2767 u118 118) u125 125),(R (R Z6988 u44 44) u108 108),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z574,(R (R Z4211 u22 22) u38 38),Z574,Z574⟩,⟨Z1370,(R (R (R Z4963 u56 56) u78 78) u120 120),Z1370,Z1370⟩,⟨Z2069,Z5986,Z2069,Z2069⟩,⟨(R u126 Z3202 126),(R (R Z7198 u44 44) u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3501,(R (R Z7470 u44 44) u108 108),(R u1 Z39 1)⟩,⟨(R Z808 u78 78),Z4415,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u127 Z1589 127),Z5325,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u126 Z2391 126),(R Z6562 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u71 Z318 71),Z3756,(R Z7738 u28 28),(R u71 Z318 71)⟩,⟨(R u84 Z1014 84),(R (R Z4697 u56 56) u120 120),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R Z1762 u114 114),Z5511,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u54 (R u50 Z2579 50) 54),Z6856,(R u54 (R u50 Z2579 50) 54),(R u54 (R u50 Z2579 50) 54)⟩⟩,⟨⟨Z462,Z4019,Z462,Z462⟩,⟨(R (R Z1206 u22 22) u56 56),Z4861,(R (R Z1206 u22 22) u56 56),(R (R Z1206 u22 22) u56 56)⟩,⟨Z1908,(R Z5715 u38 38),Z1908,Z1908⟩,⟨(R u57 Z2945 57),(R (R Z7049 u44 44) u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z609,Z4258,Z609,Z609⟩,⟨Z1392,(R (R Z4987 u53 53) u78 78),Z1392,Z1392⟩,⟨(R u121 Z2117 121),Z6110,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u127 (R Z3260 u125 125) 127),Z7270,(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3569,(R (R Z7561 u44 44) u108 108),(R u65 Z71 65)⟩,⟨(R u65 Z853 65),Z4462,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1633,(R (R Z5360 u56 56) u120 120),Z1633,Z1633⟩,⟨Z2432,(R (R Z6690 u44 44) u108 108),Z2432,Z2432⟩⟩,⟨⟨(R u7 Z335 7),Z3824,(R Z7766 u28 28),(R u7 Z335 7)⟩,⟨Z1054,(R Z4737 u78 78),Z1054,Z1054⟩,⟨Z1797,Z5559,Z1797,Z1797⟩,⟨Z2646,(R Z6891 u28 28),Z2646,Z2646⟩⟩,⟨⟨Z496,(R Z4067 u78 78),Z496,Z496⟩,⟨(R u57 Z1248 57),(R Z4894 u53 53),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z1973 u118 118),(R (R Z5771 u56 56) u120 120),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7091 u44 44) u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4294,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1436,(R Z5016 u78 78),Z1436,Z1436⟩,⟨(R Z2183 u108 108),Z6182,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3337,Z7301,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3613,(R (R Z7614 u44 44) u108 108),(R Z164 u20 20)⟩,⟨Z928,(R Z4523 u38 38),Z928,Z928⟩,⟨Z1656,(R (R (R Z5412 u53 53) u56 56) u120 120),Z1656,Z1656⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6753,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),Z3868,(R (R Z7813 u44 44) u108 108),(R u71 Z367 71)⟩,⟨Z1110,(R Z4776 u22 22),Z1110,Z1110⟩,⟨Z1825,Z5608,Z1825,Z1825⟩,⟨Z2666,Z6932,Z2666,Z2666⟩⟩,⟨⟨Z535,(R Z4094 u78 78),Z535,Z535⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z4942 u78 78),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u71 Z2013 71),(R (R (R Z5832 u53 53) u56 56) u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3058 121),Z7156,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z736 71),Z4334,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1484,(R (R (R Z5048 u56 56) u78 78) u120 120),Z1484,Z1484⟩,⟨Z2230,Z6350,Z2230,Z2230⟩,⟨Z3385,(R Z7355 u28 28),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3451,(R (R Z7430 u44 44) u108 108),(R u65 Z27 65)⟩,⟨Z780,Z4390,Z780,Z780⟩,⟨Z1558,(R (R Z5273 u22 22) u53 53),Z1558,Z1558⟩,⟨Z2334,(R Z6494 u28 28),Z2334,Z2334⟩⟩,⟨⟨(R Z269 u38 38),Z3715,(R (R Z7701 u44 44) u108 108),(R Z269 u38 38)⟩,⟨(R u84 Z1002 84),Z4614,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u50 Z1726 50),Z5471,(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R u121 Z2547 121),(R (R Z6825 u44 44) u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z436,Z3990,Z436,Z436⟩,⟨(R u71 Z1163 71),(R (R Z4823 u56 56) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1869 u108 108),(R (R Z5669 u56 56) u120 120),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2825,(R Z6999 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z583,(R Z4216 u22 22),Z583,Z583⟩,⟨Z1376,(R Z4969 u78 78),Z1376,Z1376⟩,⟨Z2078,Z6002,Z2078,Z2078⟩,⟨(R u126 Z3209 126),(R (R Z7223 u44 44) u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3519,(R (R Z7483 u44 44) u108 108),(R u1 Z43 1)⟩,⟨(R u1 Z814 1),Z4430,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u127 Z1594 127),Z5333,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2403,Z6602,Z2403,Z2403⟩⟩,⟨⟨(R u71 Z322 71),Z3760,(R (R (R Z7744 u28 28) u44 44) u108 108),(R u71 Z322 71)⟩,⟨(R u84 Z1018 84),Z4702,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1767,(R (R Z5529 u56 56) u120 120),Z1767,Z1767⟩,⟨Z2620,Z6864,Z2620,Z2620⟩⟩,⟨⟨Z476,(R (R Z4038 u56 56) u120 120),Z476,Z476⟩,⟨Z1210,Z4866,Z1210,Z1210⟩,⟨Z1920,(R (R (R Z5735 u38 38) u56 56) u120 120),Z1920,Z1920⟩,⟨(R u121 Z2949 121),(R Z7058 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z637,Z4263,Z637,Z637⟩,⟨Z1423,(R Z4994 u78 78),Z1423,Z1423⟩,⟨(R u121 Z2125 121),Z6126,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u127 (R u126 Z3293 126) 127),Z7275,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3575,(R Z7588 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z864,Z4478,Z864,Z864⟩,⟨Z1639,Z5374,Z1639,Z1639⟩,⟨(R u127 Z2437 127),Z6710,(R u127 Z2437 127),(R u127 Z2437 127)⟩⟩,⟨⟨(R u7 Z339 7),Z3837,Z7777,(R u7 Z339 7)⟩,⟨Z1064,(R Z4741 u78 78),Z1064,Z1064⟩,⟨Z1805,(R Z5568 u53 53),Z1805,Z1805⟩,⟨Z2652,Z6902,Z2652,Z2652⟩⟩,⟨⟨Z512,(R Z4074 u78 78),Z512,Z512⟩,⟨(R u121 Z1271 121),(R (R Z4901 u56 56) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u7 Z1981 7),(R (R Z5786 u56 56) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3021 57),(R (R Z7114 u44 44) u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z705,(R (R Z4304 u56 56) u120 120),Z705,Z705⟩,⟨(R u84 Z1440 84),(R Z5022 u78 78),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R Z2188 u108 108),Z6206,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3352,Z7320,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3618,(R (R Z7628 u44 44) u108 108),(R u84 Z183 84)⟩,⟨(R Z940 u20 20),(R (R (R Z4544 u38 38) u56 56) u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u1 Z1663 1),Z5424,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2484,Z6762,Z2484,Z2484⟩⟩,⟨⟨Z386,(R Z3899 u78 78),(R (R Z7823 u44 44) u108 108),Z386⟩,⟨Z1119,(R Z4782 u22 22),Z1119,Z1119⟩,⟨Z1834,Z5615,Z1834,Z1834⟩,⟨(R u50 Z2680 50),(R (R Z6942 u44 44) u108 108),(R u50 Z2680 50),(R u50 Z2680 50)⟩⟩,⟨⟨Z543,(R (R Z4107 u53 53) u78 78),Z543,Z543⟩,⟨Z1328,(R Z4947 u78 78),Z1328,Z1328⟩,⟨(R u71 Z2021 71),(R (R (R Z5847 u53 53) u56 56) u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7173,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z745 71),Z4342,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1495 u125 125),(R (R Z5197 u22 22) u38 38),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2237 u108 108),Z6370,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3415,(R (R Z7366 u44 44) u108 108),Z3415,Z3415⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39640 ok39640)
