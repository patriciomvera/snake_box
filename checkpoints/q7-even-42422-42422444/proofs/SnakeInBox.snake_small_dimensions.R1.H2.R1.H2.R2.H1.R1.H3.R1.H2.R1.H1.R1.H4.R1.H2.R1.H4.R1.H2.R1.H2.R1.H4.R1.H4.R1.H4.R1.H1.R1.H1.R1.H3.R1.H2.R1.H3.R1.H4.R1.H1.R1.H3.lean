import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s41066 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9060286475) (lf 101166478983210) (lf 57349)) (node (lf 6644097059) (lf 981879282807144492) (lf 6644097059) (lf 6644097059)) (node (lf 97926681115943860034904068) (lf 123152013983816) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 56631493189671) (lf 134701986283568) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 9740205143287027277830) (lf 100062672109579) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 95669055742090) (lf 954862085505450036) (lf 95669055742090) (lf 95669055742090)) (node (lf 114912724082885) (lf 1008923970986836054) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523800679) (lf 6124985639985762959368) (lf 8523800679) (lf 8523800679))) (node (node (lf 1543675923) (lf 119855827959898) (lf 1543675923) (lf 1543675923)) (node (lf 3557187619) (lf 963870384271835190) (lf 3557187619) (lf 3557187619)) (node (lf 14698569875) (lf 1103496267042521096) (lf 14698569875) (lf 14698569875)) (node (lf 3227925) (lf 7010429357724455305228) (lf 3227925) (lf 3227925))) (node (node (lf 10268876937) (lf 864774698184474648) (lf 10268876937) (lf 10268876937)) (node (lf 12953559221) (lf 8456699962) (lf 12953559221) (lf 12953559221)) (node (lf 1558297154224275530) (lf 1130496975293464602) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3342663) (lf 891794095985967124) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1335429) (lf 810742500255236140) (lf 936856486981271620) (lf 1335429)) (node (lf 11611185315) (lf 963864885371519020) (lf 11611185315) (lf 11611185315)) (node (lf 98531217821732469624815622) (lf 954875279644983372) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 630829) (lf 134706147819630) (lf 630829) (lf 630829))) (node (node (lf 13758505101) (lf 9060565050) (lf 13758505101) (lf 13758505101)) (node (lf 846773498580123812) (lf 98962892423220) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 7449747535) (lf 119854821310554) (lf 7449747535) (lf 7449747535)) (node (lf 2105565) (lf 693629115311538184) (lf 2105565) (lf 2105565))) (node (node (lf 29138736029715) (lf 9060532324) (lf 29138736029715) (lf 29138736029715)) (node (lf 103916265447573) (lf 100064014827574) (lf 103916265447573) (lf 103916265447573)) (node (lf 1098999269653250196) (lf 138001058463756) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3309861) (lf 828753600296828940) (lf 3309861) (lf 3309861))) (node (node (lf 1269901) (lf 7896161310237346398232) (lf 1269901) (lf 1269901)) (node (lf 96114251527134608856825886) (lf 954868680830386240) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 14832804045) (lf 1130500274499485732) (lf 14832804045) (lf 14832804045)) (node (lf 3490133) (lf 101165136805910) (lf 3490133) (lf 3490133)))) (node (node (node (lf 2483101701) (lf 94565113888779) (lf 936853182003937342) (lf 2483101701)) (node (lf 11208532105) (lf 94566053888044) (lf 11208532105) (lf 11208532105)) (node (lf 48933166948361) (lf 112158642569292) (lf 48933166948361) (lf 48933166948361)) (node (lf 1712305) (lf 134703328460868) (lf 1712305) (lf 1712305))) (node (node (lf 1187975) (lf 105562445381696) (lf 1187975) (lf 1187975)) (node (lf 11879702699) (lf 100064014319670) (lf 11879702699) (lf 11879702699)) (node (lf 16040845519) (lf 8053899364) (lf 16040845519) (lf 16040845519)) (node (lf 3219847) (lf 891813890416492552) (lf 3219847) (lf 3219847))) (node (node (lf 14295670933) (lf 774702703623634968) (lf 14295670933) (lf 14295670933)) (node (lf 105015777091751) (lf 8456306746) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804653068439) (lf 1130500273425743892) (lf 135804653068439) (lf 135804653068439)) (node (lf 3375413) (lf 6272568606372032331796) (lf 3375413) (lf 3375413))) (node (node (lf 6375596055) (lf 1008889887871205400) (lf 6375596055) (lf 6375596055)) (node (lf 106115691389105) (lf 105560230625344) (lf 106115691389105) (lf 106115691389105)) (node (lf 105785658228184424395685918) (lf 134702523793446) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3539297) (lf 891797394520850458) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13221798021) (lf 98965375500340) (lf 13221798021) (lf 13221798021)) (node (lf 1450121) (lf 864790091615698996) (lf 1450121) (lf 1450121)) (node (lf 120410282221763) (lf 1008922872817385556) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023635) (lf 1130525565817438282) (lf 2023635) (lf 2023635))) (node (node (lf 3288473613) (lf 112159515148364) (lf 3288473613) (lf 3288473613)) (node (lf 1369121227842879504) (lf 100064014434358) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14027432081) (lf 1103472077786349576) (lf 14027432081) (lf 14027432081)) (node (lf 3293449) (lf 7674737322161552801800) (lf 3293449) (lf 3293449))) (node (node (lf 6715326495144419672198) (lf 7084369463003828371480) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12416639157) (lf 117656200593466) (lf 12416639157) (lf 12416639157)) (node (lf 66526426882073) (lf 1130496975025029142) (lf 66526426882073) (lf 66526426882073)) (node (lf 3375425) (lf 7231889370199221420052) (lf 3375425) (lf 3375425))) (node (node (lf 15101075615) (lf 819749697295401004) (lf 15101075615) (lf 15101075615)) (node (lf 14161584323) (lf 116555346772040) (lf 14161584323) (lf 14161584323)) (node (lf 1585320401457315920) (lf 1130512369530224682) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3449251) (lf 891813892429758502) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 286727) (lf 83572212318232) (lf 101166881636400) (lf 286727)) (node (lf 15235063971) (lf 94565114118188) (lf 15235063971) (lf 15235063971)) (node (lf 954875284410613892) (lf 123153758814280) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 13208400242012121219110) (lf 1130534360165761072) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 352267) (lf 9060286522) (lf 352267) (lf 352267)) (node (lf 26941055131685) (lf 963869283149594676) (lf 26941055131685) (lf 26941055131685)) (node (lf 112713566560397) (lf 117654590095446) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986798647) (lf 7674512142180183867400) (lf 7986798647) (lf 7986798647))) (node (node (lf 5570224147) (lf 119856096542810) (lf 5570224147) (lf 5570224147)) (node (lf 12282405043) (lf 1008906378800791606) (lf 12282405043) (lf 12282405043)) (node (lf 48933972254741) (lf 1103503963624030216) (lf 48933972254741) (lf 48933972254741)) (node (lf 3211543) (lf 7674512144379207122956) (lf 3211543) (lf 3211543))) (node (node (lf 1269787) (lf 954846689523990552) (lf 1269787) (lf 1269787)) (node (lf 1548469) (lf 1008911876090298432) (lf 1548469) (lf 1548469)) (node (lf 9224371956933029675210) (lf 1130507970409906202) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3490121) (lf 999880487445659668) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1335431) (lf 94567060275244) (lf 108863999901766) (lf 1335431)) (node (lf 12148056197) (lf 981879283881033772) (lf 12148056197) (lf 12148056197)) (node (lf 113263053914246) (lf 963882477557563468) (lf 113263053914246) (lf 113263053914246)) (node (lf 61030076833839) (lf 1130514569895690302) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 139275) (lf 9329115194) (lf 139275) (lf 139275)) (node (lf 846773498580074636) (lf 98964100399156) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6375989319) (lf 119854821359706) (lf 6375989319) (lf 6375989319)) (node (lf 1810621) (lf 738665111585325064) (lf 1810621) (lf 1810621))) (node (node (lf 46732801122309) (lf 9329115236) (lf 46732801122309) (lf 46732801122309)) (node (lf 9002857884217955877012) (lf 105559827677242) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 52232775720983) (lf 1130514566540247052) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260711) (lf 7010555458514021908492) (lf 3260711) (lf 3260711))) (node (node (lf 1220749) (lf 954846691000483864) (lf 1220749) (lf 1220749)) (node (lf 106115691372703) (lf 954868682575216704) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332690034775) (lf 1130511269615927332) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277145) (lf 882787996242837526) (lf 3277145) (lf 3277145)))) (node (node (node (lf 4630618117) (lf 94567329153068) (lf 936856480538820676) (lf 4630618117)) (node (lf 1450151) (lf 94566456688684) (lf 1450151) (lf 1450151)) (node (lf 12101460473106039078920) (lf 8043744303011894837332) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 974931) (lf 1130534361507938372) (lf 974931) (lf 974931))) (node (node (lf 1302667) (lf 117656804573256) (lf 1302667) (lf 1302667)) (node (lf 11745452199) (lf 8043645207327418089526) (lf 11745452199) (lf 11745452199)) (node (lf 53331750412361) (lf 8456700004) (lf 53331750412361) (lf 53331750412361)) (node (lf 3285391) (lf 999900281473581064) (lf 3285391) (lf 3285391))) (node (node (lf 30238247673875) (lf 774702705905336344) (lf 30238247673875) (lf 30238247673875)) (node (lf 135802102669463) (lf 112157031759930) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108003719927611542) (lf 1103489670777962516) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3522869) (lf 8191029990041315360788) (lf 3522869) (lf 3522869))) (node (node (lf 1564831) (lf 83571340247064) (lf 1564831) (lf 1564831)) (node (lf 12953559225) (lf 105561170198592) (lf 12953559225) (lf 12953559225)) (node (lf 122610245099727) (lf 1103490771497566246) (lf 122610245099727) (lf 122610245099727)) (node (lf 3457383) (lf 7010528450110397169700) (lf 3457383) (lf 3457383)))) (node (node (node (lf 319495) (lf 100064886734902) (lf 319495) (lf 319495)) (node (lf 32438747504683) (lf 1008905279020531764) (lf 32438747504683) (lf 32438747504683)) (node (lf 981896882577490058) (lf 116556286427220) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2056371) (lf 1130525566220091472) (lf 2056371) (lf 2056371))) (node (node (lf 5436219409) (lf 116557293076564) (lf 5436219409) (lf 5436219409)) (node (lf 11879702701) (lf 918834386253217846) (lf 11879702701) (lf 11879702701)) (node (lf 5839167571) (lf 1130496974085505032) (lf 5839167571) (lf 5839167571)) (node (lf 3244301) (lf 936823495189987336) (lf 3244301) (lf 3244301))) (node (node (lf 7896026205551422750854) (lf 819738702179123224) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12416639129) (lf 119853881704506) (lf 12416639129) (lf 12416639129)) (node (lf 66526426865737) (lf 1130507970141470742) (lf 66526426865737) (lf 66526426865737)) (node (lf 3522881) (lf 792714904183635988) (lf 3522881) (lf 3522881))) (node (node (lf 1581201) (lf 981879282807029804) (lf 1581201) (lf 1581201)) (node (lf 15235342531) (lf 1008923970718318664) (lf 15235342531) (lf 15235342531)) (node (lf 17248821471) (lf 138000118513706) (lf 17248821471) (lf 17248821471)) (node (lf 3187075) (lf 999900283486847014) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548875) (lf 954846692946640920) (lf 891809489148756016) (lf 548875)) (node (lf 12013887651) (lf 918828889097732140) (lf 12013887651) (lf 12013887651)) (node (lf 116561924366468) (lf 8456552520) (lf 116561924366468) (lf 116561924366468)) (node (lf 7181262891) (lf 134703463465030) (lf 7181262891) (lf 7181262891))) (node (node (lf 1400971) (lf 119855827861562) (lf 1400971) (lf 1400971)) (node (lf 3020251173) (lf 8265123228703135580212) (lf 3020251173) (lf 3020251173)) (node (lf 936861435992506508) (lf 117654858547286) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 25233924214) (lf 828744803935240200) (lf 25233924214) (lf 25233924214))) (node (node (lf 10403094675) (lf 123154362826848) (lf 10403094675) (lf 10403094675)) (node (lf 12282388627) (lf 100062404050998) (lf 12282388627) (lf 12282388627)) (node (lf 1531270608053633044) (lf 1130484879725854732) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3326231) (lf 6272568601973985820684) (lf 3326231) (lf 3326231))) (node (node (lf 10404224882845061103626) (lf 83569729404952) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 35738356244527) (lf 105561572573248) (lf 35738356244527) (lf 35738356244527)) (node (lf 9224371956382669815962) (lf 1130517866014703642) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293515) (lf 7305649325995941199894) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1597579) (lf 963864887586111532) (lf 111063023157322) (lf 1597579)) (node (lf 10847144907794593103878) (lf 1008900881645305900) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120453701) (lf 981896877409255500) (lf 44535120453701) (lf 44535120453701)) (node (lf 13503584176538449985582) (lf 1130525565012131902) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 253963) (lf 105562444988480) (lf 253963) (lf 253963)) (node (lf 4228259887) (lf 100060390441014) (lf 4228259887) (lf 4228259887)) (node (lf 14027448519) (lf 123152416669792) (lf 14027448519) (lf 14027448519)) (node (lf 1720444884563640382) (lf 828755799051681800) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 12147925139) (lf 9060679782) (lf 12147925139) (lf 12147925139)) (node (lf 30239992635415) (lf 116553870278714) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038939215151174) (lf 1103503963892465676) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3195179) (lf 909828289194442764) (lf 3195179) (lf 3195179))) (node (node (lf 1810573) (lf 963853889852588056) (lf 1810573) (lf 1810573)) (node (lf 105565935485086) (lf 981890278594658368) (lf 105565935485086) (lf 105565935485086)) (node (lf 69825498701911) (lf 1103496268921569316) (lf 69825498701911) (lf 69825498701911)) (node (lf 3277151) (lf 936831191771381782) (lf 3277151) (lf 3277151)))) (node (node (node (lf 10000343173) (lf 98965106786356) (lf 8191291226307494019142) (lf 10000343173)) (node (lf 12416589989) (lf 98960878813236) (lf 12416589989) (lf 12416589989)) (node (lf 58829979623499) (lf 963886876543598676) (lf 58829979623499) (lf 58829979623499)) (node (lf 679987) (lf 134703462678598) (lf 679987) (lf 679987))) (node (node (lf 1433735) (lf 9060532296) (lf 1433735) (lf 1433735)) (node (lf 16040452263) (lf 864791192469504054) (lf 16040452263) (lf 16040452263)) (node (lf 12396576851988690042896) (lf 1103458883646619656) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3449251) (lf 7674701293364533772296) (lf 3449251) (lf 3449251))) (node (node (lf 84023517438318590189256710) (lf 7527082313574408159256) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 135802505322647) (lf 1008922871206674490) (lf 135802505322647) (lf 135802505322647)) (node (lf 48934106603593) (lf 1130517865612050452) (lf 48934106603593) (lf 48934106603593)) (node (lf 3359035) (lf 6494001592850987663380) (lf 3359035) (lf 3359035))) (node (node (lf 14966579355) (lf 83571340296216) (lf 14966579355) (lf 14966579355)) (node (lf 9445602264933595545776) (lf 1008918473160097864) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1008928926708973726) (lf 134701315194918) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3309935) (lf 891802892078989348) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1368199) (lf 954863185621057590) (lf 1368199) (lf 1368199)) (node (lf 58827831894059) (lf 98964502806580) (lf 58827831894059) (lf 58827831894059)) (node (lf 5436448843) (lf 116556689096788) (lf 5436448843) (lf 5436448843)) (node (lf 9224480056518695862450) (lf 134706147213400) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14026940557) (lf 116557293273172) (lf 14026940557) (lf 14026940557)) (node (lf 1450157) (lf 954863183272247350) (lf 1450157) (lf 1450157)) (node (lf 14430150867) (lf 138001058430984) (lf 14430150867) (lf 14430150867)) (node (lf 3162383) (lf 8781650052977196253192) (lf 3162383) (lf 3162383))) (node (node (lf 48929945346057) (lf 981868287690752024) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953526425) (lf 6845923386) (lf 12953526425) (lf 12953526425)) (node (lf 53332287234073) (lf 1130514567211335702) (lf 53332287234073) (lf 53332287234073)) (node (lf 3227973) (lf 936849887495585812) (lf 3227973) (lf 3227973))) (node (node (lf 15101075601) (lf 94566456180780) (lf 15101075601) (lf 15101075601)) (node (lf 1613893) (lf 117655797940296) (lf 1613893) (lf 1613893)) (node (lf 1859683) (lf 138001058758704) (lf 1859683) (lf 1859683)) (node (lf 3383707) (lf 7674737338654227218470) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 77978150488493595035746308) (lf 83571944243224) (lf 909831590682116158) (lf 77978150488493595035746308)) (node (lf 55528894275619) (lf 954857686116761644) (lf 55528894275619) (lf 55528894275619)) (node (lf 56630687899719) (lf 8265096220299510841420) (lf 56630687899719) (lf 56630687899719)) (node (lf 876621) (lf 138002669437008) (lf 876621) (lf 876621))) (node (node (lf 9887797105876965343236) (lf 6711361547) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 97318390292645) (lf 1008905279289163828) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695823) (lf 1008926170010091610) (lf 1695823) (lf 1695823)) (node (lf 2105595) (lf 675614716802023432) (lf 2105595) (lf 2105595))) (node (node (lf 14161207443) (lf 123154362990688) (lf 14161207443) (lf 14161207443)) (node (lf 169328347856916) (lf 100062672502838) (lf 169328347856916) (lf 169328347856916)) (node (lf 1098999269653364932) (lf 1130494775330652172) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3277083) (lf 6493947545257412608012) (lf 3277083) (lf 3277083))) (node (node (lf 14698143899) (lf 7822338305145354944536) (lf 14698143899) (lf 14698143899)) (node (lf 34638576148527) (lf 918839883945574464) (lf 34638576148527) (lf 34638576148527)) (node (lf 1810651) (lf 1130534358689366042) (lf 1810651) (lf 1810651)) (node (lf 3244369) (lf 6494019608349008805910) (lf 3244369) (lf 3244369)))) (node (node (node (lf 7158066364012550996100) (lf 94564711235591) (lf 7305793463174249873470) (lf 7158066364012550996100)) (node (lf 12282355879) (lf 94565114347564) (lf 12282355879) (lf 12282355879)) (node (lf 44535120453641) (lf 1008918475173527628) (lf 44535120453641) (lf 44535120453641)) (node (lf 1958097) (lf 1103492972534120516) (lf 1958097) (lf 1958097))) (node (node (lf 647199) (lf 105562445217856) (lf 647199) (lf 647199)) (node (lf 7449468971) (lf 100062269489206) (lf 7449468971) (lf 7449468971)) (node (lf 14966972619) (lf 123153356243040) (lf 14966972619) (lf 14966972619)) (node (lf 17248821441) (lf 7305703361494888349704) (lf 17248821441) (lf 17248821441))) (node (node (lf 14295441557) (lf 9329115242) (lf 14295441557) (lf 14295441557)) (node (lf 11437512784544503578646) (lf 6711476282) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122609976631495) (lf 1130488178797658132) (lf 122609976631495) (lf 122609976631495)) (node (lf 3178801) (lf 7305793435686459179020) (lf 3178801) (lf 3178801))) (node (node (lf 2080595991) (lf 8265123213309972791320) (lf 2080595991) (lf 2080595991)) (node (lf 175926223028272) (lf 1008911876358930496) (lf 175926223028272) (lf 175926223028272)) (node (lf 69825364451407) (lf 1130525563267301412) (lf 69825364451407) (lf 69825364451407)) (node (lf 3408225) (lf 6493992588950267789338) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11074117765) (lf 1008905281637974068) (lf 999913472794493008) (lf 11074117765)) (node (lf 1515685) (lf 98963160514612) (lf 1515685) (lf 1515685)) (node (lf 99740291179273090748661770) (lf 981901275053113428) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2007251) (lf 1130534361642156102) (lf 2007251) (lf 2007251))) (node (node (lf 1695919) (lf 963882479503720524) (lf 1695919) (lf 1695919)) (node (lf 35737416622125) (lf 1008906378532159542) (lf 35737416622125) (lf 35737416622125)) (node (lf 14027448525) (lf 1103464381204840456) (lf 14027448525) (lf 14027448525)) (node (lf 3178761) (lf 7674728314962298044424) (lf 3178761) (lf 3178761))) (node (node (lf 118208171548823) (lf 810731502924365848) (lf 118208171548823) (lf 118208171548823)) (node (lf 9076626847213796245654) (lf 981902372551442490) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526963769431) (lf 1130488178931875862) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244351) (lf 7305658332095684329492) (lf 3244351) (lf 3244351))) (node (node (lf 1302681) (lf 819749694074175532) (lf 1302681) (lf 1302681)) (node (lf 5033746499) (lf 963886874261880904) (lf 5033746499) (lf 5033746499)) (node (lf 1843297) (lf 1130500274902138922) (lf 1843297) (lf 1843297)) (node (lf 3252619) (lf 828755801064947750) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9739988966106397196292) (lf 1008906381149601846) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 90068884532267570048622602) (lf 8265096207105371308084) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5436448837) (lf 981902373356781654) (lf 5436448837) (lf 5436448837)) (node (lf 8523817079) (lf 828739306377019400) (lf 8523817079) (lf 8523817079))) (node (node (lf 1450129) (lf 117654589980683) (lf 1450129) (lf 1450129)) (node (lf 1581233) (lf 8265105215404137693238) (lf 1581233) (lf 1581233)) (node (lf 14698602707) (lf 1130511267736879112) (lf 14698602707) (lf 14698602707)) (node (lf 3293455) (lf 6124985642184786214924) (lf 3293455) (lf 3293455))) (node (node (lf 101715094462613) (lf 864774696171208728) (lf 101715094462613) (lf 101715094462613)) (node (lf 1414164371814629418) (lf 7114375226) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 103972048106303450790821912) (lf 1130525562327777302) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3211591) (lf 7305793440084505690132) (lf 3211591) (lf 3211591))) (node (node (lf 2885984291) (lf 864785693166534700) (lf 2885984291) (lf 2885984291)) (node (lf 55531042054213) (lf 119853613269064) (lf 55531042054213) (lf 55531042054213)) (node (lf 7181459523) (lf 1103490772168654896) (lf 7181459523) (lf 7181459523)) (node (lf 3539327) (lf 1071947978161979430) (lf 3539327) (lf 3539327)))))) (node (node (node (node (node (lf 155653) (lf 117656804573195) (lf 882806693846089776) (lf 155653)) (node (lf 11208532131) (lf 1008900880974020652) (lf 11208532131) (lf 11208532131)) (node (lf 117111747289283) (lf 123152148201544) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029808136231) (lf 138000521166896) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 684626317392527492) (lf 100064887128118) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 94569476931722) (lf 8043744285419708792884) (lf 94569476931722) (lf 94569476931722)) (node (lf 121510062301387) (lf 1008923971121053782) (lf 121510062301387) (lf 121510062301387)) (node (lf 8523800663) (lf 828743704423596040) (lf 8523800663) (lf 8523800663))) (node (node (lf 1812111379) (lf 119853613269003) (lf 1812111379) (lf 1812111379)) (node (lf 3959873587) (lf 8265123229802647207990) (lf 3959873587) (lf 3959873587)) (node (lf 1744981) (lf 1130517864806744072) (lf 1744981) (lf 1744981)) (node (lf 3277077) (lf 7231790286609372577804) (lf 3277077) (lf 3277077))) (node (node (lf 12416393365) (lf 864774698452910104) (lf 12416393365) (lf 12416393365)) (node (lf 12953559213) (lf 954868679756546112) (lf 12953559213) (lf 12953559213)) (node (lf 122610379350219) (lf 1130500273828397082) (lf 122610379350219) (lf 122610379350219)) (node (lf 3408201) (lf 8191246162823429537812) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1597573) (lf 819749699509993516) (lf 107764488273988) (lf 1597573)) (node (lf 12148056227) (lf 963864886713696300) (lf 12148056227) (lf 12148056227)) (node (lf 98531217821735768226848774) (lf 8043744298613848326220) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1957999) (lf 138004682702958) (lf 1957999) (lf 1957999))) (node (node (lf 11610988677) (lf 7114014731) (lf 11610988677) (lf 11610988677)) (node (lf 792728653582860428) (lf 98963160858676) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5302214727) (lf 119855223963738) (lf 5302214727) (lf 5302214727)) (node (lf 2105533) (lf 828752500516749320) (lf 2105533) (lf 2105533))) (node (node (lf 46732801122323) (lf 6845923339) (lf 46732801122323) (lf 46732801122323)) (node (lf 103915996881045) (lf 105557948629050) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761367) (lf 1130507969470382092) (lf 1761367) (lf 1761367)) (node (lf 3162407) (lf 7305658327697637818380) (lf 3162407) (lf 3162407))) (node (node (lf 1548443) (lf 8265096191712208519192) (lf 1548443) (lf 1548443)) (node (lf 96114251527134608588390430) (lf 954868680964603968) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1810645) (lf 134702523777060) (lf 1810645) (lf 1810645)) (node (lf 3539285) (lf 999900282413105174) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4630585349) (lf 94567328989228) (lf 7674737355146901635140) (lf 4630585349)) (node (lf 1368229) (lf 94566456541228) (lf 1368229) (lf 1368229)) (node (lf 48933703852041) (lf 112157300408396) (lf 48933703852041) (lf 48933703852041)) (node (lf 17248690353) (lf 138001863344196) (lf 17248690353) (lf 17248690353))) (node (node (lf 1302673) (lf 105562176995392) (lf 1302673) (lf 1302673)) (node (lf 11879702695) (lf 864791188845625398) (lf 11879702695) (lf 11879702695)) (node (lf 8781650092566125297862) (lf 8456552548) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3227907) (lf 909828288926007304) (lf 3227907) (lf 3227907))) (node (node (lf 117110136283269) (lf 7822194189957278826520) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015777091735) (lf 954875276826345530) (lf 105015777091735) (lf 105015777091735)) (node (lf 1108007568553951430) (lf 134702523645972) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3391797) (lf 828744804740546580) (lf 3391797) (lf 3391797))) (node (node (lf 6375858207) (lf 83569729634328) (lf 6375858207) (lf 6375858207)) (node (lf 12953575609) (lf 105561170149440) (lf 12953575609) (lf 12953575609)) (node (lf 105785658223678075989245982) (lf 138001058676774) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3391845) (lf 6272640672762163413028) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1105927) (lf 98965107179572) (lf 1105927) (lf 1105927)) (node (lf 1515657) (lf 864790092957876276) (lf 1515657) (lf 1515657)) (node (lf 8043708269824413548682) (lf 1008922873220038740) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023603) (lf 1130534361910591562) (lf 2023603) (lf 2023603))) (node (node (lf 5435957261) (lf 963886877550231636) (lf 5435957261) (lf 5435957261)) (node (lf 1369129474381430800) (lf 7822338321638029361206) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 15101206673) (lf 1130493675550572552) (lf 15101206673) (lf 15101206673)) (node (lf 3326217) (lf 891787498916200456) (lf 3326217) (lf 3326217))) (node (node (lf 7895918115861830975622) (lf 7527091320773662916632) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101717107974297) (lf 1008926169741606970) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332287332425) (lf 1130500273559961622) (lf 53332287332425) (lf 53332287332425)) (node (lf 3408193) (lf 765693306419363860) (lf 3408193) (lf 3408193))) (node (node (lf 1253521) (lf 819749698637578284) (lf 1253521) (lf 1253521)) (node (lf 15235326147) (lf 116556286296136) (lf 15235326147) (lf 15235326147)) (node (lf 193520556769360) (lf 1130514568553513002) (lf 193520556769360) (lf 193520556769360)) (node (lf 3473785) (lf 909828290939273254) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 548871) (lf 864774700399067160) (lf 7305793455477668479024) (lf 548871)) (node (lf 11476983971) (lf 94566053642284) (lf 11476983971) (lf 11476983971)) (node (lf 112163408068740) (lf 7114358856) (lf 112163408068740) (lf 112163408068740)) (node (lf 13208400238163494748198) (lf 134702926594110) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 614411) (lf 112159514787898) (lf 614411) (lf 614411)) (node (lf 26941055131661) (lf 963869283418030132) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510062301381) (lf 117654858530902) (lf 121510062301381) (lf 121510062301381)) (node (lf 7986667575) (lf 666607517547266056) (lf 7986667575) (lf 7986667575))) (node (node (lf 3422773267) (lf 119855223881735) (lf 3422773267) (lf 3422773267)) (node (lf 12148170915) (lf 1008906379203444790) (lf 12148170915) (lf 12148170915)) (node (lf 1531272257522516036) (lf 1130525561388253192) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3227927) (lf 666609716570521612) (lf 3227927) (lf 3227927))) (node (node (lf 50029859659795) (lf 963853888912949272) (lf 50029859659795) (lf 50029859659795)) (node (lf 1548461) (lf 105559827742784) (lf 1548461) (lf 1548461)) (node (lf 9224371956933029675162) (lf 1130511268944838682) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162443) (lf 1071938082557329428) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1597575) (lf 918828891312324652) (lf 999907981276201030) (lf 1597575)) (node (lf 810742502000967812) (lf 981879284820557868) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 117661100425350) (lf 981896875664425036) (lf 117661100425350) (lf 117661100425350)) (node (lf 69826438324303) (lf 1130517868430622782) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 253969) (lf 9060728890) (lf 253969) (lf 253969)) (node (lf 1433647) (lf 98964100431924) (lf 1433647) (lf 1433647)) (node (lf 7449731143) (lf 119855224012890) (lf 7449731143) (lf 7449731143)) (node (lf 1153058959936684220) (lf 828753600028393480) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 10182836929063844724740) (lf 8456536071) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9002857885867424645268) (lf 105560230330426) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106488855) (lf 1130517865075179532) (lf 48934106488855) (lf 48934106488855)) (node (lf 3309863) (lf 7305703363693911605260) (lf 3309863) (lf 3309863))) (node (node (lf 1548437) (lf 954846691940007960) (lf 1548437) (lf 1548437)) (node (lf 864796144030826654) (lf 963875880085143616) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332690034767) (lf 1103490771363348516) (lf 53332690034767) (lf 53332690034767)) (node (lf 3342681) (lf 7674737329858134196246) (lf 3342681) (lf 3342681)))) (node (node (node (lf 2483200005) (lf 819754097288069172) (lf 999906875724726340) (lf 2483200005)) (node (lf 12416508041) (lf 7527091336166825705524) (lf 12416508041) (lf 12416508041)) (node (lf 1663051) (lf 8265105231896812109908) (lf 1663051) (lf 1663051)) (node (lf 974899) (lf 1130514570432561222) (lf 974899) (lf 974899))) (node (node (lf 1433739) (lf 119855827861576) (lf 1433739) (lf 1433739)) (node (lf 12819226795) (lf 864791190724673590) (lf 12819226795) (lf 12819226795)) (node (lf 53331750395977) (lf 8053932134) (lf 53331750395977) (lf 53331750395977)) (node (lf 3293443) (lf 1071957875511640072) (lf 3293443) (lf 3293443))) (node (node (lf 30238650343447) (lf 774702706844860440) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015642841255) (lf 112157300195386) (lf 105015642841255) (lf 105015642841255)) (node (lf 1108007568553853078) (lf 1103490770289606676) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3359031) (lf 7305649324896429572116) (lf 3359031) (lf 3359031))) (node (node (lf 1826975) (lf 83569998086168) (lf 1826975) (lf 1826975)) (node (lf 12953526449) (lf 105561572851776) (lf 12953526449) (lf 12953526449)) (node (lf 122610245099679) (lf 1130512369261789222) (lf 122610245099679) (lf 122610245099679)) (node (lf 3162479) (lf 7010555471708161441828) (lf 3162479) (lf 3162479)))) (node (node (node (lf 581639) (lf 100064618414134) (lf 581639) (lf 581639)) (node (lf 58827026571307) (lf 98962757976116) (lf 58827026571307) (lf 58827026571307)) (node (lf 981897982089117834) (lf 116556689080404) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1859795) (lf 1130534362313244752) (lf 1859795) (lf 1859795))) (node (node (lf 9731940489) (lf 116557293224020) (lf 9731940489) (lf 9731940489)) (node (lf 12953460911) (lf 918834386655871030) (lf 12953460911) (lf 12953460911)) (node (lf 6107603027) (lf 1103478674856214536) (lf 6107603027) (lf 6107603027)) (node (lf 3260685) (lf 8191291192222633558024) (lf 3260685) (lf 3260685))) (node (node (lf 1253401) (lf 819738703521300504) (lf 1253401) (lf 1253401)) (node (lf 12953526453) (lf 119855223881786) (lf 12953526453) (lf 12953526453)) (node (lf 48933972287513) (lf 1130511268676403222) (lf 48933972287513) (lf 48933972287513)) (node (lf 3547567) (lf 882806691967041556) (lf 3547567) (lf 3547567))) (node (node (lf 1843345) (lf 94564711350316) (lf 1843345) (lf 1843345)) (node (lf 14161633475) (lf 117654455763016) (lf 14161633475) (lf 14161633475)) (node (lf 15101305041) (lf 1130525563669954602) (lf 15101305041) (lf 15101305041)) (node (lf 3219847) (lf 1071957877524906022) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 286739) (lf 963853892201398296) (lf 936845485422542896) (lf 286739)) (node (lf 15235113123) (lf 918828890037256236) (lf 15235113123) (lf 15235113123)) (node (lf 1630279) (lf 8053932104) (lf 1630279) (lf 1630279)) (node (lf 61030076604459) (lf 138001998348358) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1663115) (lf 119856096297018) (lf 1663115) (lf 1663115)) (node (lf 3020251149) (lf 981883681524891700) (lf 3020251149) (lf 3020251149)) (node (lf 990906280989769868) (lf 117656200724566) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 206716307161176) (lf 7231799291609604079624) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14161191059) (lf 123154631262304) (lf 14161191059) (lf 14161191059)) (node (lf 1482805) (lf 100062672486454) (lf 1482805) (lf 1482805)) (node (lf 1531272257522401300) (lf 1130485979237498892) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3162395) (lf 7305586270103599759372) (lf 3162395) (lf 3162395))) (node (node (lf 10404368998033136959498) (lf 83569997840408) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 69823350956091) (lf 7896125303430559924288) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101305051) (lf 134700509888538) (lf 15101305051) (lf 15101305051)) (node (lf 3342667) (lf 738672808166719510) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1335443) (lf 981879286095626284) (lf 114361558040656) (lf 1335443)) (node (lf 10847144912193109417990) (lf 1008900882584829996) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 48933166964805) (lf 1008918473428697164) (lf 48933166964805) (lf 48933166964805)) (node (lf 13503584176538181550126) (lf 1130534361105285182) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 385035) (lf 954868683179196480) (lf 385035) (lf 385035)) (node (lf 7449485359) (lf 918834384642457654) (lf 7449485359) (lf 7449485359)) (node (lf 14966989007) (lf 123153356193888) (lf 14966989007) (lf 14966989007)) (node (lf 1720444884563509310) (lf 7305676339897124077576) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14295408787) (lf 9060728934) (lf 14295408787) (lf 14295408787)) (node (lf 34638307581975) (lf 117653516124218) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511432038939215151126) (lf 1130525561656688652) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3244331) (lf 936849886958714892) (lf 3244331) (lf 3244331))) (node (node (lf 12684796045) (lf 963853890255241240) (lf 12684796045) (lf 12684796045)) (node (lf 864796144030826654) (lf 981890278728876096) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 69825498701903) (lf 1130517866685792292) (lf 69825498701903) (lf 69825498701903)) (node (lf 3293535) (lf 999881586957287446) (lf 3293535) (lf 3293535)))) (node (node (node (lf 11074084997) (lf 918833289358835764) (lf 999907975236354118) (lf 11074084997)) (node (lf 11879620745) (lf 981883680853540916) (lf 11879620745) (lf 11879620745)) (node (lf 58829979639883) (lf 963886876946251860) (lf 58829979639883) (lf 58829979639883)) (node (lf 1666396739890462770) (lf 138001997561926) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1695879) (lf 9060565064) (lf 1695879) (lf 1695879)) (node (lf 16040583343) (lf 954863182198407222) (lf 16040583343) (lf 16040583343)) (node (lf 12396644407632502292496) (lf 1130480481410842632) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3514795) (lf 855758701897170952) (lf 3514795) (lf 3514795))) (node (node (lf 84023517546404981246148614) (lf 7822230218754297856024) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 7010591510958326464662) (lf 116554944118842) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426882133) (lf 134700107235348) (lf 66526426882133) (lf 66526426882133)) (node (lf 3391803) (lf 828753600833699860) (lf 3391803) (lf 3391803))) (node (node (lf 12819095703) (lf 810742497637990444) (lf 12819095703) (lf 12819095703)) (node (lf 1597507) (lf 112156897542216) (lf 1597507) (lf 1597507)) (node (lf 1008928926708908190) (lf 137999850078246) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3482023) (lf 936838888352776228) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1630343) (lf 954863185889493046) (lf 1630343) (lf 1630343)) (node (lf 58827831861283) (lf 7822338320538517733428) (lf 58827831861283) (lf 58827831861283)) (node (lf 44535388921869) (lf 116556689129556) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007253) (lf 138004682096728) (lf 2007253) (lf 2007253))) (node (node (lf 1187977) (lf 981902375571374166) (lf 1187977) (lf 1187977)) (node (lf 106114751766673) (lf 954863183674900534) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698586323) (lf 1103486371437723656) (lf 14698586323) (lf 14698586323)) (node (lf 3211535) (lf 5534689831825006821388) (lf 3211535) (lf 3211535))) (node (node (lf 48929945329673) (lf 83569595072536) (lf 48929945329673) (lf 48929945329673)) (node (lf 864792845495992472) (lf 7114358842) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 66526963769369) (lf 1130517865746268182) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260741) (lf 101165002588180) (lf 3260741) (lf 3260741))) (node (node (lf 1008911880251703440) (lf 7896071249239915102252) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 46734143692867) (lf 117656200593480) (lf 46734143692867) (lf 46734143692867)) (node (lf 6913040483) (lf 1130507971886301232) (lf 6913040483) (lf 6913040483)) (node (lf 3408255) (lf 891803991590617126) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1106053) (lf 83571944390680) (lf 936853188446388286) (lf 1106053)) (node (lf 55528894341157) (lf 954857687056285740) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630687883331) (lf 954875277900152908) (lf 56630687883331) (lf 56630687883331)) (node (lf 876589) (lf 16443179096) (lf 876589) (lf 876589))) (node (node (lf 81000834017446539126980612) (lf 9328951354) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390292621) (lf 1008905279691817012) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465227) (lf 1008926170144309338) (lf 5436465227) (lf 5436465227)) (node (lf 2056413) (lf 8191029983444245594120) (lf 2056413) (lf 2056413))) (node (node (lf 12013756563) (lf 123154631426144) (lf 12013756563) (lf 12013756563)) (node (lf 1387137825643986964) (lf 100064014680118) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1098999269653364884) (lf 1130496974353940492) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3293467) (lf 7010501415318493364236) (lf 3293467) (lf 3293467))) (node (node (lf 14698111123) (lf 8265060162915189489688) (lf 14698111123) (lf 14698111123)) (node (lf 69823216705591) (lf 918839884214009920) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101305045) (lf 1130494776941264932) (lf 15101305045) (lf 15101305045)) (node (lf 3293521) (lf 792716003695263766) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1089541) (lf 94567328940076) (lf 882809986475393086) (lf 1089541)) (node (lf 819750800901554310) (lf 94566053871660) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933166964745) (lf 112157031956556) (lf 48933166964745) (lf 48933166964745)) (node (lf 1958065) (lf 1130514570298343492) (lf 1958065) (lf 1958065))) (node (node (lf 647215) (lf 105560230330379) (lf 647215) (lf 647215)) (node (lf 4228243495) (lf 100062403706934) (lf 4228243495) (lf 4228243495)) (node (lf 16040714443) (lf 123153758896224) (lf 16040714443) (lf 16040714443)) (node (lf 3162371) (lf 792708307113869320) (lf 3162371) (lf 3162371))) (node (node (lf 117108257235077) (lf 9060728938) (lf 117108257235077) (lf 117108257235077)) (node (lf 11437512780695877238806) (lf 6845694010) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122609976631447) (lf 1103472078591655956) (lf 122609976631447) (lf 122609976631447)) (node (lf 3211569) (lf 891789697939456012) (lf 3211569) (lf 3211569))) (node (node (lf 4228112411) (lf 981868290106933272) (lf 4228112411) (lf 4228112411)) (node (lf 21475369022) (lf 1008911876761583680) (lf 21475369022) (lf 21475369022)) (node (lf 69825364451359) (lf 1130534359360454692) (lf 69825364451359) (lf 69825364451359)) (node (lf 3440993) (lf 828753601236353050) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13221601413) (lf 98962757812235) (lf 1071971067906162768) (lf 13221601413)) (node (lf 1351817) (lf 864790089333997620) (lf 1351817) (lf 1351817)) (node (lf 99740291233317385855918090) (lf 981901275455766612) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2007219) (lf 1130517869235929162) (lf 2007219) (lf 2007219))) (node (node (lf 7600842271574581133446) (lf 112156897542151) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 35737416605713) (lf 100062269603894) (lf 35737416605713) (lf 35737416605713)) (node (lf 15101206735) (lf 1130485978969063432) (lf 15101206735) (lf 15101206735)) (node (lf 3211529) (lf 882780299661443080) (lf 3211529) (lf 3211529))) (node (node (lf 118209782161559) (lf 810731503863889944) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653869361651826838) (lf 117654455763002) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348761) (lf 1103472078725873686) (lf 53332287348761) (lf 53332287348761)) (node (lf 3277119) (lf 7453232284685629177876) (lf 3277119) (lf 3277119))) (node (node (lf 1581215) (lf 819749695013699628) (lf 1581215) (lf 1581215)) (node (lf 5570617411) (lf 981901273039798344) (lf 5570617411) (lf 5570617411)) (node (lf 53332690018385) (lf 138001058709546) (lf 53332690018385) (lf 53332690018385)) (node (lf 3375481) (lf 828759099599880230) (lf 3375481) (lf 3375481)))) (node (node (node (lf 79791760533807327459983364) (lf 100064887078966) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 90068884532267569981440010) (lf 954862083760619572) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388872717) (lf 981902373625217110) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121147495) (lf 7305541231908302716936) (lf 8121147495) (lf 8121147495))) (node (node (lf 1712273) (lf 117656804851798) (lf 1712273) (lf 1712273)) (node (lf 1450129) (lf 963870382527004726) (lf 1450129) (lf 1450129)) (node (lf 14430134467) (lf 1103490769484300296) (lf 14430134467) (lf 14430134467)) (node (lf 3326223) (lf 6272559594774731063308) (lf 3326223) (lf 3326223))) (node (node (lf 10268893321) (lf 7822284261949826400280) (lf 10268893321) (lf 10268893321)) (node (lf 1414164371814629402) (lf 8456552506) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1794139) (lf 1130534358420930582) (lf 1794139) (lf 1794139)) (node (lf 3227975) (lf 7453367392674450538516) (lf 3227975) (lf 3227975))) (node (node (lf 6644080675) (lf 864785693569187884) (lf 6644080675) (lf 6644080675)) (node (lf 55531042086981) (lf 119853881704520) (lf 55531042086981) (lf 55531042086981)) (node (lf 15235301538) (lf 1130512369932877872) (lf 15235301538) (lf 15235301538)) (node (lf 83571943604235) (lf 7010555475006696325162) (lf 83571943604235) (lf 83571943604235)))))) (node (node (node (node (node (lf 286725) (lf 774702708119928856) (lf 891813893100847152) (lf 286725)) (node (lf 11476967587) (lf 94564711465004) (lf 11476967587) (lf 11476967587)) (node (lf 117111747289221) (lf 123152416637000) (lf 117111747289221) (lf 117111747289221)) (node (lf 65427854647335) (lf 1103503966308384816) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 106507) (lf 100064618807350) (lf 106507) (lf 106507)) (node (lf 95668988559498) (lf 8265105214304626065460) (lf 95668988559498) (lf 95668988559498)) (node (lf 114912724082829) (lf 1008923971389489238) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523800631) (lf 7231790284410349322248) (lf 8523800631) (lf 8523800631))) (node (node (lf 1812127763) (lf 119853881704455) (lf 1812127763) (lf 1812127763)) (node (lf 3959840803) (lf 981884781439172662) (lf 3959840803) (lf 3959840803)) (node (lf 48933972369429) (lf 134699301928968) (lf 48933972369429) (lf 48933972369429)) (node (lf 3326229) (lf 7305577262904345001996) (lf 3326229) (lf 3326229))) (node (node (lf 12416393353) (lf 864774699795087384) (lf 12416393353) (lf 12416393353)) (node (lf 1581245) (lf 963875879145504832) (lf 1581245) (lf 1581245)) (node (lf 122610245066955) (lf 134702523695130) (lf 122610245066955) (lf 122610245066955)) (node (lf 3424585) (lf 909808494495481876) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1138823) (lf 94561892663303) (lf 1071964475802632260) (lf 1138823)) (node (lf 12148121765) (lf 981879283478380588) (lf 12148121765) (lf 12148121765)) (node (lf 98531217821735768159698950) (lf 963882477154910284) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 69826438324327) (lf 1130511271360757822) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 13758734477) (lf 9329000506) (lf 13758734477) (lf 13758734477)) (node (lf 846773498580123788) (lf 98964100382772) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 6375989323) (lf 119853881802842) (lf 6375989323) (lf 6375989323)) (node (lf 2007261) (lf 7305649318299359805448) (lf 2007261) (lf 2007261))) (node (node (lf 29138736029701) (lf 9060679780) (lf 29138736029701) (lf 29138736029701)) (node (lf 9002857885867424759972) (lf 963875879145439290) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106587207) (lf 1130511268005314572) (lf 48934106587207) (lf 48934106587207)) (node (lf 3211559) (lf 7010528436916257636364) (lf 3211559) (lf 3211559))) (node (node (lf 1810587) (lf 954846690597830680) (lf 1810587) (lf 1810587)) (node (lf 96114251522628260181950494) (lf 954868681233039424) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1810637) (lf 138001058660388) (lf 1810637) (lf 1810637)) (node (lf 3359063) (lf 7305766419586253045782) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1409392645) (lf 94567060668460) (lf 891820484265033796) (lf 1409392645)) (node (lf 12416589991) (lf 94566053920812) (lf 12416589991) (lf 12416589991)) (node (lf 12101460473106039095364) (lf 112158239965260) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 140753461969072) (lf 1103503967650562116) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 1433745) (lf 112159246352456) (lf 1433745) (lf 1433745)) (node (lf 12819243183) (lf 7527136373262611120182) (lf 12819243183) (lf 12819243183)) (node (lf 1712209) (lf 8053932132) (lf 1712209) (lf 1712209)) (node (lf 3252619) (lf 936849886690279432) (lf 3252619) (lf 3252619))) (node (node (lf 7822230218758660702340) (lf 8043555118842196099096) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101717107859607) (lf 981896874993221690) (lf 101717107859607) (lf 101717107859607)) (node (lf 999917328870719638) (lf 138001058529300) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3424565) (lf 7305586274501646270484) (lf 3424565) (lf 3424565))) (node (node (lf 1302683) (lf 83569998069784) (lf 1302683) (lf 1302683)) (node (lf 12953575601) (lf 105561572802624) (lf 12953575601) (lf 12953575601)) (node (lf 123710025195735) (lf 1130507971215212582) (lf 123710025195735) (lf 123710025195735)) (node (lf 3359079) (lf 828753601907441700) (lf 3359079) (lf 3359079)))) (node (node (node (lf 73735) (lf 98965375615028) (lf 73735) (lf 73735)) (node (lf 828759099600830600) (lf 954862082686779444) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 927853687049044106) (lf 116555078467668) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056419) (lf 134704133767248) (lf 2056419) (lf 2056419))) (node (node (lf 3288473609) (lf 1008922873824018516) (lf 3288473609) (lf 3288473609)) (node (lf 1369129474381414416) (lf 7896125297933001785398) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1008921229322190992) (lf 1103473177297993736) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3178765) (lf 8191246156226359771144) (lf 3178765) (lf 3178765))) (node (node (lf 7896026202252887867526) (lf 7822239225953552613400) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953526455) (lf 119853479051322) (lf 12953526455) (lf 12953526455)) (node (lf 66526963769429) (lf 134702523662358) (lf 66526963769429) (lf 66526963769429)) (node (lf 3440961) (lf 7231916391796985692180) (lf 3440961) (lf 3440961))) (node (node (lf 1581209) (lf 94562832302124) (lf 1581209) (lf 1581209)) (node (lf 13624729795) (lf 116556688949320) (lf 13624729795) (lf 13624729795)) (node (lf 123710025212113) (lf 1130517867088445482) (lf 123710025212113) (lf 123710025212113)) (node (lf 3506553) (lf 936849888703545382) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 155659) (lf 83571943997464) (lf 882802289893998640) (lf 155659)) (node (lf 12013854883) (lf 8043699245025388494892) (lf 12013854883) (lf 12013854883)) (node (lf 116561454579844) (lf 8053882952) (lf 116561454579844) (lf 116561454579844)) (node (lf 7449960523) (lf 138001461477438) (lf 7449960523) (lf 7449960523))) (node (node (lf 1155211) (lf 116557561364538) (lf 1155211) (lf 1155211)) (node (lf 3288703019) (lf 963869284357554228) (lf 3288703019) (lf 3288703019)) (node (lf 114912724033677) (lf 117655798054998) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577650871) (lf 8191020976244990836744) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570256915) (lf 119855828156506) (lf 5570256915) (lf 5570256915)) (node (lf 12148170899) (lf 1008906380142968886) (lf 12148170899) (lf 12148170899)) (node (lf 1531272257522515988) (lf 1130534357481406472) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3277079) (lf 8191020978444014092300) (lf 3277079) (lf 3277079))) (node (node (lf 50031738740763) (lf 1008889885857742872) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564735) (lf 105560230395968) (lf 1564735) (lf 1564735)) (node (lf 9224371956933029609626) (lf 1130512368456482842) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195211) (lf 693636811892932630) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1204363) (lf 954857688331354156) (lf 1071965575314260038) (lf 1204363)) (node (lf 1368103) (lf 981879285223211052) (lf 1368103) (lf 1368103)) (node (lf 117661570228358) (lf 981896876067078220) (lf 117661570228358) (lf 117661570228358)) (node (lf 69826438291535) (lf 134702925807678) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 385041) (lf 9329164346) (lf 385041) (lf 385041)) (node (lf 3288719403) (lf 98964503085108) (lf 3288719403) (lf 3288719403)) (node (lf 7449862223) (lf 119855224127578) (lf 7449862223) (lf 7449862223)) (node (lf 69826438225983) (lf 7305658325498614562824) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10182981044251920580612) (lf 7114375175) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1499191) (lf 105561169854522) (lf 1499191) (lf 1499191)) (node (lf 47834326425623) (lf 134699570364428) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326247) (lf 855785093665898508) (lf 3326247) (lf 3326247))) (node (node (lf 1810581) (lf 8043744270026546003992) (lf 1810581) (lf 1810581)) (node (lf 105565935550638) (lf 963875880219361344) (lf 105565935550638) (lf 105565935550638)) (node (lf 69825498701915) (lf 1130512369127571492) (lf 69825498701915) (lf 69825498701915)) (node (lf 3391835) (lf 891795195497594902) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630683653) (lf 98965106671668) (lf 1071964470836396100) (lf 4630683653)) (node (lf 1515687) (lf 819754094939258932) (lf 1515687) (lf 1515687)) (node (lf 50033081294923) (lf 963886875201421396) (lf 50033081294923) (lf 50033081294923)) (node (lf 811091) (lf 1103496271203270726) (lf 811091) (lf 811091))) (node (node (lf 1695883) (lf 123154362794056) (lf 1695883) (lf 1695883)) (node (lf 16040452267) (lf 864791191127326774) (lf 16040452267) (lf 16040452267)) (node (lf 53331750363153) (lf 8456700006) (lf 53331750363153) (lf 53331750363153)) (node (lf 3318163) (lf 7231979435594699227144) (lf 3318163) (lf 3318163))) (node (node (lf 47832447000599) (lf 774702707247513624) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015642841239) (lf 112158642372666) (lf 105015642841239) (lf 105015642841239)) (node (lf 9076798001593970114710) (lf 1130512368053829652) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3424567) (lf 738671708655091732) (lf 3424567) (lf 3424567))) (node (node (lf 10671579287) (lf 83570937610264) (lf 10671579287) (lf 10671579287)) (node (lf 17248559289) (lf 105561572966464) (lf 17248559289) (lf 17248559289)) (node (lf 1008928926708973774) (lf 1130514568285077542) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3244399) (lf 101166076330020) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1122439) (lf 100064886849590) (lf 1122439) (lf 1122439)) (node (lf 58826892337187) (lf 98963160629300) (lf 58826892337187) (lf 58826892337187)) (node (lf 1679437) (lf 116555346919508) (lf 1679437) (lf 1679437)) (node (lf 1859763) (lf 134705073340504) (lf 1859763) (lf 1859763))) (node (node (lf 1187981) (lf 116557561659476) (lf 1187981) (lf 1187981)) (node (lf 1450159) (lf 918834387998048310) (lf 1450159) (lf 1450159)) (node (lf 6107619411) (lf 1130500272620437512) (lf 6107619411) (lf 6107619411)) (node (lf 3293453) (lf 999873890375893000) (lf 3293453) (lf 3293453))) (node (node (lf 13745439023113) (lf 864774695634288664) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288703129) (lf 123152013983802) (lf 106115288703129) (lf 106115288703129)) (node (lf 66526426865689) (lf 1103490770423824406) (lf 66526426865689) (lf 66526426865689)) (node (lf 3178821) (lf 891813891221798932) (lf 3178821) (lf 3178821))) (node (node (lf 1843393) (lf 94564845568044) (lf 1843393) (lf 1843393)) (node (lf 15235375299) (lf 117654589980744) (lf 15235375299) (lf 15235375299)) (node (lf 17248821457) (lf 1130534359763107882) (lf 17248821457) (lf 17248821457)) (node (lf 3416479) (lf 7305793449980110340134) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548883) (lf 981868290979348504) (lf 999895880608448560) (lf 548883)) (node (lf 8338730055520019054755) (lf 8265096202707324796972) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 47833655337027) (lf 8456585288) (lf 47833655337027) (lf 47833655337027)) (node (lf 58830516477995) (lf 138002266783818) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1155085) (lf 123154362794042) (lf 1155085) (lf 1155085)) (node (lf 26941055082509) (lf 981883681927544884) (lf 26941055082509) (lf 26941055082509)) (node (lf 990904631520952460) (lf 117655798104150) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 25233924184) (lf 7305586267904576503816) (lf 25233924184) (lf 25233924184))) (node (node (lf 10403111059) (lf 123154362843232) (lf 10403111059) (lf 10403111059)) (node (lf 29140480991253) (lf 100063612010550) (lf 29140480991253) (lf 29140480991253)) (node (lf 117112149942421) (lf 1130488178260787212) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195163) (lf 675616915825278988) (lf 3195163) (lf 3195163))) (node (node (lf 10404369013426501148682) (lf 83570937364504) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 69823350956087) (lf 8265060184905422045248) (lf 69823350956087) (lf 69823350956087)) (node (lf 14832853205) (lf 137999044771866) (lf 14832853205) (lf 14832853205)) (node (lf 3178833) (lf 828753600967917590) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1597587) (lf 1008900883591462956) (lf 122058139484248) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 1008900882987483180) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 40136939708425) (lf 1008918473831350348) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040706222) (lf 1103490773510832196) (lf 16040706222) (lf 16040706222))) (node (node (lf 253959) (lf 954868683447631936) (lf 253959) (lf 253959)) (node (lf 3154468903) (lf 963870381587251254) (lf 3154468903) (lf 3154468903)) (node (lf 16040730831) (lf 123153758847072) (lf 16040730831) (lf 16040730831)) (node (lf 2105569) (lf 765686709349597192) (lf 2105569) (lf 2105569))) (node (node (lf 117110136283283) (lf 8456552459) (lf 117110136283283) (lf 117110136283283)) (node (lf 65424633159703) (lf 119852807815226) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511405016791359471638) (lf 1130534357749841932) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3260715) (lf 101164465717260) (lf 3260715) (lf 3260715))) (node (node (lf 990895282450497676) (lf 963853891194765336) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 105015575691422) (lf 981890278997311552) (lf 105015575691422) (lf 105015575691422)) (node (lf 52232909938767) (lf 134701180977188) (lf 52232909938767) (lf 52232909938767)) (node (lf 3318163) (lf 1071939182068957206) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221568645) (lf 954862086109429812) (lf 999910174259609674) (lf 13221568645)) (node (lf 1450149) (lf 98962757861428) (lf 1450149) (lf 1450149)) (node (lf 58829979607107) (lf 8265123246295321624660) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023669) (lf 1103503967784779846) (lf 2023669) (lf 2023669))) (node (node (lf 1433759) (lf 9060679752) (lf 1433759) (lf 1433759)) (node (lf 8781505959783715651750) (lf 963870381587365942) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12396644407632502259728) (lf 1103463281693196296) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3547567) (lf 8191210127429340741640) (lf 3547567) (lf 3547567))) (node (node (lf 84023517546408279848181766) (lf 8264952076524132401176) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9076653869361651925158) (lf 116555346772026) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106603545) (lf 1130525562193559572) (lf 48934106603545) (lf 48934106603545)) (node (lf 3440955) (lf 7010510426915794632724) (lf 3440955) (lf 3440955))) (node (node (lf 14966579351) (lf 810742498040643628) (lf 14966579351) (lf 14966579351)) (node (lf 4765294659) (lf 112157300195400) (lf 4765294659) (lf 4765294659)) (node (lf 1008928926440472734) (lf 1130525563401519142) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3359091) (lf 999889283538681892) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1122313) (lf 963870384875814966) (lf 1122313) (lf 1122313)) (node (lf 90067113590792198824411146) (lf 918833286741590068) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 42336231399437) (lf 116556689244244) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007221) (lf 1130534363252768862) (lf 2007221) (lf 2007221))) (node (node (lf 11879456905) (lf 1008923973335646294) (lf 11879456905) (lf 11879456905)) (node (lf 12953460909) (lf 954863184614424630) (lf 12953460909) (lf 12953460909)) (node (lf 14295916739) (lf 1130507969201946632) (lf 14295916739) (lf 14295916739)) (node (lf 3244303) (lf 5682263784414951669772) (lf 3244303) (lf 3244303))) (node (node (lf 10268893333) (lf 83569997725720) (lf 10268893333) (lf 10268893333)) (node (lf 34638576115755) (lf 8053882938) (lf 34638576115755) (lf 34638576115755)) (node (lf 66526426767385) (lf 134700241453078) (lf 66526426767385) (lf 66526426767385)) (node (lf 3342661) (lf 1071957876316946452) (lf 3342661) (lf 3342661))) (node (node (lf 1335331) (lf 8043645201829859950636) (lf 1335331) (lf 1335331)) (node (lf 46734412161093) (lf 1008926169741606984) (lf 46734412161093) (lf 46734412161093)) (node (lf 7181475939) (lf 1103489672657010736) (lf 7181475939) (lf 7181475939)) (node (lf 3441023) (lf 936839987864404006) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1138821) (lf 83572212826136) (lf 104465953390654) (lf 1138821)) (node (lf 10773132750418740527108) (lf 963864884968865836) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 98530627489893313900199942) (lf 954875278302806092) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 827469) (lf 16845832280) (lf 827469) (lf 827469))) (node (node (lf 9887797121270329483274) (lf 9060532282) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 95119232770189) (lf 1008905280631341108) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465223) (lf 1008926171352268890) (lf 5436465223) (lf 5436465223)) (node (lf 2056381) (lf 828747002958528520) (lf 2056381) (lf 2056381))) (node (node (lf 7748434236364146507923) (lf 123154363039840) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 169328347742228) (lf 100063612059702) (lf 169328347742228) (lf 169328347742228)) (node (lf 1098995421161226388) (lf 1130500272888872972) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3326235) (lf 7305649320498383061004) (lf 3326235) (lf 3326235))) (node (node (lf 981871590588432522) (lf 918817893578801176) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 69823216705567) (lf 918839885556187200) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101305037) (lf 1130496975964553252) (lf 15101305037) (lf 15101305037)) (node (lf 3342673) (lf 855785094336987158) (lf 3342673) (lf 3342673)))) (node (node (node (lf 872488965) (lf 94567328956460) (lf 7674737351848366751806) (lf 872488965)) (node (lf 11879637157) (lf 94566456524844) (lf 11879637157) (lf 11879637157)) (node (lf 48933703852101) (lf 112157300392012) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040730801) (lf 1103496271069052996) (lf 16040730801) (lf 16040730801))) (node (node (lf 81605370723245044590002182) (lf 105562445267008) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468967) (lf 100062672142390) (lf 7449468967) (lf 7449468967)) (node (lf 14966972615) (lf 123153759010912) (lf 14966972615) (lf 14966972615)) (node (lf 3187075) (lf 855785093397463048) (lf 3187075) (lf 3187075))) (node (node (lf 117110136316053) (lf 9329164394) (lf 117110136316053) (lf 117110136316053)) (node (lf 101717107957927) (lf 7114129466) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804653068487) (lf 1130494775867523092) (lf 135804653068487) (lf 135804653068487)) (node (lf 3244337) (lf 999876089399148556) (lf 3244337) (lf 3244337))) (node (node (lf 6375596059) (lf 1008889886126374936) (lf 6375596059) (lf 6375596059)) (node (lf 21475369008) (lf 1008911877701107776) (lf 21475369008) (lf 21475369008)) (node (lf 105784551419033653416149022) (lf 1130496976098770982) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3490145) (lf 101165405241370) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11074183301) (lf 98965107032116) (lf 11074183301) (lf 11074183301)) (node (lf 12416589961) (lf 864790091213045812) (lf 12416589961) (lf 12416589961)) (node (lf 99740291233317385788735498) (lf 1008922871475208276) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056439) (lf 134703731114058) (lf 2056439) (lf 2056439))) (node (node (lf 1187857) (lf 112159514984524) (lf 1187857) (lf 1187857)) (node (lf 11215908654132681342992) (lf 100062672257078) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15101206733) (lf 1103466580228128776) (lf 15101206733) (lf 15101206733)) (node (lf 3227913) (lf 8191237149027105013768) (lf 3227913) (lf 3227913))) (node (node (lf 118209782145171) (lf 810731504266543128) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653868811560468630) (lf 117654589980730) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426882121) (lf 1130493676490096662) (lf 66526426882121) (lf 66526426882121)) (node (lf 3309887) (lf 8781397857995132813332) (lf 3309887) (lf 3309887))) (node (node (lf 1843359) (lf 8043600165833586163756) (lf 1843359) (lf 1843359)) (node (lf 13356277955) (lf 1008922871206674504) (lf 13356277955) (lf 13356277955)) (node (lf 1585320401457315920) (lf 1130507971483648042) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3408249) (lf 855785095410728998) (lf 3408249) (lf 3408249)))) (node (node (node (lf 9740205138888510980100) (lf 100064618659894) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 783720904639398026) (lf 954862084163272756) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436448781) (lf 981902374564741206) (lf 5436448781) (lf 5436448781)) (node (lf 8121147479) (lf 630578720528236552) (lf 8121147479) (lf 8121147479))) (node (node (lf 14027202705) (lf 117656804900950) (lf 14027202705) (lf 14027202705)) (node (lf 3691421747) (lf 963870382929657910) (lf 3691421747) (lf 3691421747)) (node (lf 14430134419) (lf 1130512367248523272) (lf 14430134419) (lf 14430134419)) (node (lf 3178773) (lf 6493920523659648335884) (lf 3178773) (lf 3178773))) (node (node (lf 12416393367) (lf 8265006119719660945432) (lf 12416393367) (lf 12416393367)) (node (lf 1414164371814563866) (lf 8053932090) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 52232909905947) (lf 1130493676758532122) (lf 52232909905947) (lf 52232909905947)) (node (lf 3260743) (lf 8781532965983954173972) (lf 3260743) (lf 3260743))) (node (node (lf 2886000675) (lf 954857684640268332) (lf 2886000675) (lf 2886000675)) (node (lf 97926090784102505085681668) (lf 119854821228616) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6778560549) (lf 1130514568956166192) (lf 6778560549) (lf 6778560549)) (node (lf 100064618266635) (lf 855785095679164458) (lf 100064618266635) (lf 100064618266635)))))) (node (node (node (node (node (lf 548869) (lf 819738704125280280) (lf 936849889374634032) (lf 548869)) (node (lf 12013838499) (lf 94564845682732) (lf 12013838499) (lf 12013838499)) (node (lf 116561924366530) (lf 123153356161096) (lf 116561924366530) (lf 116561924366530)) (node (lf 13208400242012121219142) (lf 1130525564072607792) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 221195) (lf 100064887242806) (lf 221195) (lf 221195)) (node (lf 1417261) (lf 963869283015376948) (lf 1417261) (lf 1417261)) (node (lf 121509793849541) (lf 1008923972329013334) (lf 121509793849541) (lf 121509793849541)) (node (lf 7986798679) (lf 7305577260705321746440) (lf 7986798679) (lf 7986798679))) (node (node (lf 3422740499) (lf 119856096428122) (lf 3422740499) (lf 3422740499)) (node (lf 3959840787) (lf 981884782781349942) (lf 3959840787) (lf 3959840787)) (node (lf 46734814781461) (lf 137997836812296) (lf 46734814781461) (lf 46734814781461)) (node (lf 3162391) (lf 7453151215494289850380) (lf 3162391) (lf 3162391))) (node (node (lf 828746454143238280) (lf 918817891968155672) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12685058221) (lf 981890277923422272) (lf 12685058221) (lf 12685058221)) (node (lf 122610245001371) (lf 138001058578458) (lf 122610245001371) (lf 122610245001371)) (node (lf 3457353) (lf 936830092259754004) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1204359) (lf 94567328596012) (lf 936857586492899398) (lf 1204359)) (node (lf 11611185285) (lf 981879283612598316) (lf 11611185285) (lf 11611185285)) (node (lf 963883583311200390) (lf 963882477289128012) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 61030076833871) (lf 1130512370872401982) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 7527046280383705464964) (lf 9060679738) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 846771849111306380) (lf 98964503035956) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7449731147) (lf 119855223980122) (lf 7449731147) (lf 7449731147)) (node (lf 2007229) (lf 7674584199774221926408) (lf 2007229) (lf 2007229))) (node (node (lf 46732801155093) (lf 8053882891) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424759956) (lf 981890277923356730) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 52232775721031) (lf 1130512367516958732) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227943) (lf 828759097855049740) (lf 3227943) (lf 3227943))) (node (node (lf 10403094669) (lf 954846690732048408) (lf 10403094669) (lf 10403094669)) (node (lf 106115691372719) (lf 954868682172563520) (lf 106115691372719) (lf 106115691372719)) (node (lf 1826911) (lf 1130507971080994852) (lf 1826911) (lf 1826911)) (node (lf 3490135) (lf 7305793441184017317910) (lf 3490135) (lf 3490135)))) (node (node (node (lf 2483134469) (lf 94567329103916) (lf 8191246189211708604484) (lf 2483134469)) (node (lf 11879637129) (lf 94566456573996) (lf 11879637129) (lf 11879637129)) (node (lf 12101460469257547055112) (lf 112158642618444) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 974947) (lf 1130525565414785092) (lf 974947) (lf 974947))) (node (node (lf 1695889) (lf 116557292929096) (lf 1695889) (lf 1695889)) (node (lf 16040468655) (lf 7896071254737473241142) (lf 16040468655) (lf 16040468655)) (node (lf 44535523156041) (lf 8456585316) (lf 44535523156041) (lf 44535523156041)) (node (lf 3260675) (lf 101164197281800) (lf 3260675) (lf 3260675))) (node (node (lf 1237015) (lf 774702705502683160) (lf 1237015) (lf 1237015)) (node (lf 135802102669479) (lf 112156897542202) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568553951382) (lf 1130507970007253012) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3506485) (lf 675621313871790100) (lf 3506485) (lf 3506485))) (node (node (lf 1302679) (lf 83570937593880) (lf 1302679) (lf 1302679)) (node (lf 17248559295) (lf 105560230641728) (lf 17248559295) (lf 17248559295)) (node (lf 123710025162959) (lf 1130511269750145062) (lf 123710025162959) (lf 123710025162959)) (node (lf 3408231) (lf 7305658340891777351716) (lf 3408231) (lf 3408231)))) (node (node (node (lf 188423) (lf 98965107228724) (lf 188423) (lf 188423)) (node (lf 1400875) (lf 963869282075738164) (lf 1400875) (lf 1400875)) (node (lf 981897982156300426) (lf 116555346903124) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2056403) (lf 138002668650576) (lf 2056403) (lf 2056403))) (node (node (lf 5435957257) (lf 116557561495636) (lf 5435957257) (lf 5435957257)) (node (lf 106114751783085) (lf 8043699250522946633782) (lf 106114751783085) (lf 106114751783085)) (node (lf 1728595) (lf 1130494775062216712) (lf 1728595) (lf 1728595)) (node (lf 3195149) (lf 909801897425715208) (lf 3195149) (lf 3195149))) (node (node (lf 7896026205551489900678) (lf 819738701776470040) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 106115288719513) (lf 119853613269050) (lf 106115288719513) (lf 106115288719513)) (node (lf 53332287332377) (lf 138001058545686) (lf 53332287332377) (lf 53332287332377)) (node (lf 3506497) (lf 7305703368091958116372) (lf 3506497) (lf 3506497))) (node (node (lf 1843353) (lf 918828887084318764) (lf 1843353) (lf 1843353)) (node (lf 14161600707) (lf 981902372551442504) (lf 14161600707) (lf 14161600707)) (node (lf 15101321425) (lf 134701583630378) (lf 15101321425) (lf 15101321425)) (node (lf 3539321) (lf 101166210547750) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 286731) (lf 83572212432920) (lf 7674737344151785357360) (lf 286731)) (node (lf 15235080355) (lf 918828888695078956) (lf 15235080355) (lf 15235080355)) (node (lf 954875284410613892) (lf 8456536136) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7449960491) (lf 134703329247300) (lf 7449960491) (lf 7449960491))) (node (node (lf 1269899) (lf 117656804573242) (lf 1269899) (lf 1269899)) (node (lf 24741897609229) (lf 963869284760207412) (lf 24741897609229) (lf 24741897609229)) (node (lf 990906280989769924) (lf 117656200708182) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 206716307161176) (lf 8781316786604770230280) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10134659219) (lf 119856096591962) (lf 10134659219) (lf 10134659219)) (node (lf 12282388643) (lf 1008906380545622070) (lf 12282388643) (lf 12282388643)) (node (lf 12544182333624451366932) (lf 1103463281961631756) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3293463) (lf 8781316788803793485836) (lf 3293463) (lf 3293463))) (node (node (lf 50031738707987) (lf 83569595187224) (lf 50031738707987) (lf 50031738707987)) (node (lf 35738356244535) (lf 105561169920064) (lf 35738356244535) (lf 35738356244535)) (node (lf 9224362949183415074970) (lf 1130514567479771162) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3244363) (lf 6272631657866327261206) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1335435) (lf 963864887317676076) (lf 936859785516154954) (lf 1335435)) (node (lf 10846928735012479320070) (lf 1008900881242652716) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 963883583311200390) (lf 981896877006602316) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13503516619794991923246) (lf 138001460691006) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 647185) (lf 105562176553024) (lf 647185) (lf 647185)) (node (lf 3288719399) (lf 864791188308705334) (lf 3288719399) (lf 3288719399)) (node (lf 14027448523) (lf 123152148234336) (lf 14027448523) (lf 14027448523)) (node (lf 1720444884563640414) (lf 747672310840082440) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 117108257235091) (lf 7114375179) (lf 117108257235091) (lf 117108257235091)) (node (lf 34638307680295) (lf 105561572507706) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232641372183) (lf 137998105247756) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162411) (lf 882806691430170636) (lf 3162411) (lf 3162411))) (node (node (lf 1548429) (lf 8265105198911463276568) (lf 1548429) (lf 1548429)) (node (lf 105565935550622) (lf 963875880487796800) (lf 105565935550622) (lf 105565935550622)) (node (lf 53332690034719) (lf 1130514568150859812) (lf 53332690034719) (lf 53332690034719)) (node (lf 3211615) (lf 909809594007109654) (lf 3211615) (lf 3211615)))) (node (node (node (lf 9463472261) (lf 98965375107124) (lf 936857580050448454) (lf 9463472261)) (node (lf 1368201) (lf 819754095341912116) (lf 1368201) (lf 1368201)) (node (lf 50032947060803) (lf 963886875604074580) (lf 50032947060803) (lf 50032947060803)) (node (lf 811059) (lf 1130517868967493702) (lf 811059) (lf 811059))) (node (node (lf 1302663) (lf 9060515912) (lf 1302663) (lf 1302663)) (node (lf 12819226791) (lf 864791192066850870) (lf 12819226791) (lf 12819226791)) (node (lf 101553310987325458780586000) (lf 8456700010) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3350935) (lf 7305766411889671651336) (lf 3350935) (lf 3350935))) (node (node (lf 84022336846697872777953286) (lf 810731500642664472) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015642742935) (lf 981901273039798330) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287348821) (lf 1130514567077117972) (lf 53332287348821) (lf 53332287348821)) (node (lf 3522871) (lf 6272640663966070390804) (lf 3522871) (lf 3522871))) (node (node (lf 12819095707) (lf 83570937643032) (lf 12819095707) (lf 12819095707)) (node (lf 17248559281) (lf 954875276826345544) (lf 17248559281) (lf 17248559281)) (node (lf 8265145767599913156766) (lf 1130517866820010022) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3285391) (lf 7674737337554715590692) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1237127) (lf 918834388870463542) (lf 1237127) (lf 1237127)) (node (lf 58827831877675) (lf 98964100153396) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388921925) (lf 116556286443604) (lf 44535388921925) (lf 44535388921925)) (node (lf 1728691) (lf 138003608223832) (lf 1728691) (lf 1728691))) (node (node (lf 11879456909) (lf 116556688949255) (lf 11879456909) (lf 11879456909)) (node (lf 12953460909) (lf 8265096208204882935862) (lf 12953460909) (lf 12953460909)) (node (lf 5839151171) (lf 134702523547656) (lf 5839151171) (lf 5839151171)) (node (lf 3326221) (lf 1071931485487562760) (lf 3326221) (lf 3326221))) (node (node (lf 48929945346069) (lf 83567716024344) (lf 48929945346069) (lf 48929945346069)) (node (lf 12416622745) (lf 123152416636986) (lf 12416622745) (lf 12416622745)) (node (lf 66526963769417) (lf 1130512368188047382) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195205) (lf 909828289731313684) (lf 3195205) (lf 3195205))) (node (node (lf 15101075609) (lf 94565114003500) (lf 15101075609) (lf 15101075609)) (node (lf 8338874188302428700867) (lf 117654858416200) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1153045214564942032) (lf 134702523875376) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3359103) (lf 882796792335859750) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 548899) (lf 1008889888475185176) (lf 891817192172601406) (lf 548899)) (node (lf 1351717) (lf 954857685714108460) (lf 1351717) (lf 1351717)) (node (lf 56629748359235) (lf 8456699976) (lf 56629748359235) (lf 56629748359235)) (node (lf 876645) (lf 134704134553680) (lf 876645) (lf 876645))) (node (node (lf 9887652990688889487364) (lf 123154631229498) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3288703013) (lf 981883683269722164) (lf 3288703013) (lf 3288703013)) (node (lf 990906280989720716) (lf 117656200872022) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2056411) (lf 7674521149379438624776) (lf 2056411) (lf 2056411))) (node (node (lf 12013723795) (lf 123154362876000) (lf 12013723795) (lf 12013723795)) (node (lf 169328347856932) (lf 100064014663734) (lf 169328347856932) (lf 169328347856932)) (node (lf 121510330671253) (lf 1130493675819008012) (lf 121510330671253) (lf 121510330671253)) (node (lf 3244315) (lf 6051225687487578062860) (lf 3244315) (lf 3244315))) (node (node (lf 85232590957989897410068490) (lf 83571340017688) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823350956079) (lf 918839883811356736) (lf 69823350956079) (lf 69823350956079)) (node (lf 14832853197) (lf 1130525562596212762) (lf 14832853197) (lf 14832853197)) (node (lf 3211601) (lf 747680007421476886) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1597603) (lf 1008900883859898412) (lf 130854232637528) (lf 1597603)) (node (lf 12282290339) (lf 94564845912108) (lf 12282290339) (lf 12282290339)) (node (lf 48933703852103) (lf 1008918474770874444) (lf 48933703852103) (lf 48933703852103)) (node (lf 2105583) (lf 1130512371275055172) (lf 2105583) (lf 2105583))) (node (node (lf 385055) (lf 963875882433953856) (lf 385055) (lf 385055)) (node (lf 4228243499) (lf 981884780365168694) (lf 4228243499) (lf 4228243499)) (node (lf 13893198023) (lf 123153758863456) (lf 13893198023) (lf 13893198023)) (node (lf 2105537) (lf 828759097586614280) (lf 2105537) (lf 2105537))) (node (node (lf 12147957909) (lf 8053932043) (lf 12147957909) (lf 12147957909)) (node (lf 11437512784544503578662) (lf 123151745351738) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 103367511432038939215052822) (lf 1130485979774369812) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3309867) (lf 7305766414088694906892) (lf 3309867) (lf 3309867))) (node (node (lf 1302559) (lf 963853891597418520) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 981890280339488832) (lf 1581121) (lf 1581121)) (node (lf 69825364451415) (lf 1103503965503078436) (lf 69825364451415) (lf 69825364451415)) (node (lf 3342687) (lf 6272631660065350516762) (lf 3342687) (lf 3342687)))) (node (node (node (lf 10000375941) (lf 963869285364187188) (lf 1071967769371279434) (lf 10000375941)) (node (lf 12416491657) (lf 98962892079156) (lf 12416491657) (lf 12416491657)) (node (lf 99739700883462732043010058) (lf 981901274113589332) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056437) (lf 1130525565549002822) (lf 2056437) (lf 2056437))) (node (node (lf 1695903) (lf 9060728904) (lf 1695903) (lf 1695903)) (node (lf 1450033) (lf 981884780365283382) (lf 1450033) (lf 1450033)) (node (lf 123709085573325) (lf 1130484879457419272) (lf 123709085573325) (lf 123709085573325)) (node (lf 3383707) (lf 7305793433487435923464) (lf 3383707) (lf 3383707))) (node (node (lf 84023517546408279781031942) (lf 810731502521712664) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653869361651925142) (lf 116556286296122) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287348809) (lf 1130534358286712852) (lf 53332287348809) (lf 53332287348809)) (node (lf 3211583) (lf 7231871355800711905300) (lf 3211583) (lf 3211583))) (node (node (lf 14966841503) (lf 810742499382820908) (lf 14966841503) (lf 14966841503)) (node (lf 5033730115) (lf 112158239719496) (lf 5033730115) (lf 5033730115)) (node (lf 1004422578034032798) (lf 1130534359494672422) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3391859) (lf 6494019617145101828134) (lf 3391859) (lf 3391859)))) (node (node (node (lf 40133852209157) (lf 981884783653765174) (lf 40133852209157) (lf 40133852209157)) (node (lf 90068884478223274941366282) (lf 918833287144243252) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5167996941) (lf 981902373222563926) (lf 5167996941) (lf 5167996941)) (node (lf 2023543) (lf 5460866824533992112136) (lf 2023543) (lf 2023543))) (node (node (lf 14026940553) (lf 117656804704342) (lf 14026940553) (lf 14026940553)) (node (lf 11879686289) (lf 8043744286519220420662) (lf 11879686289) (lf 11879686289)) (node (lf 14295916691) (lf 1103489669972656136) (lf 14295916691) (lf 14295916691)) (node (lf 3260687) (lf 6051198665889813790732) (lf 3260687) (lf 3260687))) (node (node (lf 84122774184073) (lf 83571339903000) (lf 84122774184073) (lf 84122774184073)) (node (lf 34638576050203) (lf 8456536122) (lf 34638576050203) (lf 34638576050203)) (node (lf 103971162662587912732344344) (lf 137998776336406) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3162439) (lf 7305766418486741418004) (lf 3162439) (lf 3162439))) (node (node (lf 2617548835) (lf 8265006130714777223212) (lf 2617548835) (lf 2617548835)) (node (lf 55530505183301) (lf 119853479051336) (lf 55530505183301) (lf 55530505183301)) (node (lf 7181492323) (lf 1130511270421233712) (lf 7181492323) (lf 7181492323)) (node (lf 3506559) (lf 999890383050309670) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1204357) (lf 83571944439832) (lf 909834889216999492) (lf 1204357)) (node (lf 10773348923200854310916) (lf 963864885103083564) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 98531217785703672605851654) (lf 954875279242330188) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 827437) (lf 138003608961118) (lf 827437) (lf 827437))) (node (node (lf 9887797121270128132100) (lf 7114014727) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 97318390243469) (lf 1008905281033994292) (lf 97318390243469) (lf 97318390243469)) (node (lf 6376005711) (lf 119853881786458) (lf 6376005711) (lf 6376005711)) (node (lf 2105589) (lf 7305604282303086018568) (lf 2105589) (lf 2105589))) (node (node (lf 1220629) (lf 123154631475296) (lf 1220629) (lf 1220629)) (node (lf 101716973740181) (lf 100064014712886) (lf 101716973740181) (lf 101716973740181)) (node (lf 9003002017000365523092) (lf 134702523580428) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3227941) (lf 6272640659568023879692) (lf 3227941) (lf 3227941))) (node (node (lf 1269909) (lf 918817894920978456) (lf 1269909) (lf 1269909)) (node (lf 96111964126363120197550110) (lf 8265096213702441074752) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1843421) (lf 1103478676735262756) (lf 1843421) (lf 1843421)) (node (lf 3391829) (lf 891813891356016662) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1409359877) (lf 94567060553772) (lf 891817185730150462) (lf 1409359877)) (node (lf 12416508069) (lf 94565114363948) (lf 12416508069) (lf 12416508069)) (node (lf 44535120437257) (lf 112158239916108) (lf 44535120437257) (lf 44535120437257)) (node (lf 2105553) (lf 1130517868833275972) (lf 2105553) (lf 2105553))) (node (node (lf 1187979) (lf 105562176946240) (lf 1187979) (lf 1187979)) (node (lf 7449600047) (lf 100063611666486) (lf 7449600047) (lf 7449600047)) (node (lf 16040714439) (lf 7114375268) (lf 16040714439) (lf 16040714439)) (node (lf 3195139) (lf 882806691161735176) (lf 3195139) (lf 3195139))) (node (node (lf 14295408773) (lf 9060728952) (lf 14295408773) (lf 14295408773)) (node (lf 101717107957911) (lf 8053653562) (lf 101717107957911) (lf 101717107957911)) (node (lf 122609976533143) (lf 1130496974890811412) (lf 122609976533143) (lf 122609976533143)) (node (lf 3309873) (lf 5682272796012252938260) (lf 3309873) (lf 3309873))) (node (node (lf 4228112407) (lf 1008889887468552216) (lf 4228112407) (lf 4228112407)) (node (lf 12953575613) (lf 105559962189888) (lf 12953575613) (lf 12953575613)) (node (lf 105785658228184424664121374) (lf 1130500274633703462) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3514795) (lf 7305793443383040573466) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221666949) (lf 98965107064884) (lf 13221666949) (lf 13221666949)) (node (lf 1515697) (lf 864790091347263540) (lf 1515697) (lf 1515697)) (node (lf 120410416455883) (lf 1008922871609426004) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023651) (lf 138002265997386) (lf 2023651) (lf 2023651))) (node (node (lf 1140957193) (lf 112159246712908) (lf 1140957193) (lf 1140957193)) (node (lf 1369129474381430828) (lf 100063611781174) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 123709085556881) (lf 1130488177992351752) (lf 123709085556881) (lf 123709085556881)) (node (lf 3260681) (lf 7453376393276635529224) (lf 3260681) (lf 3260681))) (node (node (lf 118209782210711) (lf 819738698957897752) (lf 118209782210711) (lf 118209782210711)) (node (lf 106115288719541) (lf 117654858416186) (lf 106115288719541) (lf 106115288719541)) (node (lf 48934106505241) (lf 1130494776001740822) (lf 48934106505241) (lf 48934106505241)) (node (lf 3350935) (lf 828755799856988180) (lf 3350935) (lf 3350935))) (node (node (lf 15100797081) (lf 819749696892747820) (lf 15100797081) (lf 15100797081)) (node (lf 13624713411) (lf 116554944118856) (lf 13624713411) (lf 13624713411)) (node (lf 193520556818520) (lf 1130511270018580522) (lf 193520556818520) (lf 193520556818520)) (node (lf 3424633) (lf 882806693175001126) (lf 3424633) (lf 3424633)))) (node (node (node (lf 9740205143286557491204) (lf 100064618692662) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 783720904639398026) (lf 954862085102796852) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5167947789) (lf 981902374967394390) (lf 5167947789) (lf 5167947789)) (node (lf 8121147447) (lf 5534689829625983565832) (lf 8121147447) (lf 8121147447))) (node (node (lf 1204243) (lf 1008926172627337306) (lf 1204243) (lf 1204243)) (node (lf 3959857203) (lf 963870383869182006) (lf 3959857203) (lf 3959857203)) (node (lf 14698569923) (lf 1130514566271811592) (lf 14698569923) (lf 14698569923)) (node (lf 3195157) (lf 828743704692031500) (lf 3195157) (lf 3195157))) (node (node (lf 101715094462601) (lf 864774698050256920) (lf 101715094462601) (lf 101715094462601)) (node (lf 1414162721943142426) (lf 8456585274) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 52232909840411) (lf 1130494776270176282) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293511) (lf 7674737328758622568468) (lf 3293511) (lf 3293511))) (node (node (lf 3422871587) (lf 963864884029227052) (lf 3422871587) (lf 3422871587)) (node (lf 97926681115941660810297348) (lf 119855223881800) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1603336999258325028) (lf 1130517867491098672) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 9060171787) (lf 882806693443436586) (lf 9060171787) (lf 9060171787)))))))
set_option maxRecDepth 524288 in
private def p41066 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xaa404882cb22bd4586154915f840a0a128aec1c90d2e175c2e680d903da0ec284bc46d0d2e42fc24484851cb23924735806b093a0f5421891591cea12e42e985d70bb2148c84b515b8fd21dda8acc49d00d606f405e86f10dea1af436287950ef6133c2d4841ca2af02f48aac71522a71fac37951518392453e1629149878a0ec205ac0b51c4544f689e86f8a23319a432e806f00e20d6488c40b5816a44e28a0c6bd0db201e289cc1c922670f0c1d85113839e444205ac0b5225544260878160816b44c46f680b5058a38241448dbb051634d41678dd7065a0d0c6bd81a103524422885c70d0f9e1ca2884cd99020a06e40348d5704ae34340b6803f01ca41c60a7807914571c1c511c7e90db125363f586fe816b275c1d6910b0d2e253451681c913ae0ec416783ad016a44c46f686690cba0e346bd835922260da43418a2b128a1ac48369068929b25344ebc3c31c4525361d6910b226237b48998a2307620b3c1d68a4713e202d488486690cba35ec1ac911306c20da42768a4913ae253433e906905fe41c43ed87f10fa9288e34b86670cba075c0e981cf1cea35ec6cc857f1cc642fc72c854d0a5e288a898c091226144ce89983b72272072405a86970112450473a914f05560b3c1628dd71c1201a48a4514f876e0ed4196834f1bae01a40fe82b5045e1c8c35e8739078a38248a782dca283022489983b72272072405a911d22820ed4196834f1bae01a40fe82b5045e1c9c36286f5017a0f148a7c0dd00de382407080e51a6a34348a6c04f229705ec0415141a23a1a5c06580d905560b3c16291251bae38246cc8069224615fc88f80e12282398a8a2c48508cd44ce8999138a283119c73584851a6944e60e480b50d2e35ec89c8e75228a0ec406c82cb0bae37b42919113a28203fc0829112a28b44e473a8d7b00ce02d434b83b7228a0aac16282cb1c1237b40449149a23e451e8448e6aa28b07248a350a78126429a89ccd7b00ce072405a8697223a16dc89c808b0afe3664047819d226203fc6f69141076e45148a3c3b506ca388a8a2c0b505560b14704912301c2450e0d08d34a283019c1d683b1065a0aac16781571bae44fe38781fd227b08bc89dc6cd0e5544e62db85a722121a5c333865d1cc642fc2a68617144144de85f854ca26b1cac05e86cd0df144ce88583aca24b1a5c892513185960a02897d0891ce902d605a8d99037235ec711912d868644ae1e183ac816b02c4055819f0342355c69a8045012e1b9c360873b036e02dc05580b507620edc1e282dd1c1144a60479124a24f07f411740b5836e02dc05a86970196036416782cb224e375c6f68e7503fa175c2e9852303da0eb4196822f0e521b2438691291b32067407f8115022235ec6ab815302de39ca894c1b9221635ea893c697038206f46bd8d99224b04540ce512385ba02f439c91218fd21bc288fc69701d20b7439c86bd0de202f424d849d2235447634b84a9094a446e72c90bf1cc5446606780d10769445e06180c50769445633c90fd0d61444e6cc91118d2e443e047819ca0df19e4837510d8cce1974214842b097a151a884c38d147a28ec33c86b10fde1b5c3ed9108a2170d0c7115109947a0ebe33c8690875b0ebc06a83ac8e9f0b4c31a80d707611b5636a874e841b083410786708da714343d086930da61f92883d0e721fb43f43f740a18142125a882c67b0d1d440e33c86b2a1ab43543a85101863243fe3ee87438fda1d0a87ac67521e91b463ef86d10eca0ee287ec6d70fb61a4a87dc6bd0f2a134287cc687083214c287bc4c50c8943d61848326a1e7075c1d880d90ba943c608f8318a1df194418c50ed8cf21a4a875c209007143a6339811f0a35439e34286b2a1cb1b5c3b083baa1c70eec19c87610e971fc43a550e18ce613c42d181390a351d163a283bb0da21d9286fc7ef0fe21d0286ec5a30d55436e17e8318a1b3165c35550d7829a0ce286ac7f10fb5434e368874d06711e963f887a4a1a31f843a250cf806600d42fd4533829a14ca13ec2cb04f94336164827ea1971a3c864c5dd218f1f7c3f087baa18b1a141ca8336a1871544274850aa18314fc29c811ca1270f9484950bf812612dc1f2846aa17b19d41b58381064942ee17090b98e4642de3f48738a16b12f40ea853f0b9d42ce0398428a16301b407981810105000600380030002127421b852b083a0544857c77d215b1f3c38650ab8396174a854c0cd01a600e2104c207041219c2213c073096e109a853c4b908d5429626080daa147197c3358546a14312cc84f4f499f123d242958f82a13f072c2e7509d8936134a84dc57b2112423a84cc59d092d425e20e84cf0eee42563f48794a127024c25b84628a9719742a38b5e8a8b152c3308544a12317b42f586aaa11f33fc2bf8d0aa11b422c2a2508181260f7c840508b8962174603983dd085117362e880d70b9942260e585e7210f12cc2e9508580da12c4214508380da03dc0415081890212bc231507f8962109a83ec67f20f715cc34950798b4a0e2c35550778cce19641c290758b4a1aaa3e1c7ed0f8541ce2ce86aaa0e317d4329506f8d221ac4836c7db20d71fc43f750698cfa158434950678cfe1a4a832c4f509ee00e2831c303071e0de2830c20b059208ea82fc4ed0b012be682f8ad50ade2be282fc5590aba2b6282ec4190889) (ReplayFast.packedGroup 6 0x10e421a8de51bbe03c424691f780b6029a8fad1f103e247746748de122c647948f9c43b1bd1477604882cb050247748b151f183a6449442480f723d947be070829505c147b6037914b0d3a1a6c0278051036947ae01e919700fa08c436c80170d7a1ddc20f5145895e45128f4c4a70956392a8f3c781017a1b3c37d51978e461cac35e86cd0db21dfc8cb51e583e2477404691c7016a02a41598dbd1bc233a425580e5109203c48f280d9228a378c1ec841f0eee1dfc35e86cd0db21cac03e8005046147960e991251b02463403783b501b60cb425982331bd6478e39381bd23c31b148efc6f50179477604681d305960a041da829d068609928ebc0bd0de21bd435e86c50db21dec8cbd19700f947563ec877aa3a70b2c6ed51cf853a0a028e4d19f05c1471e034806b1b9520f60fa82848d9344b470f43ef83fa08c2054c1f1016a0fbc41e80dd0d9201bc8a680a8a2bb149c70140a99b7e074c8ea8dd903fa44946c180dd01520af4034869719da039c6ff912d21120994703805922ba1b0439282310c0637ec85f908b1bfa37dc309857f17f646ee2208e02a2bb02348e387310f1a46ec8a28dfd0c2615fc13b845b050e11b40535145811a1a5c8a246c9907a02ac1f780b503e236fc15e80691ac607248ea8dd903fa472467681a122ba360c11781050e521b24386814f02da06a46a051c984c637c28c9c3d90a5e109241ec1c907de02340f88dbf016a474c8ea8dd923ae034406c883d2326473a41ec1fd238e0af40348697224a360c41e82310c0637ec85f91c91bfa02f430986f30d821e348ec8e070afe11748edc3d30851476634b91c2907b44946c191c7057a01a434b87270e561b1436686f50efe02f40de8e07211220f46ff51d783e236fc05a83ef23aa37640fe808d23a6471c15e80690d2e19a432e83b1076a0d94196911901da0d6411780db224a1c9c6c186c50dea02f40de8e07097a12e46fd8dfd0c06184c5bc818d1949475604686690cba0b2c140829d07620ed41428365004200a40768359229609928e9c0870112360c6ec9111059647460198284a39f471c15e8069017a1bd4362872722ba4736034822f224e07d46ec82cb05094576196915ca32706848c951cb83da174a8e4c697224a360c0de8e07238714fc2eb43ef87de45761d683c31be10fbe0f880b5039245746ff8dbf22c644c46ec81fd057a01a4196822f0e521b2438687270d8a1bd468e8085238e19a432e83ef017a037c67691c304c60d628e3c697094e12ac8e2cdfd217e37ea8e1cd1d010a1a5c8448e07095a02f406f8ced224a1a7434d81b52163014485851bb895a12bc2588dfd1bf6184c1ec857f08b90fbe34b83ef224a360c0de90891c0d45766df9163226237640fe82bd00d20cb411787290d921c3439386c50dea347404280e3094202f40db83ef224a360c0de915d1c0d44960479124a2bb01a404284a1057a1c9c36286f501c602f40db872b0d9a1dfc39286c10f1a20f425c84bd1bfa37ec309847307b2116241ec4a100d21a5c2eb85230a7e380c6fd84370c06108a1f7c1b7065a36fc0348d63232607048888e0701fe04448ae8d410a46054c0b78e0283e302d416783ef22c646ec0f881b707620ed41b2834f1be20edc0db80ab0572022403886971a420a2c41e82dd0e721cec35e86c10e5e1b9c424908901f6466c06d819f095e025c002804504ee184c6a748498d3219120f8c0b523760fbc8b19131059e01c40e4913907620ed41a78df11a420edc34b828b237e126425084ad107a036c07d81f10ba639a241ec8491086189441e51c1817a1bc435e873905c146fe044828b01c200228ded0bf1cad46ee1f7916322620b3c6ed834122f946e634b84a1095a37948448deaa36f03fc08291131b0146d603c8003029d46ce07484a1224546c604b82dd235f1b9c8d6c7eb0e7546ae04984af01b5468e8d180bca3531f6438551a78e1646963ec86f4a3471bdc8d0d0ad029d0fbe12183eea33f1b3439f519da11219128cdd1991b2e07046ac5199837206f46bc5197800e107a004c2b30d2e0b7489187390012019c03586bd1ac235bc39790bf04ee46563098d70a31b021c0448d80a2ff03a40728d0287df0b3c046917b00e202d434e86690cce0a848bf81c907620ed41db8341069e03b406d81a1035204748c68ddb1ace37c46c382b90372021c24c808d0cce1994033912301d2039470c8cf1009e12bc25880a7215212341f7518fa31e464414491939b0606e46b151919b0206e46b0518f9aba06e46be518d9be236941448ddaa3171fa4383518980f2461e05e9121a2421b628c2c52f02ad460e1d683b705c546063e78718a2ff0b3c11b917d83920ed26d4cda919c610d46d6517b84160a128bcc3c122ef0d041d65175865a0edc8b640b5816a454470449d785de0ec205ac9d7016a1a7416b82a1059644e471151738a86058a8b8c2af00d202f489186f5076e1b141d68727065a08ba4ebc1c913ad45be89383b7065a0eb2511ca230e45447e34b911f224639ac88e912ea2d306e40a749d7a2e20cb48b480b5053e38248b78d0d01ca019414e8ded055a275c1d882cf0352375c6ab9127007e1c8c35e86d900f2388c0b683431af545c64eb83aca2df095c711516d85ba42e4117516b8fd21c8a8b4c0b522cf45448b151658fd61c528b1c69d054a)) (q (ReplayFast.packedGroup 6 0x32fc06c80cb076e02d4054869708d600d48898697217e099c34c8645098a4514844919b23ba472c72b84ad237d477613384ab237e34828e5c697012642fc2338d27090a393a496d1cb0786477449681fd016a184c034808b01520acc1d6832d224e1c943608731240f0a3413b516f83fa01a413b872f0e621af436087390e4a45bc16e518380d20acc05e86f10dea1af436287390e4e460c8935203862e464687f8690925b02d405482730116129c8ee91cb2406481c904892d226246dc03482b3039244e41e180d9075a0cb48c881a11a360a5412c8d9ca323022c34b91911b0202f437986f50d821b1438a870b0326055c2bf85230bae37aa904d13101ba03940708ce91a3601b40c28a40925b44c44969209232124b6034892ca41344c40e79111022234fc15981a11a36011404b91ffa3fe1b9a903d1cb23ba01a405a84a7011609cc05482b30d3a0a1c8b192070542095c67480e5238206848c8520784e607c48a65203a396477405a8273015207c49019205a29a3582901c08b0566184c0fe826304b2336c6ae80e5051209dc900c73123ff46b417051cb84e6359c0f88273197e03640e4865d0cd20d641d691ff03821a5c8e58e1ea3ff07c41398cbf059619743348359075a0edc05a84a701521a5c3338ddb0c2646fc69081a11b0e21248448e1f0afe38742a391fd8a5231ea8fdc2891a2d47760f891dd1b8547e601f8078a3c71a5c0e091cb1ba9477605a81f1015209cc8a68dbd0c26357c34e83c3075a0da41b0826304b2339c1508d9b0512291c52289ef1292275433c816d05fe44068808690a29b0b2c65fc6690cba072489c8359076909ce0f88cbf04e51b3e6e686031c9509ce0e99125016a02a415981f10d321a5c8c6914d0d9e09cc6e68093145219148a284af210234642338dc70516012423682e1188746bc04d4a2d8fd61b9a4f6c1f1015227b4514c0e901c2373c8a28d1893db02d40f88697217e372c25591c701520acc34c8a2d05c21ce435e91f9145227b48b14a2d8512366c12c8dc284e702d40f881d3224a09cc3678905229a46340548697145a42fc62191d9851236bc12c8e14945b02d430181fd00d202a41598e4b23ba4764313c0b50c0602a434b86270c4a21248a291631a4e28b44f880e1031a45c28eec0b50c0602a434c828b13da349a62bc32d224d241634b8d7f1b1e180c85f8d8c8d9f45340e99125231a09cc05481f1016a1a642538613120a35fc03486031b1a315c1438289051635f468a825b00b2337c0728645011a01bc07884b1211610a40538d8b07a611b40218d9508b211043c9807d0d9e1b8a62bc1fd00d24772482c0b5229a184c25381d3224a463405482b303e2478c4828dd5144e471c6e583d9051a315c17087390d7a1e2c8fc845c98af1a5c07490891b9d241625382b30d361a6434b86670cae06f42bf8645193e2fec4828dcb2116371c1fc8c56920b1a5c48283d908ba1e3436086f3017a037407291ed19cd47e6378872f04ee09e40fc818d1b3602f412d80e519cd478e05a914d03a644948c680a9051a478a36bc6d70fde1aca8f8ce4f144e39a28f2cd27144e34ca8f1c1fd00d2184c8eec2b323b309dc39787310d7a1b0439c8725224e0cb41d683b705bd315e28c8c56a29b074c892918d04e602d405482b303e21a5c6de8d8100d2180c6f090bf144e45346f18deb094e06f42bf80bd0de21bcc37a86bd0d821b1439c87150e4e47641179183865a460a496c2b3238109ce0e99125016a02a415981f10d2e09cc85f8a27125a32fc6de8deb1b02378c25691dca29b01bc06e80e501c233a48a68d1aa3bb074c5138deb0afe06f40458069224a477405e80dd01ca47b467451dd811601a437986f50d821b1438a8727046247660098192997f0244165828123ba458c037804f01d6452a496c1d304e6289c89280b501520acc0f8892d1886184c8d28d7f197e37528d2c08900d207f41f7917384ee1c9484dc7eb0e6132fe05a81f1015209cc0e9892d1886184c34b857f1949310e04481d3144e1a5c85f912500de363c6e68e61037a07f4256917101ba03940708cff229a34a2520c04f0105281e8d28726925b289c89282b3140e129c309862f0f9a1b14393892d1baa28fe03483ee925b1a5c4968ca507de15fc6bf4a07851602245138697217e44941598d291b1e3734730806907de12b40de87250e4e1b0436287150dea1f3405e862f01d209bc5038e5a944f12f48ec4a078d2e42fc8928d8f0962476473081bd0322040c0d48d4e84e702a48f2828d04e527b68a2864484e71a6432291e504e6281c0f891c7016a02a48a2869d04ce0a84159825b13da184c65f80a50c3a310a4f6cdcd19fe0fbc07290ba84e7281c8f2808903e2074c89280a9016a1a6434b8a2713da28fc52182730c2618ac32280f1228a37346c7818d22e203948f6909a940f074c05480b50d2e290450384a1095a12ac72790891cad290603786970cce197406e80e901ca03846958cd3211205ec041801f22e5281e8b191e503e202a405a86990c8a471c0e9912505661a5c333865d2112478c1458a271486281c2a18a41143e16dc2ae8e6ea3c7022468c8d151a66478c1f751e583e2471c05a80a9056647c48ee8dbd1bc233a425580e523ca346c8f991eaa3eb1bc43f486e4a3cb47d48f881f123ba33a46f0808d23ca) (q (ReplayFast.packedGroup 6 0xc1c18182ff04d21bfe13386ff245e48ac66f8d87246b097412b8d83051235f2917cd8919ea48bc919c1a11a4548be147828b1b4e094c6f946ff8d2e48bc6c4808f224a35a40e2819d034204446918d4701be05b437f5125839a449237fd23100ca01e436c86db0fd21fac39186ff224e37140958d23051e0a2c6d3823d1be504ae0d3812b1a8d48c601e803f1a46069c6a3522f84ce48a4915922f03920ec2917cd87245b0d941b58a4ea45748a40e79223226645446f8522985a6489e16280a8a44b068468e5223839e4494334865d05ae02a41699133076a0d640d0824323054886181839b06f51fbe3f887ef2205487e37f87eb0db548666c086131b1d423e8478cde8b77126425d84b5098216ec89180e91cd2396c2bf8d908b7706342dd8d96815f0b5c05482d322fa44c490c82df05ae02a416991190cd21974196835903a60ec41db80af0e7f12fc31a40afa24a46343cd91c70e7e037405780e101d2487c31a80cd097612d4260917f1b9e34ac6c88e691cb6393c893804f014e0f642bf872b08da1ed43c88456a43f346c6f2808d236f12d406d479b855a0abc6de473fa38e449416e873d0fb21c9c39f879b224e370a3cdd1c71b7a08bc0fb825b1b391cfe16e873d0fb21c9c36e91c7231a1cfc893822f19d23784002807d0c7210e46f2473f85ba1cfc3da879b238e35fc6e58ce7236e18e46e751b78d2e127421c91c109aa06f42ec8dd50982174a16fc2d701520b4c3a783b703920ed4196834f0c6a18e425f84c10486093c8bf82df05ca1cf43ec86c30e164614156921ea30b019c6f58de1236e07048c2521f80ce0b4c31a84c1097e12ec0449213233607048898e571a1636e473080ff03f201046aec3d900310b7e8bf8d61055a0b7c6b98d6f0e7a357466d843900d61f6402086dd00f91b1625484a50d8948760e983430769486e0889112a433484490bc2d32266485606b8634a34301bc0e991a0a42718d424c9122a4230b5c05451a186860582316d1a100d21bdc39480bd0c5a08d2907c0bd22a61cc28fdc7e90e5d460e8c191fb1a35482e34b8de3217e37828b8c09105960a04142828703ea45c2904c69708ce472c236803d0131481603491270466180c6f051f9817a478e5039126a3bb1f6439351d39ac234fc67491bf82da053a8c7c0e501c2334a8c1c295051636726d4c7d90db928a603491f8925b184c6e647cd8d2e129c25586c59b9a42fc6e5462780ce02f48d3815684e71a5c8c740a983e202d434b80a9056609cc49686271b9a357c5148093217e019c6e584ab1b521f346de808923060eb419681c9227203642358035222635fc0dc8105017a1bd4362870b02ae463e291852f0bae37528c1c62703e224b46e680b5015209cc1e18da98d2e42fc6e584ab1abe019c51482b30cd219741ac83ad039232fc1db80d90596478c6de80890d9b02f437886bd8d7a1ce4171462784e602d405482b303e21a5c334865d00d2189c1ac83ad197e032c06c82cb1b5242fc235803507a60f7c88991831ade35ac6b084ab0c060fbc39586cd0efe107c2198d76a307463434b90bf076e01a41598ddb1c26361c0fe84ab0c0606e411891bf0e4e348436291450dea38648a6c0e9017936a6313892d1c29189e12c862693db1fc43a847cd81261a5c1658285006e11ac06b91328c4f24b405a80a905661a5c1318627217e36bc67f81f701ca1f3417080690e721af4391822f065a44aa3e6c287051244c46f1462784c624b405a80a905661a643138daf1b5a349425586030c8a338c6d680690d2e45148408d171b5247aa313c0b5015224b403482b303e207dc3138cff0d9e47a472580e50462465c360c43b1cbd189e0fb80b5015209cc49687cd03e21b0434c8697012627b43018645098a12bc8e5846b010a0a5401a8627222624124f6c0a91a4a07dc03480b5056608c439186bd0db227b467e804100f205c47294d2581ca03848bf914519a527b605a84ab0e461af4372809301521a5c6928849228a12bc8408cd308ce33e40428295009227b2692c7230d7a1b9404986970082465c21c84351a4a38fc89c83df01b211aa692c0930d2e451425790811a4a119c042829513db11b404d47cd80d20acc34b8d711aba336c6b781f701ca12ac3018231232e10e421a8d73210235aa360c92d04e602d405482b303e21a5c334865d229a0eb41ac87cd0d82357c6b890bf04b235bc6ae860305124692360c1f1015209cc496914d0f9a022432e8669075a0d6419680b50d2e019c8e980930d8244e406c846b006a27b48898d7e8d8307c432e8697016a02a4496914d075a0cb4334827306b21f3403391d3217e099c04482b303fa449c39286c10e6209dc144828b04c6096468b8dad19c6068425580e5231e460a8e9c089056637340fe91270e4a1b043988277051209646d747cda3a6482403383ad065a02d41598697217e47741658dbd1bc212ac30182330e4e1b143e6862ea3bb1a5c85f80930cce19741d880d703ae11ac2a68037050a482c6de51d38d2e35c46b0809305960a141d8803701ae11aa8a6c27303e2477490291dd125a09cc0f880b52412474c8a68dbca41b035c1da51d38cd219741e1835923a61a5c85f80930cce19741da80d703ae11ac2a68037050a482e6f08deb0c0614bc6485209a29a378a8eec92d078638540f882730786) (ReplayFast.packedGroup 6 0x444c39187e90e720b7406e80e901b636442dd90891b321ab46cb46ff914209a416f8d8902561a741cd8333148e24ec37f48a184d20b7c6c4812b0d3a27bc4508abd06661bfe6ac816100660a1412c82a0889f35fc03482691b060b7c6c482b102561a7434b86ff16fe2da44f788a511462cac1ca8abd2226361c395872706c20da43da87d914b225d4365873304f23604142803703ea081415481a9014a34e42348b4b024a04846c7844f00311bfe16f86ff1afe09a46c18d89025624f406e80e523da337a49ec37d065a0ac48998393127a42ec889c069222544ce03488bd05ba1cf43ec87272227449c117883d1b011bfe6bf8d890cd219746ac835d06660df455e42df84d202a43a7826902561bfc6c182df1afe0abc03480af22c602340549229076e485c88c80ed03920ed406d832d097612d46c78d91011603a48b782dd1b021cf414287d903ea1c9c11742df815e458c046922922f60b7a65dc23f05411bfe91486690cba023c8928cbb039e444c899803306b20a1416f8df085b30f046c342698256454417882d91b1209a4523839305f227ea359ca47073627821bec37d071e0e6c5e5437d963e0e4c56642d984be449413486690cba0d5c16c82ef148e0df44f042d98cd219741ab826905b22b345e5837d8736383216cc6690cba0d5c1348e0d07260e3c58f426985e227ba095c12b22a20b62095c2d904d204ac92042eb872a2af2095cb7f0cd21974892812b06ae2af417c86ff165504ae89282d716fe19a432e824506ba2af409582f9165504ae8928395077235a46e2876306621d0c09542d984d22dfc334865d05d61acc892922505b237cc915837d165548ae143907b1bb244946b18df3244a0d9455e923b066608fc6df42d9a44a0a1c83d82d916560d941b58371157a2df452c897505fa06840f6918316de085c83e889fa1fe0c5a16cd225224a2dfc334865d05b20df61ca837d15790b6616d82d9050e41ec89288a3113e35a46ee922b05120a2c6e28da71a4607f412b81a704f633d46a38733246205b43ec86dd00f148968928b7f0d3a19a432e869907a20d5c5958abd0dff0e5470646b39b0e360c13482eb1b1222945bf82870d2e1bfc06280d501b21acc6be8289052a360468a8283059a00846cc80a70d5a365c2e98699217b137432246b384d20bac6c188a5050e08fc12b8cdf01ca42f46bf8d891b060ac4451889f16fe1acc6c046ff856209a445188a5113e2dfc14382811b020a2491a8d7d19be08fc0728d7f0d6707f413d87330e621f643f587270e76449c1ca82e285d748a417591391b0d0c1e0e9835885d748a41439131039e488c8998df084d30a1c334865d04d244c41758307224a32ec91183590d6648946ec828f04863682359c1cf24524522183c2eb1b0d0c1634185b10d650bae1349229227109a617582691be6097c1758e0c84d30c1c1758d89224a35a4143907b1bba09a418287510fe21d04144828b1a46069c6a381010dfe48b617f8316860f0bac18287510fe21d04143832d06060c1c65d907b1bba04ac6e28e0d245708fc1228da7051237ca095c32d19760a1c83d8ddd02560a3c919517d9c52129c719507b811e41ea095ce0d011e0a1c6d3831704ae094467a8df30256348c1458ddd217b0814141412b81ca48c48928d69034e351c080816d1452487c0954cbba4520dd60e783b4860f0cb41758d89245245f2175c2870d3a1a641c6837505d60cb4181839b071e24f449d8bcb060e360414182810066082c06a82c11afe0f44199837102c23562183c93d071a0a1c3348cbb217a2ab4183907b85060a0401980d522210c1e83d8d9c85d70dd41c683050ea21fc43ed82870d3a19a432e869924560e4c183922d011e44941ab8acd07a20bac1408ddaa45b0a1c6c0922f012248b2915c375071a0a1c49e922b224a3604917922d83ea0a0a183c30706ca2f2c1d78bc8860f2c7c1d78b1c860b19a432e8307071a0dd41bf830506060bfc917912524560e4c91f9243047e48b41ae8acca4874494047869d0cae1a5c334865d06ae293c19381c50222067291fc6690cba48fc91690bd06ae293a91fc69d0cae19a45308acd06c20c92917c2870d2e1a646c0809105060a040108037040a082c06280d905560b04166846b1afa35fc6c18d991b1e0a54034822f0116129c68a872b014e1ed4236879108b20f5c6c5848d0c890dd61348375245e48fc1c992431b0e48d411f825119be35fc6c1806501ca1af689386bd0e45490e6be82891b06490612f8d86a47f0e3458f923d1afa0a246c1825f0cd219741248354a45f0dd41cd838f179648bc91ec2591b0d48be3348d7d217a2ab483dc21b198d0dd61ba838d20f60e6c1c78bcb197648bc91dc267079606848c18d1d051e3682917c1a11a420a3c6d24cbb8d3a1a6491c821706d60dc46678aad13a20c5c0f6874919761dac3f3907ca0f744941ba838d0cd219749158393245e085c91d823f06ba2b349168371163a25a418b86790e9207b43b58b0b0fce41ea91dd1250d3a19a432e8699247548be892869d0cd2197434c922f24770d5c566923985f20f42917c669245e0d8485e8acca45f4494915922f149e2b341b88b1d12d219e491c821b162548e618b87490ed61f9c34992378aea2b72917c6690cba0df2915c6690cba2c7c1ab837d849a0d72183c37b06fa)))) (q (q (ReplayFast.packedGroup 6 0x51c0db84ad253a097c92c52a18c26377294ec2bd00ca03943664b0f8c4602a2227c147038a035458781cb089e32fc6c4444f81aa051c5879295164a032494c9225089e0abc15a929d24b1113e2278105028e019495182310e561ed43bf92a51c5215fc95052a581ae032434b90bf08d6389c1e9852f09521092951c0d701aa033c32e86670c6a38cc3018e270a8e10b2950c087036e1c6c0c9529f8fda1f5e3eb8652a44b113c0db8065253e08bc39587b50e1e48940b88e2ea53f035406482af056a37cc94ecddd25370bc41405299828e035465f5295997e38c2587cb25028e07140db80d50192019434e86690cba0e3415d833306ba0bac5879137010e072c94a8e0701ca41c40b68d5524f62b041bb8deb050a0a040d49297840a0aa293dc1b701ae035494b82330e561ed437c80bd0c5649ea94bc0d701aa4a5a94ac333057606dc06b80d500ca49dc56092950f6a1cac11992978c4a49ea94ac0650e1e48940b88e6ea4ef021c15d80d5019201941bb8deb050a0a0492581f5050e34cc11780df007a025c863d0c70e5549960fe8377050e09d289bc1cb1b2d2c3e19981470b4e499432e8667176e0e4c0ee8b0f0b52151c5804bb78b4e051c32e8667158216dc2a38ab4964b051c0e280d701aa032434b86690cba199c6bf8cbf03960d746e28dd5164a2cbc2bf8dcd217e11ac6e5854d006e14bc1428dbd06ee2ad41ca8b60965f1a5c932838f072a2daa592c1cb1baa1b1406a8147197e3714334865d06ba07146bf8087036e035c06480650d2e2c946de8285050200dc143846b1b9a15fc56482f51b7e039493b4ac98d2e2b245db839b164d2c960e58dd501aa051c65f8dc5038a35fc34b865d0cce0ddc0ed8b2f164e15fc2db8dcd226e2c92943c065250d0e7e1bb839ea52736a439e529185024a3e1439284a30f461c040444f81aa03240fa81fd089d4a362208e2ea517019404052898a4617642e65287808201e2942c03d012d4a0e6f692351b754a0604b8d18a4ff01948c4527d856e0ab46f9514180ca450293dc6351ce949e63098e60a4ef0ac48915275807a00fc68c81a71a791b1634b86c4a4e70afc6f65271a47e376c11f8d9ca4df09346ed526b81ae035406780c90d2e49ac714526d9b7608fc711526b88d600dc11d5269886a107a8dac0d701aa18d2838c065236a1ed4395822f0026001483851b580ca1b8438791b4a4cf12b488e4a07940e08ca932c697160e0e4c55b5263817a0e8c930c6f724bf1f3c3ad5141a2821bc292ed24b1a25496e34b84a5095235c485f8d6ea4b337cc1998d62a4af0b141ba5153803202f48a986bea4ab1be413a87378f6a1cda8afcda11bb202448af5251a4a2366291ac2052469494e3bd841ca4a30ddc6f647718fb21dc2927c205054949361608dbc8f031d7c3c0524b811a0a6c1405249a3ea02f2923c6f3017949161bb9155817a45540c852439bb20ddc6f9523f812232ea91dcd39077948d60488299050548be03280df245d48ce0b68d44a45f025c03d922b9b521ba2912c105029d485e1bb8274a3db16a465a51b3839e0b141d8517b811209d28b9c17302e234da8b7c393077144ce34e82a9054e448616082848ea71fb43a950e58f3a1d7c37750c78f6a1bb285bd1511b0534e63cf87649977082c164828493a31cdc00c893d8f6a1b2a49dcd790d5a35ea450c65d0cce150a440c0bd224201ea369c4eb0ada1b4a421d0c70bbd1eb63f687ac8fbf46a43994751a1ca1d423cfc7e10fbd1bfe37c80bc8d6736248928d68873b359c1bed1251b0d0b7e3f6879e84d30bfc18c412b825609a416f837d10860e746f98697038a06740d080330222348c6a3808501c2011404b86e70dca1fac3f4873b0e5e1acc14282ab05c11ace69180851be63774156827703fa07e46e28da7047e3832227c2851bb90e76892869d0d320e7422786b310fe0f440d085bb84b20aa2227c8430d3a19a432e835d06ae08e48bd823f06ca0a8437f439d90861a74334865d076e1bfc175835d06ae08e48bd8cba86fb0b7c6c485bb073a0bae1db837d05d62dfa1cec12b05be36242dd86b304d2360c158869d0d3221fc1e8839d1b02463449d82a11afe095c0fe8cdf04ee039439790b705b90e7634c869d04d20b7c6c485bb10fe0f441b8836b089e03540688d8302561a6c32b866705920b346bf8d9900d244cc1ce8aad13a22c7c1998d5902c2043c4508d38873b0ac434b839b073a1ab44408d97236622ee8448d908b77113c1348d8305be3624158812b0cd2197419682391afe0d54034836506c20da42dd8267059a36646c182b10d2e44cc49e8bcb073a1ab46cb90891b2222ec8d951339b321a5c34c8b7f0d5a46746cb493d8d36195c3338393155a274417f837f0ea21fc43a08319023e2286093851b18e51bfe4f78a47072627ea2ddc0691b0246340fe9173224d113e16f8d8904d204ac34e8699114235fc22785bb07a20d9437f48a19b12210c34e869922f624ec45089ef148e0e4c4fd836507a1228634e88a09277362434e86b311430a8411f8d8690ff0df459546b38d6627ba2ddc12b04d2210c16f869d0d3208b422783b707a20d941b885ba90871a74048808d054a210a37fc697038e072c0f08d591b2e0ccc58f8b050b5a2c2a2ddc06904d2360c16f8d89056204ac34b88a10dfe21fc58f8881160a) (q (ReplayFast.packedGroup 6 0x18d4968923f258a07249638377038e4b8c333857f0c2639bc2a5817112ea077c5b7855916f927460e581c9038e002407380df03c248fc34b865d0cce104c2a691b513a24ba4975837716d22d645b592ed0c261ab4956911d1af14bb673a852f1af54bae333865d0826153434b8e311ad238cc7158d230a5e45149618c7aa5d3199c32e84130a9a1a5c6ee8d611bd637b429786ad18fd27468da8667039619740e384130a9a072400480e701be03940f0923f25c24b8c93b8377223a4ab42bf89d11c0d4476972911d25cf34cc8a28e68a5cb34d48a28e6aa55b398c73086ad255927460f0923f0012037c07381cb25c2072493b8377038e4b8c08291b5015a07148c683d90afe39d430989d1047a36e293bce311c56348c2bf9276a5c74b4c68991451ae54b866f58d1b1bca15fc8a28de293a3019402081f913a209ea96fcd7b1c66041496ec377032d4b6e6b48d7125b3115495252d7a2f2376a93cc6ad24f11bee37d80bca5ab0ddc8dcc61308aa46e2969cd790afe35c2968ce750afe446a967cd7b094e35c2964d23f0c6a4b22966d2cd056e0ae431a8e32a59b48fc6ee863524e54b2e3ec86c2a593482c2538deca58349cc960511b8d2e446a963c6971c4e38c485f857f1c514b16905857f1bd54b0e3098e28a583377415c8e32a57f11ac94c83df1c4924ee8c68697257e2dac0cb810512754afe92883771ac237ac356852f0b854af635683a4a57702f495cc6f10fd21b6403e52b788da119a95ac43902da01ea959c46d099d4ac60b68150801307841248008a55f019401d807ca55b199c2d3865d0826153434b8b6b16c215fc955c52f1ae14aa60f0923f038a4a9e09592191b314a96309845ca4e70adc939529d817a4a6637887e90db20194938c043086a01f2936c46b1bc549ae8bc8e1ea40f36a43cc51d78c6a07c28dcc2790c42116222ac2b706ee005400b819708aa09ea004c00903c209346f8511d8a5e1ab45b0400981ae035431a8008874301948eb4009838a078491f918d036e01940f89263240e46e40f0923f03e2498c88e8009094e4a72004c1cb03c207c491f9263237244740e2918d036e019405e86f10fd21ce400486ad1bd6387c11f926b1b7100260e281e1247e46340f89263036e019405e86f70f9e1d6c0e391b9074200246b083771ab100260e281e1247e46340f89263036e019405e86f70f9e1d6c8dc83a10de21fa439c86d9038e44740048ddb24e208fc02082dd00f2460c0b681a91a7d00260e281e1247e46340db8377025609bc004511d838a078491f918d036e01946f681cb1cea447405e86f10fd21ce4936926b85120b728dcc1e1247e07c493181c5231a06dc06b80c900ca1a5c93591b91b3249440e381cb1af639d4082911d017a1bcc37a87eb0fb21c543bd81970afe398c85f846b1cb20f4c1ef852f083a10d472451b980ca07140f081f1247e498c93592990c1e46e294ec697095a4a928dcd18d036e1a5c32e86671b0246e40e381cb017a35846f586f5020a1ab43ec870b0c1a378c90590bf0a5e15340ab838f16c14a668c681b70d2e04ac175832d253246e40e381cb1ac237ac08286270d5a14bc655857f24154a660db869706ee2dfc356929d25321cc43f586f3017a4a9625581cb22694a8e85f8e60a53b129c05e86f30fd61cc494cc28d04f149ae91f918d036e481e0e58d891c66377471881c7244a35a405e81050de61fac398878d24d6184c2bf845d002e481a935c1b7244a1a5c714926b217e0cb471392958a5e189a8f4d1e91cb2128c731527b8de202f293bd1451c5149a6002807ca4c749f41588ddca4c346346c0925d83fa2aba92dc43909a9489634b84a5095238a485f8e26a37b46f415e82bf1b8946f66eb82bb1c6544d68de8e60a23f0a1c17051138d2e37746f186ad0afe329a6b5c60307dd2ede30192689607184c58147598d5a0ddc3078b7e889f184c5b441e1838e072c0f081c5036e035406480651ab2357c6bc80870eb2496c2278d61050a00dc8da8d7b057a2edc55780e501be49746b14bb781ae033c32e86670c0635bc592c547085d2abe89a8230889f078406b80d5089e07846af82b5039635e492d81c51ab2035434b8aaf1ae215fc3098cab0d5a32fc6b44b0384ee188422d4aaf8eb207146ac8087036e035c06480650d2e42fc2358d6f07a60f7c3018d6b008610d420f87790ef61fac3ec86bf0dea006405e810301be34dc0d48d128eb3035406481f503fa0a146b0444f8c6a35ea0f0c6690cba051c592844f244a0e34199835d2226447c0e58333155e041419982bb01ae03540648065176e0ddc0f0822f03ea18d41428ded0d5a076c56841e1836e1a5c39587270f6a1f64387875902ae0e8c2d885b7159207845814aaf9c3e381c1e59277155d447e592844f244a0ccc0a386690cba0e341ae911300ca03948da911f039639d404382bb24c237ac1bb8ac124f62af2930c1b701ae03540648697050a0a0401b828708d6448c2538e60a23f019415d833301ca46d48898087038a06dc06a80c9176e447c35684ad24c544de93080bca23f447c92882870501444e15d81c5036e0354064913722261c8c39387e90fb21ce43ac83a30d5a366431d8d8301ca0b8a5dbc697176e2ada912c1c525323624592814701aa072c94a844f244a4a748da8e32a53b38340e28d89010e) (ReplayFast.packedGroup 6 0x45440f853059cc61a641bb86ad115a036c07c8644a6070ae40048dcd260638a41da832d25f54c0e6e681fd0572021c1bb92c3a58609d2980c065012232ec1428dcd005200dc0fa82bd155e10a436752ff8afe396c07380251cc6499c0de80870012019426184130316378c15c80bd0dea1f643938759258e0ed419692fb1b9a0d0470a52fb80ca449a3acc57f031f1d64731418b81a60334012857f1cc6499c0de80870012019465d82851b9a00cc0fa8205057a36bc05e80410de21bd43f487d90db21c9c03c822f02d60cb40b083b525a60ccc7144025810e00240328697004a063c0c58093217e12ec95c846b1cae37ac1ef8e47008610d497d8e69228a34cc06f915505560b1c1688e071baa0a2c0fe827500fa4bf66d48732a2ab024c25d869722a94bee043806501ce127431a82ab05a638c40dd92ba831718e40c78e61010e019473480e70936062c15582c705a60b347038e311bd606ec14691c08317062c31a51f9893601941ec91f8a5a301948fcc439083d062e0c78e611cd2033406384bf1cae0f6421c92fb1c62062c6f591f925a246628fcc009076210e40c78e6101ce0094043806523f20ab470392f98782387a8fcc49b25f1062e00483b5065a0ec473480e7010e019465d82851baa07d41028db9008201f436c87e90d7600640c591f8a5f7063c25f8e570872031c066849b01ce0094043806503764bcc6f582b725f302f437886f30fd21fac3ca873109a211b4228846f08e609e47238d3323ef0a1c8fb52f380ca32ec1428dd5040a0aec0ef8db8831f18e40c752e381ca037c68e529d8afe06f4043806525c2482c6ef80df007a12a497c454b851a09d20c7c18f05a60aac06c80cb0afe1a5c2a592c71c5238ac233846b08da0f4c63f454b831e0b4416382ab01b2032c2bf81bd004a021c03286970a964b8c85f846708d611b41e983df25e637fc7278e3f01ca12a494e52f9886a4aea979c1bd010e0194073849f18fe02f471b86f1087e43ea978c43507414b8e0328e5b1bfa3734073849f03fa02f437886f30fd21fac39c873105c24b0e30d827a8a97063c16680d10afe06f42a5418fa4da063a954c6972551063e31a818f258615fc0de80870012126425f84bb1c9638a49718e5b076a4b4c073832d020a14bc31382ad25d745446fe52c38afe06f431a80870012033424c84bb1c52396c6f183b101ce32ec1408dcd22e20bbc6fe418fa4da063a954c09322ab11ac01592ea93a3024414280292585063e978818f056e4aa42bf81bd004a021c03292d31cb60414073849f22a9063e2bf81bd010e1a5c0c789d1012612ec015846aa55315fc01280090d3a01bc95484b50c7a4b0c9758de31bfa03ec06d808d1a520a941458826a5d71a5c04992eb08cd4b0e34e809105020a1406d820525854aa6037802513a20adc9788635010e15fc72d80e7037a019424f80bd0dea1f643bd86f30fd61c5437887e90db201bc00484bf1c9610e40c880ff002a000c934c41d00f647f6291816b02c53576032926893a315fc0de8087031e4ae42a5c54b2415063e72d849f03c24aa2012c18d031e274401280d105a635747184025804a38c489c8e1e804b0ddc6ae8deb0052009414249d1831a021c03291fd13a2131497982ab058e0b4c16692771bba48946f980df007a0a2c97bd249012d4bd601580daa4db12d431a49d1a3fa021c34d869724da024c25d846708d611b41e983df092e025497982ab05a649dc4e892c6a5e749b4978c4bb0c694bbe14480aea4db47f42bf8e2905a644e470a51fd8afe1a5c1bb91fd0052009401580d101a60a1493652d1a43a387a8fcce69010e126c9688deb056a47e2968ce690936021c048828122e20bbc7034d5d810e002434e83771bd6024465d82cd05024ae41428dd51cc207d410282bb1b7201046ae8e69096a4b426aec06501ce126c05e86f30c6a1fac25f86bf1aba395a971ce2905a64b8a89ed13d01794bae27080daa5c7487470a51fd8afe0ddc8fe92c5059a4ae495452d181b618f4961c0f105514ae604882cd050a00dc34b84bb08d54aa639f8e4aa3fb0ddc2bf818d010e002403286970952152c26280fb096a45646f192e10126119c06f803d01b611b404c82ab2491152e254857f010e002434d869703c2024c25d846708d611b401b83d307be125c2a580ed18fe036c1668de483c301946f18e5b012232ec16680e703c1456625a911d859a18d263fc08713a3039c21c91588a970aac15880db050a03bc6ec41e1850a10e46e68205057636bc0efc0bd00824ae2004c1c50012039406f80e703be360c68a8d91228a18f495441df8012039c06f80d701aa1a5c0e481cb13a2472c0ef863503c2152c7188e611cea0ddc227454b83c2077c00480df01ce035c4e891cb03921a5c63f8b6916d6152c35692c28a97077c34b8c7f01aa035c31a81c71af6152c5ac85291ce531fe0f080d501ae002407389d10c6a077c06f91cb039607240e386970cba199c1bb8d691c6638a4309854723fa38ba0f0c0d501ae078431a81df039607240e3923f0d2e37746b08deb1bda1ab42a58c7f0a5237a22a5c1cb038e1974333854683bf002406f80e701ae27448e581cb0392071c0f0923f01aa197433392c7258a4b8c1bb863525a2077c73086ad0a8e397c2948b6083bf27440e580d501ae078400480df01ce))) (q (ReplayFast.packedGroup 6 0x63c7038091057e47041438283040a0a5c6dc418f81221bc43f486e50316021c160924b05024a3c699418b804a062c0c786f9115622b406f80e7260e49da456c18f004a062c37c88ab016a0ae40499267037a021c0328697017a1bc437a87e90fb21b943ca877b16f607c46f992c7176e38ac456927691430a2c4504b7b804a499c0c7818b0df222ac5bd80b4976f024c0328bb6a2f310e404980650d2e489a5bdc0090586388c04381bd05722dec71591791c312dee34b90bf16f6019494cc0bd0de21fa43ca86f50fb21dec0498bb78d2e10e426a84d10b5211b420e83d308d122ae0de808706ee22ac16192e111560b0c1338bb70d5a21248a2869d054a27c4121824d230637c2455c009049222ac42450f78d3243da913d2d108460f4c2d48c7fa56611a25dbd267056e019405e86f10fd21b9434c8e0921ee024c34b92e51cd622b614584af11434adc98146f9831e062c01286f9114222b407280df01ce49dc1629298915b00940c5818f0df22284049869701b211ac1ef83d30556499c0de808700ca02f437a87d90ef6489c01280b500ca4b1c6e28bb71c492286133838d05da0b5237cc18b11421be407280df01ce49dc8a892988df3063c01288a10d2e062c85f86f9115a499c04381bd016a0ae403280bd0dea1f643938d6b01523712456c0a91c4d1be60129267010e06f40c788a1016a0ae403280bd0dea1f64393877b0de21fa43ca8697031642fc0048e2318fe22b404381bd0572019405e86f9212d22b634b90bf001222b48f0ce2707620f047094c7f98fe393a37cc6f916f5425e00487599b8a425c1d846f98df21ed43e882b90eb138ce19683b49c47024c34b8e3298ff0ae400480651b9e38ac0fe8603076a0cb411a4b7ba2a2389a450c0250d2e062c85f818f037a021c0048377056e388c3568b7b115622840738c7e91431a6400488ab0c8a499c03280bd0de21fa43ca88a0915712bc95448a18d5a1a5c455809300121a6c450846708d6036c9548b6187be03bc24b48a18d5a1a5c85f8b7b24ce12bc5b086031142373a5b0c25f1c25228621c84d50b5222845b04e239c46037c07392e49c47375c0fe82b70d2e42fc049926700ca02f437886f30fd21fac36c873104ea388c704927105160f7c69a848908d138ce25780fd25ea11aa456c065087222b2711c25f1c4522b604986970b6e16b420e84cf07a611b4234418f804a063c456923f260e3772456c025031e02d40c5809324ce06f40438697115a38cc06c82ab05960b0423592c71b8a37cc1ef860301ca4bc47124e33915a00940c780b5031600249828e33237a0acc15e83b11b7e425e1e08dc29c671a5c0498285006e11a4236846b095e0a0414390bf24ce06f404380650d3202f437887e90dca4bfa63fcdcf0c06393a05ac0b51c6522b60c78697031642fc0129267037a021c0328ded1b7a377415e8c7f260a47844564c7f804a37b46de82bd258a062c049869701b2119c235846d07a60f7c63f929c915b1c2c00483b5065a46146b0921d1bb5063e0c58093004a499c0de808700ca1a5c0c780d9055611ac1ef88ad247e0b0c9628ddf1bb2010c21a80e5257522b60c580930d2e063c06c846b006e0aac84b82c1050622b4970c0e501ce4a6697191451bfd22b614380250d2e062c85f809308d60f7c93381bd010e019405e86f10fd21b6493886ad109213148a2808700ca02f437887e90dca024c34b846708da02749048d190c0622b2938c0651cb249c472450978316024c34b818f01b211ac1e9846708da0aac01292c51bda31fc84b80df25c1063e0c5802524ce06f404380650d2e4c140c7923f258a49cc05e930b21024a646ef530b8d32092432253098c321342982c0930012037407280df01ce4b84142802901b612bc6ff924b1a55063e012838d237a1a5c0c590bf0126499c0de808700ca1a6405e86f10fd21b940c7909705020a14143803708d611a4257846d25ff191492592ff260700f404d52ff9a563464693843925d7180c1d050978d5a00949338087037a0e348de8065017a1be43da87d1258a36f43acc6030c65063e049808700121a5c6f68281050a0a1c01b820508d236ec23690970082026c69a418b8afe062c984857f0eb2378c012818e9c77148c0b34759804a499c04381bd03160aac032857f058237f407280bd0de21fa436c80cb1976398c1658e290d5a1d6445686cf211638ec021807d0882397a456c0bd0df21ed43e8863283171d64012857f1cc6499c0de8087001201940c58de305724bfc4568e2925d602f437986f50fd61f643988727260e4c0a975c0e525d522b66f183770d5a22b4455930181f6036a97fc0250afe398c0c58de305721d6493381bd010e019497f80bd01ca19046fe52ff804a15fc731818b1bc60ae43ac80090dea1f6439392ad1c520ed419692fb260e3732956c6f70f9e1d6c2588e4b01a6398c15c81bd0cba199c1bb86ad074a4ab41968e1502fa150c0b3418b804a15fc7319267037a021c97f818b26014bfe07280df1bfa492c6944759804a15fc97f93051bc61d64984d2291c514c169338087037a396c0738065055602f437c87b50fa2398c16582c11c5237f435686310c36470297fc57f1cb6039c0128e6324ce06f4043800900ca4bfc9808de3057202f437986f50fd61f643988727260601c49828e29260f) (q (ReplayFast.packedGroup 6 0x229611982b7010e06ec03280bd0de21fa43ca802500121a5c94482c304f2398c260926d0ba6396c2ec925a84f308cc15b80870376019405e86f50fb21dec37987eb0e621c5437887e90f2a1b641bb802500121a5c22a915508721be420e846d08a211cc29192af114a09e42eb8287018e13040538d34a513009494486c91cc54a2611982b7010e06ec03280bd0dea1f643bd86f30fd61cc438a86f10fd21e541bb802500121a5c22a91cf188645542eb82c724e3148c959841ca39f0024032869708721be420e84510a4609ec2eb81fd0982375a8aac00900ca1a5c62185d70a46107421d86351ce5310e25984c11cd51be603286970872107494484ce846706ec01280870d2e08cc2258093217e12e4233846b08da00dc1ef86f91b8e4ae4142828305820a1c8aa911b1bf638dc25080432396310c97051558d2e42fc255849d1c924b9493880432456026a6e3c6970896482c24e90891bc91be634b80090972175c291809308d60f7c1e9802b006e42fc1c680650df232ec95c8285237a0b0405e86f10dea1fa43ec86d90ef649c46e38dad1b95371e032841d084a10d43018dc68df31a5c00484b90ba61764049846b07be0f4c233846d089601949058ddf0df210d43bb877b0fd21f643ca86f5099e02f46f282ab22aa49ca119c0250d2e473c11984a1094e4bd68448e5a8467473c15f81bb004a021c00480650d2e02f437886f50fd21f643ca877b0e1608cc91f8de323e6378451384bd1ac2175c082852302a205c46f451f3a47e019434b83d90df212cc6f2843909aa4a2420e46f98012019434b85d70a4647cc20e4233a39e0afc0dd8025258e345c119802503760afc0438065017a1bd43ec870b0df2443600480650d2e372c51384bd1abe175c082852302a205c46e946f981220afc03280bd0dea1f6438586f10fd21ce41c680090d2e1be406880d90bae148c6d68a2725e2443488fd11f0505443601b910ca5e3019492c8e031ac605c40aa4dad81221bd43ec87270de21fa439c86d9057e00240328dfb25c20a1c141803303ea08141178dad065a0ccc9438d6f02d60582970c2bf05c11be604880090d3a0a0414282870052081415486f9097a4a0607680da8df31bc43f48739057e0b846fd423381220afc04381bb00ca02f437a87d90e4e1dec37887e90db2002420992811b9a1b3c118823303ea005c002832d06660a1421280791ae2034429186f8a503021c03280bd0dea1f643bd80090d2e0f6494092e701b2175c29192e108394b9e04886f10fd21b640328285040a366c020807d25c310ec6e9528187b2024403280bd0dea1f643bd80090d2e180c21285230bae036414281f5155d345e048808700ca02f40128009058248d44558281050a0a1c01481f51a2e4a0496ac4bd250b03e406d52818de21fa437280871b5a349c02080969a2f021c03280bd0de21fa43728d1700824a04913c065244d345e37887e90dca021c9428d16a58f0afc04381bb00ca02f437a87d90ef6002434b8de31b7a4b546f08a27097a4b1c6b052d58012019434b83d90c0610948fc85231bca12cc2eb51cf804a2edc34b8e63239e126c8a351cf9bda024465d8dd7071a46f40dd80870012019434b80bd0de21bd43f487d90db21dec8e78e59144e12f46bd92c78bae041419992b78a46189a8e7c3d9239e4ace21d8e72a39f024400480650d2e107403e8523007a01042eb8d351b7603648e752838dea1f6439386f10fd21b646f680911976375c1c691bd0012019494182c103ee4a1c142822f02d600a4019832d066605846bd4bb789822edc954c2d10c692ede00484c103761b249358bb7251e289c88e8dbd1bd235840b8929d866641c2947d2771c96378424d91591c9d49de251849d1bc6456472d526b85620aec6df4bb7801213040dd808700ca02f437a87d90ef62edc925911d1bc1492e34b84c10bae148c0dd8087144e44746de818f1ac12ede34b80090982175c2918065115a0f6420e843b0c6a0b346f448ad9bc645640f046c989820e861638634831f04140c5c3330c4d009634b80250316063c85f8e5707422edc44e8e31115a1b248cc48ad9cea22b415c84ab010e01940fe92278c062aba44ecbb7010e06ec1bb889c976f037c07392e6913b39d415c8697217e395c255809300ca02f437887e90dca227470390f71cd2451425788a11a65227634b90bf176e39d472b84ab0572019405e86f10fd21b6437a87d90ef61c9c1248e750572395c255800900ca37540fe8603046a227420f8423065a0ccc00385231af201ec37cc16b02cd0e86012818b1cea1a5c0c790bf1cae12ac04980871bd632ec6ea82bd0c06489c37c8e3103760e82913c18b1bd6063c07293050582381a1d0cbb70d2e42fc1d08e56976f1a5c85f8e57086a10e472390811cd1063e0c5818f01ca381c07386411cd12dee3018b7891570b04925418f831639840c788ab1c6122b66ea926b03e122ae012818b0152002416292f907611be60048065012232ec16591311baa0a141da83b1050e0af40fa832d076e08bc39187e90e720b748a88e06831f00940c58e75094e021c03281bb057e02f437987eb0e2a1cc43c6818f247e4b546f5418f804a062c73a84a7010e06ec03282bf017a1bcc3f587311baa063c6f5861306ee07f413d418f8316009473a84a7010e06ec03282bf017a) (ReplayFast.packedGroup 6 0x7c46f982b325ad4be687b82c322a208cc3ac90f7255202d425092cd25ad43de11990f7016a128497a915101514bd68de92d79676009434b80090eb2175c2918233010e01948f0ce27144e35a47178105037205c48c3c0bd234e054287bc75925ae08cc3ac8b3b0d2e4b0c71390f7217e126c71450f7967600940048233010e01947138a271ad238bc0dc81710886461a59dd0f7167608cc01291e10152446634b9118a5af0aac31a52c385a618d28f0d0f70eb247828e7c0bd0de21bd43f487d90db21dec8e7841ca3c308cc01286970c6a0b4c88cd0891c5543de59d8697004a00243ac85d30bb2175c291823321ee425e21c849d00ca18d416989d7083a0f4c1ec8e191c512cee1248b3a9c870d3c1da4b3b8466009459d8e338d2e42248a88e2a969312ac20986970012175c291806516920f4c1ec8e190d9e1b042114e198d2e345e049846a969b446406d4b4989561a5c00485d70a46019420e84250876180c6e94b3b84661d641d080b51676180c8a88dc4967701943ac80250d2e00242eb85230ba6176411983a1016a10e4255842313af1ddc3f4879509a91d661198025097a13043ac8e270152002406c8233004a12f48f087598466009426084b30eb238ac054800901b208cc01284b30eb238ac1d883c11c311d6601284c109661a643228249046600944eb84b901b2002459d87591c520ec41e08e148eb300942608233016a0364004861316f2180c3ac4b3b8466009426080b513ae0ae425c849901b2021c0048065031a02f437a87d90ef61c9c84b81fd0c0647e411a8e331c51275e01284c109661a64322823313ae48fc96b8ddc93af08cc01284c1016a12e425980d9019a002459d89d716922d3445591511bb92d3611991511a452d2634d809508e6124c5a449d79bc638a44eb828096932d2c5a6862516912cee1198025093203640438009031a345c13c8b3b115637741d883c11bb52cee1198025098202d424c8d1b1676346268bc233004a130405a84b90932378c6e68b3b857a345a13cc03d07b211cc04c86e90dce1f643f5877b0f2e1be2119c02500121a5c11980dd01ca037c07392af1c860ddc961808d04f21cbc97091cb21122cea972c3330c262af259dc72f071a169c334865d1cb647c492e8dcf06ba0ccc1d08abd0c2639aa397c4b3097a393a13cc0250466037c07392c3011a03949578e4306ee037400486970e5e4b841d0827925ca45142338dcf0912180c4528b3aa5c301c416180da8e5f009425c872ea5871a5c8448d2a84f31a5c1d090891cb639ac3098278a55f1a5c8448dfe9c871a5c8448e3f9a5622ac6f2472f8466039c06f80e5004a12cc6218e5b1bfe34ac4558de506ee184c124827996f6373a119c0250d2e08cc15b837704f2112c85f84b91c8638fc39792892413128484ed2a922351cbe0498697004a12e423583df217e38dc0438dcb213a07f40218065087e01f436c87e90e5e4b0a733c61b04e938fe721802504f212e411984ab093a399c954872381261a5c25c846b07be0f4c01a802b0012174c23384dd056e021c00480651b9e38fc0fe8043086a01f436c87e90d761c8c00c9127020604141968d511ae605840bc8e189ccf1a5c8a380249cbf10fc26740ef81261a5c23583df0056119c1618e2301b603bc84c4e4384f2024c34b8025097211ac1ef90bf0012174c233846d07a6175c2918233056e021c0dd8065017a1bc43f487950dea1f643bd8e430dca17649048e530886133a721c065083a229621d84351c8509e6119837703760094043800900ca1a5c13c84990bae148c4528e671c96289c6b88e5f020a05c40a8870b0fb21c5c0c84e67804a08cc13c88a50d2e002424c85d306ee129c24d844d08a62d2c73392a909ba39aa733c697001212642e9838d0b4e002434b86690cba4a24513835d05d62cac0f7908912ea49740b88e66a5131a5c84ed0891c9d229634b84a3093a4bd213cc233056e06ec01280870012019434b80bd0de61bd43f587d90e2a1cc43c6870b04f242744528e4b144e12f46b885d7020a148c0a881711cbd427613c8233056e021c0dd8065017a1bd43ec870b004a002434b8d5d0bae148c92d92a9221a42740c78e4b144e35c292dc697001235742eb852300ca496c082815102e239ca84ec697004a00246ae85d30bb2175c2918233056e021c0dd8065017a1bd43ec870b0de61fac39886f10fd21e541bb85a7221a07f413d8451031e4274938d08924bb47c46b9525b9cb2289c6bd418f8376021c0c74d5d897a130472c427984660adc04381bb00ca02f437a87d90ef61bcc3f5878d0e621c541bb802500121a5c13c88a51aba175c29186c1083a1cc404380170c1e09ea6aec233056e021c0dd8065017a1bcc3f587150e621e3413c88a50de21fa43ca86d906ee00942598e5b08723574984827aa3b301948e7c00700f946e6367925c914b0ddc15b81bb010e46e213cc025114a09e47318d3589824aa213cc233056e021c0dd8065017a1bd43ec877b0de61fac3988715004a002434b845504f2036416892710bad22964528233056e021c0dd8065017a1bcc3f5873106ee34d46e68dfd03fa476413a4d3584660adc04381bb00ca02f437a87d90ef61bcc3f587310e2a1bc43f4879506ee099c1c6802500121a5c22a91cf188645542eb82d50a46107421d86391ccd))))) (q (q (q (ReplayFast.packedGroup 6 0x19405e86f30fd61c5401292fe920346f401280090d2e4c4c8ec860312022d9c65383770d5a4c446f551d98de61fac3988025010e1a5c941837703fa399c5b4483d83761154012808700ca1a5c06680d90c7646f405e86f10fd21b9441e9265096239a473586ad16d60ddc6f292911c7d20f60dd808700ca02f437b87cf0f62009441e8dd51bae22b645692d0907b06ec0438065017a1bd43ec872701b20334012869723b2180c5b38ca706ee0e6c3568deb107a08d28ecc1bb010e019405e802500121a5c73a8e6b250612bc9568d2786ee1be63088b6888ab349c37c8dc508aa021c00480650d2e47642eb85d30742148c2ec91bd23c210e44eb8758a3b3009404384bd098212e471380b51c52180c1ec91f925ae475e3bc90f78fd61e3237cc6f91a4f126424e84a109360e8488d46f98376115401280870012019434b86f90bae148c1d091bd017a1bcc37a87eb0fb21c54398878d0ef61c2c3ac8d2724b6443403990bf144e063c96d9311258d394e04882c101b5349e34b80090bae148c1d080870376019405e86f50fb21dec3ac86f30fd61e3437887e90f2a1b642e985d91cb2394c22184cf08da349c7258dd38126119a693c025010e476423992a51a4e22ac6f0475980ca10e421146f983761154012808700ca12f426084b9237a02f437886f30dea1fa43f587d90f2a1e343bd87591b9637346eb83d923ae1be23acc0870376019405e86f30fd61e3439886f10fd21b9425c84bd01b203340128759087235747258dd308b6115c309800721ed1d6604381bb00ca02f437987eb0f1a1cc437887e90db2130425e84b901a600943ac8e4b1ba6476422b4759810e06ec03280bd0dea1f643bd86f30fd61c5437887e90db2009400486970eb20ddc0cb8b6701fe005400181050c06107403d91fd1af51d6604381bb00ca02f4975928288ab009404380650d2e1d6422a9309253638c471381bd00e642fc71483a1237a02d405e86f30fd61e348ed92d6a6131a5c24f849b22694a6e22a8759004a00241d091bd26261a5c85f80870376019405e86f30fd61e34012929b08864c24986837716d64c3c739530d8dee1f3c3d886f30fd61e340dd8025010e4c34941530980e6476a94dc6f30fd61c540dd8025010e4a6c97a9308a61f4a9498753098d2e42fc03986f70f9e1ec437987eb0f1a06ec012808700124a0c98486ad0b7e176c9888de8a6271a5c72b8e590d5a2dac48683771bc24c461609304a60f019405e86f10fd21b6403e8005155d4c16048828116070bdc06d44558eb2009404380650d2e033406c849908aa38c471381bd217e12fc71491bd016a02f437886f30fd21fac37287310f1a4b5c0038017260a2c0c6ee530591560a04691828708e6026a96bd2a508ae377423988ab1a45115624c8759004a021c0328697037611548de80bd0de61bdc3f587cf0f1a1ec493290bf25ae4c14983930d06ee4a945b5930f8d5a3982986c4c50d361a5c98486ad0b7e132c22b8c31241622ac24953099cc237ac22b88ab08e634ca983c75900ca009422a8499010e06ec8de80bd260a499437b87cf0f624b5c22180d307a64c1c291842aa60f06ec24c92d11cdd4b5e34b90bf0de61fac3c6802525364c1496b86ad17fd4b5e0dd849901b20334012808725ad4c1637987eb0e2a06ec012808725ff4a0c97ac37703294b5e9798e61254a37aa968c6ad0b854a6e37887e90db24762932c0d9019a009434b8e571cb21ab45b583772536378222ac1bb093203640668087097612fc7258dcb057602f437886f30fd21fac37287150e621e346e98457000e115487bcde111560a0469382870135374e15d80c7019a021c236846f08e638dc69388ab00b6378493280a68eb3009404380650d2e127421c8759074246f46e98e311b8a02d40de8603017a329c37886f50fd21f643ca877b09aa16c42114dd38eb20e848de8439093a009404381890012019434b86690cba06ec05e86f30dea1bdc3f587d90f9e1c543bd87b10846148c07c8dd3012611ac015803501b60b0449d816902c605f41aa4dd38dea1f643bd86f30fd61e34209849d004a021c6e992d121ee1b3c301845723af4a942398dbd1156346287bce750a4e39ca6e9c69707b2106c7308e6318ff1ab465344238826107421183d307b238643678e628eb310e424e8025010e019434b87591c6237140de863b016a46f430180bd194e1bc437a87e90fb21e543bd84d50b62108a59dcd23115637723acc439093a104c2628087001201940dd863b237a130c05e86f10dea1fa43ec86d90f2a1dec59d85231ba61d640b5817500f6001c01f92d11aae180c69e475981a6033434b81630eb200d42ec8c7e9ba7021c0dd8065017a1bdc3e787b10de61fac38a80d9019a00940c4893b25da4bcc142852f03ea489c6af4b3b8dea1f643bd86f30fd61c540dd8439093a00940438065083a2c3e00a8192915b149c6e94759818e034c334865d02ce07cc1e583548467019437986f50fd61f6438a877b083a06ec0128087002a0f640cb83771159009601282330eb20394073911922a24aba3acc759161e43dc96b82cf23ad2c3e97f8b3b161e43de87b8025046638ca59dd2ff0c462cec11986971c4e4bd485f917ca5ff1d6411980b525864b5a97cc69721114b5e0128233223243de3ac823321ee4aa405a84a125f2) (ReplayFast.packedGroup 6 0x3640ef83b5065a0ec41db84bb087203bc0438065017a1bd43ec877b0e4e11c444992fb1b99224e0438065017a1bd43ec877b0de61fac3c686f10fd21e5421c802507b2117420e8523242609bc26a85d9249911c606c80651bfa0f6420e8df10a5e48746b1442381b200240ef83b1076e12ec066843901de021c0328423050a0a04102828708aa11c41578d9b008201f436e87d90e7a0b92238c0d901de01946fe915f07b2010403e86d90fd21ddc8ae841c88ab0364066800907620edc2118281050e019405e86f50fb21c9c891800901b20ed419680cd239a36fa211c0651bb236f415786cc83bf130406c80cd08720094043869703be38c49798deb06ee2cd20efc4bb01b2033421c80ef010e019422a8423050a08140f08dc51be6369c15781de83c313140778025010e019493581e1017a0f6437987eb0f1a117430c845688ab12ec06380cd087203bc043806524fa02f437887e90f2a13542688a0708da38a46f9847308de470469191f71c49108e25d80ef010e01946ec8ddd04670ac405e82330a4e37a2077c02500121a5c2118071247e0b0c22a849908e22404964863524ce224c05a84a701de03f406d890f0c56241a449d267004a002434b844f06ee4a2444992d4920311c424c82c30826128c25480ef1c4618f48f440ef8d2e39a472d80ef0ba511c624c849d0942126c84e445588e211540dd91511c662c1222ad151120211c421182c3247e01c40128087001201943978635259a02f437a87d90e16115492d91d92521115671580b501fa388c22a80daa3b31a5c8ec52918d2e37b46ee8de50d5a03f448780da8e5f1cbc6938e5322aa4a44941844ea52338ac2588e26a5071a5c1bb86ad16d545566938e6b09623962729cde509623782693c4b5097e393a480d15108e2108c161923f004a021c00480650d2e240431a92c1017a1bcc37a87eb0fb21e343bd92831a4e4a8444e85d301de394c36083d924e24552693c08700ca108c91f82c308e2240431a92c1017a01c401280090d2e349c8ecc37716d6224c35680db01fa39aa480c471084648fc04380651202399c96080bd23b238ac2598e30a3b31bcc3f5878d08e2399c211923f004a021c8ec889d096612e462192711cb5399e26084b51cd124062388423058648fc01280870012019448092c1017a1bcc3f5878d1cce4a0e6ee8e2b016a388c9388e289ccf021c03280bd0de61fac3988715004a1a5c693837716d2065c0098e669a4f11c421182c3247e00940048697250637943568e23195618346f149018d2e12ec25a8e5b1c56349c6f2447188460b0c038808700121a5c4808471037606e48a880f9160a35a406d85d70a7e02340498e271a4609e47144471a2a2240421182c300e20094043800900ca1a5c94d92cd017a1bd43ec870b08e24aa492d80b51c62389c85f92d508ab1154714525b858648fc038802500121a5c22785d70ba6496c077927906ee2da4449861325aa392a93cc52300ca378429f8d611bd204140b88150889f1a5c72b8deb1cea42fc1bb844f1cc111c604380651202108c161929b259a02f437987eb0f1a48fc012869724f24a44238529b9202108c91f8025010e0024032869708724a6c31d92c1017a1bcc3f5878d2542377405a8e3124e2174c0778e28a5431bd43ec877b0de61fac3c68715084648fc01280870012019434b889d0bae174c29180ef083a394c00a92dc913b00940438e751bd622749388e60a5372404211923f004a021c032869724f24b0405e86f30fd61e349488ddd016a49c47148093257d4a464808423058648fc03880250312002434b80f901b6224c48786ad24a149e621182c30c6a24068a889009c2712fc709527187b24a92932c41d002a0f640ab8d70a49b1a5c5b58b630b622d62238cddd1c4e02d485f8e290c2611c422d51f386ee2da45b5862516cd47860cb800300f9476691f8deb0972394e37a87d90ef61bc43f48795247e47cc6f149019202131498584229203108c91f80250d2e130425d84bf160a24045d9ce271bc2349c7254b05837606f47184901810e019458280bd12022ecc15b8e0c9767108c91f89011bb52c1648084390982108c91f86f10fd21e5426a8e1f097610e46ed8e0d140f009434b823306ee16c45b54901848a108e21182c50012452241eca0701791f3615a912688ab1a5c04892a1120d108e22a84230c8238aa211c455004a002434b86690cba108c24c883d0742240494490bf144e0d749678bb30f9a0ccc583862b16092ece34b914692031a5c00480250312104c25591e91cd6388c84082c1114a494459a483d89321a5c41e92671cea12ac25392a3262520f624c83a0884706ec22a808700ca20f448083a1237a02f437a87d90ef61c2c2118b49221a20f422a89010376021c0328009074246f405e86f50fb21dec385842316921a5c2eb85230b4e063c93844238d2e00242eb852300ca496c95984229203009434b80cd01b212cc25c8c430e5e373c72d8603194a2d9c653861307264b1c5d982f5050120f622a802500121a5c41e83a1120237546e78dd70d5a03f45b5890d121e036c1bb924c920306ec043806508aa20f41d091bd017a1bdc3e787b1004a1a5c48090bf23b2394c1bb8b6924f22daa729c073001247847348deb01fa394a8f0c073037600948edd2d10a4610b28ecc1bb010e)) (q (ReplayFast.packedGroup 6 0x11c47158e27016a42fc71492a507ae422c7124471804a0164133872f237a1f1c043869706ee2da40cb801304ea0a2c8e584710df324b46eb447180b21f1c043802506ee065c00180ff0d2e22445b5800900ca449c1f78079065a11c40b5816125bd08ce3f680590f8e021c032810d237a02f437887e90db208cc7158e2721163894021928d00f908ce3f680590f8e021c032810d237a02f437b87cf0f621bd43ec870b004a08cc6eb8dcb221a373c03984b123b63752119c7ed00b21f1c0438065021a46f405e808101de212445680910df2034406c82331b5a47041438429006e0a0a238c6970c4a11c45b44233810e019405e86f10fd21b6472c8233211601f472484411ce522b63f6810d00b203bc01280090d2e0b546f6920b1bc21cbc2258073258e113c356890f26011be604886f901011fb602c87c7010e019408691bd017a1bd43ec87270de61fac38a87ed115a0ddc6e28d6b016922b6012808703291fb608691bd00b21f1c040808700ca1fb46e28ddd016a02443018aaf112707d4141828723811fb60128059021a1f1c0438065237a02f437b87cf0f621bd43ec877b0fda375c6de8893169222b46ea489381b24b9a3f6c02500b204343e3808700ca46f405e86f50fb21c9c37887e90e7202043f6809123820b8c1438b2f05060cb40fa822e8fdb104c34b8ded240a180c5b3839b194d1be614286f905011f5e05e86f30fd61c5401292f48f8f06ec88c8b04821b1f1c31c80ef24fa020402c80250d3a1a5c334865d0d32373c71581fd03760ddc08682891b6609641aa83d1165e2c9a3e3c639010201646e78de51c560aec04882cd050a0a040dd86f983ea0a1c086408181de0204054808100b203bc6ff84b52585020602c80ef1bfe009404380651be606ec37c8e09057e02f437986f50dee1fac3ec87cf0e2a1cc43c6870b0f621f1c6fd854b010248fc96c8dd8810312c40398df31c1206ec0128dbf0102476c70347c781de37cc0dd808700ca1be470482bf017a1bd43ec877b00b200943eb923f0f8d1f5e7048dff03c212cc5a446f980b203bc6ff84b5004a1a5c3eb854b223a376492186f88faf03bc6f981bb00b237fc8ac87c79bb2224c21d8e0280b3009400486970cd2197402c8499093a128424d93092236482496187d7217e289c7148dcd0f8e2eda3ebc4a1093a126c88d93090932009434b8e271c96024c23592b91b8e0f7c1bb8e37087e2cd23e3c35d1ae218561bb8333156d152e34b91c480b31314077869900b21912238c39305c508ce0438065017a1bcc3f58715004a000c0c9410d810e019405e86f50fb21c9c0129123045e0cb4597408180121a5c2eb853f0a464bc202cc0810012016416983b5021a4aa41a08e12821b03bc08592c300120b4c1da832d010e019426084bf1b96395c15781bd22e202f48f18de0821737ec25f92c280b30204012869700b248fc95484bb097e2eca02cc0810216002434b810d00b206ec0dc8b051c4e470c6b440598102042c0868025010e019434b82331c4e371485f911d055e38a46ee80bd0de61fac31a87150f1a032c06291c1050e0a2c1448d231b4e0164053846d08b609bc0ca42338102042c012808700ca0ac405e86f30fd61c54398823306ee065c009854a8467020408582b1021a44746f0847100e610fc21483dd1bbd0436012808700ca033406c84c1097e2c146e58e27057602f437886f50fd21f6439c872723820b8c1438b2f05020cb48938de08217188c0778025010e019434b8df31bf606ec85f84bf223a37f49548dd9248649ac5b48b6b017a18545b386f30d021fac30387150f8e065c3f6810d02161f5a040c4c501de1a64040864483c31a5c6f98dbf1c12381c0efc6ad0c06329a040c1df2586077c95480090d2e02040dd8b050bae174c29185d9212d02060ef843901de021c004806503c249f405e86f10de61bd43f487eb0fb21b6438a877b0e4e08cc1bb8dc5224e01f4040832d000e05ac31a841d01a2148c0a681671ad1224e043806501de49f405e86f50fb21dec37987eb0e2a1bc43f486d904ce00940048697248622440cb80ff002a000c082841d00f647f46b141e181de0784449926b055e3712449c1e103be10e488e8471810e019405e86f50fb21c9c37987eb0e2a1bc43f487390db200946de8ddd00fa000c0028197045e0e3c17141e181de37cc6ec92b903c1077e26280ef0d32077c3224233804a021c03291e083bf077c06c8009098208cc5828e43233108ce25d84c103be48fc06c8439082603bc012800900ca1a5c32e866704660ec41da83b7065a0d041a7854d08e2224c156879b18f609c45ac4893887203bc0438065017a1bd43ec877b0e1649943cd8e1f11264aaa3cdce070a5e358a238c4131bd6378c6b083d9230a14bc3888781083908ce25d84c1087203bc012808700ca08cc93e80bd0de21bcc3f487eb0f2a1c5426a847125ea38c2238c4390bb6281c7174233897613040ef923f087203bc04380651bba37ac1198dd883bf1314077869903be191222acdf3250638220efc0d901de002403284c103be02dc0de8b051baa381c1d883b5076e0cb421186bd1bd5108e06c80cd050a0a040fa828722d9077e26080d901de021c004806503be0ed419684231baa381c15780bd23c61152211c0ef0846099c238879b056a36fa238c4230012) (q (ReplayFast.packedGroup 6 0x4ac0328ac9011202f437a87d90e162d9c3098dcd1ae227446a74b6780ca35ec6ab89d11bad2b2624c80d9019a019403a85b31b7a35840458333017a469c8e9490181ce126406c80cd004a04ac03286971b1a366485f92191b1e48d44558281011635f468a8287017a010423991f5013518b631d8ac9224a130c0698697019a00240ce803301b22402261c0d9019a1a5c004819d00660a1408880ff224a009409586690cba0d7426184b90c5a2d360df8d7b1ae21be63098d608c5b49cc0738499004a04ac032862d164e022405e86f50fb21c2c37c80650c0635ec6ab89d1866646fa316c0e709320364066806500b2398c6e685b31ae2353c0fe80890c59130e89286690cba0d7420980d9019a1a5c004819d00660a14939811101fe00d421c80e7098a12640128065032a130c234846d16922744974808901012d26012819524e6019473a8deb1baa35e46aa80890c0607f4316c33302da18b458d49d1a4e6039c03289d1164e022494c4b279bda180c6de49d1a4e6039c0328b0f01122742587cded1b7a3584356833316352b26012812b1b322b2491f860f1b012b260128d99057e10e4073849902561a5c6bf86031592486425c8d97140e31fa564c02500ca22ac8f58d14940f00946cc8d7f0c06104c15f80e7098a126403281950986365c356893513a302f437886f50fd21f643ca877b22f124ee892892d833a00cc48049078a5e4ac2480c6690cba08ec1228356915b0aec6de48a1811e06740139284913b009406f80e71a5606846c848918a5e4ac46a8472f807e05b403c41e1804a13040ca84bb09320334004869703c2363c7308dcd224a06746b880ff06664a52391c41d0d7b456c36c4455804a002434b8d891bba023c22a462b804a002434b8d8d08aa37822d9c02500121a5c6c78de308ab47440ce41e1804a04ac22880ba832b06fc0e18d79224a365a05dc08b08720194040c0bd21f61bc202cc0650116479c8fc40258012016406e80e501ce009404092e31bfe023405480ad85a612d489c8b4c81034544012c05901ce03940128081015a02ec95784551c0d04366e280b50d2e389c3018ca4815b009402c80e501be039c04080ad0d2e02ec97192af1be638246ec808d1c0e32ec35681e11bf6422c6fb91bb17fd03be17680da8177009402c80e501be039c0408641015b1a5c6ff8e2b1cd647cc71f408180b2039c07280dd004a002434e86970d32020425a863d021a4b8c6f9808d06ee224406d82d11b7e02b43f68ab707a249641b8897102c2043c70181731a8102b60048081096a18f402c80e701ca04346f98377004a1a5c06e92e3011a224406d82d11b7e02ac05681948103016407380e50c7637fa02cc0ef00b202a402c808109324b0a02cc081004a1a5c35e80bb24ce1cbc02c837716d22dac315912e80b3020405d926700b21a5c8be80b51c6242fc255928881771c8c05d82d124d902ee04080590176489488c8e3081771c8c34b90890b661a5c01286bd06ee224404080ef00121a7434c8dd501762adc3f6833307a235e41b8897102c2043c73781731aa902ee1bb8025017637522d9c6bd06ee009434b8b6b010216cc5b186c5113a07b43f6489d804a02ee05c80bb032b021c032832d224e1cac3da871b0329212614589e88e471af4040849900b2009400486970cd2197471592a906ee373c3918e4f217e396c252925d23e20ccc1ae8ab68e47020424c92a900b2128c2548e5b0e4639a23f6cb2f15911af604086970d7a499c39787d70956129c844869722691f5e34b912e8f8f0da41aa472f8102499c02c86971cd639a425584a7251242fc72d46bd8102108c6ee86bd2416112c2528bb71bd51af625492771b8e37aa211c499223904366ff8dd9059a2742040c0ef021a0204054423380ca108a040c10d0102016400482d3076a08cc15686bd24da0cb40438dcf069e4aa46b98d271cce04140dc92948d7b020411982ad00120434238c2d3076a0cb41d883b7089f019435e4233821a0b4c04080590c7200241da832d07620edc0328de5012232ec89882851b9e0a1c0fa82af22d90436040805901de009404380650d2e1f1c086923f24c602f437987eb0e2a1e34119844f0e5e11c405a8e27217e38a458792a488e31f1c238472f889e08cc02c87c7010e019404080ef021a48fc93180bd0de61fac3c686f10fd21b9401286970e5e38ac05a92711c52024c8a284af1142348a397c44f00b21f1c0438065010203bc086923f24c61f5a227c23300b21f1c0438065010203bc086923f24c602f437b87cf0f621bd43ec870b004a37746ed87ed0e5e378422780710859113e6f680250a4649e4968844e8fdb1fb4086923f00b237946ee82331bda1f1c0438065010203bc93180bd0dee1f3c3d886f30fd61e3438a8071004a062400486971092422449d889d02fa38ec9684849a47e021c34b832d068a4ba46b085d7020a4ada3f6c10d247e01646f28ddd046637b43e3808700ca02040779263017a1bcc3f5878d004a1a5c25984af113a378c35683d908ae1864655423380b21f1c0438065010203bc086923f24c602f437987eb0e2a0b4411987ed24da38aa3f6c02508e3021c97a423385a248fc9368de4821b01643e38081004a021c0328697021a46f405e86f10de61bd43f487eb0fb21b6439c87150e621e3439387ed0466) (ReplayFast.packedGroup 6 0xb3407f926b00ca1b142eb8523164a36f46af8d3d1b9a02240b681510e0e1c343f487cf0db21bdc31580bc964b02ec34b800900b20fbc5a4808f224a22740ce8027022200d4935842913ad18ae34b849b211218aa362c05901762d2404791250012227434b819d022218d4166926b00ca2c946de92751abe34f46ea808902da1b148c44b2580b202ec1f78b49011e4494004889d0d2e06740138111006a49ac4eb865d0cce2c924ebcd6f13ae35325a4c0251b1e009488e8b2f9b02184409543ef81764aa405d841307de449445d8059113a1a5c0478009033a04449358635059a0784564cdcd1ae2353c4ebc33302da41c245dc02500121a5c32e8667032a22862a485d6913b068497141e187b2128c045926b0d2e023c004819d022203fc8928065017a1bc437986f50fd21fac3ec86d90d7e1c2c39381e1113a09ce6af8d3d04e64ac244ec697011e00240ce811101fe449403281fd003200fc69b8333224d078634b808f0012067408891251a7e35840f08dbc87df02ec0128d8f25520f642518059004a360c07283ef1b2a1a5c00485d30bb2175c291802500ca10ec20e89d711750fbe0128d7f0c6a0b346c081fd0946022c15880e50256019434b8195017a1bc437a87e90fb21ce43ca87270c720b84171822f1b2209bc1ca843909a211445b540bb80b2009400480650d2e033406c8499096a130425f889d032a0fbc892819d00660444142893b0176392c6b78d4d011600fc0b691888177016406c80cd0d2e00241f7819d0066449406988a1017524ee93e92631bb12286334865d047609341ab4881913a019469f8d611bca00fc95a40bb81b2033434b800900b20fbc0ce8033050a044407f9125004a13040ca84b5113a1264032926b1592022405e86f10fd21b6431580bb1b9a35c40f08d4e8c5722746e78d731aa207860b68a2881770f6424c805924d600942608195096a227403280d9019a1a5c00483ef033a00cc142912501fe04445648089017a1bd43ec877b0cd219741ae8667097e1534095843903c202ec20e8b2f0fda11cc3cd921304de06840f6924d1a650fbe01284c1032a12d444e84bf093201946c18d8f1b22365c6c682b1011610e405e86f10fd21e5426a85db1b290166012812b0012019434b863b00b2362435980b5011e067491880350222351c0b683ef01120ae43098e29217e11ac7138499095e12e444e8e2b1c6210e40e0888087df016422a82c11bb9016631d80090d361a5c3158059247e0b0c4508bb70c5a1314049846708d62d8497040598c560094004869700b20fbc04990bf08d6363401a819c87df016431d91bd0c56009409580090d2e0fbc0479125033a2284013803501fe044416089351276184c2148e4a927744946f18d61037e24ca49ac0651af637b46eb81bf066644fc5b349338d2e023c004819d022203fc89280250256019404584a70c2636f469f8d6102da0ccc0a7870d0f9e1bdc05e80df125b068468d4759804a065434b808f0012067408880ff224a01946f68e7516ce0224933870d0f9e1bdc49680bc87df00940048d8d0c5a01cc98840598c7646f431580250012019434b80590bae148c3ac844b012611ac01b803507a644446cc8d7f120a12ac212877f0f6a1cac890802500ca0fbc6c047598c561a5c00480590bae148c209863b237a19743338759224a15223acc41323d200940328d991afe363c316860307b248d42128d7d0efe07dc3da872b0461016631d91bd0c56009400480650d2e065402c844b012611ac01a83d307be44446c58d991b2e241421a84ab0d5a107c49a877b0fb21bd405e80df113a451468a40598cba18ec20991bd0c56009409580090cd2199c8f480590eb24494450835d0a9a0b0448080891266184c3678e611ae21ab449d49338d2e023c004819d01fe449401281951af64bb46eb83330c4e24b606f91428eb300940048d911b3235fc6cb862d01fa1ab43018091058224cc06d40598c76104c8f48025032a46f4315812b0012019434b86690cba039c02c808f224a0674450835d01fe044416089011692022405e86f50fb21dec385875916ce14bc8ca405981ce104c8f480251b3235fc6c7860300b1228634b88a08c5b0094953462b8c5618b406c80d30c7648fc5db91250d2e0334004892c988702243134bb7804a04ac0048d911b32388c90c462d804a18ac587819501b2033431d812b00121a5c8de862d22aa2edc892819d006603fc08882851ca6184c62190bf1c46393a621cbb3113a12c47254bb79b2212c46c64b0f81b20334012812b00121a5c2598c430972364472d819d0c2600cc1428de48c5b197431d84130c56036401280090cce18b47118e6b1b22373c7348603224a1ab46b9854d127714bc649462d804a065431d91bd01b2033409580090d2e19a432e862d224a06741ae803301fe04441428bb301be24048a18613034234a2480cdeb164e2c3a316c49901b20334012812b1b3235fc6c79219011622ac1428d1503ea037c913462b81b2034c066863b004a002434b862d0c5606545db923f24e624ec4804bb7804a18b431581950c7646f45db462b81b2034c0668025025600246ae92d5097218ac3098e4a976f039c24c80d9019a00240328697120244940ce803301fe04441428bb3089642fc9058dcb1ade3534044833302da468a5d9c499004a)))) (q (q (ReplayFast.packedGroup 6 0xec05d82ab04e6449465f42738076002415583b1004a35fc15782d91b0502ee01d80bb245204468928cbf007502ee02c80251b06363c6bf80bb094a126c6cb92f91b2102ee0128d8f011600ec0048065017a45c437a862d1b021f64169872718ae0ed202cc03b004a0024334865d058a0ec41da83c106fa0d6201dc0250012019434b805900763624359808f224a067444e8033006a03fc08880bb1c5242fc23584691c4e036424c84bb095e12e42368455050a4b0471880890382152c05e40bb804a00ec3598d890d2e023c004819d0222351c0b68059113a48c4095808b0176371491f8ddd1276184c05a827324fe070469a8e3084e7126495440bb8116009401d86b31b121a5c0478009033a04446a3816d00b222749188a290db61fac37380bb038238c488c81a11a4611cc04c40bb80b200ec6f980250d66362434b808f001206740888d4702da227451486d90fd21c1c37882af011603fc03280bd02a2126425285230bae38c201dc059004a002403286970076024c85f80bb00e248fc49d81e104e602ac05c81950972175c2e98e1908ce22ec29183d307be11b48928d8d114a179c20e8d910eee425426142738d2e42fc049802500121a6413c8d8d033a00d4139846a84f31a5c049800900ca0fbc13c819d113a00d407f811108d611a424c84af097211b42a580bd01120214496454b80ca1bc437a87e90fb21e5438584c31ae6224473444c38872134213cc0250012019434b8d831ab246346cc80e5095602f437a87d90ef609e470c83d307be362c21a841d0a4614bc2eb8d9687df00940048065224a360c8c68d9901ca12ac05e86f10dea1fa43ec86d90ef609e470c803507a60f7c6c58043086a49a213cc69904e712bc32241e189764aa205dc697007642fc012800900ca02ec05580b9032a12e42eb8e191176148c1e983df224a362c6c688a500861c8c03e40bb80b249ac34b803b217e024c2258025001202ec2a58d8d1b960394892819d0222275a05dc059007649ac0588697217e024c00486690cba199c05d9125033a0d7401a846b098612bc25c8d731b9e39ac734854d06661ab42978b00817749ac058844b004a01946cc8d831afe241425580e524c202ec70c83df1b1610d49839197001e08c205dc0251b3212ac22589051afe1a5c25784b901763644503890281631a5c85f80250012019425d92b91c3200d41ef91111b16360c6c6918d008610d4072807d0db21fa437880bd093a18e46c8403b804a04ac058803b247e18b48928b4d016200ec91f862d0d2e023c004819d0222016444e912524e6078403282731ae2353c6f1803f02da02248a080bd093248249338e5b21123982139c0b1007648fc3168697011e00240ce811100b22274892927300ca022c13980bd094a129c24d91471ce909ce012812b247e0fbc03286f10fd21b6413986130e5e34fa139c6f10fd21b64032872f1aad00ee0588059004a1a5c34c862b00b202c40f091bd00761a5c0478009033a044444e9125159202c48de805903c200ec1398279094a129c24d87d71cd509e683d808b0d2e023c004819d022203fc44e912500ca02f437a87d90e1609e4045879a84f301946b18d4113a236fa139c697011e00240ce811101fe44944998934807700940048d990c5a360c6c78d8d1afe022c253803b037e06545138d5880770394048802500ca02f437886f50dee1fa43ec87cf0db21ce439387b1007635641998893045d00ee0728091004a00245138d970d5a00ec019911e807701cc048802500ca09cc94380791afa00ec021820500720f746c54273804a00245138d9700e601940b5816102c60cb4291822f0b823654002857100f907860588059004a04ac0f0923f0c5a449444e8b4d0c5a1a5c0478009033a04448929273082647a4032827304f2378c6b88d4f011200fc0b680bd0de21fa436c86c100f509e634b8009224a104c32e8667114249cc032808b017a1bc43f486d9004a04ac8928697011e00240ce811109662c3c44082790c26450a139c62d0d2e023c004819d022203fc892841323d20094095806504e6022c05e86f50fb21c2c1f786c50c264bb49588d568d8b019469f89071bd50fbe37c8d7a84e701946f18d711a9e3984044816d0a5e461a0f0c4130162016401291bd07de44940f081951176130c58741e180b202c48de83ef0d2e023c004819d022203fc019865d224a227420986670d8a228405891bd00b20fbc0479125113a1a5c004819d006603fc08886c5082647a403288f9017a1bd43ec870b04e602c402c91bd07de449447c8697011e00240ce80ff0cd219741ae889d082647a40f0875920f61e6e143879a91f3199c32e84130a9a022c7318d711cc21b3c29788f88f3701948e047599bfa49646b1879b0116189a0f0c3ef011e449444e86970012067401980ff02221b1420991e900ca07844808759011246e2362c0d9050a2eca1f7c41323d2009434b86991b32363c6bf83ef0c5746740ca43ef8c06022c0128d8301ca019455781f7247a35f205dc091004a019406c828503ea2abc1188195232e10e458740b181764aa41f780bb00b2009400486971692023c892819d022218d4166862b016206fc0e181951ac634dc6b0803f034242246bb8d1324ba45cc1458443245d18ae02c80bb1692023c8928009113a1a5c0ce81110c6a) (q (ReplayFast.packedGroup 6 0xa140148281050e22ac91a81bb04a609cc1308009016a33fa139c0fd0962036a05ac0091a1a129c67380690169094e012809105820a14014923511560a0414380ad010e06ec13091e9238e002467f80b5021a078607e81df8966036a086c0090d2e339c6868cfd211e077c68540ad804a024416082851156002434d86690cba199c31e849303c2130425f80ad1b2e36346c48d8f19be35fc6c88d15021a11cc1ae8d590a9a0ccc2978ae4815b00940f084bf09821a6c455863d09260244160828504ce002434b865d0cce02b467a8e291c562cec7188e27021a11cc2bf8d690a9a14bc61141e181220b041428029260902b604380ad0c7a009404882c105020a1c14288ab246a099c8e386c9251e078408682531b9a35c47258e5b1a52398415d8333020a14bc071862684a71b2432e866906ba471c04388ab0c7a0244160828503ea0a04143923504a60414139857f05de1fb2139ce691cae36e469983d9008e11cc071809b00324b2c37442538d36124c34b92d31ae6344c2398b4518620e6c57341e1801202d467f410d806600a4334865d0cce09741aa854302d102d60048ce71a06338c66982bb008e11cc07180b3a492026a012c025015a4a9c0dd81b9160a38a46e28ddd016a35a451386131c4e0434301818d16f102b60568d890d920652056c6c916090096004802501664a9c0f0827300b219a432e835d015a1a5c1bb82531b9a35c4731806903fa04141998ac1157a1ab43128e61046a12f42eb872b0a461ed4387815684a719a432e825284f315fc96983331ba909ce00480590cba02cc0f092a70cd200941ae837704e637346b88e630d9e0ccc55d427383c202cc95386690cba0094129c35d04a509ae34b865d0cce2282129c37704c200246738cdb25ca34320f0c0b3254e19a432e802506ba02b4004869719d237746f18dbd1ac237b4034810506660784209826b097a175c29181570e1a1f3c39482531b3a07dc117426b8d2e37ac96282338d5a2c1a0f0cded1bc22c9c3068b18816702cc5978d8e81670b1c01280b30e7e19a432e835d0d9204440f0825d1c190786333865d0d9215341bb81e125a608cc6e68e4b1cc20ccc2978ab483c31a5c3f68ab716b207841e581ef12e205346b342338cce19742a692d30afe375472b8333156a14ac73741e18d2e2adc9268dd5066635e2088c6690cba0d74004869719ce336c67a908f0c2902ce31e82c70cd219741ae80090d361a5c6748ddd1bc636f46b0806d01ea0ccc05984bf01b6023444188770926114443740b39ac21a5c32e86670d9237842a68deb0a5e15fc57b4025816600949538261016f002434b8ce719ea33fc68683770c262da48478a2716f633f2012c3a10012197433384c1097e009405b8cde804b12fc26080090cba199c0888025016e342a088c0090cba199c67f80b78a860442012c4bf238e126407c80b3015a46342bf80250fd61bcc3bc87af017a02dc0bd81110a4616f42ec82f903e504460bd806f0cd219740b3825d06a902de2bf84bf238e130424c863d00121a6c34b869919ea340c67e837707b22dac05b85ef16c502de2d880b6804b15fc25f84c10932033407c863d0d361a643c680bb02f600947158e2707b2115c23684731a46013c05382ef0bde07ca012c4c10e621c542bf869706ee009430d8b6881771cc40048ce719ea07f41bb861104f502de266841c815f378c6f684a71b7a01a434b86f50dee1f643e7877b0f6202dc0578dea816f0024674817b1bc637b42538d811bba1a5c356857f0b7e170c4dd855b1bd102ce0048ce904ba376a058cded1bc22c9c88940af944e175c6f0852307b22c9c21240ad815a0adc15a8dc4815b22b46ee405984c233d201dc57f1c3d009613a801303fa065c6e6857f1ba9002601d915100120094059803a801300ec012923f00b20b640d09163015e009401d82d903e2002402c808f059e01c41d883b503d2036c260834f015a358c0e08e0680b300ec0128009059e0ed41a7923f015a466c69a862c804b00ec00486970162024c0129125033a00d423580d9197d0096058809300b202b405580b70076009400486971afe360c05d8d8105960ec41da8285076e0cb401b823308d502ee02c80251b0635fc01d80a9015a02ac05b803b001211c2058c0b100b200ec05d80a882171f3c38140bb807644941698cbe8163016405680ab016e00ec012800900ca35fc6c180b1012244c41658285050e0ec41da81f522e902c601280ad015602dc01d80090c5a11c46c040ad807602b405882d9016707840f840b1815a024c00486970162067401a846b01b20442058c0ad00b200ec0128d7f1b060abc05880a8815b00ec056827322a22272056c03b0176002416783b5069e0ec491f827906fa023c90d82d903e206840f49163015a0e7405980afa44602ba059c0b3007600940958d411bb234740858dff007e05b41358439245d0e766b182ad1ac10df601d80251b020ab485b4279807602ec00482cf076201c4032869704f2023c0ce921b01fe07a406d849906fa02f4044808b0b650df601d8009059e0ed41a0832d00ca1bd43ec870b06fa48cc0a7437d8076002416783b5068200941ce42d9a2a200ea13cc03b0176002416783b5068200946c340bb807619a432e80bb04e6449444e91b324ae0f041ac427381ca00ec01290b68177) (ReplayFast.packedGroup 6 0x34d4847410d80121a5c34c8d0d233a04320c2c025247e49ba088c025048e00241228cf0817733d41258e0c816f483c13d4025804a361c004826319bd02d60ea8a26816301548414025804a00ea056c00904c633d201dc00919ea098c70640258076009434c8697233a02b2057c0b507262bb2056c00904a602bc01d8025001202dc05880ad0176342c1318e1e8177129c93581bb0cd219742bf86ad06fa1fb41ae81c702fa098c0438009017603b40f981a90bb2335c2df81030f6e064c3af871c81771a5c48580bb231e031405e81f30dee17643e787b10b7d02b6012803b016202bc05b8697021a02b46ea8deb07de0ddc3098111073902b6012803b015e02dc334865d0afe4a0c1be87ed1b7a02b40e3835c821b0024674908f2506342a058ce0704e615fc058837c816f49ac0dd8087001219a432e8d0d1bae39d403680f300d2499c2bf837d0fda061412b832d06ba36ec0e381f703e608bc2ec872b0f6a1c6c3d981930b7a03fc2918162815f0094004869d0d320f44057826319fd02be34c80250d3a0f4401d8009015e02dc1318ce6816f02dc1db806904f2098c004810d211e342c3568365046605f40e38697137601cc04880090d3a1a6c32b86690cce0584019810f0506335c28d829d18b60ca40938a9684f3129c058926b0376021c05d80d101aa098c004908f1a16463c35680bd0dee1f3c3ad87b107464b441968523046605f40b340b78012098c68640b18122002467680f3030a095c0588021009e44cc14140b18012020c67640af8d32009434e83d100760024139827903b602b46738dbd1baa0e841ce80b1250502b6012803b04e609e4334865d015a0d741318232815b129c05780ed011a00ec01282d50d2e01bc06d80ad016e0ddc30983ef022302c45b440ad801233a405684b107dd02be034802504e600ec93581bb010e0024088839d1a3633a405680e107de12c405780bc84f3002434e86971a1a37b49288e7504ae15fc1508dbb04eb0a244f44273801233b46df8dd90a960fba118c069046102ee048869d22c20a0201dc009017600ec129ccff04c6385205dc0bb059a485201dc69d004a02ec04882cd05020a1410282a901da00a493581bb010e108c06d84b5098212fc8e3825304e6098c01d837c84e70b340488281050e45fc8e042538012115467640bba36a02ea088c02504a60e74088854b04e5094e34e82a50cd219741ae80090d2e33a46ec8dbd1bd635842bf833306fa277412b91828177009493581bb010e02ec6e68de300d207f41bb8253001233fc0278275030a385213ac0f3010701b404142539bc637f434e869b0d2e0a94694828b01c227a413a89f10e621fac37980bd0b7239848448e5b0926279c26389e48177009434b8253211203ec261854b073a02ec036804f05b202c6027854b06ee1a5c844926b0376021c34e857f1baa01a405887eb0de61c943ab844d017a09e416d8e1f08e2449a13cc06d01f61a5c84481bb073e452c13c444d8d2e4224737869b0cae199c229844d169612348588e470a3e35542848b548163021c05840bb8d2e4224012926b010e00246738111211e01a40fe837d017605f43f587250eae16cc62b87ec8b6701bc1bb81bb010e00241db839f065a058407f81970e321f3c39a827505120964671439d86ee009493581bb010e1a7434b82a50b660e7414580e113d220944f7857f08a6375405e81fd24a916ce0048697211e2124669454b86ee03ec34b908900121a746768e0700da15fc1be818504ae0a846d089e9051e290468e44c381f61a5c844926b037600246748dd91b7a37ac0368069094a15fc1be81851482002467480871a36038405e86f10de61fa43f586e50e2a0384043819304ae000c8c1809688e30e544f882570541119e37b80bc88ab381c2bf826306f9094e012869704a611546de8377074213042e984671b7e36f46e7869d0d360a942498d1908e60a2c4f343a18742375222ac02504a61a5c1f784c10ba6119c22a446b89364532233c04f01e601b40f3808288ab130434b85d70a46169c034926b0d3a1a6c152849308ce0ddc22a8dff1a560a2c4f789e908a2279a22ac0690376021c24d846b1a3a34bc07480bd031e1bd468987d908aa4792235c49b06ee03cc03680e308e6063c4f3828b051e358c6d0817b00a6020a233c4c10d2e175c291926b0376021c6ec8d1b1bca37a4070849b017a492c37a8de10fb211561ec843724a50fbe034926b037609cc1f78377074239a424d8454874309cc02780f300da0e8222ac0871c0e03a405e86f30fd602c638a81a9016235521f7c04f01e601b46f583a18afe0b661be8185010509ce34e869b0d2e0a94249827306ee0e7416c8dff1cd20a2c2bf89e8873b1a7415286971a3a34cc2bf89e92306095c1bec69d0cd2197434c835507a21fb216cc69708e6279c5a2828b0afe381a139c69d054a1a5c334865d1bb2346c6f58de50afe11cc5068b451862460c1cd825706aa2b9a129d26b0376021c0048ce71a0633a4676806901d2126c1bb81fd017a1bcc3f587150e6209d41458cd30352335c058c103032100960588025039619a432e825306ba18ec130823380121a5c6738cdb1a1a423c68583330465094e0e38024816b1a5c55e8ab708a22aca058c00900b102b60588dea804b49040048059010e02b401280910582))) (q (ReplayFast.packedGroup 6 0xf7429f87be9177021c03482bb037644f2456c1af0d5522ae2fd867087d30fa41f38670914b1e0420e48a181120adc922489d87120c9205bc089056e0ddc05b48938b3a123a448c6530b81190e0d881af0c85220625890b290ff13c428c48778a520542437c1f7250e288c117484986120c9241ec5e703e5209601e843f08f61fc603d87eba45602623f4c1d502c11f861e083aa8f270ad40fe808900d2477c8ee87928c87190c35547d981be00f403c47d781b213923eac5a10d551f4e1bb81bb03211f4616281d703c11f260eb87c88f9f0f5420e437d83a601bc1be47cd87c610323e5c351069a19c23e4c2d321491f1625e853f08591efe25e81108f7b415c25690548f6f0bfc1bc47b588f602623d9c5a10a351ec688582348c2b054485686148f5f12c427247ab8c7e1aaa3d4c03708151e9e0a8918b0df91e8629781568f3b1424096479b87ba04423c9c22f0f1b0cb41d5475d851600f43ae478b841208aa3c4cda900f91e1e25f85d08f0b074c3bdc10f02c11dde16983b28eeb0edc1d5476f9b5201e23b5c0f1091a029a3b4c3dd08191d7e8e486e08ebb09dc97e80788eb71bc41dd43e387c60f8433847598e961d023abc2ad051207e490082768e9b1b742ee4749855e1cae0708047052a1caa39fc0fb09c91cd61ad81628e630384398423381c20abc1194731a3fe025a397c36503e50d6e346835486a70d4c331835a8257070c095472b810a46c2393c069155d1c8e034883c889f0abc227472180d6465a38fc089242d1c760738e5e8e37022c9384719895a4b420c7c2bb031d1c5625291928e270214917470d810a4c0a385c2b5234901f6032807c80f3019403c407f80ca01fa03dc06500f506460438190845f01a4117409b810a026a04fc085013d09de04482768327021c0c94197810e065a210c06b0841107e035841e812f021404b44598116116220ec06b083910960358424846b01a411a415780ce055a0a8c06702a1054e033815282ab019c0aa414f80ce053a22bc08b08ad116e045845a8133021404c409d810a027213dc08904f51176045845c84a705f412947078fc21e12381c7e10e9916fe3ec85be8e031f6438f46f98fb21c0237bc7e924f516d63f485b48deb1fa43e546f38fd21e2a378c76b0ed11b9e3b587488dbb1efc3de46cf8f7e1e9a365c7bf0f411b263df87888d8f1f4c3e446c58fa61e1a315c7f10c551b0e3f887c48d831d7c3db46bf8ebe1eaa35dc75f0f391ace3af87748d3b1ed43e846998f6a1c82329c7cf0f6118ee3e787a88b731fac2dc462d8fd61dba315c7d50ca5006636580188c2b1b1c00c45bf8d8600622dcc6bf003116d635d80188b6701a43e64591820a019c8b442eb85d621fa2c7c091219909f6048827c8b1b01cc83f44638126118a053c08d014d0ca633a832888cb024c2324469812611a211dc07104750a16048828484ff024413f428181220a02141c0910505146e339851a8b171a5c2c545898d2e16322a5c6970b1d148634b858882c301bc0b0416780de059a0b4c06f02d10596037816482c701bc0b1451f8ce6148228ec6730a3914663398518898f19cc28f43278cea0c9a195c67506550c9633a832489871a5c2c8442b80e610aa216c0730859109e1f2842688e301c4830446b8012342a22ac0091a0d114e0048d02889b002467e442f801233e2214c00919d9108e0048ce887df002467343a38012338a1d0c00919b50e7e0048cd6873b002466f437d85a646da16dc06f038e05f40b042d9838e01bc0ba9108853b1b743ec873d05c509e60728a2884eb01bc0e3817b02c109761e686aa849746b4398423380d207dc14a90bb045d06762f390a0832b009c01a8428825704ac31381570b721c3c05d83a4825716dc2da913707490446039842e821b072c2eb40bd8ba6175427c858e81771ed43ae40b38ebe1e4a02cc7e90e2500961258e15004a092c7064025804a067c0d0808b031219a432e912504960d5c095869900b21a741e882330fda114c22880bb247e24ec6b38067037e02f412091831b4a3514690804b01c202ca05ec059049637c205dc025031219a432e912504960d5c095869900b21a741e887ed08a608cc34b808f038a067407f81a101161a6c33380bb021a49ac0888493092a422405881950a8e05ac0f38d67029e1c343e786f7017a09740708d2084bb381c701852915f22bfa125c059004a4494004825d19fe38a46fe8d710496095c93580671b9a36bc19981f7045e1cac3da86ed034234a404280e1052a011c04b425d84c60972139c019127a1caa12ec00919ea08ce045819f03424494004869719da336c8c78cd319ae0ac403381bf008a08cc04b86e70fd61bcc23580bd1a0612948448d0a84670024143828b20f633a202cc00900b209141238cf0815f023c0e881e080b3009489280090cd219741ae8059011e1a5c0e2819d006644840d08189025644940578261030902be1e5825d015d044608887ec821b04346b34185801233c2057c7ed00121a6c6738cff19b633a419984510c2602bc686863d0925044622880ae821b0ccc6e140af815e2b1205dc06700d2357a012c009004a02ec66f824b1b0d02ee012800901760094127818506ee0444012923f001204341198273047e33c2139c00919da1a7434b8ce3054209d2129c071038e0d140b042338012) (q (ReplayFast.packedGroup 6 0xa92411c395077520868128ecb086a40b240ecfd91fc6184c7f5468b8d16213c413468b8d16211c30f8928900b201447f85b1121d20162d485b7123d1b9e2ce88e08d171a2c37388049013024c0468031003a22a2402c1ed0c3e244a373c0cb0d161b9c2d1838511351b9e40285650dcd201630f88e68dcf024c04686e70dba178c262862111ba1d1e2d284928dcf1f94833886c8d171a2c41186e7105a19fc1c281ed106e1d1c27588ed0b3220ca3a3c5650126023404786930fba1f9416f86dd0a1a142c08f85e3036a1694415847b08de3cc2373c8230dce1d1c402808d011e0e140f681b5106e047c0a0907d10421f743a182688e8f1b9c046808f070a04e40da46e78b4220ec415468b81960a4c40e880910d222c4411837106d6246c2d18821100a0c0c016801d0122023c41681450ada049c18c87410e8e1b9c3a586cb0fce1a2c286907d106213ac45a491b86d620841b88805060619fc48d882d127315b40938896923719cc12ec38504b923b6049808f09ce13ac2a588329153103424a489b8ce62aba44bc319111b1b9c3f386929077187441d4869901222c44134809903a22a44048868909f187c44d480986e20dac42782fd10120234047838503da225c83e87dd0e860c6408f8127036a168c44648a9852621b41b583cb078623b404680911152246c1268939052a3c441998f1e92733e641998fd6923702340488ffb052a3c92454c36b07960f0c476809112360934454491b850e0074017822a91db0a1c046801d005e246c1bb8d2f045623b248dc287003a00bc48d822b127134ce1cd906e9a5f0a3c1448f289a571f743a1922c92370234047828f05123c62476cf1b05163f2a470c093011a137424940cb8196032404983b50049237630f88dc91533f247c783331f851a2e181868a910f024c047859511c11a2e345814d06723d041bb8f3e90cb1a2c86b481d9152221c181838501260234016801d011e0dc41b5881d10ca0f0c1e681ed004a246c47681b5028a242633986aa91db168c2cc88ed121234a62758567024e2b2628683190f471b9c3d14939811a02440478f171f6e0a2c7dc48f9811a024415248e189e6152a460c08d01220a9a458c383011a024445848b5812620cc47c883691630bbc152487b8cfe21ea445d0d30fe91b5636a833890f70ce434986d58daa1f9a439c675159121b630f887a88ef00f403d922b0e190a4e149802d019205840b4814702fa11dc436802d0192058406581e5075521b60f288c121c221b444588b50ad222c2436d0e110e615a443648c18122023c7de900106ee4072445c67f06060e3c8714477805a03240b0817d0526032c23b838b070a0eac04888871182211c1c78ffd04de24e223bc02d0192058414980cb0126023404781e505b20b6c1d581b50b4a238444388c1071e3cb423b901885270b6401680c902c205a4870888d011a024416d81e7112e222c1c588271152159479a82932001222e046808f036a169444588a9012602342b28f3508ee40c2693ca2b029d348e02d80a68c8f191c32685308423084410986709a43022415686fe81e30e2c0784d1d89460f6421291d708b9346e03481f70b69346625383d90c06109268ac4651a2e165c5a44d138116129437b421d83ee0872686c5db0b81342e34086b09a0f03e40e480da9a0703e40e580da99ff408c21f903299fb12fc216441b820a06e4033924723be189c2dc91dd083608d267cc05301051fbe3f787da99bf01bc66f4cf58b3e25c6278897099e3281c8334ced8be617dc5894ce99ec6184c7c54ce79e1605c47794ce382da05cc7cd4cdf80e6151266dc0fb01da3c223abc6130ead335e01e8473013124ee2bf8456832301740a2418d837204140c8400b894e184c15c80e308e6026437291fb0de6116422d800b002e24ec0c6827a99a7481c268476f8ede1ba265dca2d01311e76026879c994b024416580da98ff039403c48ad836222b263dc4410a1201ec90f812c98af019c8c34c3180c200e2125c2ad05ba092c8bd4c23897a10b259dc4b716752ede1848389064d2ece0e782cb07552dee868876496d70e6c8834b67a0d61aba5b1c4e90a9e14325b0c137064d2d662cd86aa969b166c28c4b4989f2162a59dc3e521652cbe07d81f2882302941544407880e008c20840f181e2029a593c05b09120f7c2044b258b5a177a587c59509e6146a583c4f3098d2c0e346854c95ff13c428e4af98b6215642ef4af785fa0e5419c4ae78b362b96278851a95930e043554ac58b4e162a497c6b50d55248e497892295831a340ad85469577168c28c4ab793a21eea55ac2cb07611e5e3168796955f1adc3554a2994520c62520c13f098d28a63258692944f159428583f1092e13142f14a2389e61482506c2e9160524be30b892e940f34e41dd41eb83d6077406d49e789ba17ba194c1410651279609c851a86ff0bfc1bf49dd840a09fa1e8c2ef07a1275e2cc86aa93a31e7c34949718282146a1bac2cb06e924f6034877f23aa44ec8ef800f046124ee04584a70ded24d60469280926728b43bc492d883e1af403e41df839603ec0ef471580ce14bc38a90af02ad242e07084750092026a483c905202211048054905886a10ec8064903822a09d22e4c5c909f21482480c1bf0666053a3aec0e5056a07f43ae48f989f2164c2e285208f7f) (ReplayFast.packedGroup 6 0x80421d84350e0e360c3ae806d073e120a6c1c43b08723e1a383c201087610e47c485e71f0d08060c7806d1d1a08042e7806d00e23a0431c8e8f0c03180c48a420180da18020ffc20103fe18aa364c62b0fb518062f385cf9d1610dc744418f80da176438385cf1d16173c2ec870700e601b40c78ee28b9f15bc2b185710aae23ac40d90e111f5063e6dd85cf031e1c1c03682591d51173e03687071d8d1126335865f0a91063e06980c10e0e180431f84e5031e36343648d830ce616843d585cf07e205041c584491b15360e013801b028a242633a8d508d931c1c3008639031e04e4364856f0ac623aa364c07100da3bbc75786031b6511262b7869508921b243f245cf81a6033c036851909e213cc2e78eed08663b72300c18f00da36ec7744107855e018c92386ff1a9a16e489d86050c02041c084822f0c56360c3ed868f10351c1e0c78dbf087624243834d7d85764a726b9c25f20251d36118832d1ae51c1e6df843b086a1c1c6be818f0056006c49884191b8a23ec6e3840d1ae224fc33b874d0d5d371e82486392099371621d84351b1a034c06080710c0637447fa8fef09ca18fc24586ab0306358a6dfc7071b7e15bc2b185710aae23ac40d88fb027a35c4431893f0d1a221486d874120d6439c1cd88a69b7f35f4383818f1b1a01cc8278e510306358c0d687aa9b7b358c0f9848b155d36ee2b785630ae223ac09c881a9b672424498483f8e860c72383cd7d031e034c0608073107e3dfc27287070ade158c2ab88eb11f633a62d08ae48e0f33a448489250bba1eec38385fd088933a60398db2907f063c6c6843508761d742418f868ebb00ac00d8673081a3522241c0d30182139431c875d00e23d5c7be8603057a12ac23680d10052120c7bd83d90c5e184c1428f60890701c47ab86411eca03947be82bd08da03440148483090a1eac781838b04fe3d841458a3f218e1c323aec6410902123424587ab107e3e140688029071609fc6b1816b1ed23c2c674875d1ec520fe0388f511df20e2c0388f5d1eb60344014827f1e9e0a2c309883e9afb063c06980d1018201cc03880291afa3dc47b68f5309ca10d42368f6b090218e47b78f7509460f6415e86030c5e184c1428f5e9afb063c6c680d3018201cc6be8e1b205240cc21a84e5204618fc2458db983561aaa6becdbb1b7215bc2b18d7c9b73063c6c6881b0ade36e26ddc18f1b1a05ac2b88db99c36357c8194909a1921a520c7c07300da063c4848ec1088640a26d9c2591e9536be2e78b0f081936b635581af1b593686015801b081535f609c88ea9213237c21f8443031e35f40b58daf1b1a033c0608d6303e606b41e689091b4136be6be88df0886063c039806f1b5e05b47d64daf831e237c22180731f013686039802b003636ba6bec8df087e110c0c780730056006c6d08d7d1b5f10348224d7d81a635f458790aa9b5b026479d4da78cf21aba6d0c8df0886060c421881a91bf132c6d0856f0ac615c42ab88df11f623ac40d85a103062b926d0c18f00da01cc7714d9b814a125a6c7c4f30b9d35661e181f290fb07dc6a6418f887210dc06980cf00da063c264c5d51dd9063e26584c9086e10e46c786b70c6e366c0c7887d00e201b4757487d89f2148c2bd806d10fa161c7778da11dcd21f606880cf00e601bc0368ef10a9a180c34683b31ab221f2421c8430d2936861ec8d1923ae115a6cec3932205063e26684c9086e10e46c786b700da3bb406780d30baa148c068807100de01b474c8eaf1ad23a84346818f07663b4a6cdc0d3019e01b42e98eec9b1f10c421c843700da363c76d4d9987b2115a6cbc0cf004e443a1c8c39106f13656015801b0819363e015801b081a10e421b806d1afa363c7634d9184be19126c7c6731b1a034c0678d690baa174c3468b0f0b2a1aac190838502720dca6c6c0d3019e01b434b85d308d5362e4228863043624926c4c743062d24b600b80051259361e1c290dc9b07052c0a491529b031b648ad841c926724cc04c4d7f824e144a6bec07300da3bb421c90529af701cc038806d086e110c7564d799af2153c2b188c89af323342a888f49aef01cc0368eef0c063b8a6b9c0cf00e601bc7d8904f0666180c820877720b535a606980cf00e601bc2ea8d690ba535c6039806f1adf13c42a44d6b80e601bc0368eed1d3614ac7724d6989f215226b3c2352216055a6b1c0cf018235861c281f29abf033c06081f3070a034c6aec4e50b4a1eaa6acc06f00da3a6c1998ed48e9b1d343fb4d578de21fe26aac6ab0b4616942044d51871241d26a7c6df0efa10e420e800700f5353615787268e431c841184d47837206ec8714d458cd619bc10a4d4187aa10cc20e4d3f83ee34f615e82309a6f2aec0a24d35899e1e263c487989a5f013c07580828ee3126c237845707fa1dc43c74ac9a15242ca48fc4bf2165246e1678e428c6b031c0628634921f12243c8c3df08c518be22c862f0d3a1e4247fc57f032d23b60e182bf2579239e0dc810502ad238603381c10dfd237627d83ed0ce122d60ba816291530ad411a489b837e055a2e4c59708be1722436ca070d2921a625d83ed08c9213e0c4837a908f01bc0b1802d01b520ee278868d0ce120de3468546906719243258ac886c70d8c5db483183923292416c68d0a8520ae01c90650266146a413c38b014a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b4039806f1d2a04040d7812d008a39ea417c3c901a2033c1d846018d7201cc03686008d7300ac00d859b1b19180667d844d0d55173e241806d00e601bc74a85e71dca14a4771448380da01cc5b38ee2851f0a3c75c82511d490ece14a809a873f09bc83143358b1215fc479418f887610cc75f4107820e167c0c7810701a60304191c5a509c9063e08381ad0b9d041e0c785a719be01c4037806d1baa0c8c6c585cf020e0e7c25483351d763ba474c8eaf01d20abc297880304b22384754913b03ee08bc19683331da6120c1d985ee8907033c06081831ab10cd61cf85a70a4e337c19a439f80e601b42d38cdf00de3b8c74a8529066b060c47d85751025041e6c585a719be01cc0378107066a110c7d581710a52060c409433580e635ec037904f20223eb4073849f055e070412c839f008201cc03181a91e76021414a92f6820f362c2d38cdf00e201bc254843b08723fd47d8901304b2070429780e500063f4c401816b00ee07dc6a68417020d0c8e037860100120cd421a843b1b960c8c6dc8f468647063c19a852f1baa18040048323090610d421d8dcb0b4e337c35c8f6904b23d34848838b035e20bc14a8f0a8d7310ec21a8dcb001236e219ac601001201cc03883351eb237246dc43358c020024039806f066a35b46dc8f44866b3754300800900e60cd47b38df91b710cd60c7860109060024039833502e23e0472881ab21210cd6157860101ca063c0e083230906169c66f9071253a0cb419a83310d7214a4409836f11f6440442b46b9801201cc7c08e51207e06ac35583b381a2033c35c83b2890700242d38cdf00e6360c2418f811ca236e60d587aa8907169c66f8d83001210d46e587ab0356120a001c4a900c60704297880301ca0abc37b8c570db2000c03c4d838eba2d9e2ab855d12310c8e300818f0b4e337c039806f064618e45b3843b1f3e14a43ae4b678b4e337c039807100de40a47d08fe7206e14bc30188f68647180403980091baa063c2d38cdf00e201bc03680630056006c5b38f7320523e847f39009095210d46dc81c10a5e0abc072902310061bdc13286e5035e0c8c2058f35050e11b43864b6780e6063c2d38cdf01a2033c038806f087640147cf8fe101ca07040b88529055e41c494e8813065a405c0f783aa8c03063c2d38cdf00e601b43008ec11d8e149c2198b671d7d18066c18dd50356034c036802b0c72060c30087ab1c3200946ebd2110851360e0c785a719be01cc037806d1d0e39fc745852f08663a145b3cb670ebb23d42b788fa8b9f01cc2e78d830eb9173e039806d0b9e3a1a6eac25f1b9f19046c54db99b1610d421d8dcb2121362e0398d8b0bcb179421d864b887240ca2f2d02904d7110c81342019ca2110471a418f8402063c135864b087210d421d85e51b71363e12f90228bcb363c82585e5209136e6100818f04d6192c0d58db89b9b07f43934323803600a4191822a9b7310d421d8dcb0d6a36e26e5c7831c8136e600486aa8c9708040c7826b0d6a0024039864b1b96110422190431c9a36e26e5c0730012413c728843f208a36e66c78db89b7f0ad451f4b6789ba3682325c26b031e08042f3864a8edf039403980711f8e3c8c02082950ede1c32325c6b5001201cc8298e550882110c82390510c9636e2235d03504be4052135c18f040201cc036846b04d62d9c6df8ee31dc210f476b86b500da01cc6c78cfb1b7136fe036846b04d636fc6828ee908623b6c6c786b51b7136fe036846b04d610dc2198ed90bd236fa6e2c7ef075d36fe6c7806d1a0236e26c7c02b0036145c6c6c59d0811362e039806d1d823b1c21b8ec496cf08040c785e708d5245e14a91c084d7034c067807300de09aa48ac67f111b464486d47838056006c339840c88d701cc0368eed1dca10dc2198eeb1dba192c35a846a8c9700ac00d848b0a2e1022235c06d08d634246dc4423a5de108a300c027003619d433981448a27191c3034321911a09a20c7c321031e144c21c843b122a01c43008ff50c7224747fc8625122d144e2898321031e01c40368dbf1d5e2454300c9190c0a180c34787db16ce2472289c18f123201b447285690a2636543258eda8a27063c48c88e50ad20c8421a88e50a261a52222c435087201c47f786011b8d0c860c7891900e60c8422288e50ad24114325c3f912211116039806d088a36fc77144458642034c06780c100e636fc8299045087e413c27285a10a3213c46c74321840201cc0368321098a36546bd8dbf1dc640a412c839f04be404406780c100e6060c0f981a9076e1d2479d43218056006c206818f040224646d08d8b09160fc46c680730ce636fc81484450f061b143d587430fc60c8434788590c960c626dfc18f123208042ba855d102e23d409e8d7110b2247434683af10f236ee3ee8db38e86436a6c5c91901a2033c039807100de409c7f88fab209e15d42b4855d102e239447a8d710d1a0dc443c83b3066640f26bdc07300e23fcc6bd8ff0873f3f442218fce84030804039806d1d0e0e7c3aecf7f08863e02289c7dd05be144a1cfc07304023e0c2f3839e8e0f123407887aa873f063c10084c500da01cc74380d3018224642728911122a0e7c22085690aba3de447288f509162b921cfc9190cf61a3c3f187db0d8a1e9422283f107f223942d084c709ce13c487c88f48403) (ReplayFast.packedGroup 6 0x146c330866f08360eec1c6835d10ea0e5447e441b8eca1e7c348867b11ed0a6606980c109ca1d74147cce90b9e158c2b4891884bb01cc03788130a8a179c40b856f1035063e04d81070202063c036825d1dd2080424e828f083610c476d86b90531106e04d820104ba041c080818f00da3ba424e828f01a2033c31e8ed30f1a106a264c1a50d55106e04d820104ba01b477481070202063c24e828f0bda033c060841b03e6132403191a30382237c1b48878899301c40368eaf055e13222f6c06d0bd918f6036841b00e23abc03182bb066606fc8d185ed81d2132612f8eba883702140438e7d03423a82147c07100da3abc03183cb07863aec76982af01d20ccc0df91a30ff60d9c3fe425d831e01b468284550136080420d828f0d6e0f2412e428f81a603040838201031e106c272846d00e201b47578101013616942f68e7d008a1324291828f0e121c3c516913b0132038475d863d1dde35dc1288d3f1d510a3e03680711d5e03440678901051e054a264c06d0402033c060818f0836034c27285a50bda39f423684c50992041c0228101040214bc24188f5116e1c24516809901c20ef42f186dd0ecd17b60368d0508aa17960d787aa883701b42f38cdf1dda14bc19ac1e71025063e0368d0508aa026c1008107023e033c060816b031e3b6c2188ee9066a07cc2f685eb0bce147c66f8eed0a5e238c1fa812711b2354442b4335879a0f240f6825d81a6030483a84e4831f01b40b58d0508aa026c06780c10056006c0c781f31ac60f346aa418f813601b468284550d72097435c820100da041c08f816b031e3ba414cc29900da341422a892e85331274038806d1d5e040406880cf00c600a40d781a3071639f4750827f010a011407181b91d6a0ad40fe88a108360a3e3c68ed2831f01b46828455120e3b9c0c786b90bce424466f8eed0a5e068c19a8ea0831f034c06780c1031d026e083806d01360a3c0b6816f1d8d0a3e100806f00da3a4421d8fa0831f36f4272409b9b1601b414782010136063c763409b820e01b4037828f1d220404677818504020c4c73c80450bca11b4240848b1d860f6404d87090d3206e474e81a30f55026e042807100da3aac0688063005228b42dc87a703ee3ac4751827f050e0a6404d80e11d6d1a66147806d020e01bc7488201020205442958ec68bcb0a3c1008107023e034c060806f00da00ac00d84e508122b9c2f38ec7030e3b242938812851f0a3c07280df040210e421a806d030a373c803900306463c9a10fc699043d0a3e083803f00f2362c1478201087601bc7d08783040210ec2f24701845609922f2c06d030a0804083811f00de061c6af85e719be40d42978812890707042978150851f080421a80711fbe10e481086e1233e1b648b580d100e601b401486390c822084801860305660b8451f828704fe3ffa100c28f020e01bc03982011f3e05b4708806d089a047c2f29029030e357c2f38cdf090640aa100c28f020e01cc037802b0036097c100870119c64044221900f081601cc036844d06463cac06f803f08da1c1c36d80788e0f037c01f8cba8e030804083828f007e01cc036844d0056006c380816d02021c1c1918d7b04f21b6c4a6882f0819241e015801b10ef1204840876f961e1022383c7010056006c205846d020205b4072803f00e6034406780790db21b6c8c58a2d04b21dbc157890101323cdc78e83c30f1a21ba380c0e5007e01cc036844d00de3eb422181731f5601e436d8a2d06463c4c6d0846d01360a5412c8f9086471e0c189c01b03621c1a10ec29503ee0abc3958323076e1ba438091dd043a08bc189832d06e50c8e14a809684030a3c0838073121e01cc10088770c7e0f24039806d089a034c06086ab21220c8a43bc25f007e01cc036844d01a2033c038806f120e039410088771f5a3fcc0b6810104f21b6436d918b145a240481f8d4d2122068c7e0878d0b213536039806d089a034c06084e508da169431f8dac90ef039401f807300da113406980c100e201bc0b984411f4e3fb408082790db21b6c8c58a2d10ee139423685a50c7e1aac04c81af1e7121de039806f1f4e01b422690910bce068c8238fbf037a21da487c90f08861104821490fa08a10fc827482f8a0604b2241c52910250a3e039806d020e3b04241828f1dc51e9e04481fd0b71180666f88fa851f1804281802b003601cc03685091dae102423685690ac601bc74a816f0202047c06880290b4a1e9c73d8045105e3a7c0da81b90716054413f87091d6628b404c809f01c20a3a417c06d00e633ec22681a30d5620bc2d38cdf1026079c6bc482f80e601b477285e912311e9e015801b081201c4039806d1d5a01bc74a8b27091a3b7c770808b0936097c75c82af01d2315c0dc890e8c0301b4039806f1d2a05bc08f86010f4e39ec417890f83423a7a417c11f0c0201b4039806f1d2a05bc08081b902a21c244a691650f4e39ec069812d0326013476b890f1dbe15fc4178ee496cf168c572482f80da01cc67d844d01a6033c0d881af0d5617a42e947a780da01cc0378e950202365c74f81b90f4e3532300c07300de2c3c47185450b8a173e472856f11d5120e083806d00e601bc74a810100e23ab476084830b9e3b84771816f0a52154421e8ee51dae17a4300882f1d9e2404384894d16cd3536022812c96cf)) (q (ReplayFast.packedGroup 6 0x240263bc09320ca146428d83df026600e255bcab7180215d44de4ab78ade15cc4c745df956e177a520c5b118ed27462d0840514811d563aa867913a135561b28352990b15bc2ae8c849aa30e3c6784d4f80062352457c003115d35361ca8cf0839f073c1d84d3d83120dfa69bc0350046051269ac4eb1a370294683431b85fa0c6a686d23b0d251b4e09386d29983185c6604d078aca289c34a4cff85e20aa2358c685072a1ac20ecc1d901b5338e08f81890369289e2d287dd0fca0b7c36e8a2698ff137435a8c7e820f17dc33d810693cf167435a89e6999b0e4c1d790d50f6d23d613490ff075d1fd647a87f4997f0e54527486f8d261f743a182df10dd32ee44f869499071f743484c498b5a16c462448798ace21e263fc2f10c892dae2ac856f17b117762858531086217725b0c5b719052abe65c85ad195128fe67f8ec6939f185c5d0492d8c2e2ee248dc05d0551244606a81f28fdf1fbc349490f8b62177a483c39316e924161fc90c292030bbc15448ff87062aba47bcdbb20cd23d63cf83ae91cb071406d48df85ea163a428c00310a123662b18565181922d62b2854f0c0122a630b89ce9143000c46348999742185c5d248958ac615942a78bf090f3158c2a7898a90df43bc286485d8ac61594537485981ce34d2317c4a70c5d20ee2b9886c906b1a145b5482f8376228205bc1bb016d20960738d4e8ee30f5c3b84715893e343234cc1c10e29113e072844e876719f434c4047808e0eca410c1bd11fd205e339883a8f6b038c3da4803858a341a3fec0e310491c7e15b871e8e37128c38d471983861c62389c03d0e2511ae24d846a879307441e447fb87122d8220dcae708351f062d28d9a8f4f071c45a479783a6246a3c6c39521cd1dde0eb87768e1b037c386478381a201bc015869701a6345c0388cbf00490d8e09b83628ecf1d7444c46f58c061bd23aec08701120dfa3a6c4c1059a036a390c82d05b11c4633783588e0f0f5421046f5925a1c82364c4c103ae174a35cc1fd11511a662a984e90a6918f62cd851a8c671a1c33e8683199917b6346842a8bd707dc15d822e8b9f13cc2c5425d8cf209722e0c3dd0b19163e35b864488d70f5c2378456888b082c2c743c98972161c2e943a1822a46821cbc59f071624ba19ac03f18fd0c8e01183df11ba0c2469b428f840608ea13cc43d08f60124071849d07aa09e46a0877923aa18b43cc83fd0ace133a13cc43d08f6012407185550ab60ff43cb84ce843b021c08281b922a5080602a8082831f063c472855911c5063e2b2855311e904ae2f981078d921a4204dc6031a79000e06980c100e201bc03681070402026c00183a1031e10ec01f843508723e5c7d48fb10646097c78a8f9b01be04ac272863908da3ed430182591f260ecc8638d3e825701bc0018201020e026c0c7843b08723ec409585e71f6504ae0c7843b00de10e47d884351f5201b41d080711f2e097c7cd83231e2a037c01f82591f2608740378071031e10ec7cb84351f5209647c981f70b4e337c03683a108723ec412f8f9b055e0c8c78a80df023e241c7d783d90946022c01f806302d609e436c86f7025606f45878d971f19063e037806d023e3a6421b84331d2e3a4c0c785e719be3a6c29388fb00de01b474c85750669063e1478d828257018c8b582310832063c40185b506de048c09543138b42131a14cc4eb0a15097687e86ae831f238c20c88e88257215c20c885c800708040c784390876000c083809b1ae601c47fa816d0202039413c82af0db2462c8b5825912023f4c820886f03ee0f0c3a6400384ba08040c7843b086a372c083816d0012040408f85e719be000c48383130256204c29783c8800709742f38cdf020e063c0b68201086a10ec0388fef2096363c00189048257041c08f825d03de179c66f85d90402063c21d84351b9605b4004810100c6241c18983c9038212a429784830532200c45b87110d821a542de85c10fce1bc41dd83bd072a0e5c1c980e502550f261008107007e10ec04d80711fee3cf482a846b010a0f6413c86d91a3609647ea42998a5e23ea12ec20104ba0a642d3852f0c010a66100825d1232063c21d810702da10e4080809b00e2206c2f087c10de20a641e48ff506e222fc12f901304f21b648c5890107750f2621d84351b96002406980c11ab90a661e488bf0776229c1c7836911090976100818f087610d46e5800901a6030414c84e504ba1114245863f0f5635441c5869510b220d444a87dd05fe1d0c18b821b1221097614c8107031e05b41008439086a10ec08080710c8209744828fef1b8e09e415784ab0c061b648c586f5090624046e2863284bb08040c7843b0d2a1f9436e80d301820a6427281070872047c2458d9515ca097429785e08533041c0c78201087210d421d811f20920a646ca841b80de01cc2a280d3019e106a14cc201031e10e421d84352092041c08f80d3019e00ac00d825d0a5e36bc82c425d831e080421c843b11ea1a543f286dd0bc5063e1008107023e01b40c78437086614ac12e8ed905321d74147c0d3019e01cc037802b00361514147840908372c3c2e94299831e041c0b7829903ce206a14cc201031e041c0b7852b023e15a419a8ae703ce204212ec107031e05bc100852b023e01c4037825d053217ac2f381ef19be22dc47d856911c6) (q (ReplayFast.packedGroup 6 0x108e89884229c3338640124f1f87d6118a78ec35906aa074c0b14aef95de15bc56747458e8a0c5a2bec753253e15f41bd4b6b96d6152a76fc4bd2165292676f8a489e372e041c78b209e330e4c1dd4f1786c60c2439ac73506a53c4e2cc850103363c4c78ace6f0a953c4e2cc8c2f0b1611940cd90a88eb3284c3ac8af69e2306642c54ef19af6374a567cad315b2159456f46d58cf21b548764abf957e2b3a558c3931561394e1ee8eca9c97394c7254ba78ade2cc25abcba707262d5a777c3591dd704643384ee7818a030c1d84ee5a0123f3414490009dbf333c1378b809dbb280c2b289fc9d970c2c18680389ce70c3c7394a3380e20344765476b80b61daa2b1ca0b1466158c50d4e7d89f230ba739c3110071397e25984e49cb71d3c0124e579cae26242b98bdc9caf15b42b2898c834f168c279854b034e2c3a596c1cb1c8d2b3e596839b159d31f626585e2989316c463e49af989226ba629c5a918a5298e72f8e571cfa31824ddca6314c12476301887c921b050419548fd923a24342d488fc91e323c449f8565123920ae2d1882a925f167c49749b9937626e472d4c55814a1d1a5dec13706552c36416868d0cde0d5257acb0d15e92a7654e8b8f174e158c5de4a9d953a15a42b28b889377305c63a8563197926e62b48565181125de1c78976935f312c2db8c54935b26b44dc85b7135d21e643c8e72936f26ec2d489b6957f0e541c98abe9dab16640cc854a98b3057c58141d983c60762617c5990a412ff669583ae8feb16b462c8bfd185e132c3fa4ecb80de033c1d883529d9314042c54eb98cf6324a3fac3f50ac641222aac7f51b4d154675c85510ad615545f84a658aea2992761cec30ad215b44a04ec393fa15d44a14ebf9d7e15a42b689929d7f2f842ba89a89d7715a42ba89a09d7331444d5855f17c515464ca855113693ade2a487e90a85260e5668983029a2eba75ac00310513ace10b82649d630f7421545338b6e14ca422c14d1f410c9611183248a6713b429943fb87f621125ebc2f90c891d6e1ca875b0d6121161fc8bd689bf187c42244d789be135c06d4ead8b46146a751c95921c229f23f7c6790fdd3a861b28e9f8d6e48e2522c5b11b89088e1118229007128ee5228a3a9d3b186c5e04a3b9476186c6624e9b8de61b92522c61f0c2e2912365c61f0d953a5e1dd8d3920d116f623386530b793a4e17e812706313a3e4e9861b1545372e6e58cc69d1b168c43f4e8b8f1a437c50949ad8b5a16c44d64e898ac60fe414c4e8787762dee5bd83189d0b1d2c19c4e8187d204422e9c5470a9212f42e94e7f80ae0512739ce7317b2156c4c44e759cea2fa42aa898c9cfb15c45f14e7b81ae13923fdc36f0ff50db61b687fa9cf312e46e9494d929a1de273ac5510ad626ba739c5570ae226825f6c05b03691a063408bec9cdf12e42324e6b87ea430a304c7e30d8e1822734c56d1bb1399e09389949cbf397c72b4e638aca15a42b6898c9cc342fc2a14e5f8ace15ac6034e5b98c615bc5f24b0d961a158c56f4e5985b2423254ece59173d217642e8a6f153a158c53f485d9cb621742b78a649cb729a42b48a789cb315bc5c14aef95de15a456c4e57937e26542b189aa96d712e42ea4b1b8006203244ace57112a2dac58d4e579cb6396472b4e5b989631842ae8bdc9cb3154c2b48be89caf301c2a88c86963731442ab8be2952f19e433f867b16352a3e2b7894e95072a0c54b85a9151d2a0e2d885ad1505394e2b985590ade262a727c0bf019207ca725ce4b0ac215d45f44e4b931a15744d74e49811e02340da4ac78cfe19f45634e47836a03b40f94e43858209fa71fc3df08c936b62b9856f1c4643844c94a11942236b2713c5a31c4d38c627386511c6138ee2db8da69c6f12fc0884897823e225a719c5b10ab20972718d0f1098d38be10b92029c5719e433f8b1e9c53322c30f8a209c4f04e428f4e258c3a32c2711c5590ade2fba70ac61f13f529062d68a409c270e541824e098b6e16b46434e07a1c22faa701c5b7190137fe2ae8c809bfb16542798519161e0f7c02f840a9bf713cc2ca85189bef17dc50b4df38c2e2f0a6f8c06100ba131a6f6cc1d0c3a319a368c6d10d2137ae31182d70c8937a686490ec9bcb0b5c1de4de38c3a29ca050c5a5014137862cf85ee9bbf18746164ddd8ac60fe42854ddb80c21032615c6191855376609388329bab18745514dcf8aca2c226e5c61b1479285e20c855d0d261f8c36386068d130bf4344862a8d9f1b3c50b861f18cd285e30d86cf942e1b2e30b8a188bbb1b7436786cb0d0613a42d885dc9b93086c44fc89f20cd163e17c858e9b8f36ec6dec9d51b1f187c55140ef85f603ba531cd8f14c536ee30b861b13a536e633d86909b5f13143118644987b086c509c2fd062d284630c861b1425283e5078c3d0c3e18745084c3d9472188461e4dad948a18846224a0f8c32185c30d8a0e9837186430b8c1a9b370bc41504d9785ae0a82437c565106720cc4374d8f8c4a297a619c6190c2e30ca6c6c6190c2e30fa6c5c6171499360e30c8b978c2e2e5a6bdc4af097619126bcca750c322a8a288d0ef0a2135de30e8b9a9ae718746224d6d8c322e5a65fccbf15591fe61f284b708c91d6e3ad87f89ac7185c659489f85fa227a6afc2d30c89357683285188e431c842a24d598706) (ReplayFast.packedGroup 6 0x1bd625586f49ad7037c03e4d57859a0a12216c4b10859342e2d0851e98f7194429a48239aae208a5b1c0310815025e01e8096927f04140a84931820a064a3c8c4b90f210b7694982dc91ff00f403d48fd895e38fa1bdc30306f51b3615986cc849707e4144824a91f70ab417148f19fc20ccc80b48eb8d661bba465c0f3038e07ca461c1d5210d22fe0e38e46839b04540e6401180221c9e00b8726916f0f7c73748b580ce01a419d48b387060bbc15048a79a5e0992447d1a90b7e13bc793488b86e23a7a442c10f02c91d7e072875f00f921d62d1851e90e307b41b9486789361342431c0610455215e2b98cf090ab05045db46af8cf6189435743ed8cd6162c2a583ed1cdd212e25c846289fb13f42a4435f86be43d240fd0a71cc1206e0308f2890332bbc4dc8a9d10ba1d66342875890271a1444590e69023077c2588542901703a42684807839245223fbc06525751fce2548d408fe312742958d408f63128c1ec841c8f47110423a87f08f4300fc63d472f878e0efc355462183821e82300c8ff0ec5173e2ca85ce8bbb0b5c759454f870a19cc86e452d84d21e8c5b1436781ca01f20ffc287012d063e341888b0609034e0c780d3019e1754466807300e201bc1b38d4f0cf2153c87687db20d623ac2d883051ad6414c7fb8fb31e9224c415d852d102204040df816d029e07fc3d8454f91fa353a0c7c18f06cf000c46b418f81a6033c2ea88cd004e006c0c7814506ce16c42a7818320690d9e0c7811f10ae238c46680d3019e175445a883311f5063e06980cf0baa2334038818f10c6177442b88fb06ce21d431086010fee3fa2310c11f220636cc3f9460186ce21d431089310ae60dc440943678cf2047c300872f111e0c841c98573116e0d9c409472f8fde15cc09c88128c0301c40378353071a37122eec18f10c6177406980cf0baa2334060806f0c0204e440d855b1f66053439788848c0301cc0378fa3206a14ac81545dd919a156434185de831f034c06785d509e616540cf858a80c7233403186010ae615942ee8661031e201c45990e11015063e46685730ab2063c4f28812900f233403186010ae615943468cdf0b4e206440f887121c2201a40fc3951b89206647890e1103d1ffe86f82688c03177445f80630cc224fc3ff860111f6169c3468885114e1e346ab8f188fff23342a7855b13ca206a031cd4f0bba018c40c85a7119a337c45b85b11185018e40c88cd0102018c2d488ea80c7018c46540818b4e337a031c5991032212c33b88cd0d261f9c37883bd0fca1b742f180e900c60eec15881c3093e19842d387dd0ea61ffc290800301a600ac040846d08c9212e40c884b10cd213e181884e9097169c466807300de16c42a288569033233433b85de8c4322dc1ca88748bbb212c6c38d0b01a6188406785d510aa1774037806d004e006c0a28f891f663bb40b68819103d361e68580d30c42033c2ea885506e240d2685c62111fa1772498c07100de3fdc1998fb291ff1d4c479481980e601c4037806d004e006c0a28ff71f663bb48298f8902da204440c458f898a163a47ec8cd0ab223aa465c00311951ffe3ae87fe91e70bfc1bd48558c422334001885491d7000c46448118c0609723fbc06f06663e8a2eec621109623ec47588cd0a9e034c06785d5127e204403980711fee414c47987f70bba2352479c6770d5e180c4984863919a23f42d885ad11e5215646485b111ad212e32a87830d6e361a408c93f0b6223ea310cd4f0cc220444258621109b168428c46219022000c46b88cd0caa1e0c06980c109ca2314310882907061adc46f86ab0c4616542aa85ad1195212e32a8da100061e0c2d088cf0c3e23fc41448118d1a233466f85a71022212c431886710aa15943f7839b109920464668d0b1eaa337c2d3867703ca20447b2c5650bbd3d564668d0b19be169c33b85730bbd342e346893111d63d540f2881b024e342a7aac027003607940a24d0b910a24fc06880cf00e601c445383b504d20e6c3a08f551eee41ac3018d0a9d93169c3f74bbd85fe18aa466c003119924662ca86aa866f0c0c1c783368a9f148c0c788eb0a9e2462139c1f704e617aa412c49d104917161c48bbc808f038402345938b2617123d3c5991d910fae08787a686470fac1914f63887e010c03d42f385e60b9c06d4f6180a2020a7afc41920513d761c386aa9eb7017c2044f59861a0c9a503ca070d21357e1628d5e9eaf0b1c6814b7b96f63c627a8cf731d8e05b47d04f4f8b5a439a3a4d0091f9a3cd43a48fe6823b1984331811c81d703ac05349e58b4627924d0c9a10aea2f624afc39312bd3d36346815b0a912bd60eb83b095df2bbc57a4f4b8b46392409c8e4e9e3707148874e0980be0512624ce09189232725e6cf1b17993ae606080d309c918ce3198eb89e8f0a9c15482e905093d1645080030aca233260cc573183117162e28b489e833bc40124f3f85120ee279ec2890f6d3cee0e48f399dce07ca796cf2d20753ca60498f2893b30e541c989d888470e4c1bd43a38852009421183a29e6f12cc2ea4f2da0961ab48264ec983363b2273dc0c31cf507360e681628f6b01243da4f2b839a04540b04f2987be00e25d3cba7166e15a45a84ba78aca2e9a793c10102a13c966308c3707ea301a791c2cb05093a164dc8a97075e2bbc3ed82fd1d09)))) (q (q (ReplayFast.packedGroup 6 0xa241704e57868a3bfa71ec5271e1538e67408f049c6b0d0477f4dcd811237326d8cd9f1b1136ae30184ab23aa477420f80170135367e07482bd08721bd247ec48111f9362673b825784ae3bfa6adcef319ce4a7267cc1b719f23c040dd81bf1dea3bcc2c3912899f306dc6888d0f0e5e0ec2679cbcf1dfd339677e82b301d210e437a8cdd9df232761268efe82ff3bfc0bf8c759cee2f5e21d8f0a979f0b6c08a8ef5037644ac7804bcd81363c125d3c2631dfd2dee30183d5095610925a9cb531db610e48244b53886210d47744a6394c62ca672b8e630aea15bc4d148a985e222a2483c907178527c65d0839316a5278e58b8bc5071e2dda4ecc97715960e6c5944977872a0e4c55c453d93b2278c1c789f0841b14e429e820c92d7257c4bb898492bf257c4b54abf957e2f325abd067162d172e2e58af78b323c42558c5a5091d1e26073878910cd2aa66da8d5b1b562aa469d481390263992554c52b017911de06f847690cf11bc433494392860a9a546c0e708861354903807a89a343942684a7f80b63da2532c3df0819258600a841c92bf257c4b049fd81ee3d824d5c509086626224d3c39515611a0634186809343187c4ed4583890e160c3c8499182820e242d18e4891c70074017822b1286238a286c4e90aa614324b2d06721aa418a4a1c01d005e250a4adc6b710e5208e411878c92870bc411549338126023424948e3871623e22e2c2ff16f50bce1c183d085cf08942e241e1871602940cd81990072078494b882683c30b9c179845f0a42078424948b18d2e2da2454c387044a0a82445d22b0e1921c60798cf8903322c4345481388723942327c7c31b12193c2ff477787861dda0a9c10102a514166d886411b3d0c5633f9191142504962ff864f062d02f609280bd062a049c20b8569024e141428488130ad22642409c813131d1af603f86058d7a1ec220bc8a9138d0f6e30e899e862b256c33a82938ad215b44a74125817a19cc33a812512a6299453f41258ce604941498125017a19cc4d5856f13110a4e2b8857317c504963398293024a02f463089a30aea395a149c6731552238a092c0bd0ce60a4c0928315134d0e8630b8ebe862b02f408f867302de05cc18a8c75074234bc6778cd910e20d941a18b5719e50e8635286a70cea07b40da83a1065a222a18ac17302de02f408f86730aea2f9433c83af0fb61d2c18a81ed07422bdc5c143158ce62f7c30f89fd014a18745e742938ce626846284125817a2064546869f0ce604944d2861f12860bc430e8293133213744138645059a07aa092c32d023e19cc0b78173024204941d08d2f19de3364126825903420d0c1498ce519c233746798069062a021c13983d3216633ec20b83db0c0a2f8c0958bde87431a9435381b51266098c66c8cd1049a096412f83a119ca33846758cf30576361c2f5493399de347c130825b049e37bc6d182331b81206605e811f0d4a1a9c3398675103226ac0b7817310e234bc0f681b511170dcc7958d6490e319d44388cee903302f435386730cf620642ba8ad317be0bf430f920313fa085c30e82f108222f3a40cc6730cf61a9c4d289650c3e0bf44a1920305e2085c30e82a9014a2662409c5f30cf61a4409587dd062a1f0c2ff47f58882110c71e47c7a2b61db23adc0e30f6211cc4994657837e3c9a2e3c0e71ec51146239885885271a9434f85c709b617ba0acc1591c6a383c21d826319ed056621984411c22098c67d40bd83ce3ddc32a86730cb22254554829302b2151c2a48edf167612f41ee8f67017a036a176c67f140d02f633988951ece12f43528657017a079417686730d4a195432d869f034212543d786450c460b4416987c70eb62bba0acc673112a195434f86750cb2051c0ad815908a21fd42a184b1097e191417882f91eea20623fac69f0b4e13042598bd710251146339889502b62bbc33a885d028e1a9c4dc8e85071a0e544458a9c82b319cc44a815b15de05641498aa91eee1a9432c80db1ef61f1459d85d10a423dfc31186391efa26e42288d33174d1146352848f0ce62abc3fa8c371e4a32742288e389eff3dec2e88b3b1eee19cc44a829302b22aa406d82ed02b62bbc0a3867510ba1a9434f864509ca26e424a81e5153a20641ca8e85014a3dd27bec673112a056c0a386a705a6222c409c67310262bba7bdc6731ef6079454e4f7b8cb219cc44a86550a86169c0ad8aef028e0edc409c673153a19d442e82fd102626e2149c6550cb200c406690b30a92056c1494f799ece2aa432a86591022036a7bbc0c7018a030405f81d89eeb19d4339885d0ac6086c7b8cc6911b232ca3adc673153a1d6c4dc4f6d8ad23db27b7cc0111b22f7a7b6c56f18b93dae02a87689ed319cc3b4495b8cea256c2b58a6e9ecf195432c81cb038e151a409c39510252a3608f8a8c9553195432c806f00e61522546c6a50d4e39224e6ca8d024e26d24e0c9cd024e2aa24dbc9ad136e2702366c0e90d99365e1c790630772099c6cb4f578ce60e2c86e4ea79d4e10ec7e747a980421ea27aac0e5250d3d362608f569e9313e478f42dd85ba4a1a759c4f11e99246633986971231369e2d68da68d531aa41524d5d8b463572075c04f01d539be70c83df00492b062788ac09cc3017c28c4db387360c0c1bc4d87852a038485d484986c22122449c4dd1125) (q (ReplayFast.packedGroup 6 0x3f478092e106663be2308c0b31de6201c07f8499097a12dc2588f0d1e0e3c240e0808b1f1618441518c568c2302cc77984bd1f063c322c6cf8f2515116e22d807c89870d9c22dc005045d0a8e5d38f908497442c35c419584760444196852311cd045638b91dd03fa02de199822e8167201c07f8035022a3bd404380b308b602dc78782c705a60b341688efd1e023bec77c8f8f06ee01a40ca8f051ef63c345e78f07104212948ab4195816602dc78782d11df206541668efb058e3bf41698f010b663bfc19681151dea0ddc7c782591dee0a8c144853d0495065605980b71e1e0b4477c8069022a3bd41698f01059a3bec1bb82c71dfa3e3c22d80d9010e201c07f80350e4a47748b291df032e128c26140b78b1a1c9405980b71dfa0b0c77c82c11df607f40ca8bcc8b1b045477a80b3016e3bf41628f0105823bec1bb82c31df207f422d80d9100e03fc01a909b22ca09ec0cb8613098715ec68b8f06816f02dc77c8ba71cee019408a8ef501660b3c78082c91df63e3c07f858d105d02de7c7845b0166036408a8ef5010e00d405b8f0d095a130c73b825721663c1212bcf8f0c0621f412b44c388b601a408a8ef5010e201c8ef91d50dfe44ec2f581951e0a180c04d8723002e001419684252312148c0b58166832b02cc06c819488bb1fdc0218f84816f16347c78f8908b601a408a8ef5010e201c8ef80b301b200d405b8f0517ae36aa22dc0b301b2031408a8ef5100e00d4013802d015606f40dd8f0d1e021f245d382cf1e1e39dc77c80b71e0a2f5c37a40b78a7e0442059c0b3016e065478240b7816e3c3c01680270bd602cc06d8d151df2201c06e8ba719b6107e74086f51ced02de05980b706fb4b0c78040b39a2a3be426186531df6126403481151dea021c403837d1e0a12f425b84bf1e1a3c1c78781bd0afe184c37d80b308b50df61be8f091a2a3be426186531df6126403481151dea021c403841f1e1e130425d8f0d1e0e06f42bf83d90df602cc308845c883f07f424c81151dea201c04d86030e5a37343c081bd083e3c341ec84b91e0d0df626186531df6126406380b71e02345477c81151dea201c01684b106fa12cc7828f0f1e1a180c0de8dcc8987345477c81151dea04647c587191e123c3c25884b3095e3c1478684c31e0e180c2bf8ba71cee3c2c21d8bf8883f1264740841e88b7126401a801f08ba116c1eb846d08163c0a329c033050902de08a8ef501fe00cc3298e35230202dc26084bb1f523c3205bc0350ca61c6408a8ef5010e201c0dd8d151df201a408b8119005a009c2f580db10d21bfc39b8033050a3bec0fe871f0c3602da7d4cf0710420ddc3934e379a2e11942cb858a90d321a478684a9094a3c147838bcf979e38da434c5eb1a22343c7bd8f05093a3c2443484a31e0d21a627084e310d219c42a085d49c6b194c38c81151dea06ec68a8ef900d2021c403803508ce38d47868fa9093a126c7828f070a7e109a7d4c653022a3bd40dd8087100e345477c80690e32119c01680270bd612647c3ccdb01b538d6254891f1e091c66013802d0bd603747c580db096a3c22329c1151dea345477c8027005a17ac787865301ba3e2c06d8f09096212cc2578f051e1a3c1c2bf8e3d0e311c9e1428efa8e3334647c387188ca73c3c08a8ef50376345477c8069010e201c2c6846723be194c8ea8e350a463ea478286030e4e10927d4c523022a3bd40dd80350a7e3c3478586ad0e2a22047844e359a2a3be401a8e350c0610ac7824e35822a3bd40dd8d151df2201c01982851df637342c6c117022a00d425684a109563c347848f052182163268ace57006608ea403c2ab0066201c11d8807048a3bf41588e34900f3be41578efd05763c041558806979f12ec68a434383862f3c1a18f009f4f176c24f8a8c9f47128415f91de9f3744ec35c4f9988863c2a7c5c0e71f113e162e88f028f9f10c43e745eb9f1217ac0e48f008bd717ac0e38ef28bd73e1464e8ef906663e2c387913b193a3be419981b71afa17ac0728ef704aa3bf27c9c21105093e466738e769f1f03947c44f8d88e23bea7c5c1c7038a3bcc2c88ef49c6b38d47804f89974e39da7c3c6530ef93e160e38ce6848b091477f4f838a523c2a7c0cefd1acf097c77f4235837e019c1998d6723be189c8ee80130469359e006800f1acd398e07482ab059e0b2c77c8efb1b623bdc6df90b91cc53dfe15582c3058a3be478081fd066608d488588e69efb0ab47314eeb822e3baa7bdc53f1c6d3dde6888d0f0936127424f8f071e0a3c3410684268eeb058477942dd855a0a243ba82dc82d3148c297816899cb339473b4f6780660b3c71a823a8fc31f8477f4f639dfe08fc77b425784ae3bda792c17d1dfd3c461f4858c9dd30f942c64c3187c630c2481c1d502c5211e0fb82af01d2130425d8f0d1e0e022c24e806b1d02211c3bf91d52276477c11781c1037a0cb477989031de933967408efd01d2010403e86d922b6339478784c109763c347838e3d0f613b6e0798cdb1cee3a040208e8482d305a4779484787b2128c3d8841f108e3c3c301824f1df1211e2918edb11763bcc0e38846917714ac785484781e605ec0b181cd02ce211c00f8ef5065a0b1c16982cd05a2420c77e8f011df63be478480e903fa22ea76dc4c11c7a3c32742c0e700f93a0621b8f0a9cc7) (ReplayFast.packedGroup 6 0x3c3a002c4131f02327477c82af174e39dc7c785eb1b3e047421c849d1e1e065c77d8091059a036c0378ef303be200403286f723be1fdc8e786d923ba0014945814d045d065e64e8ef9174e39dc7c08d9f1e1e104c08e819706f9077e6888d0f03723bd431b81a30991065e64e8ef903fa022424e8ba71cee10e47c082af1f1e019400885eb032e1bdc8ef91cf0db24774291928b045e05ac19981631de5065e24e8ba71cee10e47c08c9d1df20abc7c780110bd606fc7798197045e1cb48b586d906ce4a2c003816b02c6148c4524197837e3bcc1968cf2832b3bfc1a181c11de505a621c8e84823b3c1477c811d1dee06547878d9f1f110476157806b1f16126400885eb1b623c3c25d84c11e0e3c3404583d91d02047437f86f723be44ec36c91d5083a05a4196845b1b11047600885eb03823bcc5d38e3d1cee1ec43bf878122761b8c945845b02d604720cac2d7108e33920aac2451e16110c25e807100ca17ac6888d0f1dfa065c088853f041a3bcc673858d0db236a48c581df032a3bd4047815501b5077e7c582cf05920b447808efb1e1e06fc0448fa2832f0f74781804307ca3c1c78584430f1105560cb80110bd63bf477f80af02d6339c1a28160815f004405782531de502be36c81df1e02462c0638d111a1e06fc057832d068e0cf40aa85230a5638e2057c0dd018a02bc11d8f7719b5077e062823f1dee03742f5834108e20b7477d41979ec6062e02080dd00f9055e1578f8f002217ac6d491dd2516130c0b58ce7023b0cb40b041159e06010c221878901ff2cec78340fd9de606fc6ad40b388761104782908b1e0502be0328471051e3bec77b8089056e01048c44027802200bc00e803101263c1c2518ac91e0900463088f05022a3bd400884a9094612747868f071e12161c8444011804e00b42f580111e1a03f40578f0f0982036c66d80fd015e3c3c12880111e1a065c125811d1df2184478280b31de6019c4038027005a2e9c7a68e811cee3bf48e780ff0efe1e0489d86e30986052c94540ff8c223c1474080af1e1e00447868ba71cee02cc779880700ce092c07e819704a2473c26081151dea00d43d8841d1e0e0f542c384631e06121c67c40af81fa00447868027022a3bd407f8efd015e3c243088f05023a3be40cb8807174e107a07fc6111e0a047477c80111e1a03f4013802d174e077c73b8d9f1e1103f6125811d1df2184478280b31de6201c0c580fd04ae3c3c30182351e020b141658efd1df6398c6df8f090e5a1e0468c8b7b1e0e420478140fd81b2092c08e8ef900223c343088f0501663bcc07f80ab1f163e3c7848efd01fa0b1c16081571e1e3bec38786031f35095e125811d1df202cc779880701fe0b4c1668f011df606fc1998c428317092c08e8ef900223c3408a8ef501663bcc40380ff0b0e3c1c045825705863c3c1698f01037e062a161c257022a3bd40088f0d0b0e3c1c2bd824b023a3be43088f0501663bcc4038603046a3474780861305963bea12bc0d90496004478680b31de603fc0558f8b1f1e3c2477e80fd058e0b040ab8f0f1df61c2487b81151dea1844782857b0b0e1c6c783411d81663bcc3088f0511762e9c73b825705863bf47c780b31de60b3c78081bf05923bec04488070239095e0088f0d01663bcc40380ff0066065c125825104760cb431381bf1ece3c02125c6111e0a02cc45d8ef2832f009c01685eb01ba3e2c06d84b31e11004666e81971dfa184478283771e1e180c12580b31de617ac00882570d31092e3088f0501663bcc07f82c1058a3bec780833304961882008c6111e0a0ddc787860301663bcc0e0852f100e00421bbc1971dfa02cc77981c10c223c14297880701fe17ac163871904a2189c12bc32d04ad094601980890e4d065e7c48f8f01663bcc0e086111e0a14bc40380330022180c78781970112355c77d419781663bcc40381c10c223c14297811d81fe339c62b4011927a00442124115822a09447878027005a17ac1638719250a094478780b31de606e404386111e0a019c40384990976130425a86fb1e0e3c34784878107b214bc740841c822b02cc7798c9d1df204741998f01065a3bf408a85eb0769047677e81150c223c14013802d0bd6047477e8f8f0d71047624c849d1f0d04567c782511e1e327477c80b30312047477981b90c223c1440380ff0bd6036416982cd1e023bec1998377022a1ae40cb84a90af63c3427e85d684a3327477c80b31de606e43088f05100e180c25582510e3e3bf47c787230666194c780471f84a218447828c9d1df2180c0598ef305823bec45d8f7e84a318447828c9d1df2180c0598ef30bd61c7c1288f8f0d323bf412bc3330fc23c02128c6111e0a12ac64e8ef90c0602cc77981b9010e019c40386ff0df644ec3c0872304a23bf412b809b1cee005c0028425029a4622128c0b31de6327477c8eff0c223c1425581b9100e021c03386ff2276180c1288d3f1ded1c8e3088f05095602cc77981b9100e021c64e8ef90c061c8a38fc6111e0a12ac64e8ef90c0602cc77981b9010e201c19687230d33184478280b31de603fc013802d0bd603747c580db1e1212cc2578f0d0d323c1a35cc6111e0a02cc7798087037203fc40388bb0c4d194e16282cb1dfa3bec7c78dcc81fb02cc7798027005a17ac07e4611806a184485940fd8fa2))) (q (ReplayFast.packedGroup 6 0x188c6f4858f14c20d1e1c98a58868b0c0c432433f8ac22112194c33f0652279a1a1c6b51bc105fe339817e868334e478c43298652137419fcdd514ed0cf65368aab0aba15d42b48ea315150ca635a83290c8a0bc46de43298c462aac2d3855515590c4e2f98606816f02dc82742e387061adc1e842dd8c2e385216dc2db0aba3aea16dc2db0ac215b45ec42db9312154c4c542d190f239d45ee89a30abe312a167ce590bdd03e607c81f2859315240878eb6858f1a5c4eb42c38c2e282215bc38d02950a8e181929e853b01241fe88eb01310a3e2b990ec84f734ac876425787260c12129cc17181215645f942518cf6480a125c6870f4a1b0c28942458d0e191c305423f80e6394a11dc05f1a6e103211ac05b0f99089e1c7839b1721083608187a08417129449d420382d212746c041df8c3a18646634197870624620cacc49197900de01b828283171ad4839417f8d6a2d620abc61d0c2e30b20aac22719fd053e20283128297099c1bc412d870e0894424411d98f216c464d41159ea204547a181731d2104560b8816f1d0503f64cc899b0aca267a05cc6610cde0d5a05bcb53087e3b8a059c6751eb902be91483b080ef0e2419440278df204b200bc39b060605342b086d4802748841cd8189158a1fba008c4030a39003e4af896b072a0e6c4b6400d87020d7a002ccdd1dfe0014157825f1df90016007800501ba2e9c73b800d0026336c24f84a100223c347878ef901fa3bfc3bb8f008027003419680131df202e40078ef3000a03745d38e7719ce41c2009c00519b600460088f05174e39dc24f81551e190046002849d19b500360078ba71cee339c00280dd1ace3bf400683b7053a0042006c00d000a03142f583b08023001466d80dd174e39dc7cc928a801b0014013800501ba2e9c73b8065001e3bcc78081bf001a477c8ee91a90dee1b6406380111e0602bc77c83331afa130c05b801700ee004c0b4889b1e0a148c3cd40af801e3bcc78081bf174e39dc032800501ba003437b86d900223c0c77f823f022a3bda008c005174e39dc07f8cda801b003c780800501ba2e9c73b800d01fa3be2006c00d01123e32006cf01015e3be4059811d1e0600440448efb0416022c78380050182206c77b800d065a003c77981bf01ba2e9c73b8ce70295045600280c70229052e0a78a2b250d047600280270166022477d800519b6001406e811d0dc2467c1708287088904765d380ff1ced02ce0078ef3037e001406e8ba71cee019437b86d9002e02cc07f8f028167003c77981bf174e39dc032800501ba1bdc36c80c7018202fc0088d111a1e3bfc19e834701663bdc08acedb0ba23c12059c203186102be0078ef31e0206fc00280dd174e39dc6be82a3001f001407c8f0b174e39dc0078443002f02cc784400f801e005c782853f1e1a3c2c5d38e771dfa02bc77c800501ba055c3cc80b31e12127c2ed84d4816703ec00240179dfa02bc77c82af001e148c05986d922b645ac08a811d032e08c400b8420823b003c29180b30db2456c08a8efd015e3be4157916b00223c2424e841d002e08bc19682db1dfd04565d38c7481672e9c73b800501ba00442f580b302c205ac0bf928a81672e9c73b8efd015e3be40078523000a037406080bf00223444687832d0d1a02cc786853b1e1610ec0c5807d25163bdc021811d041230c478140b3855e2e9c73b80050952336c74081690986001c452872c815f00442f580af1cae0582057c16b1dfa001406e8ba71cee3bfc11f8f0b1dee02bc943402781f23bf2007c0110bd63c940b14005800a3c140078027097a0654786402781663c240028f05174e39dc78585d10229003e0598f09004e001478280731f02327477c82af174e39dc7c780110bd6052c77d81df1e06010c21f80ff0fee1b64045800f22d63c1c11784b7065a329478083331dfe0b6c77941df800a3c141ee80051e0a42cc0028f0508562e9c73b80651f023e3c64e8ef9055e001478284b71e0e12f47868d130e720b8c1db814b1df617ac29181df156a3c020efcf81193a3be41578f8f174e39dc0328027000a3c1425b8f0701161bec36084bd1e1a02cc78484bf1e1e1ab438a8f0a829702cc7848027000a3c147c08c9d1df20abc5d38e771f1e01942f5808903fa34848ef87370d3a36a407f8f0307ba2cec48f90b31e0e3c3c06c86130d9a09ec31883b707261e4c78040ff808610fc74240b38c72001478284b100e62e9c73b8f81193a3be47c785eb0166077c6528efb21163c0c02180ff0f1e36a48ee8079029616ca07fc0051e0a12c485983d301fe3c1c78785eb00e602cc0ef8ca51df6184c0138d111a1e116423687af0bce3c340de8ef503464242059cf81193a3be41578f8f01fe3c1c0458ba71cee009c0028f05096211740598f0a83bf3c040df81c31de61f14786411d802217ac0b58161067e3bfa07fc00516763c12013c0051e0a009c78784a701fd009e0ef8f0d1f02327477c82af1f1e2e9c73b811d01fa3c040028f0500e6009c3e441df9f02327477c82af1f1e2e9c73b811d01fa3c040028f0500e617ac24f84ad094a3c247878f0705a646aa08ec0051e0a00442f58f2502c614fc786849f095a0474784414b865a00442f5816b02961dd20cbc603023900165d38e7717ae00147848f81193a3be41578ba71cee3e3c37a811d8c72) (q (ReplayFast.packedGroup 6 0xa610b889e8037106c039807100de01b4095880b068e13c406880630a9a099406780c10056006c0148d610b461474431840b014a31541e481b481a30cbc00180d0901704ac20d808100e601bc036802b0036202c069811507020c9c406866f016e146c2d0840a90bf1adc3e6412b9a9e106c42f8003068e047c466807100da20341328573042e04ac43590670fba1d0c18d8851065e034242fc41b0282034a423c1ed0101106e20d88cf0c2e234a20dc07300da106a095c08100e201bc6aa812b071a3b2446b441b9b2a02da190c12706410d1e1a3841a908b13a4151483d828201dc337851a865f0204038806d05de0cba3c6c595160d18de24e841c81a3233c30f8eb48103020400188d08103353c0408003119d020631b80810f1a0342414c38f1e7e418a068c0d106c222bc6dc87db20d6000c43586b111ad020630e8db90fca1b743ee87c30be602041f885ff0c3e085c001802b0036102c41485e185e21042040c003118a187c41487c1098a137446680d30ae602042f0478d81a236e431b87db20d621141b0861d115e000c43588c5108e22842b6883d029a232466f85a70f19211e0a08d0a908b17cc6dc87dd0f860fc42ff861f042e03441b087e70de21f743a98003115e21ac41483871b2e222231bc637163520f6039807100de20f47cb463781a20da4001863711a91e363c688d68c6f000c43588af000622241c782ec88230e2c20845dd80c601cc03780d31ad21512292c0ab00f50d1e09e8636865f0894132412b80e601c403783471605034606883f11a9e000c45780cf01820cbc58d81f30bba149443586b910a204ac2b086c311911ae60a083890a3a19bc19345dd800622842b686b90bba21aa35cc07100de0d4c1c6886c865f28cc19745dd800633c41c7888881a322bc6a7800300e601c403780d106a60e342ee86b91d66232433e8a068d7317746a7802b0036103481181e71e89177645780d11a9e033c060802b00362c6c0f98525114210342b690228a4b01bc0388353071a000c0398525023e050442886b90ac223243468d6e8a4b01bc0388353071a000c5738e971191034600180d1119d0cbe001886b1a9e01bc0368187023e0cbc450813703ce21447a28832865f047c6a7867f027a2234428412b8cfe1a4c3ee874300e201b417e83170bba3432068c003108e21ac06880cf0756000c4648d4f00e601c4037884510be3e7c7ca8fa1065e149409588d090bf2114039807111e20ccc424c52b1fcd211603788451f3a14ac80e4847800621ac6a788af11ae0e5466f85a71b892116039807100de23c47d246098be6182241ec6031f5920be02f8bec89bf137c49248218b62177a405c06d00de061a403cc0b0c362812402c61d168920061c582a08fff023c47247d595061f5454847f387160aa22c2c58509723c7a2f5c67d0bd51fbe2cd851e87ff142402683fe8a0348fc15244ff8a0213fc01c44e3839617ba15ac4e30c8907f60fe82b504ed1d36048874c8fc314a41bb47d5953e16dc54247d19c0632d23e7c5ad0b522fca3e6c6730fa91e6e833906d0d61112622490a28f2715a42b28a028f130154207477f89f2151a3bbd0af06ed156e2918e4b180e156c4ca477586c22eda111c66f09ea13dc11180768eab392c4da8bf10ae2321a300c1890c011cde1c787510d391cb627885191d661c8c5604727808e46bc8f7472387ba3b7a097c4f115ca3acc09783dd0a311c7e4d38b408e37186453a4719803a2d8a38ac3930df1180630083ba8e230e3c1818e868e1f357c1d846f9877634e41d746f596ea185c5be44499dbe112236ac61703c11b3603087688b7b021c2bf84a50b791b0e2788b4c8d730eec3b187650e861e7c514469d871e0dea34cc56d18311a1e30b8c468c4f1d54313465b93e231aa329c34121d9191e4968bba8c6f018c6b846338ffe3672318c9d913c5189e1c988f28c43198c32d86690cde3e4a309c887100914c627685b70a6118461cd83048c0f185c57d45eb8cfe19e458045d7980216ce30b8c0482773124656412f825e04ec01c458f839620f22c6c4a11015118601984608aa3128c6cc41978d6e065a299c49d0f9d0b9e1b782e68a27037c47f44fd807a35aa264c17b1195130e29387f2896b165451143238d1a0c8a243c3111ddd087633e8a1680cf019c10e412b8cf604aa230c01f1e251176341853288b7168c63b44258cf218ca210c2db0aa1107e1ee83e7098d0f465f38bff0b622fd21bec05d21d50dde0dc893e812f0a2c04b436780b60f7c244840a86bf038448b42cd859a27721a3c6610e2102de05b8b53087610dc2198ed8816f02dc1a38441087a3b821a3d04308863b5a05bc0b720890d164e2861f12910ca678c8d39051d07865558329153607845458559155a16c41a241e1955a0784530834703c22984555886d15560d7c0f08a6106522a6c2b2857314fa25645608a4f197e0bb21a2c36715550cf62748a2684bb0e3c1a241e186522a6c12e81e1151616c455641e184ba169c1c286b706522a6c42f8861067a2ab42d68a9509f239f42cc858b1546363c4ea82f5032e29f430e8a77014a209c23081e1120200840308a6d1aae0a141fc82cb1e590d9e1948a9b0cf2177a0c7c14d031d0d7e2d3825c86af0e1435b8918831f0e6c181818e84bb2aac536832915362ab42b7825d0fde) (ReplayFast.packedGroup 6 0x35b2388c5750ad2269236bc10f120518ce27f85208227044c7044611871224ba270c4e109b2036a2ebd0ed0fce1bc43ee8753072609ec79e916e8b9739a453a45c58c3628da2d9c619133915f61c28e9e8ae71f4464c44f989f2172a2a9ce231809123e339869709e619c2243c051098d050e0ef8c40826b050c09a41d18baa07442a54235891e08d424943fb97d6154c5ef437b9cc2146a1a3c6790b5a432a197c617150d0c6616e8318826b04d401c43199d3a27e2167cbc5148a2eaa147c4871e39094e26e841118aa1f040308a64844f0fc408f851c8447436c0f0412b802603460688c0c802f1f7c1bb40138256088c00b80130bae15642b982cf0c2e36b2009c8af044e0fec00985b3073643b43ed906b1e9e0dec197422795b6089c0cb89a0844f2b6487687db20d619e456b85ad1b4e187c86586230afa276a00bc22302560dc40958223063222bc1a381e5002d004e1cd90ed0fb641ac3ee8753180218447a78beb17ee166427c8012802f0e6c88a8623106a169c87687e50dba1f6c8358227002e166414740178736445431188350b4e43b43f286dd0fb641ac00b8253051f0a3c1cd8f4f0c3e178c500857d898a237a147cc050c4a300a00bc67f07421a5c4ad80170c22262c533832117b1005e4c6801717d1089e1cd8c01044e3d3c1478bf6868f04ac1118319115e19fc59b8b3121da1f9436e81e51eca2c942d385b1166a0a3c5994319844604ac57081e5159e43b43f286dd0cf22b645698f65164a169c2d88ad715aa0a3e2cc8253969222ec73e4227931e005c5f5422383da04ae113889b0256094c1a3822306322e245228b8521c225e42b9828f106a1f6c2d6837b170d0c663298319027243845878dc507430f442d685b717d10c662d1807315ca047c0a083190b8a253a18cc3290b8a29a2167ce07131d088e44d83470606089c09582530b4619fc1d686b503ce088c4bc8017170a13c467a8ae70d86296c08f8319059d088e35a85a30742194c11183731c1a3d5c2be84f115ce1b0c16785a7104515f6435857d1282262c10d87590a523a2a2bec303002e1d144ff422382822644111863c8743168c4c7801717d613c467a8ae70d8629ac08f8632868f089c44d812b04a62c8c1a38b37148a2ccc870885712dd0d1e59185a30cfe1ad40f3896f1a9a158459984f119ea2b9c3618a51023e0b3c17e83198632169c36b874084a72d045c88347181235442b9825321c2265a1a3cb4103ce265c6a8856117e633d45738a71023e1c42095c89b0cfe089c45783fb07420d1c0958a9d171220d43498a450b4e16b43ee8b85170e1d4c2cc884f169104ae0958bdd148a2f646e285a70b5a1cdc5ed8189084716645a4412b8ca61594531812b14d21c7c3a18753187a48b46d98a03042e099c1c58d9a82570e2409b88230ca61594181867f0e3e04ac60185990be615f45fa412b8ea6108c0c4861d0c3e2f440958a028e3f1f7438f434797be2e2c1a3865287430fec45783a1117d1d1610d87448743079c3a683a10ca522fe5ef8b8b117e079c4c748bf8ada194a1fdc3fb167122ee7958b3b0a8922be4508c0e914b079c4cb43218ada0c82450c6171829226e44d8ada8c670b3c2d386329137185c56e437b873641ac4f690e70b4e0dec0c485ce911326440a085a3111121e617788a71ab120be41780a510f11c7e34883af0cfe2b82113c71f15861c7c1138b228e3f1c7c1c789a715c1225e30f89409113088c28d48878a9a146a1a5c34b04c921e62d18b0f0a3613dc43c487d90fa221c239846f1e5d221e80f847b1e6121f6799902f08ea408243ccf1b036920be2d18b0f0a36147c27b84f51e3620ba435ca6f129e15845334869981a263c2b08bea90c3284c10b8850905f20bc20544b59bfa12d2428cde5082120ae4158a6e85d30e2c1744847839a22fa418cf2b117d20ae10d8a0a9037085c2f0474d8c2e2e32001c0030e9913fe00184fe825f000c097437d80060df2111c003044503be00180ee9023000c8d5480d800630c2405c0031035201e0018d5c9007000c40847ff80063d320ecc00303b11f260018f288f77000c41547b980063b2a26bc00309ad1e7e0018e7288b7000c22d4783800620c23aac0031a05192600188028c07000c50645dd800624d20f5c00303d5156e00187c881b7000c06d4039800600e22a6c00320c9137e12a8644819f033c069c61d01a5033e0678bd288370ee413382d7104d0fee30b8b3c8793085c6ac437183ca298a1a3c8d918010cbe30b8bfa864b201c17bc61f05850ba605282a6825702940da40d38c2e2f52068c6171825033e30c8c0a81832f8c1fd8c0c8103000c19240738ab61d52038c403109901be00180a508220ba417b85a5036a1ffc26c8c5508be3d1c0198f1a80db043c0b140639dd6058a015c3d507f9000e04082f9000602040f685dc8007000c015808107021e0c33a9090805702041c08003005602043c1885f1d7100ae040836b065e000c26f88cd098a018c01585e280c715bc2b288c680571eec3cf87b905be441434788d1124223a43248ddc8037180c81b4003908e106c04088cd0036000c6a7837106ca0dac58d886b01a621442b9867f09e20bf444b800301020d944358371163615cc1b588510a3a00ac6d08411119e372475a402b81020dc458d857300060d94435836b10a2))))) (q (q (q (ReplayFast.packedGroup 6 0x19fc34787e70de21f743a18165139e185c53d8a13042e214460d416582ca088430b838b06e608c633f868f0fba1d4c178814d104e085c133831520c62952110c61706e619cc1c5867f0d1e1f9436e814d042e0c545358a7518fa2a6470e892e82cb04840b284f1071619fc34787dd0e860dcc4e8814d11c6085c110861714ba0c6c08f80110f7505965cb838b06e6053410b867f0d1e1f9436e87dd0e86185c5c58a5d0636047c5738c7d17710536178847082430cfc090833116261874575862b0f7104862f58331024205943678231068a17ac3478e290fb61e943a5814d076604ac20c88c684631a3c15187dc82cb0cfc11283870bd60cc4090868f0fba1f9c3a986f10a6a05946cb8b5e82cb048419882310bd61a3c3ee82df02ca264c48289c482cb0484198833f0bd61a3c29a87db0e9609740a68164846317ac34787db0f4a1d2c3f186c718ce26a46278be118da08c420c8313067614dc3568c7282cb08942fb82e90822059412f8fa08bef2dcc30e8b4a8a6b1f742f58ba505472f1c5d78bc10be613a41518b2a867f0cc4090833f10ca078433f868f0fba1d0c3c9850f98ce3a4c4e2433f8662078409085eb0d1e1f7416f833f15e62b744b48afd1626049c27483f90a1d0cfe1b982f10662078417e8cbb042e0e2c23843318a6a17ac34787dd0662048442b822505be0bc42fa833f0c2e2bec735841115d117d630b8ada8a6b048419885348b5b293473489668a6b0cfc30b8a4d1bb2259a19fc61715e1041e274867f020d0cc62d6833f0a6a419c3ed87a50e961f8c36387dd0ea619fc009861711920cc418e45ad8b5a0e1c17882250a6a419c3f386f10fba1d4c6cb84110b97185c2e2c619168d16b619f853520ce1f7433f81210b96185c2d687450b89172e09083731c36387419f81550716172c2d287ab0f82299462a45cb86e6101c81180cf0c2e0fd42e5899c82cb05940b3803301aa0a1219fc1210d9e0cfc090822505e2104460d433f82420dcc30b89a5067e31322e2d0670fba1d4c1cfc947073e25ca29ac5350c2e2b2a29ac8a702422b1c34787db0f4a1f8c363853512f626044bc833189d2041e2fb81070832182c19883b28a6b0484563814d0d1e1f6c3d28535076622bc20c87ec8a6b2e845d18b830bea285c3128ba8867f0cfc0e38166865f19d4308431d943a0e7c5ad4301905228e2113c38f10750486009812111120cbc11385f706e617ac3478d8b063a181c1808a170c4a2b4218eceb10c2e3d7c57d43018bee168c3ed87a50fc61b1c3ee87431c624a7c5de83010c0e106410e90f90c1618a4117872924be23b44364227865e048444481e1110617ac34787dd0e861f0c4328ced16261874575815505e2104410b8221063a17fc2a68226865f04845888617163104860908325024217ac34787db0b8a0cbc444853510620cbc2fb85eb142e26ec2fb85eb0d1e1f6c34484e70b4643a447b48318c3627ca2e2c889106217142fb81210b4617ac34787db0e961f743a188cb0c2e23144ab825d14a9232e30b88bf8c3628722e2c8310242185c2e24831824217ac34787930fb61d2c4e28c8b04ba2dca3f6c61717150486009838b0b4617ac34787db0ce60484197888906e620c42fb88a70832285c3f686251309229e30b8baa906317ac34787db0a6b248c52f8981117e2eb2197c5eb0d1e1f6c3d28983175e2f1c20c85350a6e139c27685a7176a30bc57b87a7084e058c7d641218716168c2f5868f0fb619cc453888906e604842fb88cb065e106410e862512ba1fb63d2874b029a14d419d84ed0fda24bc41848cb8fba1d0c3ed88c5a1b61a2408f84e70a35048646285eb024120c6418833e8243248c34787db0e96232c12e812114ad232e30b8c8882431f743a187db1426048486d48c99386322412e8b70914f0e2c2f5868f0fba1d0c178888906e60784509821708e30a841548471114d231e64889cb04ba2de2462c617138522fe44f812111ed22ee30b8966915f185c5df40cd81b203323d1c0df0f4504d633781348d071a5c86c406f871601ba15ac6b5056914c63418530812f037c04b41138a2a044a447c4dd213120f62d1883c8b1f03ec2c74461806a1182008c4f500212216084888e90070abc6c3427380d209ca191c0350645033606688028f4701243d142038872080a106c17304191e8607d8f788e4b05cc3d045638e4a158a414c82916e51e4e34a87db0e96187c3c989fa90632214418486596261ee630f89e08243012c3a582fd116a04823c9c94913c2288412e89ee8e4b3b743c9856f14290c7e2ba855d1365053e337831f029d18ae11285e08bf30fe41fb8b4286bf02141af430b87122432114c22900be0caa0a7c011026b0c2c09a814f0f710cee0a68c7b10c908c6627814d1351048609082308577168c4b842318e960534432833b03ee0aec11887250b7217e4277862a8f3718943cd44f782ca221427b863c913728bc2ac8a1c8ae729042b948458c3a2bb22d6caa1149a2a1c52a8a7b0bee2112194c617065105561c580a302a9047608e85ad16c121ae4e2861b128d1d363a68b1690af215c4ef861713c1215e30d861f1625213e4f2807286532b2c5848b1712ce0ca455c47df977235445b647d18e821d2c86247598aba15a4626474d978a331c51e8b7704df09bc4b247458cfe0bf449c471f8822) (q (ReplayFast.packedGroup 6 0x152a083c41105d20b047c9403b84ae2dc200bc67d1bed00461388390801f04d40088017161600ec0838aeb15ba005c008800f21c22bcc2b28b1302420fe409b8b1f21da1f743e182df0c3e37744f0864d00de085c2ff41218022005c00790e115e60784432886f1a36047c71586511c5e01ba083c011002e1874589403b802e004457e8b0b0ab219f44108b1e802f003c0f3803b0022005c00886950c2e2b2c3f386f1162e25dc1dd40178c2e005a01dc011007604842b785f4807700440078617161200ec8708afa80771a543f286dd121e2c5a014cab90c3a2aca00bcdcf15e1004600781e70cfe00a434887e70de21f743a98017007600445b98a39071e418c14683b88023003c01d80170052041c008861f0d9628c42b28d4d148d00461c48137141e16947248010820f00a400b803b001e07840b583150cfe1a443f386f10fba1d4c180867f0d221f743a987db0e960bf48808315009622d430f8219108227bc1c7869d20c60cdc36883391a8e0ab413b870b0e6617cc4428bbc80530c6400bc03b0cfe003c1c580290d221f743a18753027a005c2d280a5036a062434e82ed072a2dfa00bc00f03ce003c08390e10a4600ec014867f0d221f743ed874b0ea60a1c0b5814b186a30742b280171695052e01d8e25001e041c87085230cfe00a434887db0e961f743a98287007605ac6f6861d0aca2dcc00bc303071e1a74831833710f6005c0fe413d823e04dc11141078cfe00a434887db20d600ec0838c35188e384c61441078c3a077c6458e13196100a600781e70076003c01490e1174a22f433f8bbb0aca1a3c3ee8753020e2e6c0528a27179619442758bb509f217243018b2b104e0e6c0a540298076003c5d781e7007619fc0078bbb0ab21a3c0838b9b014a00a419e8ba48053156409c813d00de00a40f04107807618745e0403b844e00ec33f82210d2100ee08382270076003c33f86910fce1bc43ee874321c2079c430861705ce19fc34887db20d629ec54c8a55154e15944b2860f0d61089e18c800f05ce089a118c4f11099089e18c800f0076041c87081e7044e185c5dc8bb11a6a2e82113c38b02ca19fc27c85c90c06104410b86910fba1d0c30b8a1314b9041e09a810682cb024404689430549041e007803b21c2041c61985651835041e507800f05ce0e2c6c190670fce1bc43ee87530c32185c53a8315042e365c2e5403b8076041c00781e70cfe1a443ed906b0461041e083813583ce003a083c00f0076041c173867f0d221f743a9861702ca0c72008c011026a1fea0b2c67f0d221f6c83582510e9904f609e8389105d041e0b281070c2e1d641fd4107844e059433f86910fba0b7c0838617150e36ec53d8a6b1cd629d41788252820f186c33f803b0d221f743a1861702ca1f9c37887db0f4a1f8c363826f10c21b3c1928a1d020e28da137c6190cfe1a4430b81650fb61e943f186c71836033c61281071875089e30b8165044e2a645438a7b09d218646dd8d1b14e9089e30b867f00761a443f386f10fba1d4c3a18315042e186c1138619071621846cb8b468463185c1188c810ade2faa118c55d1802384c60741658076003c0f381650461094670987de8463185c30d889b044f35444f54165871604e4417403b801e079c01d414f89e63c542e7403b8c8e185c31882ce801f00ec007814f246e25a20a7c00f00763afc0b2800f029e00ec18f8992829f00ec2b68575001e2f840a78165801e19fc27885a31112146c0f0811f1119053e01d85750ac22fbc007c00f117600ec2ba800f0be9048630b8b08801f003c090861b0c2e251a090c03b0aea0c94007c12102ca003a090c03b001e2224594400f807604840a7800f0526254a007c00f024219fc34887dd0e861f9c37888610407185c2d9414f8cfe1a443ee87430b46053c101861712ad080e33990db023e18f43338396829f053c5478954829f19fc34887dd0e86436c08f8ae51c95003e1b9803b0242053c4bd856512fa0eb40078e0b1c1a0e5a0a7c373029e19cc1cb83ad001e38320a7c97d0ade25e2090c03b0aea04aa01dc03b02422b3458f86531579048601d8121029e215c0b2c6b50cea08941cb82f10d2e10441d68f40829f00ec1944121824200ec42b412180760e2c1b983290242185c2d68af0824338740bf407787aa080a01dc077029e04840b28227071219d4507818b075a0bac01d4227844e187c51889490a7a20ea113c9c51962089c5b94165829e0c62090c14f0cfe01dc34787dd0e8604840f090db023e2d9c0b28c3d0a1d05964a48e931431053e0b2838b05e219fc03b868f0fce1bc43ee8753029e08942088d970bed053e1c5867f00ee1a3c3ee874303c2284c10b814e82cb01dc5e082f107162f1c0b28225082235da0b2c1e1029e0bf410b825080ef0a8c0b282250c2e01dc17884110c3231043cd8c3a82cb185c03b838b06e6053c10b831504621c6a03bc0770c2e059411282f10e3d059633f868f0fba1d0c4bf8e9314b9053e1b9814c80ef01dc4e7861718ca1e6c635407782ca053c83387dd0ea601dc0908cf50c2e0e7c12e826f071e20ec517414f863201de30b80770cfe1a3c3f386f10fba1d4c11283871b2e35345bb40778c2e22e4112830b00ee053c6b6416582ca0a8e18c867f0d1e08863f386f10c2e088412ec61b13d508861c783ba82cb) (ReplayFast.packedGroup 6 0x3cd48188a2d121502260728065065a022422782ad11f63f9c39d87390f2e28b437b8fa1012e06e479a81a11f790ca60418201090d08f611e82a483fb0c4c76a81fc8643308c213842b07ce1482175ce6714dd02e60af81cb01722c0a171c063219e058a0e6c1cd04510a3e335866f051d07560e681d504550b2e1fc8a72858b15ac6bf407180e21eec202813f0a3d09ae3d9840b0a3908ae2ca84f30451017602e822a80571f1c01542478b421cb20cbcf23247e0d520b2c243247e22ca07bc033061e08dc78e409d801e004e040809d00260e140f281e90d6e1f3483b89d11576020c0c283c3079600946bd8e6e81430284041409d80261694236838501ee0a1c05281e902ca0f1c1e183c522ce209c20890790f060dd46f78d1f093206d46c2825b04860384042809d05b233bc6e086e51aca019415781b90ded059600980f7014a356407ec25905c503de0f2861703c238ac30f894914320c844f740a181ee028205bc3291ca100a634c80fc8027004c35b82f9141e065c7ab8ef1004a02a40a792c2802707b40f28a63080e283c0aa838502ca004c0f480830052211412388df147e02dc12c84bf223a22ca123c15503ca07a404184550d6e39ec3d784e5027a03640a78259049a0b2c6ac826b115a1e8419981671ae900a650781ed03d22a5c0aa81e50106004c203824700520e6c699862311be1ebc272814f059500a6014861d15c6292c1908962848f185c2fb41f187f20baa0ebc7a910c504862ca812080e313d403840b58d2e42fc01281d7058a2bd41e08669016a19741da824906b1035e05780d7258607c4123917703090ce6427889483b339240ec4337871620ba198c0810f150cbe0de85bc865713c43904329886a3902193cda71b5e0d1a18ec6231a650c6e04780930b110c561c282c686271f24319430d990a154a185c36505c50c262e69035205240cc763843904a107560ea85ce860b0bbc05443038ad2142a17dc88b0fb1026e0fb880301350bae2b4829885b70f8c096402f805e00c42fd412d841222aa056cc37183e159c4cf4081810202b40968a3a826309040988082858302fc04142a398a231bc20c8be281830bb40604235920e33220b4c7a907c617ea040c081025a02b20a6c04102d10206056814d10aa0202098cee706a9020605682c1141e0534040868d0612003435a84dd113a137c3a7824306a9020605682c10d1a283c184814d001a19d41b18775071204c444e85a51c9e020415189090c7e08d2151c25b054508d646e8234858302b40a6885505810b466638cc3002e323a160c0ad05820b440f382da85a30d8c16842c1941e02b4184814d001a0b0435a84dd0b3a138c3878775026222741218f16858302b400684250d1e1f743ed82df20d61dd408f83190d9e0b0428688bf05d50ad617d82b485d7331c6458cb104ae2dca160c6170c3e28c45238a2104ae27ba11fc1cf15ea162a112c13710d105361b080ac829313746c840ad801a02b40078abe815b052400683ad015a053210cc313061902b6056832e829300340078abf0616052418a8267115229220a4c00d001e08fc185800d029a003c55f836f06360bac112838705e20aa405282c102920862175c00d05d505261dd876120d60c143b287030ec61d4c34283030e6e208c6d983371e9e1ac419c81891a8e169c0a481930e2e47746df8625155e108c64a431b801a003c37a430b801a0c2a18acb8116421d4483142b58c6a0ad2189cd8d1ae50c366c68cc48617003c6f98bc88433086458e414d87120532173c87f00e50b2e18582e705950c2e81c8ecd087640ea173c44108663b3a0a6c00d05d60894173814c8603185c654414b9ede3db47b8411d823a052a176c2ed18d20fd41fc8c3e85db0fdc1fc8c1e85d7003c51d42cfa0823b4c21c903e81eb03d415442cb9da610d481f42c187b6271a15dd1ed194506562e6819484532dac2c54195827640d208ec11d194e16a4649414b823a32da09dcc49032a04ec2d48c96801b0dac00683812162096c19540b387d21522006c1ed029602cc1b182a301660b0400640b383da052c059866906da0a8a059c36b04521adc05982f505c606c435481db05960ed2114c38106d607940ed82bb02961a2c33a812b05820c9c3378663061a0b3c5318eb70ba608a42cc87ab147d0b3e1c086b70f9a283a160c1ad12b508fe6b18cb8845308a411f42bb85b23d640b042a38576298c22a4293a17e3adc01a881e851b3b0c50d856b1295052e146836b02960e0419581e510e10a36858814b82961adc1c082a30526050441e828d0a350a4e35b81e505250a8e0a585a30b4a101a0a5c6b7029607941b586b9052707b4168845510e5052e14985a30b3e0794168836b035a2edc0a5812a85270e041b581ad06550a3633384f500c21f34205422184420a3213bc4371d29088e13b8eaa80e701cc725822282e33f9c0b88f94851b40a43258ec684ef3f8421c8fe484e33aa47e984391fa109be02f840c84d73abc7f784351fe509461d083d10f9e3022002c03f007a0012113c453085e10c42264223844615c42ab89b4844726fc2af8c868443088476284371d81088621d826a8433185c58a413d827a408a0fec4c10ba9053e06c920c8297408c51f825b085a04f67638435205104de2ba855d136104d6573819f0b250486279814f07be))) (q (ReplayFast.packedGroup 6 0x467c15982e0803b3c8423d804907e213140e781e3018603fc0498fe309220f5c1fe80810a0600b400e816b10a605140938f5281ff3aac23d80e30236334c07f40c3839e3aac79086b30185078e0e78eab1fb63c84190847b0dd21e6438680470b1a0a1c1458fc51fd60b347ec41cf9e42078c01180531f8a11ec1308fdb008e1bbc35d858d1fd6247c0e741e382d601dc04141cf9fce09e47f0411b8942127c7f587ff1fd1045e23d829c81db05ac03b8f6081bb02040a240c38dc613f205fc1731fcd01de07d8fe500ee3fa419980f301da3c8403b83051fd101de03b83070cda198c0618dc11b8603cc75580dd017e031c06287551fb6030c2ee8f2101e63aac1678713060e0314143829505163f147ec820704fd03760b5806302e101de07d8fe50a4603747ef807701e63aac2e386d922b6462c2998fe10a7e3e5408b83771fba3eec32b830880ef03cc29180dd1fbe03ec7f28eab02363f840218076823714fc0b840dd81f63f9406e849d1fc212843c38fea81bb037418386630cde046c391854882370c1c1a69116822f148c16780c7018603142ee8f210a261b648c581171f2a0ddc7dd81e9039d045e183834d022e078c3f440dd8a460c1c33686630cde0b3c07d8fe5018e031405f8dc11b863f740768f2101e61d547558fdb05623f9c06e81bb037e3eec7ca853f1fc20cd428986d922b618dc3d883d31fc6090c08d846d02990cd60b98309833e3d4a06eceab007a021416780dd0fed0c1e18480f31d563f9c18380fb1fca030c19d8fdf066a05ac0b8817304f23d4c7f0853f00d90cd619a80bf018e0c1c06287551fb603cc75582cf067d0cee19a80bf018e0c1c06287551fb603cc75582cf06760cfe23b8287052a0a2c7e289dd1fb10cee19a80bf018e0c1c062875501e63aac7f380fb1fca030c6e08dc302d605c40b98f5300da043c2a0853f0a760f8c1be814d1fc10cd607d847d1fc905367ed8fc5029a48ac0234307860e03ec7f28fe90667176c7f343079fd203b41838f20860b0ccc1828fe2866703cc755803d01f63f9424f82cf10b203ec7f280c708da11ec71f8fde829b3aac0a68fc4860f0c1c0798eaa860f03ec7f2849f059e0c1c3cc83219b5213f2184c0ed1e410c1e16780fb1fca037426a43059d5600f407d8fe5093e0b3c22842eb884e3f8a167c0fb1fca3f9c21e8fdf086e3f8406385d0858318e47f542bb8342391a0dac1b504ce34f215bc2ff0d2a32ec15b87e682db020453d40d782da0bea057c79f06b502a6334865d060a02a405783ad01ae097c18342b7842e1bc442842ad855a047c13487410e8627b43b1841b0f6d0ab62d280a5071618040da42a38726029478c87630e861d4c1348ce311e509c635b831484d7330466542298b4e12943de407d859e08a403e424981020782121c5871095090674d80988477255c30e8950846719ec3048db88453110c21d903c83fb15ec2e6413f827e15320eacf3d0da1073617e83951d0d06de0db8beb17e62ccc0e6871517e1073659982ff17e61a045c28bf102561a445fe861f0fba085c4ff83650ea60e0c74f82b7116506de0408a66800b10e400241a784e23a9c22184371d49065600e82c0827b1a441d7867b18210016002807a823719c4104811b101504ce035808b0946477a050c0a10ae6323a08ec49b08de1c7206dc6f308d503068c5915b0a5e12a44b08482814315cc15d407d9d9e10dc7684073818a1f5a02ec115038e058c00f8035023209ac206401b80e6392c02e8fe70142386c1478089003601f2050c32d1a5e098412d8f35201208cc7e6401b9c360a3c7f380c11a6e10ac00d8599014103067f38abb0b463ac406d801ba052173418490350c72006c08e40a19c360fac0cf81ab06a61eac0e48229061101f67258f731d5a0ccc2cc807d1e760d4a03ec1c7039901ce02e808900fa047c03981951c36166414783212052036c11d82a320460304099813d00a20282099ca6f17e2301c2968b3e81b707541a9823f1dce244203ec073032a06dc81485990641017602e8e4b049e09248048243046e022403e838b055206a47b9824101b61664199407d80ba392c1278ec704863f3402082492012039411c823701120ab4099823b1a6e10ac09e807d0dc2467c7be8445200104ce76380e50b4604fc09980710a9a201c22d8eb12062069c0fe827f206e1d5c80042ad9d8e3f3402090091ee609041998599064240a413f90011dca0ab43af8731027a10e479a876b2065090658785a310ea01c475881a7861239ec597405d8112017417881a7048234bc3f941a780e60bc48048287032a08e411b8ec701ca0bac2cc8155064213fc11f901d05620b8439e8da9034e08ec811813d008601f20d3c2370716116c0d3850085d706541c5859901b501761278073032a08dc02e8a10836f2c3c7b981b7054501760398597064240a403882a3036e3dcc02e823b1f9a04f44158c0c836f0bac4e084191399036e4238fa101b606dc0df8f39203908a62cc82288667173481a89b70faa049c4d78c5b18a6318a147c661051d036e7d08ec7065a04547b983350202349a044c1ed00e60e1475083a9074e0d941db82f903d2402406d80891d8e34bc4388f351f9a35643959131055a4002044c49920121adc70d83b701ca02248009131050e3d5c83c82e5080e22b46bd873b2046) (q (ReplayFast.packedGroup 6 0x114005810d1fd215142ed8a8d1d5605ec0e7410d9fce3f8424e80071ea6011421b811308e6046c7f14105800e2d9c5934085800e3d4c08186d90db60164516819300ee06f40dd8fe91fba12e43c18649010902fe0e3817b017e1322076c3df00aa21da06ec57b210103367f085231dd1030e261894d0f39029e23684730812016c790409780162a347f340498b8e481c08e40079b86370400380491e4201dc02b809700923c8400381b31b82370c0c54097872e029a042cfd9012e3f6a024d0b11d5600f40248fdf000e002c0cf81dd03da3eec0428f9507d6148c2c980cd1fca053406180b108da11cc2348fe28187030c7f240cd83ce037c03285d90016179c8408fe91fce3f8c066832f0afe3f841558815096207aa042c00b037202142f38fe91fce1f843849165126215ec2bf90811fc5021608281b91d56037c032808500163f94076918b01ba054424e849b0a460bac7f040ed9fca3aac00586d9008e144a06ec1b90016462c02c86f70b2206341558399065a0eac7ee40519fd60acc7ed40498092037c07640499fce0fc4003859f1b82370c06e8f95033e0124755805102ee1b0c27b828f0a31012602480070016110405887fd0f4611b47f28fe3095e179c16c83eb0d1a3d242c990930a85037606e85230a5614a47f08fe9033e3eec08281b9097a012409380990dca01640c9857b0219049e23a82ea81bb001c02481270efa1bac06e80991fc211b423a87f91fc5049e005822281bb1fc42618fe50bce3fa2058c51301be1faa028c10f00a205dc06e401d8bfa3f12003c01d1fce001c7ef90b11d5611044dc814b0086298c44a811f0016020403f885d0db21b848c5919f01622bbc09381448163148c005815b033e02c20a2ca9d05f23f6c30f80e505c9049e17e87d121b5001e00e8007112a3f9a003c523024e3f840058fe721623aac21d814502e63f9424e80e7000e1e0437181fe800f11b40938fe1003a002c3d8841d1fc6001c593807b0fd63c820b9c00b091a120479080cd1fc505160938fe1003a002c7ad83df1fc603340d54127803a00ae02f8768803b002c00e8fe51fce05140158126815f148c2948111097a3fa2015c02b1fc205d41ee801d1fca05cc7558fe7015e3e540a2800b0bb63fa425e81110a46067c7dd8377215a1b7c0ffc513035505d60b98eab003a3f947f3802b1fc202bc7ca81450a06002c7ef8dfb0b8e1b648c5817503c6148c10341758016171c37186bb0dbe18ec2bb811d0a460baa0b9c07700a204e4041414580ee10f42218fdf1d56145428b8139065102be7f3801d1fca01dc057843d08863f7c75585150a2e05dc19440af9fce00747f2802b1fc202bc7f485db0016049e09c898c815f1efc6fd90b480573f9c00e8fe50a06002c209843702e6148c2788279021e07fc2ed8fe9216206a40ba82d90a823aac790880f005600f40668fdf028a3f8c057812684f305cc291801d1fca3e54076800b104a088e856820786ee067c7dd41ff82e6148c7f3801d1fca10dc281800b131a15dc0bb863b104a3aaa0b9cfe7003a3f9421b81b7027205ca0f1c5db1fd212f484f40b181623e52015c533009211ec01541c58bb62a320b9c5270a563fa436b8f94803b01dc00e81731fbe1ebc72f8fe91fc23f9c2198527065606da0d5c1a91e4105ce00e80770f5e3f847f3851700be002c6e08dc31cf601cc72f88111fd23f8c29387ab01e23c8406680eda1623aaa00ec01d1fc2422c07641719f8a002c75586411fb605be14a82fa81db37046e1884d0cc219bc2788f10819b10ec07640b186ee3eea00ecfe7003a002c6e180cd091a14542408f210f9a3f8c05890b102ea3aac7ca80ff887614ac076c6050a2502c67f3800b00ee02c4755843b1ac207140e581c7132e173c7f4908d135903367f3800b1fbe21346fd84f1033a067c1f58fe91f763e542948777098500762d086a31b82370c3d5400b80ee370c0b5800b1fca00747558fe702e205cc0e38f5307d60b6434680ed03e6358453184f1019a217c39f40ed9b86002c7f2801d1d563f9c0b98f530356370484840bf8112059a00ec00b1fca00742f38fe702d602c47ef807703ba07b40768f530fde05bc7ca8083003e008c0b18161210a3f9c2848fe1161a10cc1c68be517061be45f1401d80163f940b5801d13fa3d4a00ec00b1fca05ac058811f1fce21d4531400b801606a47a980bf001605ac697400b801600747ef816b00ee05c41008eaa801700747ef800b07d603fa0e7c0770401002e0e3816b00ee002c0b0877b003e3d4c7f3817301063aaa005c01d1fbe002c07fcf5302d601dc10080bf817e3aaa005c52301fe00747ef8f2102d601dc100814d015e023c04880931f763f647f18eab007a038c2628cd700161ba47f591d50f0e3f8411187b0829b3aac01e8523098a0f7c1ee8fe31fc2088c3ad40af80be071c8a780ae828b148c6e08dc306460f747f1875b1fc1049e0498fe11b82370c2a1837d029a046e23688b681ff00747ef816b00ee080407f411381c6134404c40ff803a3f7c07f80811e42038c0b58dc11b863aac132803d1d0a018436d8a2d1fce05c40b98f5307d60b64089868d03fe0cc207fc16b00ee0804061ceab008f110c7f3401d9e42038c0b5807708f60074218843f1fc23aac12d808304c23f140118fdb052a011c48f86ed1fd6) (ReplayFast.packedGroup 6 0x20c0bd8f95015e001c7a98101002a3f8c0018fe50936022c005878704b609847f58fc51fb60acc0748c570eae07040df8fd91fd23f7425e8782808b001c7a98fdf009a00547f183d700063f942378fe70a1210f41fe87730216002c022898902f63e54080879c808b3f7c00a8fe300063f947f3843d000e3d4c02685090ee215ec237800115fe342c3f781e317a1000e000908b000500166748ae70e7d000e00a800100ee37046e1800303ce1ebc2d285e50929000e00080770106008c44040019fc200040608fe11d5602140038f53007e000c00a8fe31fc2002c35e400380063aac29180011fc23f9c21d85271fd2011400f890303ce00040e380051e6e3c847f2805b00a23f7a022cfe11fce149c7f480031d56148c00081c7000e37046e1804503ce059c1478ead084101167f08fe7087600b40008119000e3d4c01f81c7002a3f8c7f083d900d6022c00580051e4202340d08f371f763f9408180e700a201ec7ef86d907c216d40fa8038805b0ce47f340058002071c79b80048007148c00081c71fc237046e1817b02ce058c016808909923f9c2938fe90bd2163c00288ad1e4100067f08f95109200040038f531f2a040400a8fe31fc20f64251806b0116012c38490f7145a154422c80031fd215fc7dd81a11e42011404c80e1013e16e47ed828703ea09b47218fd880073f8400a8fe31f2a0004025870921ee15442bd8a2d22ca013c0e5807700063f640038f530202023c7dd87d300f23f740f686c8811f001c7a9808f03421ffc7908fdb008a038404c4079839601dc0018fd9000e3d4c08087d31fba0b4c1d8404f9fc200547f183d909460004025870921ee11643068fea809700547f18fe11f2a00041ec84a3009e001c7a9810100d6022c0058dc11b86054c24183770cae0cb47f48fbb1fba096c7e2804b00f211643c785bf03ea07e47ec8bb304fa0f141df83c7115a0aa203cc077011e156c00a83751039013e7ca8fe1002a3f8c0038f5300163aac01f80790156013c3d840ab9d563f84042c43b1fcd01e67ca88491fc1014600a8fe30016171c07386e30d76219a027c77d0f0242b437185251e4d00067ca80011fca11b47f0807700f23c840428eab012a3fa40e0805101c2013a04ac5e71cbd01467f3852b000e3d4c08080151fc6128c045800b00a2315a042c0151fc6002c07f8fe680f33e540008fe51b82370c0d781b10f55000623680071ea6040400a8fe31fc20f64035808b001601dc239846f1e423f7c69181a11f7606e403c80e91fb60a6c14f8fe71fb23f14295800103f2185203cc1b9000e3d4c0808fe1002a3f8c03c8709235245940998193055615fc7f481cb0bba13047f582b305723f6c14d8fd880f306e40038f531fc2002c4248f2680b31ebc078892e80a3190431c8050809f09847ed4027a1ee07f4235401d83a2173200ac007010a3c8403c804f002a00747ef8489004d007600a83e5096e02547dd801d1fd206f40038f53020602147908fe7001614243ce86fd0e0a016435f81930af6118c2428fe5087a176c2bb8523084d005600e8fe91fce3f842938079000e3d4c04a8fbb02060214790800b01863f7c08280ed1fca00540db4079803a3fa40428f21089637046e18eab00f202c40728fe50c863f6a00ec0071ea63f9c0428f21015612247ef84851fca02547dd810300161e7408586df0b8e3aac12d8007010a3c8405584891fbe3d4c04a8fbb020611b42428fe500163f9c3ce804d087a142438286b3003a1002055c0cd1fbe161425c80071ea602547dd8103010a3c847f3800b1b82370c3ce86fd00b206c46e9846107da15ec0c980ab037206ec3928f951fba3aac3e58274819b16140428f21000e016c1ef85830a36103a058ceab01ce01e204ac0850127068479040859fce024c0038f53001602c475580df16763f8421d8513012a3eec1068085000a03747ef409581623aac0058fe716763f8421d85130dbe18ec36d862d0db2456c22580951fd2001c7a98587000a42040ce8fdf0a4614241ea8d410e0e15e41ff84ab046502c605883e5210a0012058c00701623f7c076800481633f847f380c11f2a14ac0038f5307aa10cc05880051a8212ac16040c19fce001c7a9800b00ee071c0bd8083003e01540b18fdf15fe26aa058c509008a1de4316847f07f9025675580df00f33f9c7f180071ea63aac01f800b00f23e9c7f240799fce3aac03b84af00f213940038f53007e002c236848509023c847ef8441016101e62ec8fe7000e3d4c755803f001601e436c86df22b618ec0308fdf0882142426180cd0aed018675580611f8a002c03b864109ba18e47ed8feb01ca0acc7aa86e1233e47bc1708f21050e348a030c00700ee018426d84dd012a101c38c87a9110d025624584e50b36101a013c3df0ede424a00ac43716763f82002cfe501c6001c7a9804500163f9c0028fdf087a14243da81170dd2005401340059fce3f9407180071ea6011400283dd012a3f8c239849b01321bbc35d84d3017f176c76f8fe8812b2cec002cfe71fca038c0038f53008a02540058fe1086e1274089846d08e63f8c04983df021a02fc2c182430b0a1e447dd851b0af603047558085000903061ef8788817f3f947f0849d1fce10dc0058dc31fd2176c54684d51d561e540608f95068602fa086cfe51fce3f8424e80071ea6)))) (q (q (ReplayFast.packedGroup 6 0x76c1c280730f5e20441d182810a9e1aac5318e011a0a379c72e8e71155203943ab400185f20edc0b580210046007c19681ed070a3a7c0018371022a4024763834d069e0d440008265089e4004102819680070e1474f818505f21adc03c80030f9a21d40eb834b00d5000e0c2816b0112017406480030229007e0b58021004606140f68029022a0e1474f81ed05f21adc00f816520f221e40a792c30e7e137a011c1ed035a008c014c67314c6386a011c57d030a1cba00fc1d302c200cc00f87970e010086046824f000205ac697825b05f203cc1008083004642cc01085a5092e223c02a86391e6a3f348149009013640da010c25b02d634bc6ac80f30106008414180230402023412784651a5e35640ca82f9076e07b439f80a7005102360b5825b1a5e35640ca824f05f20edc06c80c7050208040f680a714c61d2202fcb670716168c87090b100be050408f802f0ce601e4046800f01520eb455f901d1d7a110c3d5901a81532e3c60b8adf039a29ba02fd0e1005e13c406586970cba0b241498025222e1e147b08547016a156c6eb4031a49e0aa2017d0e100be00bc01880798d6e3d5a018c36510e20612017c05f04b2017c27885a31be219cc346803121c2014c10482db102e00bc403405380a6061202fd0e1071600c402f84f105e20a841548d2f00f21a6c0c284c706ca0d9c0128e5b015101e634684f10ce6205c10885fb07c61472035c68d0ce605a440b405f80be00c403c8817089200c403c805f0d1a19cc035407980be01e4278869b0a3101e634684f10a921c8c41b405f87162304018868d09e219cc0ae8e8d00be02b403c83e3081600e410882e880f31a5c03c83df103d01e60c291a1004900c601884f10b460dea018c6691eae0c3c1c584f100622b9c36185e9105a0f740d4879f1e8e095447c4031871600c43cf88f9079e3d2a018c6b70d420c3c018812f01660e2c0588079035202ac06a815f0392188411e835280f31a841878031025e02cc1c584f1083e02bc03c81a1015707cc07c80c5015502c6350830f006204bc1c584f1016102ce3508311061e0e2c27883cd1e9600e4097825901633d1c0d481a1083e02be5968c591c8d02b669780f5010502ae31082a4805303ac43e80290e91029e43a8abb1a8a04fa04fc3f50589016e206805b0551026630e8c20812f3a64776852f1dc5024e2218276811f023c0f38092811f023c2b78559036d023e1868617011d0256028856f011d024e1128617063e013c2b081b6811f37fc028408d81020dca045c08b12e501be288811f00de085c092408b8c2e25d2042c0850e86186c30b82030102251c01f80a512e61c5491683c912fd021633c8c82809f014444b808512f2003401f8997132a004c1d7896f0fba2ff43a98217009d02164ca89970e2a25ba03fc5710ad6002a03dc67d104101e60e480b880e3168c038407781f60252029c053026101b6020927e80d713ec059406186360c4a014c0290159016635a814880ab0b9c5314051967201446078c0d0cf204ac34887dd0ea62ff410b805517160c94027c6b71166099c3db838d009d01566078c0d0cf21a443f386f10fba1d4c5fe8217072633348b781d504ce0b5c4008a0480a30204535404f86ca0bca026c6d51531012e329804996da185c5b74047906a25ca022c61f0c2e252201fc6d512ad00b6339818b09ba1b0c449888f084e34bc11340279cd231aa00ac5a5071602940da82e88017317463080050139001e1c9906e800b31840028b9f18c61c545a8400596a2317c630867b0d221f7400387530e86001450a82ff245a085c459826706f20e341854007810229e2002c61f18b9000e036816302321472000c0031d5600147ef8049004e00147ef8001002a3f8c0038f53001601dc7f38aff0a122624016846d03ce11bc3d78fe4805b002c00380051ea63f7c7f38509000600547f1802d1fd20f5c755803f07fa1db435986f30dc6082c28980931f7500b601380051fbe000c7558001000e3d4c005853f0a72061c7f3851d0a1211044c440278002011408883e7004e3f9402580471fd2179c016404b800a3f7c0018eab009311047f34047800e3d4c0018eab007e002c03f81b7002a3f8c2528047000a3f7c1eb800b0db21bcc22b857b0b6e22941284047804e3f9400080450222008c0028fdf002a3f8c03b8dc11b8611b423a80591e41009e00a8fe3000a3f7c0018eab001610fc2e380490db21b6c2ec86f3004e11ac3e78fe8808b00147ef80031d56000400a8fe3001612c425e8fe51fd210fc2e38049036e1b642d480da800b001c7a980031d5600fc000800b07ba001429185c102223f9424c84bd1fd207147f34005809a011c02580051fca00547f1800107ba000c755800b1fce110c0278fe90bb62f44022898c809f00147f280031d563f9c221804d008e00041ee80151fc6001c005853f0a72061c4c38ead014d01360018eab000a3f9407380151fc600043c38feb094e0f740038f53007e002c2368fe7088601ec37186bb017e133a023c0051fca000c7558047036d012e2ec80031d5600147f280151fc600043c38feb094e001c7a9803f012d0016001800100ee001403087ae800b370c6e080770002012c79085c10962001c23680050d9a000c0b8404b891a016c02c4045a1c2029a001cfe7000201141ee807700aa) (q (ReplayFast.packedGroup 6 0xc04650402183be1a1c620401d81022a9a001c02b009e00d400e800300a219cc7108def0566008470b803d1c2210cc707825b080e368c236872700dd00f60108e17007a10b4001852303020152010c04f006a10dc21e8e110042383a01ec035000619cc21085232162015201ac00304c6386a00ec01d0057098c0014021800619cc7b5401d8c72385c70d8021003a3842010c7871c1e10f4027401d886e013a001c0030056007402780210876110c01a84dd1c99000e00e804f004200ac01e85e7000500f6028869f008500ae00e804f004210ec00180510caa1a7c3398659112a00ac2a4803d008719143c387f4807b000c03b801d009e008432a8673112a1964001843b0056152425980cf088200f42e88d48807b00740278021000610ec01584410caa19cc44a86590a92052c30f8563007a3da40218e0e8057033c3398a63112a14fc6a581791c21008600e80210056336406d805709ba033c66a817919dd015e0158cd9003a013c0018673080e33dc21987c519f500ae01080030bce00740278147005633dc6778673029602cc176861f0ac6010e05280510d4e16ea01ec0510d4e015c48d402b8042007432a86730cb2101c26e8895019e15240158cd48043007402780510d3e19146808437087a33ec3c38cf6803b341400180510ce600740108e011c82101c53f83dd0f7e11b4696826f1bb635d46a980d11b6900860288e01003a2cec001801d009e10fc73280210c7239c472e84a707ae0fc4352849501ca00f429f8d750566010c70d8259049a36d46e881f700ce06846c9403d9846000a010c077000500760278673003a008201ac04f0ce600862038020803b013c0108e51009e10e4236800300a21a9432a86591cca380425984dd090212340728e5d1a5a00f400e8549118615ec120855080071a9432a86730cb20334065804f00fe000c2a18021080e1204246846d09ba148444a8e511cba34b425483d90142187c38686e50de6185c22c402182b202da001c0c900fe013c06980cb019a19cc25880030bb213742038021088210b432a86730cea19642918547017a05f46a48d372165008631c80e500ca195432c8e71056612b421685230a8e44b471681c30d5a22440544003819a10b406480cd0196016c31c80d3018e39c4159807f096242cc1f28229006a195407280650d4a1a9c33986750cb2151c12c8db502fa468469b8e2d0386026c1af8021050e34b400181c70575031e02786550ce619642208a63112a033c2a381791a91016e06480cd00a21a943538673080e12341ee85c108da20241378ddb00b6035c0638d2d0e4e0aac3d040d79b6a033c69d40c9809e032c06684c500a21a9c3398e01087603246fc840707ba1b3428284dd00b6031a03fce6d00a2381402780cb019a19cc220843b1c8a3954203848d0d9a11b426e8d3100fe36da069c0cd019601446f786731c36013c220843b1c1e384420386cd08da13740378da300ff01fc0b740cf8ce6033a068c29501ad032e32a86591a12034466c8d050a8e14a406980bd01963352068c0d11a0a036e0288ceb0d4e19cc33a80d30a4602f466a810f1cfe064466882a919c20a54146804e81a719cc21040d182fa33ba067c0bd0a462252066c0d1019a399402780510d3e191406980cd0caa196421f80cf1c81034e06680510d3e191467e8d051026013a068cd05019b1a7c35286550ce619642f780cd028e151c44a40cd819a340434f86a50bde014432286550ce6196402788950fea033e3c38542819b1a7c35285ef019a3364677817d0ce6298a066c443009d032e0c18cee8193014467584411be9031e027867301663dd2037ce0f091a347a028c26104be33bc3208e17009e110c70d404f81a201bc028804f013901be02880d101a60bdc30b8c05013a02040f0806d0fba0b7c3a187c3014a031c5f0886f00de341a063cc15013a00bc0db807b8ab201ea061c86f1a3601be283806e810f04e40ec404f80a2021c0f3804e816715a405940c18102371a022c6cf1cd2011443540bf89ae07ac25d88ad0e8d006610f801880b7376c02d40b98e222adc5738136816b322405c826b00da1f743a18081151202d4178861d184e104410b922d16b902e604e826a816b287c30f8c88814f03a424f80a6816715bc005406d8d2219ec33e83af19261a4433d83af19861a4433d8695075e30442b4861f18e200bc52140538cd2014c6d24021804201b2058c02104e502be01088e08157008437d40a98042119a053c0210dfd00660108018813700848e0408d8042448a02ac0551c35021e04086d5019e021c10d808111420b0c04683650001023663f86170c462cf40038b8c810f020404387dd0279021e3a186d50c2e48b459e40299a5e061401488ac80e70fdc165406b8c36327a02ecca30c2e32aa02ac0bd1a8500de08f80148043008401b8db9124500de3ee80810ea6015430b803680ab1d9c42d403783c21d744514033852e0ef2011c5cf039608aa010c9370c2e249a00fc4150c5d000e31c8081000205ac1b282f9103209641268003141e1adc0ed83850b4a138426c82d5006e220470c854f0d56298c7008d051ce2364c7168db51ca237440728087037612ac48e40038d6e076c1c288190342067c79581a5000611b427082ab05aa41ec01b854f0d5622045318e011a5a1c9c554400383d2) (ReplayFast.packedGroup 6 0x114143801307e60fd428388db177a07ec00c4079802a01b43ee82df0e8600740098317245a194428583f5168d01ce006800b002a0da40228e1d00c9002e0098c6b001601360468ba0801707bc005800500260034635806d0fca1b7457c8c4c808b00340368013003a01146e5804303ca0d0418c403f906600760408013003a030417882531af10076040801d03ca00fc000836500190076040801314aa004c00e808100262974040804d00e615943294073802605b2034c08b245a08ea00fc7db20d61f743d6801f0b6e417c3068e3a8093003403687db20d61f743a987430102004c01b8aa714ba095c5434021802635e40108bfd0b8a2dca021c25d16e500be35a8048802718740348043005e004c1c5805f00e62e745c98b99075e1f6c835807902fe01ec5ca40798d2e2e6c01585b70d5d01ce012807880d300bc34383af0fce1bc401786171e322d2a021c09d0c2e010c017861d16962e6c38a8c468087013c009806d0fba0b7c3a187c3005e0204014821700d217fc021864d060501a6039922d0bf1010e3278de280531adc17a838305520d940f281ed005100be0278043013a01b43ee87530e86004c0178617006e2d7c02f881b16aa0fe4327402f813a01b43ee82df009e241401780430ea61d0c0098069023e185c01b8b5510361e341f8864e80d3027403687dd008601a4009402f8086027403687dd0e8600bc3a98037002500be009809d00da024c017808f0056013c236861716be007c5bf4093813a01b43ee82df009e00ac0f8809480d3206c41f404980da1f9c378916f1bd6001a009c0490026185c30f808106ca00040f289488097133404d4049801a01b430f82dd0c2e291c1a089ee803f1f6c3d2906b0fba1eb471d85b7003e0afc881401f89da14c487c801f20bd00562b4804e800b00340f390e1002a0124002401583ce438400a80498166013a00ac36303ce0134024806d0fba1d4c3a181e5002a187c30e804b006e2e5438a8c38802b079c00281e5008d00160f390e103ca0d8c002806d0fce1bc43f286dd0fba0b7c3a98743065a148c2f18843093e01a40498aa712562f1441983bd0776047c07482b1038602ac05486c124be170c1d28299245a11e410b82971882005451e409380da1f9436e88430b4e056c3468b250efe00aa034c8430b4e056c346877f00da1f7416f802b1d12013a002c899000a01a4049884300da1f9436e85e30fce1bc419683bb077a0ac40e1809f150223bc05380bb074a0adc04c409f8ca6025630b8b5481272264635808d93e21be2034c06d0fce1bc43658068809728d402589f680d3226432d83ba808f2ee40258cb4804b0794046838505de0aa405180ad011a0e1417782a1247e0aa42088287085206141f78069055e1a5c1db83c3034200941ce8dd31cf234945828046811b096c0c283c301f9011e24c808c806b00d404a81ed178500d604a8bc31476024c04f841719662dd417f8cc91252011c0158d2918d2017c646818f006a2c5204fc09503ca2f0a04ac09316ea0edc11a8095147500f635b803c812b0ab410c409381022a92044c51504dd01fe0498fac80ef1e9c0304037a45a09a410b80368007000c05f406f80060b8a035c0030259019e001810680c7000c031406580060e5a02ec0031019016e001907880af000c108405580061eaa028c003041100f600186aa806b0d9404486970b9a04ec70f400f80be013c09b81e701290036007804f001a00f40f280350026014458b89c90e8a31aa028c01310d619e4009871100a21f9436e804700561b4c0f68b250015011e0018270806b07940068013009e00d42ba80b912ce047c48a4035802600f401a8a3d0026015a01ac05506ae00ac00981e5007a003487687dd0fb61d0c3a987a510ae23dc509811f15ce00d422e85b7008d00d650e803516b5015601e88570026003401e81e506ae00ac55b80510fca1b743ee8055164a372a02bc61b198d01563a18a130ea632d45178035009101468768b56807b00340f6801305de01440f28411156e085c02a827b009243b43ed906b00790156009889f162d0146027800d03da004c0288b17196a310433f856f09961a4c86587dd05be07942d38c41009e272404f8c6b00be12d40504051800600340f680130cf21adc0f28315156e00ac34987db20d61e9401e8b09137a1b4c22e800b00be3202006c00d00263a3c027800d00262a9c0f083af0fb641ac028804d00060be41c180550d6e2a9c193861900561a0c53a4051801a014202ac5750ade00fc0f7804c80a31adc0098aa7149a0bd46bc90bd063a295201ec003070a1adc17a8327058e00ae02e8051005600f4007405180ae186c0328b6500ca016c02a805100cb185c02b405b93d200f44fa87150055015e015803d00ae016c4fa871513d1016e015806d0c3e00f45d8834116c9015e64f80570b4600f46ef8081176a0e2c5b482a303c1015e001805711620e5c02d8b65010200ac03687dd05be1d0c3e18a530092030c5a7405b80ae20145b2405780561c5401e8bb480a30204549403d80ba020401e8a9316ca014402ac02b193e0ebc47a8bfd0fba047c10b8753002a30aa028c03d144a01ac01ec02b0c3e00f40f2801306ca02040008944807b00f4021c0810da900f6015805d007a085c5fe861716d100f6177841102ad00d61488db28057))) (q (ReplayFast.packedGroup 5 0x4c0148523003e3ac402784190012013c2ae905280130014006800f003e101420185a300da1f8c36283f1009e157482e84c50a463ac420c89330f3e111c073800900ea19f400980170d8e0cb4050849f09e61e9c2478c2f15ee01ac01c85f1041e117c0fa821d0c1603bc15e8265045e0da489d806f015e01fa00bc00f000a007c20183f1001a01b43ed804f002619dc34685ed011e009c003802d0036188c0108017083232c466385b1049500b6006806d0fb641ac00080130b4e43cc014800d00da1f6c3d287e30d8e1b14196804f20ba106487c84c5048a111c29b810909de08b403a814706a609640d3807d008202c2003c00100262eac05a8c8f191618940038b5a8037009c006868d011e007c1f8806d0fb641ac3f186c5009e0004009801b098a4174014cbbf198600ec657401b8036003c002800d0d1a023c00f84030bda40d4006804f0692098c04b90530872416200dc027001e0014006868d003e100c32f86630cba198420280810026184c05087a7185e2bdc01c88fd06ce117c07786450d4600c401480c5005a279400d402d801a00041b481f28053001400682370b460004140823f010e085412c8734804f003c002800d003e100c2f68661080a013c4f284dd056a020c01380590441009e002800f0cba05fc009800d0d1a198400f8403009e168c31191b5004e169c2aa82d0804f137435a86e7000606bc0d180d91c6e124a010c00d0d1a004c05a8cc31c6632ba00fc005001e08c4007801f004200a45584021803e001400785a30042009c24a80298896001455d84f30056139c009800d00da1f743d680a10b01009e00780050366342a010c0051576199c2d18054803f0014713800f009e223c0d7802c803b1b9c007400b8026003403687dd0e860204005400f801e118400284f30d2e168c0408a0f00be0bc40aa806515761ea409080610332175406c82851002085c0104019800a13cc02780130ade15d404789e5026a26f2007c02b000a003403680010026283c02f800f0286006430c8bc106822dca00cc00d00da013c009801f1849005610b800d000209640294001801a0d9404080130002079400a400b808648b46e34005800a002c009801912fe272438a89728033006400e8e690016004c0264019803a004c013400b808a0e0c012800b0b4a00f200ac9c9010a2712005c005008a0204006806d06ca00a43ee8001042e1d0c03440058016011400e8013001a01b43ee87430ea600540398019014a00dc0f28005008e0cf45ad4019801600340278079002a00fc03687db06d2004c03d83f5003219e4620407b880e408a00cc01307ea2d1c00e81290246) (q (ReplayFast.packedGroup 4 0x6002800d001e007c202840300161e7c0048007002e01b43ee87430b4600049168269042e047c57388870d6a08dc10a866501ee01648da80028003003c26e800d000202040098a5d005e2a9a005c01d000d00260098042800f002430d8013000e244c0058a2e800f003c006806d0fba1d4c3a180010102004c008800714ba00dc4fc40078022001c2d38013001a01b43ed906b1b3a28f4000800f000a017c02440118002001400989eb07163d2c005c00f014a0e2c002805f001a007c20284030f3e001c00b82f10b9a104401886970046066c02e40098002004c007804f01022f040f08cb10ade002451c82b716e500260278013196215bc04081e100022f045b985d7198d001e0008013000a003403687e70de2001c02f800b00122f040198a388013186c0098005001e00340038247156e017c00c802b000201b43f386f10fca1b743ee8753009e02044e9883913f228bc51b89eb0cf60bfc2ef85e3077a00442d585af0095001e00480068033005c002800f09e61a5c2d1801f080a01dc02880670026010c007800509e6005c00f84050d2e168c03b805100ce173c0c480190002004c040801b1b8e186c18c86271479006e0008013001a01b43f386f10fba1d4c3a180811782078451c922d06fe0a241de4009801a01b43ed906b0002) (ReplayFast.packedGroup 3 0xc30b8000800700440068003000a002c00380090726003a008c61d0001003e15682488003000401a400d80023112005c001179100260008b7c800f000466740058002000c35b802500b60862001ca3b0003003c000838b014a000c4138255054d000e00780070002079c00b8003002a1782001c001002e003c002801f08061014001805701120cda001c0910f7500060038017001e001400f8403080a0034005879f03ce00041418445050244c410980d501b239bc1ae881700c50006004800d00da1f743a180810026000408f82691d1d000600381e7000a2b9c00680010472002c00b800f00e21ecc07b82591a89)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41066 : (runProg 6 (evenMask 217) (s41066,get4 s41066 0) p41066).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h64 h78 h80 h84 h93 h108 h116 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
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
  have good : Claims4 f s41066 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3927 u100 100),(R (R Z7648 u28 28) u108 108),(R u1 Z3 1)⟩,⟨(R u1 Z827 1),(R Z5250 u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1738,(R (R Z5687 u100 100) u114 114),Z1738,Z1738⟩,⟨Z2629,(R Z6518 u108 108),Z2629,Z2629⟩⟩,⟨⟨(R Z166 u20 20),(R Z4355 u117 117),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5381 u127 127),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1951,(R Z5796 u114 114),Z1951,Z1951⟩,⟨(R u57 Z3029 57),Z6735,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4630 u115 115),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1244 57),(R Z5480 u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2128 121),Z6010,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3415,Z6892,Z3415,Z3415⟩⟩,⟨⟨(R u80 Z583 80),(R Z4833 u115 115),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R u126 Z1539 126),(R (R (R Z5586 u93 93) u124 124) u127 127),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6248,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3651,(R Z7154 u108 108),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4192,(R Z7743 u28 28),(R u65 Z22 65)⟩,⟨(R u84 Z891 84),(R Z5281 u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1789,(R Z5716 u127 127),Z1789,Z1789⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z6566 u28 28),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u78 Z288 78),(R (R Z4406 u93 93) u117 117),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R Z1124 u118 118),(R (R Z5403 u114 114) u115 115),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1987 7),(R (R Z5826 u114 114) u124 124),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3202 126),(R Z6775 u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z443,(R (R Z4674 u114 114) u115 115),Z443,Z443⟩,⟨Z1326,(R (R Z5508 u124 124) u127 127),Z1326,Z1326⟩,⟨(R Z2188 u108 108),(R Z6064 u28 28),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3495,(R Z6961 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R u80 (R u78 Z680 78) 80),Z4859,(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,⟨Z1577,(R Z5611 u114 114),Z1577,Z1577⟩,⟨(R u126 Z2391 126),Z6360,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3713,(R (R Z7253 u28 28) u108 108),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4239 u117 117),(R Z7787 u108 108),(R u1 Z38 1)⟩,⟨(R u84 Z999 84),(R (R Z5305 u115 115) u124 124),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1833,(R (R Z5742 u114 114) u127 127),Z1833,Z1833⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z6614 u108 108),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4464 u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1158 71),(R (R Z5430 u93 93) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2023 71),(R (R (R Z5855 u114 114) u115 115) u124 124),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3320,(R Z6841 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u78 Z485 78),(R Z4772 u100 100),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1372,(R (R (R Z5531 u93 93) u100 100) u127 127),Z1372,Z1372⟩,⟨Z2234,Z6128,Z2234,Z2234⟩,⟨Z3563,Z7041,Z3563,Z3563⟩⟩,⟨⟨(R u7 Z723 7),(R Z4888 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1637,(R (R Z5639 u114 114) u117 117),Z1637,Z1637⟩,⟨Z2426,(R Z6410 u28 28),Z2426,Z2426⟩,⟨Z3764,(R Z7379 u108 108),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4300 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5348 u117 117),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1902,(R Z5772 u124 124),Z1902,Z1902⟩,⟨(R u121 Z2956 121),Z6664,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4548 u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z5453 u100 100) u127 127),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u120 Z2072 120),Z5974,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3357,Z6864,Z3357,Z3357⟩⟩,⟨⟨Z540,Z4800,Z540,Z540⟩,⟨(R u84 Z1422 84),(R (R Z5558 u93 93) u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2252,Z6188,Z2252,Z2252⟩,⟨Z3614,Z7110,Z3614,Z3614⟩⟩,⟨⟨(R u80 Z794 80),(R Z5218 u117 117),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u65 Z1694 65),(R (R Z5668 u100 100) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2479 u16 16) u64 64),Z6468,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3861,(R Z7590 u28 28),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z3996 u93 93),(R (R Z7693 u28 28) u108 108),(R u1 Z10 1)⟩,⟨(R u65 Z847 65),(R (R Z5254 u100 100) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1760 u100 100),(R (R Z5692 u100 100) u127 127),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2635 u52 52),Z6532,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4374 u93 93) u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1077,(R Z5385 u115 115),Z1077,Z1077⟩,⟨Z1957,(R (R Z5802 u114 114) u115 115),Z1957,Z1957⟩,⟨(R u57 Z3033 57),Z6743,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4644 u124 124),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1265 121),(R Z5488 u114 114),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2151,Z6018,Z2151,Z2151⟩,⟨Z3424,Z6896,Z3424,Z3424⟩⟩,⟨⟨Z599,(R Z4839 u100 100),Z599,Z599⟩,⟨(R u126 (R u78 Z1545 78) 126),(R Z5591 u100 100),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨Z2342,Z6260,Z2342,Z2342⟩,⟨Z3658,(R Z7167 u108 108),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4206 u100 100),(R (R Z7750 u28 28) u108 108),(R u65 Z26 65)⟩,⟨(R u84 Z904 84),(R Z5288 u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1814 u100 100) u115 115),(R Z5721 u117 117),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨Z2838,Z6580,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4416 u93 93) u124 124),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1128 u118 118),(R (R Z5410 u115 115) u124 124),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1995 7),(R (R Z5833 u117 117) u124 124),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3209 126),(R Z6802 u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z460,(R (R Z4688 u114 114) u124 124),Z460,Z460⟩,⟨Z1339,(R (R Z5515 u93 93) u114 114),Z1339,Z1339⟩,⟨Z2196,Z6080,Z2196,Z2196⟩,⟨Z3503,Z6983,Z3503,Z3503⟩⟩,⟨⟨(R u80 (R u78 Z689 78) 80),(R Z4864 u117 117),(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,⟨Z1585,(R Z5616 u127 127),Z1585,Z1585⟩,⟨Z2402,Z6372,Z2402,Z2402⟩,⟨Z3729,(R Z7268 u108 108),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4252 u127 127),(R Z7808 u108 108),(R u1 Z42 1)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5312 u124 124) u127 127),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R Z1844 u52 52),Z5753,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u57 Z2940 57),Z6628,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4478 u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1167 71),Z5435,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2035,(R (R (R Z5862 u114 114) u124 124) u127 127),Z2035,Z2035⟩,⟨Z3324,(R Z6845 u28 28),Z3324,Z3324⟩⟩,⟨⟨Z496,(R Z4780 u117 117),Z496,Z496⟩,⟨Z1377,(R (R Z5537 u93 93) u115 115),Z1377,Z1377⟩,⟨(R Z2239 u108 108),Z6138,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3570,Z7050,Z3570,Z3570⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z4893 u114 114) u127 127),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u80 Z1644 80),(R (R Z5648 u117 117) u124 124),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2438,Z6422,Z2438,Z2438⟩,⟨Z3789,Z7503,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4316 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1025,(R Z5356 u100 100),Z1025,Z1025⟩,⟨(R Z1922 u117 117),(R (R Z5777 u114 114) u124 124),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2960 121),Z6680,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4570 u115 115),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u120 Z1212 120),(R Z5458 u114 114),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u57 Z2086 57),Z5984,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3375,(R Z6874 u108 108),Z3375,Z3375⟩⟩,⟨⟨Z545,(R Z4809 u117 117),Z545,Z545⟩,⟨(R u84 Z1428 84),(R (R Z5562 u93 93) u117 117),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2256,Z6200,Z2256,Z2256⟩,⟨Z3619,(R Z7124 u108 108),Z3619,Z3619⟩⟩,⟨⟨(R u80 (R u78 Z798 78) 80),(R Z5227 u93 93),(R u80 (R u78 Z798 78) 80),(R u80 (R u78 Z798 78) 80)⟩,⟨(R u65 Z1701 65),(R Z5673 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u80 Z2490 80),(R Z6480 u108 108),(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3866,(R Z7594 u28 28),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4010,(R Z7714 u108 108),(R u1 Z14 1)⟩,⟨(R u65 Z854 65),(R Z5264 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1764 u100 100) u114 114),(R (R (R Z5701 u100 100) u115 115) u127 127),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u54 Z2729 54),(R Z6542 u28 28),(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4390 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u54 Z1083 54),Z5390,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R Z1973 u118 118),(R (R Z5807 u115 115) u117 117),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6754 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4650 u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1277 121),(R (R Z5494 u114 114) u115 115),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6032,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3430,Z6905,Z3430,Z3430⟩⟩,⟨⟨(R Z620 u14 14),(R (R Z4844 u100 100) u115 115),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1555,(R (R Z5597 u100 100) u127 127),Z1555,Z1555⟩,⟨Z2347,Z6276,Z2347,Z2347⟩,⟨Z3668,Z7208,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4220,(R (R Z7755 u28 28) u108 108),(R u65 Z30 65)⟩,⟨(R Z940 u20 20),(R Z5294 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1819,(R Z5731 u127 127),Z1819,Z1819⟩,⟨(R Z2849 u56 56),Z6592,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4424 u100 100),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1137 7),(R (R Z5419 u93 93) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2010 71),(R (R Z5839 u114 114) u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6819 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4702 u115 115) u124 124),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1355,(R (R Z5522 u93 93) u100 100),Z1355,Z1355⟩,⟨Z2210,Z6090,Z2210,Z2210⟩,⟨Z3519,(R Z6995 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u80 (R u78 Z693 78) 80),(R Z4870 u114 114),(R u80 (R u78 Z693 78) 80),(R u80 (R u78 Z693 78) 80)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5626 u114 114),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2407,Z6382,Z2407,Z2407⟩,⟨Z3754,(R Z7283 u108 108),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4266 u100 100),Z7824,(R u65 Z63 65)⟩,⟨(R u84 Z1007 84),(R (R Z5328 u93 93) u100 100),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1879,(R Z5759 u124 124),Z1879,Z1879⟩,⟨(R u57 Z2947 57),(R Z6638 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4494 u100 100) u115 115),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1174 71),(R Z5442 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2053 u56 56),Z5954,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3333,Z6851,Z3333,Z3333⟩⟩,⟨⟨Z515,Z4788,Z515,Z515⟩,⟨Z1386,(R Z5544 u93 93),Z1386,Z1386⟩,⟨Z2244,Z6152,Z2244,Z2244⟩,⟨Z3589,Z7096,Z3589,Z3589⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4900 u117 117) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1654,(R Z5656 u100 100),Z1654,Z1654⟩,⟨(R Z2450 u127 127),(R Z6434 u108 108),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3824,(R Z7548 u108 108),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4330,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1038,(R (R Z5362 u100 100) u127 127),Z1038,Z1038⟩,⟨(R u54 Z1927 54),(R (R Z5782 u115 115) u127 127),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u121 Z2964 121),(R Z6698 u108 108),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4586 u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z5467 u114 114),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u121 Z2112 121),(R Z5992 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3382,Z6882,Z3382,Z3382⟩⟩,⟨⟨Z555,(R Z4818 u93 93),Z555,Z555⟩,⟨(R u84 Z1437 84),(R (R (R Z5572 u93 93) u114 114) u115 115),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2260,Z6212,Z2260,Z2260⟩,⟨Z3635,(R Z7132 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u80 Z804 80),(R (R Z5234 u93 93) u127 127),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1712,(R (R Z5678 u100 100) u124 124),Z1712,Z1712⟩,⟨Z2507,(R Z6496 u28 28),Z2507,Z2507⟩,⟨Z3881,Z7613,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4030 u115 115),(R Z7735 u28 28),(R u1 Z18 1)⟩,⟨Z873,(R Z5273 u117 117),Z873,Z873⟩,⟨Z1773,Z5710,Z1773,Z1773⟩,⟨(R u62 (R u54 Z2780 54) 62),(R Z6552 u28 28),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4399 u93 93) u114 114),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1103,(R Z5397 u114 114),Z1103,Z1103⟩,⟨Z1977,(R Z5817 u114 114),Z1977,Z1977⟩,⟨(R u126 Z3195 126),(R Z6760 u108 108),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4666 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5499 u115 115) u117 117),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2183 u108 108),Z6052,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3446,Z6921,Z3446,Z3446⟩⟩,⟨⟨(R u78 Z629 78),Z4849,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1564,(R Z5603 u115 115),Z1564,Z1564⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6292,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3691,Z7227,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4229 u114 114),Z7769,(R u65 Z34 65)⟩,⟨(R u84 Z948 84),(R (R Z5299 u114 114) u117 117),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1825,(R Z5737 u127 127),Z1825,Z1825⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6606,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4448 u114 114),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1145 7),(R (R Z5425 u93 93) u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2018 71),(R (R Z5848 u117 117) u124 124),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3306 126),Z6832,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u78 Z479 78),(R (R Z4716 u117 117) u124 124),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R Z1364 u28 28),(R (R (R Z5526 u93 93) u100 100) u114 114),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2226,Z6108,Z2226,Z2226⟩,⟨Z3545,Z7009,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z716 7),Z4876,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5632 u114 114),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2415,Z6392,Z2415,Z2415⟩,⟨Z3759,Z7309,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4286,(R Z7843 u108 108),(R u65 Z67 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R Z5336 u93 93) u117 117),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1894,(R Z5766 u124 124),Z1894,Z1894⟩,⟨(R u121 Z2952 121),Z6652,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4518,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1184,(R Z5447 u100 100),Z1184,Z1184⟩,⟨(R u120 Z2059 120),Z5962,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3351,Z6858,Z3351,Z3351⟩⟩,⟨⟨Z526,(R Z4795 u117 117),Z526,Z526⟩,⟨Z1391,(R Z5551 u93 93),Z1391,Z1391⟩,⟨Z2248,Z6172,Z2248,Z2248⟩,⟨Z3609,Z7100,Z3609,Z3609⟩⟩,⟨⟨(R u80 (R u78 Z785 78) 80),(R Z5208 u93 93),(R u80 (R u78 Z785 78) 80),(R u80 (R u78 Z785 78) 80)⟩,⟨(R u1 Z1672 1),(R Z5663 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2454,Z6452,Z2454,Z2454⟩,⟨Z3854,(R Z7568 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4342,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1047,Z5375,Z1047,Z1047⟩,⟨(R u54 Z1936 54),(R Z5791 u115 115),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u57 Z3019 57),(R Z6721 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4603 u115 115),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u120 (R u84 Z1226 84) 120),Z5474,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u121 Z2121 121),Z6000,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3388,Z6888,Z3388,Z3388⟩⟩,⟨⟨Z575,(R Z4826 u100 100),Z575,Z575⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z5577 u93 93) u115 115) u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2266,Z6224,Z2266,Z2266⟩,⟨Z3644,Z7145,Z3644,Z3644⟩⟩,⟨⟨(R u1 Z817 1),(R Z5241 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1726,(R (R Z5682 u100 100) u115 115),Z1726,Z1726⟩,⟨(R u57 Z2524 57),Z6506,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3886,(R Z7629 u108 108),Z3886,Z3886⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3939,(R Z7689 u28 28),(R u1 Z5 1)⟩,⟨(R u65 Z840 65),(R Z5251 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1743,(R (R Z5688 u100 100) u115 115),Z1743,Z1743⟩,⟨Z2632,(R Z6520 u108 108),Z2632,Z2632⟩⟩,⟨⟨(R Z189 u100 100),(R Z4356 u117 117),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5382,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1952,(R Z5797 u115 115),Z1952,Z1952⟩,⟨(R u57 Z3030 57),(R Z6738 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4631 u115 115),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),Z5481,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2136,Z6012,Z2136,Z2136⟩,⟨Z3417,Z6893,Z3417,Z3417⟩⟩,⟨⟨(R u80 Z584 80),(R Z4834 u117 117),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R u126 Z1541 126),(R Z5588 u100 100),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2323,Z6252,Z2323,Z2323⟩,⟨Z3653,Z7155,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4196,(R (R Z7744 u28 28) u108 108),(R u65 Z23 65)⟩,⟨(R u84 Z892 84),(R Z5284 u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1790,Z5717,Z1790,Z1790⟩,⟨Z2825,(R Z6568 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z4407 u93 93) u117 117),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R Z1125 u118 118),(R (R Z5404 u114 114) u117 117),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1990 7),(R (R Z5827 u114 114) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3203 126),(R Z6796 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z450,(R (R Z4675 u114 114) u115 115),Z450,Z450⟩,⟨Z1331,(R (R Z5509 u93 93) u100 100),Z1331,Z1331⟩,⟨Z2189,Z6068,Z2189,Z2189⟩,⟨Z3498,Z6964,Z3498,Z3498⟩⟩,⟨⟨(R u80 (R u78 Z681 78) 80),Z4861,(R u80 (R u78 Z681 78) 80),(R u80 (R u78 Z681 78) 80)⟩,⟨Z1578,(R Z5612 u115 115),Z1578,Z1578⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z6362 u28 28),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3715,(R Z7254 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4240 u117 117),Z7798,(R u1 Z39 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5306 u115 115) u127 127),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1836,(R (R Z5743 u115 115) u117 117),Z1836,Z1836⟩,⟨(R u120 Z2924 120),(R Z6616 u108 108),(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4466 u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1161 71),(R Z5431 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2024,(R (R (R Z5856 u114 114) u115 115) u127 127),Z2024,Z2024⟩,⟨Z3321,(R Z6842 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z486,Z4774,Z486,Z486⟩,⟨Z1373,(R Z5532 u93 93),Z1373,Z1373⟩,⟨(R Z2236 u108 108),(R Z6130 u28 28),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3564,(R Z7043 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4889 u114 114) u115 115),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u80 Z1638 80),(R (R Z5641 u114 114) u124 124),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2427,(R Z6412 u28 28),Z2427,Z2427⟩,⟨Z3776,Z7489,Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z88,(R Z4306 u124 124),Z88,Z88⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5351 u127 127),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1919,(R Z5773 u127 127),Z1919,Z1919⟩,⟨(R u121 Z2957 121),Z6672,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4554,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5454,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u120 Z2076 120),Z5976,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3359,(R Z6865 u108 108),Z3359,Z3359⟩⟩,⟨⟨Z541,Z4802,Z541,Z541⟩,⟨Z1423,(R Z5559 u93 93),Z1423,Z1423⟩,⟨Z2253,Z6192,Z2253,Z2253⟩,⟨Z3615,(R Z7114 u108 108),Z3615,Z3615⟩⟩,⟨⟨(R u80 (R u78 Z795 78) 80),(R Z5221 u127 127),(R u80 (R u78 Z795 78) 80),(R u80 (R u78 Z795 78) 80)⟩,⟨(R u65 Z1695 65),(R (R Z5670 u100 100) u124 124),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6472,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3862,(R Z7591 u28 28),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3998,Z7705,(R u1 Z11 1)⟩,⟨(R u65 Z849 65),(R (R Z5256 u100 100) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1761 u100 100) u114 114),(R (R (R Z5694 u100 100) u114 114) u117 117),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R Z2637 u52 52),(R Z6534 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4380 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1079,(R Z5386 u117 117),Z1079,Z1079⟩,⟨Z1961,(R (R Z5803 u114 114) u117 117),Z1961,Z1961⟩,⟨(R u57 Z3034 57),(R Z6744 u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4645 u127 127),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u121 Z1270 121),(R Z5490 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6020,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3425,(R Z6897 u108 108),Z3425,Z3425⟩⟩,⟨⟨Z612,(R Z4840 u100 100),Z612,Z612⟩,⟨(R u126 (R u78 Z1546 78) 126),(R (R Z5592 u100 100) u114 114),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2344,Z6264,Z2344,Z2344⟩,⟨Z3661,(R Z7169 u108 108),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4212,(R Z7751 u28 28),(R u65 Z27 65)⟩,⟨(R Z915 u114 114),(R Z5290 u124 124),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R (R Z1815 u100 100) u115 115),(R Z5726 u114 114),(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨Z2839,Z6584,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4418 u93 93) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1129,(R (R Z5413 u117 117) u124 124),Z1129,Z1129⟩,⟨(R u7 Z1996 7),(R (R Z5834 u117 117) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R Z3210 u118 118) 126),(R Z6808 u28 28),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4689 u114 114) u127 127),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1340,(R (R Z5517 u93 93) u117 117),Z1340,Z1340⟩,⟨Z2198,Z6084,Z2198,Z2198⟩,⟨Z3505,Z6985,Z3505,Z3505⟩⟩,⟨⟨(R u80 (R u78 Z690 78) 80),(R Z4866 u124 124),(R u80 (R u78 Z690 78) 80),(R u80 (R u78 Z690 78) 80)⟩,⟨(R Z1600 u93 93),(R Z5619 u114 114),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2403,Z6374,Z2403,Z2403⟩,⟨Z3732,Z7273,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4254,(R Z7812 u108 108),(R u1 Z43 1)⟩,⟨(R u84 Z1004 84),Z5316,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1871,Z5754,Z1871,Z1871⟩,⟨(R u57 Z2941 57),Z6632,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4482 u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1169 71),(R Z5437 u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2041,(R (R (R Z5864 u115 115) u117 117) u124 124),Z2041,Z2041⟩,⟨Z3325,(R Z6847 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z499,(R Z4782 u124 124),Z499,Z499⟩,⟨Z1378,(R (R Z5538 u93 93) u117 117),Z1378,Z1378⟩,⟨(R Z2240 u108 108),Z6142,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3572,Z7088,Z3572,Z3572⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z4894 u115 115) u117 117),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u80 Z1649 80),(R (R Z5649 u117 117) u127 127),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2440,Z6424,Z2440,Z2440⟩,⟨Z3818,Z7513,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4322 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1027,(R (R Z5357 u100 100) u114 114),Z1027,Z1027⟩,⟨(R Z1923 u117 117),(R (R Z5778 u114 114) u127 127),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2961 121),Z6688,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4582 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1213 84),(R Z5460 u117 117),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u57 Z2089 57),Z5986,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3376,Z6875,Z3376,Z3376⟩⟩,⟨⟨Z546,(R Z4812 u127 127),Z546,Z546⟩,⟨(R u84 Z1431 84),(R (R Z5565 u93 93) u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2257,Z6204,Z2257,Z2257⟩,⟨Z3620,(R Z7129 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u80 (R u78 Z799 78) 80),(R (R Z5229 u93 93) u114 114),(R u80 (R u78 Z799 78) 80),(R u80 (R u78 Z799 78) 80)⟩,⟨(R u65 Z1703 65),(R (R Z5674 u100 100) u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u80 Z2495 80),Z6484,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3868,(R Z7596 u28 28),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4014,(R Z7723 u108 108),(R u1 Z15 1)⟩,⟨(R u65 Z856 65),(R Z5266 u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1765,(R (R (R Z5703 u100 100) u117 117) u124 124),Z1765,Z1765⟩,⟨Z2735,(R Z6544 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4392 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u54 Z1086 54),(R Z5391 u114 114),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R Z1974 u118 118),(R (R Z5810 u115 115) u127 127),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6756,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4652 u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1288,(R (R Z5495 u114 114) u117 117),Z1288,Z1288⟩,⟨(R (R Z2162 u46 46) u58 58),Z6036,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3441,Z6910,Z3441,Z3441⟩⟩,⟨⟨(R Z621 u14 14),(R (R Z4845 u100 100) u117 117),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1557,Z5599,Z1557,Z1557⟩,⟨(R u126 Z2377 126),(R Z6278 u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3670,(R Z7211 u108 108),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4224,(R (R Z7759 u28 28) u108 108),(R u65 Z31 65)⟩,⟨(R Z942 u20 20),(R Z5296 u124 124),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1820,(R Z5732 u114 114),Z1820,Z1820⟩,⟨(R Z2850 u56 56),Z6600,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 Z309 7),Z4430,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1139 7),(R Z5420 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2012 71),(R (R Z5841 u114 114) u124 124),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6822,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z473 78),(R (R Z4706 u115 115) u127 127),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1358,(R (R Z5523 u93 93) u100 100),Z1358,Z1358⟩,⟨Z2212,Z6092,Z2212,Z2212⟩,⟨Z3521,(R Z6996 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u78 Z695 78),(R Z4872 u117 117),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R Z1604 u127 127),(R Z5627 u115 115),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2409,Z6384,Z2409,Z2409⟩,⟨Z3755,(R Z7287 u108 108),Z3755,Z3755⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4272,(R Z7827 u108 108),(R u65 Z64 65)⟩,⟨(R u84 Z1008 84),(R Z5332 u93 93),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1885,(R Z5760 u127 127),Z1885,Z1885⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6640 u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4498 u100 100) u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1175 71),(R Z5444 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2054 u56 56),Z5956,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3337,(R Z6852 u108 108),Z3337,Z3337⟩⟩,⟨⟨Z517,Z4789,Z517,Z517⟩,⟨Z1388,(R (R Z5545 u93 93) u114 114),Z1388,Z1388⟩,⟨Z2245,(R Z6154 u108 108),Z2245,Z2245⟩,⟨Z3591,(R Z7097 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u71 Z748 71),(R Z5202 u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1659,(R (R Z5657 u100 100) u114 114),Z1659,Z1659⟩,⟨(R Z2451 u127 127),(R Z6436 u108 108),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3830,(R Z7557 u108 108),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4332,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1041,Z5363,Z1041,Z1041⟩,⟨Z1928,(R (R Z5785 u117 117) u127 127),Z1928,Z1928⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6700 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4590,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1222,(R Z5469 u117 117),Z1222,Z1222⟩,⟨(R u121 Z2115 121),Z5994,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3384,Z6884,Z3384,Z3384⟩⟩,⟨⟨Z561,(R (R Z4820 u93 93) u114 114),Z561,Z561⟩,⟨(R Z1443 u124 124),(R (R (R Z5573 u93 93) u114 114) u117 117),(R Z1443 u124 124),(R Z1443 u124 124)⟩,⟨Z2261,Z6216,Z2261,Z2261⟩,⟨Z3637,(R (R Z7133 u28 28) u108 108),Z3637,Z3637⟩⟩,⟨⟨(R u80 Z809 80),Z5238,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1714,(R (R Z5679 u100 100) u127 127),Z1714,Z1714⟩,⟨(R u57 Z2509 57),Z6500,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3882,(R Z7614 u108 108),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4042 u124 124),(R Z7736 u28 28),(R u65 Z19 65)⟩,⟨Z882,(R Z5275 u124 124),Z882,Z882⟩,⟨Z1779,(R Z5711 u114 114),Z1779,Z1779⟩,⟨(R u62 (R u54 Z2781 54) 62),(R (R Z6554 u28 28) u108 108),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨Z270,(R (R Z4400 u93 93) u114 114),Z270,Z270⟩,⟨Z1105,(R Z5399 u117 117),Z1105,Z1105⟩,⟨(R u7 Z1981 7),(R Z5818 u115 115),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3198 126),Z6761,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4668 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5502 u115 115) u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2185 u108 108),Z6056,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3447,Z6950,Z3447,Z3447⟩⟩,⟨⟨(R u78 Z632 78),Z4852,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1566,(R Z5604 u117 117),Z1566,Z1566⟩,⟨(R u126 Z2386 126),Z6352,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3694,(R Z7244 u108 108),Z3694,Z3694⟩⟩⟩,⟨⟨⟨Z35,(R Z4232 u114 114),(R Z7772 u108 108),Z35⟩,⟨(R Z969 u115 115),(R (R Z5301 u114 114) u124 124),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1827,(R (R Z5738 u114 114) u115 115),Z1827,Z1827⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6608,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4455 u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1146 7),(R (R Z5426 u93 93) u115 115),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2019 71),(R (R Z5849 u117 117) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3317,(R Z6835 u108 108),Z3317,Z3317⟩⟩,⟨⟨Z481,(R (R Z4718 u117 117) u127 127),Z481,Z481⟩,⟨(R Z1365 u28 28),(R (R (R Z5527 u93 93) u100 100) u115 115),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2228,Z6114,Z2228,Z2228⟩,⟨Z3546,(R Z7018 u108 108),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z719 7),(R Z4882 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5634 u117 117),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2417,Z6400,Z2417,Z2417⟩,⟨Z3760,(R Z7322 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4291 u114 114),(R Z7845 u108 108),(R u65 Z68 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5340 u100 100),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1895,(R Z5767 u127 127),Z1895,Z1895⟩,⟨(R u121 Z2953 121),Z6656,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4529 u114 114),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1196,(R (R Z5448 u100 100) u114 114),Z1196,Z1196⟩,⟨(R u120 Z2064 120),Z5964,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3352,(R Z6859 u108 108),Z3352,Z3352⟩⟩,⟨⟨Z529,(R Z4797 u124 124),Z529,Z529⟩,⟨Z1392,(R (R Z5553 u93 93) u114 114),Z1392,Z1392⟩,⟨Z2249,Z6178,Z2249,Z2249⟩,⟨Z3610,Z7101,Z3610,Z3610⟩⟩,⟨⟨(R u80 (R u78 Z787 78) 80),(R Z5210 u100 100),(R u80 (R u78 Z787 78) 80),(R u80 (R u78 Z787 78) 80)⟩,⟨(R u1 Z1674 1),(R Z5664 u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2459,(R Z6456 u28 28),Z2459,Z2459⟩,⟨Z3858,(R Z7578 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z163,(R Z4348 u114 114),Z163,Z163⟩,⟨Z1049,(R Z5376 u114 114),Z1049,Z1049⟩,⟨Z1937,(R Z5792 u117 117),Z1937,Z1937⟩,⟨(R u57 Z3020 57),Z6724,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4614 u124 124),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R Z5475 u114 114),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u121 Z2123 121),Z6002,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3390,Z6889,Z3390,Z3390⟩⟩,⟨⟨(R u80 Z577 80),Z4828,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R (R Z5580 u93 93) u115 115) u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2295,Z6232,Z2295,Z2295⟩,⟨Z3645,Z7146,Z3645,Z3645⟩⟩,⟨⟨(R u1 Z821 1),(R Z5243 u117 117),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1729,(R (R Z5683 u100 100) u117 117),Z1729,Z1729⟩,⟨(R (R (R Z2556 u114 114) u115 115) u117 117),Z6508,(R (R (R Z2556 u114 114) u115 115) u117 117),(R (R (R Z2556 u114 114) u115 115) u117 117)⟩,⟨Z3895,Z7634,Z3895,Z3895⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3984,(R Z7690 u28 28),(R u1 Z6 1)⟩,⟨(R u65 Z843 65),(R (R Z5252 u100 100) u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1756,(R (R Z5689 u100 100) u117 117),Z1756,Z1756⟩,⟨Z2633,Z6522,Z2633,Z2633⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4362 u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5383,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1954,(R Z5798 u117 117),Z1954,Z1954⟩,⟨(R u57 Z3031 57),Z6740,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4633 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1253 57),(R Z5484 u117 117),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2140,(R Z6014 u108 108),Z2140,Z2140⟩,⟨Z3420,Z6894,Z3420,Z3420⟩⟩,⟨⟨(R u80 Z589 80),(R Z4837 u127 127),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5589 u100 100),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2332,(R Z6254 u28 28),Z2332,Z2332⟩,⟨Z3654,(R Z7159 u108 108),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4197 u93 93),(R Z7747 u28 28),(R u65 Z24 65)⟩,⟨(R u84 Z901 84),(R Z5286 u114 114),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1791,(R Z5719 u114 114),Z1791,Z1791⟩,⟨Z2836,Z6572,Z2836,Z2836⟩⟩,⟨⟨(R u78 Z293 78),(R (R Z4408 u93 93) u117 117),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R Z1126 u118 118),(R (R Z5406 u114 114) u124 124),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1992 7),(R (R Z5828 u115 115) u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3205 126),Z6799,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z454,(R (R Z4686 u114 114) u124 124),Z454,Z454⟩,⟨Z1336,(R Z5512 u93 93),Z1336,Z1336⟩,⟨Z2191,Z6072,Z2191,Z2191⟩,⟨Z3500,Z6973,Z3500,Z3500⟩⟩,⟨⟨(R u80 (R u78 Z682 78) 80),(R Z4862 u114 114),(R u80 (R u78 Z682 78) 80),(R u80 (R u78 Z682 78) 80)⟩,⟨Z1579,(R Z5613 u117 117),Z1579,Z1579⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z6364 u28 28),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3716,Z7258,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4246 u124 124),(R Z7799 u108 108),(R u1 Z40 1)⟩,⟨(R u84 Z1001 84),(R (R Z5308 u117 117) u124 124),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1839 u52 52),(R (R Z5748 u117 117) u124 124),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u120 (R Z2928 u118 118) 120),Z6618,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4470 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1163 71),Z5432,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2030,(R (R (R Z5858 u114 114) u117 117) u124 124),Z2030,Z2030⟩,⟨Z3322,(R Z6843 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z490,Z4776,Z490,Z490⟩,⟨Z1375,(R Z5534 u93 93),Z1375,Z1375⟩,⟨(R Z2237 u108 108),(R Z6132 u28 28),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3566,Z7046,Z3566,Z3566⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z4890 u114 114) u117 117),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u80 Z1640 80),(R (R Z5642 u114 114) u127 127),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2428,Z6416,Z2428,Z2428⟩,⟨Z3784,(R Z7491 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4308 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1017 84),(R Z5353 u100 100),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1920 u117 117),(R (R Z5774 u114 114) u115 115),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2958 121),(R Z6674 u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4562,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1208 u20 20) u56 56),Z5455,(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R Z2078 u100 100),Z5978,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3372,Z6866,Z3372,Z3372⟩⟩,⟨⟨Z543,Z4803,Z543,Z543⟩,⟨(R u84 Z1425 84),(R (R Z5560 u93 93) u114 114),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2254,(R Z6194 u28 28),Z2254,Z2254⟩,⟨Z3616,Z7120,Z3616,Z3616⟩⟩,⟨⟨(R u80 (R u78 Z796 78) 80),(R (R Z5223 u93 93) u100 100),(R u80 (R u78 Z796 78) 80),(R u80 (R u78 Z796 78) 80)⟩,⟨(R u65 Z1698 65),(R (R Z5671 u100 100) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2482,Z6476,Z2482,Z2482⟩,⟨Z3863,(R Z7592 u28 28),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4002 u100 100),(R Z7708 u108 108),(R u1 Z12 1)⟩,⟨(R u65 Z851 65),Z5260,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R (R Z5696 u100 100) u114 114) u124 124),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u54 Z2722 54),(R Z6536 u28 28),(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4384 u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u54 Z1080 54),(R Z5388 u124 124),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1963,(R (R Z5805 u114 114) u124 124),Z1963,Z1963⟩,⟨(R u121 Z3060 121),Z6745,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4646 u127 127),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u121 Z1271 121),(R Z5492 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6028,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3427,Z6898,Z3427,Z3427⟩⟩,⟨⟨Z615,(R Z4842 u100 100),Z615,Z615⟩,⟨Z1553,(R (R Z5594 u100 100) u117 117),Z1553,Z1553⟩,⟨Z2345,Z6268,Z2345,Z2345⟩,⟨Z3663,(R Z7184 u108 108),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4216,(R Z7753 u28 28),(R u65 Z28 65)⟩,⟨Z917,(R Z5291 u127 127),Z917,Z917⟩,⟨(R (R Z1816 u100 100) u115 115),(R Z5728 u117 117),(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨Z2842,(R Z6586 u108 108),Z2842,Z2842⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4420 u93 93) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1132 7),(R (R Z5414 u117 117) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1997 7),(R (R Z5837 u124 124) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3231,Z6811,Z3231,Z3231⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4693 u115 115) u117 117),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1341,(R (R Z5519 u93 93) u124 124),Z1341,Z1341⟩,⟨Z2204,(R Z6086 u108 108),Z2204,Z2204⟩,⟨Z3506,(R Z6992 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u80 (R u78 Z691 78) 80),Z4868,(R u80 (R u78 Z691 78) 80),(R u80 (R u78 Z691 78) 80)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5620 u115 115),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2404,Z6376,Z2404,Z2404⟩,⟨Z3735,(R Z7274 u108 108),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4258 u93 93),(R Z7814 u108 108),(R u1 Z44 1)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5321 u114 114),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1873,(R Z5755 u114 114),Z1873,Z1873⟩,⟨(R u57 Z2945 57),Z6634,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4486 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1171 71),(R Z5439 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2048,(R (R (R Z5868 u115 115) u124 124) u127 127),Z2048,Z2048⟩,⟨Z3326,Z6848,Z3326,Z3326⟩⟩,⟨⟨Z503,(R Z4783 u127 127),Z503,Z503⟩,⟨Z1379,(R (R Z5541 u93 93) u127 127),Z1379,Z1379⟩,⟨Z2241,Z6144,Z2241,Z2241⟩,⟨Z3575,(R Z7091 u108 108),Z3575,Z3575⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4896 u115 115) u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u80 Z1651 80),(R (R Z5652 u124 124) u127 127),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R Z2448 u127 127),Z6428,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3821,(R (R Z7527 u28 28) u108 108),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4324 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1030,(R (R Z5359 u100 100) u117 117),Z1030,Z1030⟩,⟨Z1924,(R (R Z5779 u115 115) u117 117),Z1924,Z1924⟩,⟨(R u121 Z2962 121),(R Z6690 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4584 u124 124),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R Z5463 u127 127),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u57 Z2095 57),Z5988,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3378,(R Z6878 u108 108),Z3378,Z3378⟩⟩,⟨⟨Z548,(R Z4813 u93 93),Z548,Z548⟩,⟨Z1432,(R (R Z5566 u93 93) u114 114),Z1432,Z1432⟩,⟨Z2258,Z6206,Z2258,Z2258⟩,⟨Z3632,(R Z7130 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u80 (R u78 Z800 78) 80),(R (R Z5230 u93 93) u115 115),(R u80 (R u78 Z800 78) 80),(R u80 (R u78 Z800 78) 80)⟩,⟨(R u65 Z1704 65),(R (R Z5675 u100 100) u115 115),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u80 Z2500 80),Z6492,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3875,Z7605,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4020,(R Z7727 u108 108),(R u1 Z16 1)⟩,⟨Z859,Z5270,Z859,Z859⟩,⟨Z1767,(R (R (R Z5704 u100 100) u117 117) u127 127),Z1767,Z1767⟩,⟨Z2738,(R Z6548 u28 28),Z2738,Z2738⟩⟩,⟨⟨Z247,(R Z4394 u93 93),Z247,Z247⟩,⟨Z1088,(R Z5393 u117 117),Z1088,Z1088⟩,⟨(R Z1975 u118 118),(R (R Z5812 u117 117) u124 124),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6757,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4654 u115 115),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1296,(R (R Z5497 u114 114) u124 124),Z1296,Z1296⟩,⟨Z2171,Z6040,Z2171,Z2171⟩,⟨Z3443,(R Z6913 u108 108),Z3443,Z3443⟩⟩,⟨⟨(R Z623 u14 14),(R (R Z4847 u100 100) u124 124),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1560,Z5601,Z1560,Z1560⟩,⟨(R u126 Z2380 126),(R Z6280 u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3689,(R Z7217 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4226,(R (R Z7763 u28 28) u108 108),(R u65 Z32 65)⟩,⟨Z943,(R Z5297 u127 127),Z943,Z943⟩,⟨Z1822,(R Z5734 u117 117),Z1822,Z1822⟩,⟨(R (R (R Z2877 u115 115) u117 117) u127 127),Z6602,(R (R (R Z2877 u115 115) u117 117) u127 127),(R (R (R Z2877 u115 115) u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z311 7),Z4432,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u7 Z1141 7),(R Z5422 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2013 71),(R (R Z5842 u114 114) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z6825 u108 108),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z476,(R (R Z4707 u115 115) u127 127),Z476,Z476⟩,⟨Z1361,(R (R Z5524 u93 93) u100 100),Z1361,Z1361⟩,⟨Z2213,Z6100,Z2213,Z2213⟩,⟨Z3522,(R (R Z6997 u28 28) u108 108),Z3522,Z3522⟩⟩,⟨⟨(R u78 Z703 78),(R Z4874 u124 124),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5628 u117 117),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2412,(R Z6386 u108 108),Z2412,Z2412⟩,⟨Z3756,(R Z7289 u108 108),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4274,(R Z7837 u108 108),(R u65 Z65 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5334 u93 93) u114 114),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1888,Z5761,Z1888,Z1888⟩,⟨(R u121 Z2949 121),Z6642,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4506 u100 100) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1177,(R Z5445 u100 100),Z1177,Z1177⟩,⟨(R Z2055 u56 56),Z5958,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3339,Z6853,Z3339,Z3339⟩⟩,⟨⟨Z518,Z4792,Z518,Z518⟩,⟨Z1389,(R (R Z5547 u93 93) u117 117),Z1389,Z1389⟩,⟨Z2246,Z6160,Z2246,Z2246⟩,⟨Z3593,Z7098,Z3593,Z3593⟩⟩,⟨⟨(R u71 Z749 71),(R Z5204 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1663 1),(R (R Z5659 u100 100) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2452 u127 127),Z6440,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3833,(R Z7561 u108 108),Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z141,Z4334,Z141,Z141⟩,⟨Z1044,(R Z5367 u114 114),Z1044,Z1044⟩,⟨Z1931,(R (R Z5788 u124 124) u127 127),Z1931,Z1931⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6708,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4594,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u120 Z1223 120),(R Z5471 u124 124),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u121 Z2117 121),Z5996,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3385,Z6885,Z3385,Z3385⟩⟩,⟨⟨(R u80 Z573 80),(R (R Z4822 u93 93) u117 117),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1458,(R (R (R Z5575 u93 93) u114 114) u124 124),Z1458,Z1458⟩,⟨Z2262,(R Z6218 u108 108),Z2262,Z2262⟩,⟨Z3641,(R Z7136 u28 28),Z3641,Z3641⟩⟩,⟨⟨Z811,Z5239,Z811,Z811⟩,⟨Z1723,(R Z5680 u100 100),Z1723,Z1723⟩,⟨(R u57 Z2512 57),Z6502,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3883,(R Z7623 u108 108),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4044 u124 124),(R (R Z7737 u28 28) u108 108),(R u65 Z20 65)⟩,⟨(R Z885 u20 20),(R Z5279 u114 114),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1787,(R Z5713 u117 117),Z1787,Z1787⟩,⟨(R u62 (R u54 Z2789 54) 62),(R (R Z6556 u28 28) u108 108),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R Z271 u14 14),(R (R Z4402 u93 93) u115 115),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1108,(R Z5401 u124 124),Z1108,Z1108⟩,⟨(R u7 Z1984 7),(R Z5821 u124 124),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3199 126),(R Z6769 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z436,(R Z4670 u127 127),Z436,Z436⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5504 u117 117) u124 124),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2186 u108 108),Z6060,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3449,Z6952,Z3449,Z3449⟩⟩,⟨⟨(R Z651 u93 93),(R Z4853 u114 114),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1569,(R Z5607 u127 127),Z1569,Z1569⟩,⟨(R u126 Z2388 126),Z6356,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3696,(R Z7248 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4236 u115 115),Z7777,(R u1 Z36 1)⟩,⟨(R u84 Z997 84),(R (R Z5302 u114 114) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1829,(R (R Z5739 u114 114) u117 117),Z1829,Z1829⟩,⟨(R u120 Z2914 120),Z6610,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4456 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1148 7),(R (R Z5427 u93 93) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2021 71),(R (R Z5852 u124 124) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3318,(R Z6839 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z482,(R (R Z4720 u117 117) u127 127),Z482,Z482⟩,⟨Z1369,(R (R (R Z5528 u93 93) u100 100) u117 117),Z1369,Z1369⟩,⟨Z2232,Z6120,Z2232,Z2232⟩,⟨Z3547,(R Z7031 u108 108),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z720 7),(R Z4883 u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5636 u124 124),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2423,Z6404,Z2423,Z2423⟩,⟨Z3762,(R (R Z7358 u28 28) u108 108),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4294 u115 115),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1013 84),(R Z5346 u114 114),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1897,(R Z5768 u114 114),Z1897,Z1897⟩,⟨(R u121 Z2954 121),(R Z6658 u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z334,(R Z4532 u114 114),Z334,Z334⟩,⟨(R Z1203 u20 20),(R (R Z5450 u100 100) u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u120 Z2070 120),Z5966,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z3353,Z6860,Z3353,Z3353⟩⟩,⟨⟨Z535,(R Z4798 u127 127),Z535,Z535⟩,⟨Z1393,(R (R Z5554 u93 93) u115 115),Z1393,Z1393⟩,⟨Z2250,Z6180,Z2250,Z2250⟩,⟨Z3611,Z7106,Z3611,Z3611⟩⟩,⟨⟨(R u80 (R u78 Z788 78) 80),Z5214,(R u80 (R u78 Z788 78) 80),(R u80 (R u78 Z788 78) 80)⟩,⟨(R u65 Z1689 65),(R Z5665 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6460,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3859,(R Z7588 u28 28),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4350 u115 115),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1070 u93 93),(R Z5378 u117 117),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u54 Z1940 54),(R Z5794 u124 124),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u57 Z3021 57),(R Z6727 u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4618 u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1239 57),(R Z5477 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2125 121),Z6004,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3412,Z6890,Z3412,Z3412⟩⟩,⟨⟨(R u80 Z578 80),Z4831,(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R (R Z5582 u93 93) u117 117) u124 124),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2308,Z6240,Z2308,Z2308⟩,⟨Z3647,Z7151,Z3647,Z3647⟩⟩,⟨⟨(R u1 Z823 1),(R Z5248 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1734,(R (R Z5685 u100 100) u124 124),Z1734,Z1734⟩,⟨(R u54 Z2579 54),Z6512,(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3915,(R Z7643 u28 28),Z3915,Z3915⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3990,(R Z7692 u28 28),(R u1 Z7 1)⟩,⟨(R u65 Z845 65),(R (R Z5253 u100 100) u115 115),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1759 u100 100) u114 114),(R (R Z5691 u100 100) u124 124),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R Z2634 u52 52),Z6524,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4364 u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1076,(R Z5384 u114 114),Z1076,Z1076⟩,⟨Z1955,(R Z5800 u124 124),Z1955,Z1955⟩,⟨(R u57 Z3032 57),Z6741,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4636 u117 117),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u57 Z1254 57),(R Z5487 u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2145,(R Z6016 u108 108),Z2145,Z2145⟩,⟨Z3422,Z6895,Z3422,Z3422⟩⟩,⟨⟨(R Z596 u108 108),(R Z4838 u100 100),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u126 Z1544 126),(R Z5590 u100 100),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2336,(R Z6256 u28 28),Z2336,Z2336⟩,⟨Z3656,(R Z7163 u108 108),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4200 u93 93),(R Z7749 u28 28),(R u65 Z25 65)⟩,⟨(R u84 Z902 84),(R Z5287 u115 115),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1813 u100 100),(R Z5720 u115 115),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2837,Z6576,Z2837,Z2837⟩⟩,⟨⟨Z296,(R (R Z4414 u93 93) u124 124),Z296,Z296⟩,⟨(R Z1127 u118 118),(R (R Z5407 u114 114) u127 127),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1993 7),(R (R Z5831 u115 115) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3206 126),Z6801,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z456,(R (R Z4687 u114 114) u124 124),Z456,Z456⟩,⟨Z1337,(R Z5513 u93 93),Z1337,Z1337⟩,⟨Z2194,Z6076,Z2194,Z2194⟩,⟨Z3501,(R Z6982 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u78 Z683 78),(R Z4863 u115 115),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1584,(R Z5615 u124 124),Z1584,Z1584⟩,⟨Z2401,Z6368,Z2401,Z2401⟩,⟨Z3722,Z7265,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4248 u124 124),Z7800,(R u1 Z41 1)⟩,⟨(R u84 Z1002 84),(R (R Z5309 u117 117) u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1842 u52 52),(R (R Z5749 u117 117) u127 127),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u57 Z2939 57),Z6620,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4474 u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1165 71),Z5434,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2031,(R (R (R Z5859 u114 114) u117 117) u127 127),Z2031,Z2031⟩,⟨Z3323,(R (R Z6844 u28 28) u108 108),Z3323,Z3323⟩⟩,⟨⟨Z493,(R Z4778 u114 114),Z493,Z493⟩,⟨Z1376,(R (R Z5536 u93 93) u114 114),Z1376,Z1376⟩,⟨(R Z2238 u108 108),Z6136,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3569,(R Z7049 u108 108),Z3569,Z3569⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z4892 u114 114) u124 124),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u80 Z1642 80),(R (R Z5643 u115 115) u117 117),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2432,Z6420,Z2432,Z2432⟩,⟨Z3786,Z7494,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4310 u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1023,(R Z5354 u100 100),Z1023,Z1023⟩,⟨(R Z1921 u117 117),(R (R Z5775 u114 114) u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2959 121),(R Z6676 u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4568 u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1210,Z5456,Z1210,Z1210⟩,⟨Z2083,Z5980,Z2083,Z2083⟩,⟨Z3373,(R Z6870 u108 108),Z3373,Z3373⟩⟩,⟨⟨Z544,(R Z4807 u114 114),Z544,Z544⟩,⟨Z1426,(R (R Z5561 u93 93) u115 115),Z1426,Z1426⟩,⟨Z2255,(R Z6196 u28 28),Z2255,Z2255⟩,⟨Z3618,Z7121,Z3618,Z3618⟩⟩,⟨⟨(R u80 (R u78 Z797 78) 80),(R Z5224 u93 93),(R u80 (R u78 Z797 78) 80),(R u80 (R u78 Z797 78) 80)⟩,⟨(R u65 Z1700 65),(R Z5672 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u80 Z2489 80),(R Z6478 u108 108),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3864,(R (R Z7593 u28 28) u108 108),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4004 u100 100),Z7713,(R u1 Z13 1)⟩,⟨(R u65 Z853 65),(R Z5262 u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1763 u114 114),(R (R (R Z5697 u100 100) u114 114) u127 127),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u54 Z2723 54),(R Z6538 u28 28),(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4386 u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1082,(R Z5389 u127 127),Z1082,Z1082⟩,⟨(R Z1971 u118 118),(R (R Z5806 u114 114) u127 127),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6747,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4648 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1276 121),(R Z5493 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2160 u58 58),Z6030,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3428,Z6900,Z3428,Z3428⟩⟩,⟨⟨Z618,(R (R Z4843 u100 100) u114 114),Z618,Z618⟩,⟨Z1554,(R (R Z5596 u100 100) u124 124),Z1554,Z1554⟩,⟨Z2346,Z6272,Z2346,Z2346⟩,⟨Z3665,Z7203,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4218,(R Z7754 u28 28),(R u65 Z29 65)⟩,⟨(R Z938 u20 20),(R Z5292 u114 114),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1817 u115 115),(R Z5730 u124 124),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R Z2848 u56 56),(R Z6588 u108 108),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4422 u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1135 7),(R Z5418 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2007 71),(R (R Z5838 u114 114) u115 115),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6814 u108 108),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z470,(R (R Z4695 u115 115) u117 117),Z470,Z470⟩,⟨Z1352,(R (R Z5520 u93 93) u127 127),Z1352,Z1352⟩,⟨Z2207,(R Z6088 u108 108),Z2207,Z2207⟩,⟨Z3517,(R Z6993 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u80 (R u78 Z692 78) 80),Z4869,(R u80 (R u78 Z692 78) 80),(R u80 (R u78 Z692 78) 80)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5621 u117 117),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2405,Z6380,Z2405,Z2405⟩,⟨Z3752,(R Z7279 u108 108),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4260 u93 93),(R Z7823 u108 108),(R u65 Z62 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5323 u117 117),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1876,(R Z5757 u117 117),Z1876,Z1876⟩,⟨(R u57 Z2946 57),Z6636,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4490 u100 100) u114 114),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1172 71),(R Z5441 u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2052,(R (R (R Z5871 u117 117) u124 124) u127 127),Z2052,Z2052⟩,⟨Z3328,Z6849,Z3328,Z3328⟩⟩,⟨⟨Z514,(R Z4787 u100 100),Z514,Z514⟩,⟨Z1384,(R Z5543 u93 93),Z1384,Z1384⟩,⟨Z2243,Z6148,Z2243,Z2243⟩,⟨Z3579,Z7095,Z3579,Z3579⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4899 u117 117) u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u80 Z1652 80),(R Z5653 u100 100),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2449,Z6432,Z2449,Z2449⟩,⟨Z3823,Z7547,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4328,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1032,(R (R Z5361 u100 100) u124 124),Z1032,Z1032⟩,⟨Z1925,(R (R Z5781 u115 115) u124 124),Z1925,Z1925⟩,⟨(R u121 Z2963 121),(R Z6692 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4585 u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1219 84),Z5466,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u57 Z2097 57),(R Z5990 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3380,(R Z6880 u108 108),Z3380,Z3380⟩⟩,⟨⟨Z550,(R (R Z4814 u93 93) u100 100),Z550,Z550⟩,⟨(R u84 Z1434 84),(R (R Z5568 u93 93) u117 117),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2259,Z6208,Z2259,Z2259⟩,⟨Z3633,(R Z7131 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u80 Z803 80),(R (R Z5231 u93 93) u117 117),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1706,(R (R Z5676 u100 100) u117 117),Z1706,Z1706⟩,⟨(R Z2501 u108 108),(R Z6494 u28 28),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3880,(R Z7608 u108 108),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4022,(R Z7734 u28 28),(R u1 Z17 1)⟩,⟨Z864,(R Z5271 u114 114),Z864,Z864⟩,⟨Z1768,(R (R (R Z5707 u100 100) u124 124) u127 127),Z1768,Z1768⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z6550 u28 28),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4396 u93 93),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u54 Z1089 54),(R Z5396 u127 127),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R Z1976 u118 118),(R (R Z5816 u124 124) u127 127),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6759,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4658 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5498 u114 114) u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2180,Z6048,Z2180,Z2180⟩,⟨Z3445,Z6918,Z3445,Z3445⟩⟩,⟨⟨Z625,(R (R Z4848 u100 100) u127 127),Z625,Z625⟩,⟨Z1562,(R Z5602 u114 114),Z1562,Z1562⟩,⟨(R u126 Z2382 126),Z6284,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3690,(R Z7223 u108 108),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4228,(R (R Z7765 u28 28) u108 108),(R u65 Z33 65)⟩,⟨(R u84 Z945 84),(R (R Z5298 u114 114) u115 115),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1823,(R Z5736 u124 124),Z1823,Z1823⟩,⟨(R u120 (R u116 Z2909 116) 120),Z6604,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨(R u7 Z314 7),Z4434,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1143 7),(R Z5423 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2016 71),(R (R Z5846 u115 115) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z6829 u28 28),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4715 u117 117) u124 124),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1363 u28 28),(R (R Z5525 u93 93) u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2214,Z6104,Z2214,Z2214⟩,⟨Z3524,Z7002,Z3524,Z3524⟩⟩,⟨⟨Z705,(R Z4875 u127 127),Z705,Z705⟩,⟨Z1606,(R Z5631 u127 127),Z1606,Z1606⟩,⟨Z2413,Z6390,Z2413,Z2413⟩,⟨Z3757,Z7308,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4278,(R Z7839 u108 108),(R u65 Z66 65)⟩,⟨(R u84 Z1010 84),(R (R Z5335 u93 93) u115 115),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1893,(R Z5764 u117 117),Z1893,Z1893⟩,⟨(R u121 Z2950 121),Z6644,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4510 u100 100) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1182,(R Z5446 u100 100),Z1182,Z1182⟩,⟨Z2058,Z5960,Z2058,Z2058⟩,⟨Z3341,Z6856,Z3341,Z3341⟩⟩,⟨⟨Z519,(R Z4793 u114 114),Z519,Z519⟩,⟨Z1390,(R (R Z5549 u93 93) u124 124),Z1390,Z1390⟩,⟨Z2247,Z6168,Z2247,Z2247⟩,⟨Z3608,Z7099,Z3608,Z3608⟩⟩,⟨⟨(R u71 Z751 71),(R Z5207 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1666 1),(R (R Z5661 u100 100) u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2453 u127 127),Z6448,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3835,Z7567,Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z156,Z4340,Z156,Z156⟩,⟨Z1046,(R Z5369 u117 117),Z1046,Z1046⟩,⟨(R u54 Z1934 54),(R Z5790 u114 114),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z3018,Z6713,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z367 71),(R Z4602 u115 115),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u120 Z1224 120),Z5473,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 Z2119 121),Z5998,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3386,Z6887,Z3386,Z3386⟩⟩,⟨⟨Z574,(R (R Z4825 u93 93) u127 127),Z574,Z574⟩,⟨Z1461,(R (R (R Z5576 u93 93) u114 114) u127 127),Z1461,Z1461⟩,⟨Z2264,(R Z6220 u108 108),Z2264,Z2264⟩,⟨Z3642,Z7138,Z3642,Z3642⟩⟩,⟨⟨(R u1 Z814 1),Z5240,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1724,(R (R Z5681 u100 100) u114 114),Z1724,Z1724⟩,⟨(R u57 Z2518 57),Z6504,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3885,(R Z7627 u108 108),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4046 u127 127),(R Z7742 u28 28),(R u65 Z21 65)⟩,⟨(R Z887 u20 20),(R Z5280 u115 115),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1788,(R Z5715 u124 124),Z1788,Z1788⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z6560 u28 28),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R Z272 u14 14),(R (R Z4405 u93 93) u117 117),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1114,(R Z5402 u127 127),Z1114,Z1114⟩,⟨(R u7 Z1986 7),(R (R Z5824 u114 114) u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3200 126),Z6772,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z440,(R Z4672 u127 127),Z440,Z440⟩,⟨Z1317,(R (R Z5505 u117 117) u127 127),Z1317,Z1317⟩,⟨Z2187,(R Z6062 u28 28),Z2187,Z2187⟩,⟨Z3491,Z6959,Z3491,Z3491⟩⟩,⟨⟨(R u80 (R u78 Z679 78) 80),(R Z4857 u124 124),(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,⟨Z1574,Z5610,Z1574,Z1574⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6358,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3708,(R Z7250 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4238 u117 117),(R Z7778 u108 108),(R u1 Z37 1)⟩,⟨(R u84 Z998 84),(R (R Z5303 u115 115) u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1831,(R (R Z5741 u114 114) u124 124),Z1831,Z1831⟩,⟨(R u120 (R u116 Z2921 116) 120),Z6612,(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4462 u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1149 7),(R (R Z5429 u93 93) u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2022 71),(R (R (R Z5853 u114 114) u115 115) u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3319,(R Z6840 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u78 Z484 78),(R (R Z4730 u124 124) u127 127),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1370,(R (R (R Z5530 u93 93) u100 100) u124 124),Z1370,Z1370⟩,⟨Z2233,Z6124,Z2233,Z2233⟩,⟨Z3550,Z7037,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z722 7),(R Z4887 u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u80 Z1635 80),(R (R Z5638 u114 114) u115 115),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2425,Z6408,Z2425,Z2425⟩,⟨Z3763,Z7370,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4298 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5347 u115 115),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1899,(R Z5769 u115 115),Z1899,Z1899⟩,⟨(R u121 Z2955 121),(R Z6660 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4546 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1204 u20 20) u56 56),(R (R Z5452 u100 100) u124 124),(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨Z2071,Z5968,Z2071,Z2071⟩,⟨Z3355,Z6863,Z3355,Z3355⟩⟩,⟨⟨Z538,(R Z4799 u93 93),Z538,Z538⟩,⟨Z1421,(R (R Z5555 u93 93) u117 117),Z1421,Z1421⟩,⟨Z2251,Z6184,Z2251,Z2251⟩,⟨Z3613,(R Z7108 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u80 Z791 80),(R Z5216 u114 114),(R u80 Z791 80),(R u80 Z791 80)⟩,⟨(R u65 Z1692 65),(R (R Z5666 u100 100) u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6464,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3860,(R Z7589 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4354 u117 117),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1072 u117 117),(R Z5380 u124 124),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u54 Z1943 54),(R Z5795 u127 127),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u57 Z3022 57),Z6731,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z387,Z4624,Z387,Z387⟩,⟨(R u57 Z1242 57),(R Z5479 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2126 121),Z6008,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3413,(R Z6891 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z580,(R Z4832 u114 114),Z580,Z580⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R Z5583 u93 93) u117 117) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2310,Z6244,Z2310,Z2310⟩,⟨Z3649,Z7153,Z3649,Z3649⟩⟩,⟨⟨(R u1 Z825 1),(R Z5249 u100 100),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1736,(R (R Z5686 u100 100) u127 127),Z1736,Z1736⟩,⟨(R (R Z2584 u52 52) u58 58),Z6516,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨(R Z3919 u93 93),(R Z7644 u28 28),(R Z3919 u93 93),(R Z3919 u93 93)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41066 ok41066)
