import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s25032 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10201169944) (lf 57349) (lf 57349)) (node (lf 8486322024707295297670) (lf 123151745384506) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6376005711) (lf 7010483406417541988374) (lf 6376005711) (lf 6376005711)) (lf 3260685)) (node (node (lf 1187975) (lf 7896071240443822080028) (lf 1187975) (lf 1187975)) (node (lf 12819226791) (lf 8855446071655795523656) (lf 12819226791) (lf 12819226791)) (node (lf 66526963769369) (lf 8191210140623480274976) (lf 66526963769369) (lf 66526963769369)) (lf 3547567)) (node (node (lf 6715326495144419672198) (lf 109962706092076) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076626847213796245654) (lf 1035953265735155812) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 108203214782563847118798886) (lf 936849889374634032) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 1008889888475185176)) (node (node (lf 35736342700049) (lf 125356405981236) (lf 35736342700049) (lf 35736342700049)) (node (lf 9445602264933327044768) (lf 7305703361494888349704) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 9445818464107209818288) (lf 1035953267681312868))) (node (node (node (lf 1335443) (lf 8855464059666025971736) (lf 1335443) (lf 1335443)) (node (lf 101166882259080) (lf 126450951569466) (lf 101166882259080) (lf 101166882259080)) (node (lf 16040714439) (lf 7305703369191469744150) (lf 16040714439) (lf 16040714439)) (lf 3490073)) (node (node (lf 2214731789) (lf 1035913683047907356) (lf 2214731789) (lf 2214731789)) (node (lf 16174686381) (lf 1080981565829988428) (lf 16174686381) (lf 16174686381)) (node (lf 1576312652513787934) (lf 7010555471708161441828) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3359063)) (node (node (lf 88520954929289) (lf 9150620983040286703660) (lf 88520954929289) (lf 88520954929289)) (node (lf 16711622809) (lf 5903588682303826657288) (lf 16711622809) (lf 16711622809)) (node (lf 57731273498697) (lf 1071961177267748926) (lf 57731273498697) (lf 57731273498697)) (lf 1080949681536499740)) (node (node (lf 123708011454621) (lf 900819986133090358) (lf 123708011454621) (lf 123708011454621)) (node (lf 47834058006599) (lf 891787499989942280) (lf 47834058006599) (lf 47834058006599)) (lf 7986798679) (lf 8412417942723020161048))) (node (node (node (lf 1122313) (lf 8486276978811053899804) (lf 1122313) (lf 1122313)) (node (lf 97318390292645) (lf 8855401031261475225664) (lf 97318390292645) (lf 97318390292645)) (node (lf 132506252353681) (lf 8781541974282720559126) (lf 132506252353681) (lf 132506252353681)) (lf 3227943)) (node (node (lf 11879587985) (lf 8486529180390187106332) (lf 11879587985) (lf 11879587985)) (node (lf 819754100241744018) (lf 136347495776332) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 123710025113761) (lf 855785095410728998) (lf 123710025113761) (lf 123710025113761)) (lf 3309929)) (node (node (lf 10805813403) (lf 1026919677798334516) (lf 10805813403) (lf 10805813403)) (node (lf 35738356211743) (lf 675614716802023432) (lf 35738356211743) (lf 35738356211743)) (node (lf 131957302001836) (lf 130854232637544) (lf 131957302001836) (lf 131957302001836)) (lf 963870384875814966)) (node (node (lf 12013838499) (lf 12214435894) (lf 12013838499) (lf 12013838499)) (node (lf 8486466154191170060422) (lf 7010501415318493364236) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 17181909238) (lf 9150395792063801491480))) (node (node (node (lf 1400971) (lf 8412535038512355262492) (lf 1400971) (lf 1400971)) (node (lf 1433647) (lf 136352327729216) (lf 1433647) (lf 1433647)) (node (lf 135804653068487) (lf 828753601639006240) (lf 135804653068487) (lf 135804653068487)) (lf 3473717)) (node (node (lf 12147990681) (lf 8855247897879028072492) (lf 12147990681) (lf 12147990681)) (node (lf 11437512784544503578662) (lf 14362165334) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1035953273856082082) (lf 999890383050309670) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3424633)) (node (node (lf 6375596055) (lf 963869282075770932) (lf 6375596055) (lf 6375596055)) (node (lf 106115691421881) (lf 6272631650169745866760) (lf 106115691421881) (lf 106115691421881)) (node (lf 62129856913457) (lf 999907975236354118) (lf 62129856913457) (lf 62129856913457)) (lf 1080973870792310856)) (node (node (lf 125905692565667) (lf 1035927976967716918) (lf 125905692565667) (lf 125905692565667)) (node (lf 14027399367) (lf 855785093665898508) (lf 14027399367) (lf 14027399367)) (lf 3187075) (lf 900803493458673688)))) (node (node (node (node (lf 548869) (lf 963853890255241240) (lf 548869) (lf 548869)) (node (lf 12416589991) (lf 131948912148538) (lf 12416589991) (lf 12416589991)) (node (lf 7449731147) (lf 720658410730946582) (lf 7449731147) (lf 7449731147)) (lf 3211535)) (node (node (lf 1302667) (lf 864776897476165660) (lf 1302667) (lf 1302667)) (node (lf 35737416605713) (lf 8855464086054305038408) (lf 35737416605713) (lf 35737416605713)) (node (lf 12691900403601495359512) (lf 909815091565248544) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3260743)) (node (node (lf 7896026205551422750854) (lf 1116987273641558060) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12416639157) (lf 1080989262411546724) (lf 12416639157) (lf 12416639157)) (node (lf 127008828350631) (lf 1071957878195994672) (lf 127008828350631) (lf 127008828350631)) (lf 1035911486239457304)) (node (node (lf 87046201075363972919820304) (lf 12080463924) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1630403) (lf 891813890416492552) (lf 1630403) (lf 1630403)) (lf 974899) (lf 1080990363466727526))) (node (node (node (lf 872488965) (lf 8855473066865280729112) (lf 872488965) (lf 872488965)) (node (lf 90068884478223274941366282) (lf 1117024657037197370) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 53331750395977) (lf 936849887629803542) (lf 53331750395977) (lf 53331750395977)) (lf 3293467)) (node (node (lf 3288473609) (lf 10469605404) (lf 3288473609) (lf 3288473609)) (node (lf 16174686353) (lf 123152416637004) (lf 16174686353) (lf 16174686353)) (node (lf 15101321375) (lf 855785095276511268) (lf 15101321375) (lf 15101321375)) (lf 3342681)) (node (node (lf 828750302635278472) (lf 131952938975276) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1414164371814629402) (lf 7305541231908302716936) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 66528037642341) (lf 108864000032838) (lf 66528037642341) (lf 66528037642341)) (lf 1116987274648551468)) (node (node (lf 123708011454609) (lf 8486403093894271664182) (lf 123708011454609) (lf 123708011454609)) (node (lf 98531217821735768226848774) (lf 936823496263729160) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 16712130775) (lf 9150287705672744402968))) (node (node (node (lf 9740205143287027277830) (lf 7379508363183486566428) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 130303739125925) (lf 8855446067257749012544) (lf 130303739125925) (lf 130303739125925)) (node (lf 1080987069898670224) (lf 82470352125974) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3162411)) (node (node (lf 1204243) (lf 125354795368476) (lf 1204243) (lf 1204243)) (node (lf 169328347856932) (lf 16643981388) (lf 169328347856932) (lf 169328347856932)) (node (lf 140752589668512) (lf 101166210547750) (lf 140752589668512) (lf 140752589668512)) (lf 3441003)) (node (node (lf 10805813389) (lf 864790089602433076) (lf 10805813389) (lf 10805813389)) (node (lf 106115691372703) (lf 7305604282303086018568) (lf 106115691372703) (lf 106115691372703)) (node (lf 61030076833871) (lf 8781541996272953114686) (lf 61030076833871) (lf 61030076833871)) (lf 1105978)) (node (node (lf 15235080355) (lf 8855401025763917086774) (lf 15235080355) (lf 15235080355)) (node (lf 48933703852103) (lf 828753600296828940) (lf 48933703852103) (lf 48933703852103)) (lf 17181909176) (lf 819738702179123224))) (node (node (node (lf 80999653353768227677749252) (lf 100066027552796) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449485359) (lf 1035937872303718472) (lf 7449485359) (lf 7449485359)) (node (lf 122060220711062) (lf 828759099197227040) (lf 122060220711062) (lf 122060220711062)) (lf 3522871)) (node (node (lf 98966516727954) (lf 8486322023603420708908) (lf 98966516727954) (lf 98966516727954)) (node (lf 101717107957911) (lf 8486529217773582450784) (lf 101717107957911) (lf 101717107957911)) (node (lf 195719848542244) (lf 828759099868315690) (lf 195719848542244) (lf 195719848542244)) (lf 3539321)) (node (node (lf 12819112095) (lf 1080962874132234292) (lf 12819112095) (lf 12819112095)) (node (lf 141300197744817) (lf 6494001586253917896712) (lf 141300197744817) (lf 141300197744817)) (node (lf 1657386792662138928) (lf 8781650087062056714310) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 13422911560)) (node (node (lf 125906229502117) (lf 9150666024534118629430) (lf 125906229502117) (lf 125906229502117)) (node (lf 114362699792520) (lf 1071957875780075532) (lf 114362699792520) (lf 114362699792520)) (lf 3514795) (lf 8486403077401597247512)))) (node (node (node (node (lf 548883) (lf 8412724187497681911832) (lf 548883) (lf 548883)) (node (lf 11879620745) (lf 14362001466) (lf 11879620745) (lf 11879620745)) (node (lf 14027448523) (lf 738672808166719510) (lf 14027448523) (lf 14027448523)) (lf 3326223)) (node (node (lf 1433735) (lf 900805692481929244) (lf 1433735) (lf 1433735)) (node (lf 11216124835161333678096) (lf 9150620998433449492552) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1818778) (lf 1071944679627096096) (lf 1818778) (lf 1818778)) (lf 3424585)) (node (node (lf 48929945346057) (lf 9150593961442522431532) (lf 48929945346057) (lf 48929945346057)) (node (lf 136902151184567) (lf 136354743648356) (lf 136902151184567) (lf 136902151184567)) (node (lf 135805189808295) (lf 936845485422542896) (lf 135805189808295) (lf 135805189808295)) (lf 10201653272)) (node (node (lf 123705863954589) (lf 100060658876470) (lf 123705863954589) (lf 123705863954589)) (node (lf 15235342531) (lf 101164197412872) (lf 15235342531) (lf 15235342531)) (lf 2023651) (lf 1117024658043895920))) (node (node (node (lf 73735) (lf 9150666008041444212760) (lf 73735) (lf 73735)) (node (lf 95669055742090) (lf 8412616123096857378880) (lf 95669055742090) (lf 95669055742090)) (node (lf 101553310987325458780586000) (lf 1071957876451164182) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3244321)) (node (node (lf 5436219409) (lf 9150548916650155622428) (lf 5436219409) (lf 5436219409)) (node (lf 3691421747) (lf 1035953265466703948) (lf 3691421747) (lf 3691421747)) (node (lf 14967038111) (lf 855774095059959844) (lf 14967038111) (lf 14967038111)) (lf 3277151)) (node (node (lf 10671595675) (lf 8412535051706494795828) (lf 10671595675) (lf 10671595675)) (node (lf 12953559197) (lf 6051207670890045292552) (lf 12953559197) (lf 12953559197)) (node (lf 13282196226605860044872) (lf 999913478834339920) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 963869285364187188)) (node (node (lf 8265006124671624773776) (lf 109963377180726) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 118211393167559) (lf 999873891047030792) (lf 118211393167559) (lf 118211393167559)) (lf 16577650871) (lf 7895981166252251250712))) (node (node (node (lf 13490135177) (lf 8486313007608072929308) (lf 13490135177) (lf 13490135177)) (node (lf 103915460010125) (lf 1026926275271098432) (lf 103915460010125) (lf 103915460010125)) (node (lf 48934106587207) (lf 828753601236353050) (lf 48934106587207) (lf 48934106587207)) (lf 3211569)) (node (node (lf 1466515) (lf 1080949679992946716) (lf 1466515) (lf 1466515)) (node (lf 103916265447589) (lf 123159664394326) (lf 103916265447589) (lf 103916265447589)) (node (lf 7181475939) (lf 7305766428382346068006) (lf 7181475939) (lf 7181475939)) (lf 3441009)) (node (node (lf 2214846491) (lf 105565196386356) (lf 2214846491) (lf 2214846491)) (node (lf 105565935485086) (lf 6125039683181291503624) (lf 105565935485086) (lf 105565935485086)) (node (lf 132507192058031) (lf 104460584681534) (lf 132507192058031) (lf 132507192058031)) (lf 1008911876090232839)) (node (node (lf 1351717) (lf 8855446061760190873654) (lf 1351717) (lf 1351717)) (node (lf 48933166964745) (lf 765688908372852748) (lf 48933166964745) (lf 48933166964745)) (lf 17181802684) (lf 1080947480969297944))) (node (node (node (lf 774704907479523466) (lf 1008892084880883740) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 7449468967) (lf 13422395464) (lf 7449468967) (lf 7449468967)) (node (lf 53332287348809) (lf 891813892027105312) (lf 53332287348809) (lf 53332287348809)) (lf 3473723)) (node (node (lf 84023517438318590189256710) (lf 1080958476085575724) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101717107859607) (lf 1035951066711900256) (lf 101717107859607) (lf 101717107859607)) (node (lf 15906676901) (lf 855785095679164458) (lf 15906676901) (lf 15906676901)) (lf 3383707)) (node (node (lf 14966579355) (lf 8855401024664405458996) (lf 14966579355) (lf 14966579355)) (node (lf 106115288670369) (lf 747672311913824264) (lf 106115288670369) (lf 106115288670369)) (node (lf 141303419363537) (lf 1071971067906162768) (lf 141303419363537) (lf 141303419363537)) (lf 1008923973335646294)) (node (node (lf 10847144907794593103878) (lf 105558217064506) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 113263322349706) (lf 76972793987084) (lf 113263322349706) (lf 113263322349706)) (lf 3211529) (lf 109961363914776)))) (node (node (node (node (lf 1597575) (lf 9150593950447406153752) (lf 1597575) (lf 1597575)) (node (lf 101166882275492) (lf 1035953265466703930) (lf 101166882275492) (lf 101166882275492)) (node (lf 13893198023) (lf 8191102048734865047574) (lf 13893198023) (lf 13893198023)) (lf 3277079)) (node (node (lf 1695919) (lf 900805694495195164) (lf 1695919) (lf 1695919)) (node (lf 16174686383) (lf 131954818023496) (lf 16174686383) (lf 16174686383)) (node (lf 630813) (lf 828755800930730020) (lf 630813) (lf 630813)) (lf 3211601)) (node (node (lf 1261056276323049480) (lf 8855464070661142249516) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 136902151184565) (lf 136354877866086) (lf 136902151184565) (lf 136902151184565)) (node (lf 1108012517094375590) (lf 891817192172601406) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 819740903148535836)) (node (node (lf 106113677893785) (lf 1080963973643714614) (lf 106113677893785) (lf 106113677893785)) (node (lf 1876163) (lf 855758702970912776) (lf 1876163) (lf 1876163)) (lf 2023543) (lf 6346382606463792283672))) (node (node (node (lf 1122439) (lf 774704901707366428) (lf 1122439) (lf 1122439)) (node (lf 26941055131685) (lf 1026926274868248640) (lf 26941055131685) (lf 26941055131685)) (node (lf 132506252353743) (lf 855766399552307222) (lf 132506252353743) (lf 132506252353743)) (lf 3195173)) (node (node (lf 14026940557) (lf 1008892085552283676) (lf 14026940557) (lf 14026940557)) (node (lf 12148170915) (lf 126450951569484) (lf 12148170915) (lf 12148170915)) (node (lf 53332690018337) (lf 828755801064947750) (lf 53332690018337) (lf 53332690018337)) (lf 3424613)) (node (node (lf 18143888236557) (lf 100067638165556) (lf 18143888236557) (lf 18143888236557)) (node (lf 864795044384964764) (lf 828744803935240200) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1630361895557480490) (lf 12348883032) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 12080701492)) (node (node (lf 2617548835) (lf 1035927976699068470) (lf 2617548835) (lf 2617548835)) (node (lf 127008023044291) (lf 6493929530858903093260) (lf 127008023044291) (lf 127008023044291)) (lf 206716307161192) (lf 94568200896536))) (node (node (node (lf 352267) (lf 7379517370382741323804) (lf 352267) (lf 352267)) (node (lf 8707655931444491223180) (lf 8855473088855513284672) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232641372183) (lf 891797394520850458) (lf 52232641372183) (lf 52232641372183)) (lf 3326257)) (node (node (lf 1253523) (lf 131951865233436) (lf 1253523) (lf 1253523)) (node (lf 1499191) (lf 1035945569153761366) (lf 1499191) (lf 1499191)) (node (lf 15369789635) (lf 891803991590617126) (lf 15369789635) (lf 15369789635)) (lf 3539315)) (node (node (lf 2080595991) (lf 8486403092794760036404) (lf 2080595991) (lf 2080595991)) (node (lf 35738356162593) (lf 7305631303900850290696) (lf 35738356162593) (lf 35738356162593)) (node (lf 1080995317645164718) (lf 909835982286176326) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 1008916274136809479)) (node (node (lf 10773348923200854310916) (lf 1026920777712959542) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729796874249) (lf 7305703363693911605260) (lf 57729796874249) (lf 57729796874249)) (lf 17248952545) (lf 864774698452910104))) (node (node (node (lf 385055) (lf 1116978477548388380) (lf 385055) (lf 385055)) (node (lf 16040468655) (lf 8855401035659521736776) (lf 16040468655) (lf 16040468655)) (node (lf 48934106505241) (lf 1071957877122252832) (lf 48934106505241) (lf 48934106505241)) (lf 3375425)) (node (node (lf 118209782161559) (lf 900814488574951468) (lf 118209782161559) (lf 118209782161559)) (node (lf 135802505322663) (lf 15033253984) (lf 135802505322663) (lf 135802505322663)) (node (lf 61029942616103) (lf 1071957877793341482) (lf 61029942616103) (lf 61029942616103)) (lf 864774695634010119)) (node (node (lf 1318945) (lf 123157382692916) (lf 1318945) (lf 1318945)) (node (lf 7121298999747529801888) (lf 7305676339897124077576) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 141303419117745) (lf 130849266532440) (lf 141303419117745) (lf 141303419117745)) (lf 1117010364392734806)) (node (node (lf 12282355879) (lf 1080973869248479290) (lf 12282355879) (lf 12282355879)) (node (lf 5436448781) (lf 6051252714582900473878) (lf 5436448781) (lf 5436448781)) (lf 3326217) (lf 1035911484024651800))))) (node (node (node (node (node (lf 90117) (lf 8265105198911463276568) (lf 90117) (lf 90117)) (node (lf 11879637157) (lf 125351037075514) (lf 11879637157) (lf 11879637157)) (node (lf 7449747535) (lf 7305631311597431685142) (lf 7449747535) (lf 7449747535)) (lf 3293453)) (node (node (lf 1302673) (lf 8265006121918684200988) (lf 1302673) (lf 1302673)) (node (lf 16040452263) (lf 9150593976835685220424) (lf 16040452263) (lf 16040452263)) (node (lf 66526426767385) (lf 855771897110446112) (lf 66526426767385) (lf 66526426767385)) (lf 3162439)) (node (node (lf 7895918115861830975622) (lf 1008900880974053420) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076653869361651826838) (lf 8855473108646722584676) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 108203214755541699262988326) (lf 101166881636400) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 1008889888743620632)) (node (node (lf 53330676293657) (lf 8855473082258443518004) (lf 53330676293657) (lf 53330676293657)) (node (lf 9445602263833815416992) (lf 792708307113869320) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 1153054011731607728) (lf 1080989263955099748))) (node (node (node (lf 1597587) (lf 9150611964845915668504) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 1080990361923141690) (lf 1400875) (lf 1400875)) (node (lf 16040845519) (lf 792716003695263766) (lf 16040845519) (lf 16040845519)) (lf 3162395)) (node (node (lf 3288473613) (lf 85769021128732) (lf 3288473613) (lf 3288473613)) (node (lf 132504104607917) (lf 14362001484) (lf 132504104607917) (lf 132504104607917)) (node (lf 12913153249393488019486) (lf 7305703376888051138596) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3178841)) (node (node (lf 10805780617) (lf 126455380754476) (lf 10805780617) (lf 10805780617)) (node (lf 9150449853405433594008) (lf 6051162634893771505672) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 66528037642343) (lf 936857586492899398) (lf 66528037642343) (lf 66528037642343)) (lf 1116978478555529244)) (node (node (lf 106113677861009) (lf 7896107283534492270646) (lf 106113677861009) (lf 106113677861009)) (node (lf 56630687899719) (lf 8781541966586139164680) (lf 56630687899719) (lf 56630687899719)) (lf 7986798647) (lf 8486204919017992585240))) (node (node (node (lf 9739988966106397196292) (lf 8855211860285916020764) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 103915728511147) (lf 117660629778496) (lf 103915728511147) (lf 103915728511147)) (node (lf 1080987069898670280) (lf 8191291199919214952470) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 3260711)) (node (node (lf 14027071633) (lf 1026906484061798428) (lf 14027071633) (lf 14027071633)) (node (lf 1482805) (lf 868428) (lf 1482805) (lf 1482805)) (node (lf 141302345375905) (lf 891813892429758502) (lf 141302345375905) (lf 141302345375905)) (lf 3342697)) (node (node (lf 88521223397517) (lf 1035926877187293236) (lf 88521223397517) (lf 88521223397517)) (node (lf 96111964126363120197550110) (lf 8191029983444245594120) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1957999) (lf 891817185730150462) (lf 1957999) (lf 1957999)) (lf 1080963973643681803)) (node (node (lf 15235063971) (lf 8412679167994082541622) (lf 15235063971) (lf 15235063971)) (node (lf 8486466157489772093574) (lf 7305649320498383061004) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 140754200477880) (lf 98966247473176))) (node (node (node (lf 1663115) (lf 8486322014807327686684) (lf 1663115) (lf 1663115)) (node (lf 3288719403) (lf 963880277192048712) (lf 3288719403) (lf 3288719403)) (node (lf 122609976533143) (lf 7010510433512864399392) (lf 122609976533143) (lf 122609976533143)) (lf 3522869)) (node (node (lf 1286297) (lf 98967589650476) (lf 1286297) (lf 1286297)) (node (lf 11437512784544503578646) (lf 9150666042126304673878) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1876069) (lf 91266445148198) (lf 1876069) (lf 1876069)) (lf 3449251)) (node (node (lf 6375858207) (lf 1008905279020564532) (lf 6375858207) (lf 6375858207)) (node (lf 106115691421873) (lf 6493992579054663139336) (lf 106115691421873) (lf 106115691421873)) (node (lf 62129856716849) (lf 108858631192646) (lf 62129856716849) (lf 62129856716849)) (lf 1117002667811340360)) (node (node (lf 12148121765) (lf 8855473083357955145782) (lf 12148121765) (lf 12148121765)) (node (lf 13490512009) (lf 936849886958714892) (lf 13490512009) (lf 13490512009)) (lf 3318163) (lf 7896107267041817853976)))) (node (node (node (node (lf 155659) (lf 8855401009271242670104) (lf 155659) (lf 155659)) (node (lf 11879637129) (lf 136347495530554) (lf 11879637129) (lf 11879637129)) (node (lf 6375989319) (lf 8781370837496880168982) (lf 6375989319) (lf 6375989319)) (lf 3244303)) (node (node (lf 1433739) (lf 8855301932278463594524) (lf 1433739) (lf 1433739)) (node (lf 62126769446957) (lf 9150611991234194735176) (lf 62126769446957) (lf 62126769446957)) (node (lf 12691900407449987383320) (lf 936836690403262496) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3293511)) (node (node (lf 1253401) (lf 11543347244) (lf 1253401) (lf 1253401)) (node (lf 101717107974297) (lf 15301689444) (lf 101717107974297) (lf 101717107974297)) (node (lf 135805726941383) (lf 855780692129726512) (lf 135805726941383) (lf 135805726941383)) (lf 1080947480969019399)) (node (node (lf 87046201075363972919787536) (lf 9150666023434607001652) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1663171) (lf 936849886690279432) (lf 1663171) (lf 1663171)) (lf 811059) (lf 1117019160485757030))) (node (node (node (lf 2483101701) (lf 126454038577176) (lf 2483101701) (lf 2483101701)) (node (lf 96218878664867) (lf 16107044922) (lf 96218878664867) (lf 96218878664867)) (node (lf 62127843418185) (lf 101165136805910) (lf 62127843418185) (lf 62127843418185)) (lf 3440925)) (node (node (lf 5435957257) (lf 8265105201110486532124) (lf 5435957257) (lf 5435957257)) (node (lf 132504104607889) (lf 1080987063388209228) (lf 132504104607889) (lf 132504104607889)) (node (lf 123710025162959) (lf 936849888569327652) (lf 123710025162959) (lf 123710025162959)) (lf 3178845)) (node (node (lf 1269787) (lf 136350985551916) (lf 1269787) (lf 1269787)) (node (lf 1414162721943142426) (lf 630578720528236552) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 62129454227529) (lf 1071965575314260038) (lf 62129454227529) (lf 62129454227529)) (lf 1116987274916986924)) (node (node (lf 7084274890716363292816) (lf 900819988146356278) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 98531217821735768159698950) (lf 999873890375893000) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16712130743) (lf 85772107743256))) (node (node (node (lf 10268844169) (lf 810733699934355484) (lf 10268844169) (lf 10268844169)) (node (lf 97318390243469) (lf 9150593972437638709312) (lf 97318390243469) (lf 97318390243469)) (node (lf 8855446076609906933904) (lf 1071939182068957206) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3195179)) (node (node (lf 1812127763) (lf 1035913683316555804) (lf 1812127763) (lf 1812127763)) (node (lf 20669964324) (lf 8412724221582542372950) (lf 20669964324) (lf 20669964324)) (node (lf 1153045214564843680) (lf 999900283486847014) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3457387)) (node (node (lf 12684894365) (lf 8412580087702768582708) (lf 12684894365) (lf 12684894365)) (node (lf 864796144030826654) (lf 693629115311538184) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 61030076833839) (lf 936853182003937342) (lf 61030076833839) (lf 61030076833839)) (lf 475147)) (node (node (lf 12013887651) (lf 117659958689846) (lf 12013887651) (lf 12013887651)) (node (lf 57729796874311) (lf 747674509863337996) (lf 57729796874311) (lf 57729796874311)) (lf 2105581) (lf 8855256894083166552088))) (node (node (node (lf 81000833945388945089052676) (lf 900805692213379100) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3154468903) (lf 109958276939848) (lf 3154468903) (lf 3154468903)) (node (lf 135254830145686) (lf 7010555469509138186272) (lf 135254830145686) (lf 135254830145686)) (lf 3359035)) (node (node (lf 1237015) (lf 9150404810258172526636) (lf 1237015) (lf 1237015)) (node (lf 105015777091751) (lf 8855464099248444571744) (lf 105015777091751) (lf 105015777091751)) (node (lf 195720049893412) (lf 7305703380186586021930) (lf 195720049893412) (lf 195720049893412)) (lf 3187075)) (node (node (lf 14966595743) (lf 1116991671688069172) (lf 14966595743) (lf 14966595743)) (node (lf 106115557171377) (lf 828753600028393480) (lf 106115557171377) (lf 106115557171377)) (node (lf 1657386792661942320) (lf 1071965570348154950) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 131950455947340)) (node (node (lf 1026919682631049378) (lf 131953610063926) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1663051) (lf 891789697939456012) (lf 1663051) (lf 1663051)) (lf 3547567) (lf 900803495471939608)))) (node (node (node (node (lf 548899) (lf 8486511163792654336024) (lf 548899) (lf 548899)) (node (lf 12416491657) (lf 1026943867054456890) (lf 12416491657) (lf 12416491657)) (node (lf 14027448519) (lf 828753600967917590) (lf 14027448519) (lf 14027448519)) (lf 3162391)) (node (node (lf 1695879) (lf 8265042150715703230492) (lf 1695879) (lf 1695879)) (node (lf 11879702701) (lf 126457259802696) (lf 11879702701) (lf 11879702701)) (node (lf 1654938) (lf 999887085186564128) (lf 1654938) (lf 1654938)) (lf 3457353)) (node (node (lf 48930482233353) (lf 123156845821996) (lf 48930482233353) (lf 48930482233353)) (node (lf 12416639129) (lf 15435907174) (lf 12416639129) (lf 12416639129)) (node (lf 1108016365720846534) (lf 936845486496284720) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 774704906874748956)) (node (node (lf 106113677910169) (lf 1008906378532044854) (lf 106113677910169) (lf 106113677910169)) (node (lf 15235375299) (lf 1071957875511640072) (lf 15235375299) (lf 15235375299)) (lf 2023603) (lf 16107233392))) (node (node (node (lf 188423) (lf 131951596797976) (lf 188423) (lf 188423)) (node (lf 94569476931722) (lf 900825485704495168) (lf 94569476931722) (lf 94569476931722)) (node (lf 101553901350691461298454544) (lf 7305766419586253045782) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3277089)) (node (node (lf 9731940489) (lf 117658213859356) (lf 9731940489) (lf 9731940489)) (node (lf 3959857203) (lf 1080989262411497548) (lf 3959857203) (lf 3959857203)) (node (lf 1008928926440472734) (lf 891802892078989348) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3318163)) (node (node (lf 10537361555) (lf 8486322028001467220020) (lf 10537361555) (lf 10537361555)) (node (lf 12685058221) (lf 6124994647185017716744) (lf 12685058221) (lf 12685058221)) (node (lf 61030076604459) (lf 114361558171728) (lf 61030076604459) (lf 61030076604459)) (lf 1026919680147488820)) (node (node (lf 8265006124671624741008) (lf 963870381587398710) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 127007486189767) (lf 1071931485487693832) (lf 127007486189767) (lf 127007486189767)) (lf 1117028512710705334) (lf 8264916047727113371672))) (node (node (node (lf 900803498022609030) (lf 8855247889082935050268) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 130303739076749) (lf 8855464081656258527296) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232775721031) (lf 936849887898239002) (lf 52232775721031) (lf 52232775721031)) (lf 3244337)) (node (node (lf 10403111059) (lf 1116978477548781596) (lf 10403111059) (lf 10403111059)) (node (lf 12685090997) (lf 8486529212276024311894) (lf 12685090997) (lf 12685090997)) (node (lf 6778806339) (lf 855775194571587622) (lf 6778806339) (lf 6778806339)) (lf 3457393)) (node (node (lf 2214846487) (lf 900818886621462580) (lf 2214846487) (lf 2214846487)) (node (lf 864796144030826654) (lf 6493974564656153624584) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 131957436235982) (lf 999903577860980798) (lf 131957436235982) (lf 131957436235982)) (lf 12886007872)) (node (node (lf 29140078338083) (lf 9150593966940080570422) (lf 29140078338083) (lf 29140078338083)) (node (lf 57729259986953) (lf 765688909446594572) (lf 57729259986953) (lf 57729259986953)) (lf 17249018097) (lf 10201022488))) (node (node (node (lf 85771571798154) (lf 1026906483658801180) (lf 85771571798154) (lf 85771571798154)) (node (lf 7449600047) (lf 8265105225299742343240) (lf 7449600047) (lf 7449600047)) (node (lf 66526963769431) (lf 936849888300892192) (lf 66526963769431) (lf 66526963769431)) (lf 3277119)) (node (node (lf 84023517546408279848181766) (lf 11543199788) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105015642841239) (lf 8855473106447699329120) (lf 105015642841239) (lf 105015642841239)) (node (lf 129757741858980) (lf 936849888971980842) (lf 129757741858980) (lf 129757741858980)) (lf 117656804573195)) (node (node (lf 12819095703) (lf 117659824472116) (lf 12819095703) (lf 12819095703)) (node (lf 141300197695665) (lf 8781397851398063046664) (lf 141300197695665) (lf 141300197695665)) (node (lf 141303419363505) (lf 999913473465630800) (lf 141303419363505) (lf 141303419363505)) (lf 1026938371845161046)) (node (node (lf 10847144912193109417990) (lf 109956263641146) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5436448843) (lf 1071933684510818316) (lf 5436448843) (lf 5436448843)) (lf 3227913) (lf 963853888912982040)))) (node (node (node (node (lf 1204363) (lf 123155503644696) (lf 1204363) (lf 1204363)) (node (lf 96768164659336) (lf 125351439925306) (lf 96768164659336) (lf 96768164659336)) (node (lf 14966972619) (lf 747680008495218710) (lf 14966972619) (lf 14966972619)) (lf 3293463)) (node (node (lf 7600842271574581133446) (lf 8855337961075482624028) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 132504104607919) (lf 136352864600136) (lf 132504104607919) (lf 132504104607919)) (node (lf 191321466306588) (lf 7305676355290286866468) (lf 191321466306588) (lf 191321466306588)) (lf 3244369)) (node (node (lf 10805780631) (lf 9150611975841031946284) (lf 10805780631) (lf 10805780631)) (node (lf 12416622745) (lf 16107044970) (lf 12416622745) (lf 12416622745)) (node (lf 1108016365720617126) (lf 936853188446388286) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 85770967285788)) (node (node (lf 123705863938201) (lf 7379562420672666271798) (lf 123705863938201) (lf 123705863938201)) (node (lf 1876169) (lf 7674737322161552801800) (lf 1876169) (lf 1876169)) (lf 8121147495) (lf 7379400274593406222360))) (node (node (node (lf 1237127) (lf 7379472334386467536924) (lf 1237127) (lf 1237127)) (node (lf 26941055131661) (lf 1035933474257207360) (lf 26941055131661) (lf 26941055131661)) (node (lf 132506252353737) (lf 891795195497594902) (lf 132506252353737) (lf 132506252353737)) (lf 3227941)) (node (node (lf 10805715081) (lf 8855446047466539712540) (lf 10805715081) (lf 10805715081)) (node (lf 12148170899) (lf 1080990361923141708) (lf 12148170899) (lf 12148170899)) (node (lf 53332689952801) (lf 8781415882289246978086) (lf 53332689952801) (lf 53332689952801)) (lf 3457381)) (node (node (lf 2214830107) (lf 900818886352912436) (lf 2214830107) (lf 2214830107)) (node (lf 1564735) (lf 7010438362724686807048) (lf 1564735) (lf 1564735)) (node (lf 16175177957) (lf 130854232637528) (lf 16175177957) (lf 16175177957)) (lf 12080021515)) (node (node (lf 2886000675) (lf 100062672289846) (lf 2886000675) (lf 2886000675)) (node (lf 127008023109831) (lf 828744804203675660) (lf 127008023109831) (lf 127008023109831)) (lf 206716307161176) (lf 810731499703140376))) (node (node (node (lf 614411) (lf 819740899189112860) (lf 614411) (lf 614411)) (node (lf 8707709976289488486540) (lf 126456722931776) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 103367511432038939215151174) (lf 891797395594592282) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3375413)) (node (node (lf 12147990675) (lf 136349911810076) (lf 12147990675) (lf 12147990675)) (node (lf 30239992635415) (lf 8855473100950141190230) (lf 30239992635415) (lf 30239992635415)) (node (lf 15369789603) (lf 8191246172719034187814) (lf 15369789603) (lf 15369789603)) (lf 3252619)) (node (node (lf 4228112411) (lf 8855337974269622157364) (lf 4228112411) (lf 4228112411)) (node (lf 175926223028272) (lf 720650713075810312) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407076245678) (lf 8191264204709729747014) (lf 131407076245678) (lf 131407076245678)) (lf 1008916276754251848)) (node (node (lf 11611185315) (lf 8855464076158700388406) (lf 11611185315) (lf 11611185315)) (node (lf 57730333745161) (lf 7674638245168773726220) (lf 57730333745161) (lf 57730333745161)) (lf 17248952513) (lf 8855301930079440338968))) (node (node (node (lf 647215) (lf 10469457948) (lf 647215) (lf 647215)) (node (lf 11745452199) (lf 9150548940839411433544) (lf 11745452199) (lf 11745452199)) (node (lf 66526426882073) (lf 7305766425083811184672) (lf 66526426882073) (lf 66526426882073)) (lf 3408193)) (node (node (lf 100615985488019) (lf 7896107278036934131756) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802505322647) (lf 9150666047623862812768) (lf 135802505322647) (lf 135802505322647)) (node (lf 57731273252903) (lf 891806190613872682) (lf 57731273252903) (lf 57731273252903)) (lf 900803497418096664)) (node (node (lf 35736342732825) (lf 8486529193584326639668) (lf 35736342732825) (lf 35736342732825)) (node (lf 9445602264933595545776) (lf 7674611221371986198536) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1153054011731837136) (lf 1071978764487688286) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 14362402902)) (node (node (lf 15503581351) (lf 1117002666804314170) (lf 15503581351) (lf 15503581351)) (node (lf 1695823) (lf 6125039690877872898070) (lf 1695823) (lf 1695823)) (lf 3178765) (lf 83569997873176))))) (node (node (node (node (node (lf 155653) (lf 8412679151501408124952) (lf 155653) (lf 155653)) (node (lf 12416508069) (lf 126450682921018) (lf 12416508069) (lf 12416508069)) (node (lf 5302214727) (lf 720658409657204758) (lf 5302214727) (lf 5302214727)) (lf 3326221)) (node (node (lf 1433745) (lf 8412580074508629049372) (lf 1433745) (lf 1433745)) (node (lf 16040583343) (lf 123158724870216) (lf 16040583343) (lf 16040583343)) (node (lf 12691900407449987498056) (lf 891800693055733792) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3211591)) (node (node (lf 7896026202252887867526) (lf 1026915279751970860) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653868811560468630) (lf 9150621013826612281444) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 131407143526599) (lf 999900284157935664) (lf 131407143526599) (lf 131407143526599)) (lf 1026904284635267079)) (node (node (lf 87045020344130017658339344) (lf 9150620987438333214772) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1597507) (lf 792708308187611144) (lf 1597507) (lf 1597507)) (lf 1153054011597390000) (lf 1117018060974129252))) (node (node (node (lf 1597603) (lf 125354526933016) (lf 1597603) (lf 1597603)) (node (lf 58827831877675) (lf 15435874362) (lf 58827831877675) (lf 58827831877675)) (node (lf 1712209) (lf 855785094336987158) (lf 1712209) (lf 1712209)) (lf 3195163)) (node (node (lf 5435957261) (lf 1080949679992700956) (lf 5435957261) (lf 5435957261)) (node (lf 12953460881) (lf 1026943867054456908) (lf 12953460881) (lf 12953460881)) (node (lf 15101321431) (lf 792723700276658212) (lf 15101321431) (lf 15101321431)) (lf 3227993)) (node (node (lf 12416458905) (lf 11543593004) (lf 12416458905) (lf 12416458905)) (node (lf 34638576050203) (lf 6272523563778688778248) (lf 34638576050203) (lf 34638576050203)) (node (lf 62129454243913) (lf 108863999901766) (lf 62129454243913) (lf 62129454243913)) (lf 963864887317676076)) (node (node (lf 123705863905425) (lf 8265042165009354391606) (lf 123705863905425) (lf 123705863905425)) (node (lf 98530627489893313900199942) (lf 909801897425715208) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 7986667575) (lf 702645111867277336))) (node (node (node (lf 79791760533807327459983364) (lf 9150359765465805717532) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 103915460059301) (lf 8412724209487914467392) (lf 103915460059301) (lf 103915460059301)) (node (lf 1008921229322158224) (lf 8781587010278994346006) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3309863)) (node (node (lf 14027202705) (lf 8855464061865049227292) (lf 14027202705) (lf 14027202705)) (node (lf 169328347856932) (lf 1117024657037197388) (lf 169328347856932) (lf 169328347856932)) (node (lf 140752589668560) (lf 909828290939273254) (lf 140752589668560) (lf 140752589668560)) (lf 3359083)) (node (node (lf 10537361549) (lf 1080962874132086836) (lf 10537361549) (lf 10537361549)) (node (lf 11732412989545260630046) (lf 675614717875765256) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 62129856929895) (lf 8191246185913173721150) (lf 62129856929895) (lf 62129856929895)) (lf 1116992772206690358)) (node (node (lf 11476983971) (lf 8486466144289054965814) (lf 11476983971) (lf 11476983971)) (node (lf 8486466157489704943750) (lf 738667310608580620) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 140754200477880) (lf 7379517368183718068248))) (node (node (node (lf 1155085) (lf 819740901202378780) (lf 1155085) (lf 1155085)) (node (lf 3288719399) (lf 1008916274136842312) (lf 3288719399) (lf 3288719399)) (node (lf 135804653068439) (lf 747685504979615776) (lf 135804653068439) (lf 135804653068439)) (lf 3359031)) (node (node (lf 1482905) (lf 7379517379178834346028) (lf 1482905) (lf 1482905)) (node (lf 11437512780695877238806) (lf 131955757547606) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 195720049893474) (lf 999890383721447462) (lf 195720049893474) (lf 195720049893474)) (lf 3473785)) (node (node (lf 10805829787) (lf 1026919677798481972) (lf 10805829787) (lf 10805829787)) (node (lf 106115691389105) (lf 738665111585325064) (lf 106115691389105) (lf 106115691389105)) (node (lf 62129454063665) (lf 1071965570348023878) (lf 62129454063665) (lf 62129454063665)) (lf 1117002668079775816)) (node (node (lf 15369347237) (lf 126456051843126) (lf 15369347237) (lf 15369347237)) (node (lf 114912455614601) (lf 101164465717260) (lf 114912455614601) (lf 114912455614601)) (lf 3449251) (lf 8265042148516679974936)))) (node (node (node (node (lf 548875) (lf 9150548914451132366872) (lf 548875) (lf 548875)) (node (lf 12416508041) (lf 622650) (lf 12416508041) (lf 12416508041)) (node (lf 7449731143) (lf 6272631657866327261206) (lf 7449731143) (lf 7449731143)) (lf 3260687)) (node (node (lf 1695883) (lf 9150449837458353291292) (lf 1695883) (lf 1695883)) (node (lf 11215908654132681342992) (lf 125357748158536) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14966939803) (lf 999887084515426336) (lf 14966939803) (lf 14966939803)) (lf 3342663)) (node (node (lf 18143619768329) (lf 8855401020266358947884) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953526455) (lf 9150666049822886068324) (lf 12953526455) (lf 12953526455)) (node (lf 135805726941351) (lf 891809489148756016) (lf 135805726941351) (lf 135805726941351)) (lf 1080947482513244184)) (node (node (lf 87046201075363972785569808) (lf 131953475846196) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 1859779) (lf 101164197281800) (lf 1859779) (lf 1859779)) (lf 679987) (lf 15436144742))) (node (node (node (lf 2483134469) (lf 1080947480969691160) (lf 2483134469) (lf 2483134469)) (node (lf 783720904639398026) (lf 16643981370) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 62128917192781) (lf 999900282413105174) (lf 62128917192781) (lf 62128917192781)) (lf 3178785)) (node (node (lf 3288604689) (lf 8412679153700431380508) (lf 3288604689) (lf 3288604689)) (node (lf 8855301943827497320592) (lf 1117015860944044108) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 123710025162911) (lf 101166076330020) (lf 123710025162911) (lf 123710025162911)) (lf 3162463)) (node (node (lf 85231410240267290920763402) (lf 819754093328646196) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953559221) (lf 630578721601978376) (lf 12953559221) (lf 12953559221)) (node (lf 66527500738633) (lf 111063023157322) (lf 66527500738633) (lf 66527500738633)) (lf 900818890580885556)) (node (node (lf 8264866511433774596240) (lf 8855337975369133785142) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 118210990497987) (lf 74773770731528) (lf 118210990497987) (lf 118210990497987)) (lf 16577781975) (lf 7379472332187444281368))) (node (node (node (lf 110511187435657) (lf 8264952078723155656732) (lf 110511187435657) (lf 110511187435657)) (node (lf 130304007577765) (lf 123158187999296) (lf 130304007577765) (lf 130304007577765)) (node (lf 1080987069898621072) (lf 999881587628425238) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 3309867)) (node (node (lf 1237139) (lf 8855473069064303984668) (lf 1237139) (lf 1237139)) (node (lf 12416622771) (lf 8855446079352376918102) (lf 12416622771) (lf 12416622771)) (node (lf 140752589553824) (lf 101166210678822) (lf 140752589553824) (lf 140752589553824)) (lf 3285391)) (node (node (lf 846764701413228684) (lf 8486367063997741006900) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 105565935550638) (lf 693629116385280008) (lf 105565935550638) (lf 105565935550638)) (node (lf 13503521126143398363182) (lf 8191291221909447508030) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 900825483422728199)) (node (node (lf 15235113123) (lf 8412724203990356328502) (lf 15235113123) (lf 15235113123)) (node (lf 44535120453641) (lf 828755799320117260) (lf 44535120453641) (lf 44535120453641)) (lf 2105533) (lf 100065759117336))) (node (node (node (lf 81000834017446539126980612) (lf 85767007715356) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228243499) (lf 1080973869248512072) (lf 4228243499) (lf 4228243499)) (node (lf 135254360244374) (lf 792721501253402656) (lf 135254360244374) (lf 135254360244374)) (lf 3391803)) (node (node (lf 47832447000599) (lf 100067101294636) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015777091735) (lf 9150612004428334268512) (lf 105015777091735) (lf 105015777091735)) (node (lf 15906676963) (lf 792726998811541546) (lf 15906676963) (lf 15906676963)) (lf 3219847)) (node (node (lf 10671579287) (lf 12080218164) (lf 10671579287) (lf 10671579287)) (node (lf 106115557171361) (lf 7305658325498614562824) (lf 106115557171361) (lf 106115557171361)) (node (lf 1657386792259289136) (lf 8191291228506517274698) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 136348502523980)) (node (node (lf 1368103) (lf 136351656640566) (lf 1368103) (lf 1368103)) (node (lf 12175202411205714526218) (lf 891789699013197836) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 3383707) (lf 8855337958876459368472)))) (node (node (node (node (lf 1204359) (lf 1008889886529028120) (lf 1204359) (lf 1204359)) (node (lf 12416589961) (lf 1117015860944044090) (lf 12416589961) (lf 12416589961)) (node (lf 14966989007) (lf 7305658333195195957270) (lf 14966989007) (lf 14966989007)) (lf 3211543)) (node (node (lf 1433759) (lf 8412616103305648078876) (lf 1433759) (lf 1433759)) (node (lf 132503030849709) (lf 13422641224) (lf 132503030849709) (lf 132503030849709)) (node (lf 794701) (lf 1071944679627227168) (lf 794701) (lf 794701)) (lf 3195211)) (node (node (lf 1261056276323049494) (lf 8486529189186280128556) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 16711622839) (lf 9150666050922397696102) (lf 16711622839) (lf 16711622839)) (node (lf 1108016365720846502) (lf 96764003287088) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 774704907143184412)) (node (node (lf 123705863954585) (lf 1026920777309962294) (lf 123705863954585) (lf 123705863954585)) (node (lf 1646787) (lf 7305766411889671651336) (lf 1646787) (lf 1646787)) (lf 1859763) (lf 16644104312))) (node (node (node (lf 319495) (lf 136349643374616) (lf 319495) (lf 319495)) (node (lf 95668988559498) (lf 109964048269376) (lf 95668988559498) (lf 95668988559498)) (node (lf 123709085573321) (lf 855766398478565398) (lf 123709085573321) (lf 123709085573321)) (lf 3293473)) (node (node (lf 10805715085) (lf 8412724189696705167388) (lf 10805715085) (lf 10805715085)) (node (lf 3959873587) (lf 1117018059967332428) (lf 3959873587) (lf 3959873587)) (node (lf 1843297) (lf 936838888352776228) (lf 1843297) (lf 1843297)) (lf 3342687)) (node (node (lf 711654513434574986) (lf 8855256909476329340980) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12685058205) (lf 6272568599774962565128) (lf 12685058205) (lf 12685058205)) (node (lf 1630363545429098570) (lf 1071971072872398928) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 1035926879402246196)) (node (node (lf 8265006124671490523280) (lf 1008906378532192310) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 127008023060679) (lf 6051207673089068548108) (lf 127008023060679) (lf 127008023060679)) (lf 2039929) (lf 8855211858086892765208))) (node (node (node (lf 106507) (lf 9150395794262824747036) (lf 106507) (lf 106507)) (node (lf 6936768500368374268044) (lf 125357211287616) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 52232775720983) (lf 101165405241370) (lf 52232775720983) (lf 52232775720983)) (lf 3260721)) (node (node (lf 12013723795) (lf 10469851164) (lf 12013723795) (lf 12013723795)) (node (lf 12416622757) (lf 8855464093750886432854) (lf 12416622757) (lf 12416622757)) (node (lf 7181492323) (lf 855775195645329446) (lf 7181492323) (lf 7181492323)) (lf 3482023)) (node (node (lf 4228128799) (lf 8265042163909842763828) (lf 4228128799) (lf 4228128799)) (node (lf 105015575691422) (lf 828750301493461000) (lf 105015575691422) (lf 105015575691422)) (node (lf 131957436235950) (lf 1071961172301643838) (lf 131957436235950) (lf 131957436235950)) (lf 109960223096904)) (node (node (lf 55528894341157) (lf 123157516910646) (lf 55528894341157) (lf 55528894341157)) (node (lf 57730333810761) (lf 828759097855049740) (lf 57730333810761) (lf 57730333810761)) (lf 17249018081) (lf 864774696439644184))) (node (node (node (lf 94567664820362) (lf 1035913683047759900) (lf 94567664820362) (lf 94567664820362)) (node (lf 11879702699) (lf 8412679177889687191624) (lf 11879702699) (lf 11879702699)) (node (lf 53332287348761) (lf 101165807894560) (lf 53332287348761) (lf 53332287348761)) (lf 3309887)) (node (node (lf 100615582834835) (lf 864785691555921964) (lf 100615582834835) (lf 100615582834835)) (node (lf 100617327796375) (lf 126458870415456) (lf 100617327796375) (lf 100617327796375)) (node (lf 1892455) (lf 101166478983210) (lf 1892455) (lf 1892455)) (lf 702645113813434392)) (node (node (lf 14966579351) (lf 8412724202890844700724) (lf 14966579351) (lf 14966579351)) (node (lf 141300197695649) (lf 6494019600652427411464) (lf 141300197695649) (lf 141300197695649)) (node (lf 132507191877809) (lf 1071971067906293840) (lf 132507191877809) (lf 132507191877809)) (lf 1035945571099918422)) (node (node (lf 12282290339) (lf 1026930672914726970) (lf 12282290339) (lf 12282290339)) (node (lf 44535388921869) (lf 1071933684510949388) (lf 44535388921869) (lf 44535388921869)) (lf 3260681) (lf 1008889885857775640)))) (node (node (node (node (lf 1335435) (lf 8486529178191163850776) (lf 1335435) (lf 1335435)) (node (lf 101166211170440) (lf 1080989262411497530) (lf 101166211170440) (lf 101166211170440)) (node (lf 16040714443) (lf 6494019608349008805910) (lf 16040714443) (lf 16040714443)) (lf 3326231)) (node (node (lf 1187857) (lf 109961632350236) (lf 1187857) (lf 1187857)) (node (lf 12953460909) (lf 1008923970718318668) (lf 12953460909) (lf 12953460909)) (node (lf 1826911) (lf 765702102512386084) (lf 1826911) (lf 1826911)) (lf 3293521)) (node (node (lf 10268893321) (lf 125355869110316) (lf 10268893321) (lf 10268893321)) (node (lf 12953526425) (lf 16643981418) (lf 12953526425) (lf 12953526425)) (node (lf 62129454243941) (lf 104465953390654) (lf 62129454243941) (lf 62129454243941)) (lf 963856091224653852)) (node (node (lf 106113677893777) (lf 864791189114060854) (lf 106113677893777) (lf 106113677893777)) (node (lf 15302459586) (lf 891787498916200456) (lf 15302459586) (lf 15302459586)) (lf 8121147479) (lf 7895909108658213191704))) (node (node (node (lf 1368199) (lf 7895981168451274506268) (lf 1368199) (lf 1368199)) (node (lf 24741897609229) (lf 1080969471202000960) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709085524113) (lf 8191246163922941165590) (lf 123709085524113) (lf 123709085524113)) (lf 3162407)) (node (node (lf 11879456905) (lf 9150593952646429409308) (lf 11879456905) (lf 11879456905)) (node (lf 12282388643) (lf 1117019159478976588) (lf 12282388643) (lf 12282388643)) (node (lf 53332287299617) (lf 828759099599880230) (lf 53332287299617) (lf 53332287299617)) (lf 3539301)) (node (node (lf 2214830093) (lf 98961147248692) (lf 2214830093) (lf 2214830093)) (node (lf 35738356244535) (lf 7305586267904576503816) (lf 35738356244535) (lf 35738356244535)) (node (lf 16175177901) (lf 122058139566174) (lf 16175177901) (lf 16175177901)) (lf 900819990092513334)) (node (node (lf 11208532131) (lf 1080963973643862070) (lf 11208532131) (lf 11208532131)) (node (lf 7896134315035445444742) (lf 6272586616372495335436) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 206716307046488) (lf 8412526029114077249560))) (node (node (node (lf 1155211) (lf 7896026204447548293148) (lf 1155211) (lf 1155211)) (node (lf 8707709974640019669132) (lf 12885770304) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 103367511432038939215151126) (lf 84669375381530) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3391797)) (node (node (lf 1286291) (lf 810742496027377708) (lf 1286291) (lf 1286291)) (node (lf 34638307581975) (lf 126458199326806) (lf 34638307581975) (lf 34638307581975)) (node (lf 15504007363) (lf 891803992664358950) (lf 15504007363) (lf 15504007363)) (lf 3375481)) (node (node (lf 6375596059) (lf 9150485879449511854132) (lf 6375596059) (lf 6375596059)) (node (lf 175926223028256) (lf 720650714149552136) (lf 175926223028256) (lf 175926223028256)) (node (lf 1974385) (lf 936857580050448454) (lf 1974385) (lf 1974385)) (lf 1008916277022687304)) (node (node (lf 12148056227) (lf 9150611981338590085174) (lf 12148056227) (lf 12148056227)) (node (lf 12101532535098593321030) (lf 792710506137124876) (lf 12101532535098593321030) (lf 12101532535098593321030)) (lf 17248821441) (lf 9150449835259330035736))) (node (node (node (lf 81605370723245044590002182) (lf 7379562406379015110684) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226795) (lf 117661166649416) (lf 12819226795) (lf 12819226795)) (node (lf 66526963769417) (lf 7674701306558673305632) (lf 66526963769417) (lf 66526963769417)) (lf 3440961)) (node (node (lf 118209782145171) (lf 8412616112101741101100) (lf 118209782145171) (lf 118209782145171)) (node (lf 7010591510958326464662) (lf 131956428636256) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 61029808136231) (lf 891806191687614506) (lf 61029808136231) (lf 61029808136231)) (lf 900803497686532120)) (node (node (lf 53328528777241) (lf 8855464075059188760628) (lf 53328528777241) (lf 53328528777241)) (node (lf 9445602264933595545760) (lf 765686709349597192) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 1153054011731837104) (lf 15033491552)) (node (node (lf 15503646887) (lf 13422362682) (lf 15503646887) (lf 15503646887)) (node (lf 5436465227) (lf 6493974572352735019030) (lf 5436465227) (lf 5436465227)) (lf 3195149) (lf 1080947480969445400))))) (node (node (node (node (node (lf 286725) (lf 8486466127796380549144) (lf 286725) (lf 286725)) (node (lf 11208532105) (lf 7114162234) (lf 11208532105) (lf 11208532105)) (node (lf 6375989323) (lf 8191075027137100775446) (lf 6375989323) (lf 6375989323)) (lf 3162383)) (node (node (lf 1695889) (lf 8486367050803601473564) (lf 1695889) (lf 1695889)) (node (lf 1450033) (lf 8486529204579442917448) (lf 1450033) (lf 1450033)) (node (lf 12691792317210438467608) (lf 891800694129475616) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3227975)) (node (node (lf 7896026205551489900678) (lf 1035922479140929580) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 106115288719541) (lf 126459138850916) (lf 106115288719541) (lf 106115288719541)) (node (lf 131407143526567) (lf 101166881767472) (lf 131407143526567) (lf 131407143526567)) (lf 1026904286984699928)) (node (node (lf 87046200935750735069642768) (lf 126455917625396) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5033746499) (lf 855785093397463048) (lf 5033746499) (lf 5033746499)) (lf 974947) (lf 15301927012))) (node (node (node (lf 873787397950750854) (lf 1035911484293300248) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 90067113590792198824411146) (lf 868410) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 62128917192783) (lf 891813891356016662) (lf 62128917192783) (lf 62128917192783)) (lf 3277083)) (node (node (lf 2214731785) (lf 1116978477548535836) (lf 2214731785) (lf 2214731785)) (node (lf 16174817457) (lf 1035951066443415628) (lf 16174817457) (lf 16174817457)) (node (lf 15101321423) (lf 792723701350400036) (lf 15101321423) (lf 15101321423)) (lf 3277145)) (node (node (lf 12416393353) (lf 9150666019036560490540) (lf 12416393353) (lf 12416393353)) (node (lf 1414164371814629418) (lf 6493884492663606050824) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 66527500755017) (lf 999907981276201030) (lf 66527500755017) (lf 66527500755017)) (lf 1035922481355735084)) (node (node (lf 123708011454617) (lf 8412616117599299239990) (lf 123708011454617) (lf 123708011454617)) (node (lf 98531217785703672605851654) (lf 936823495189987336) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16712130791) (lf 8855139800492854706200))) (node (node (node (lf 9740205138888510980100) (lf 94568469331996) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 95119232770189) (lf 1008911876761583680) (lf 95119232770189) (lf 95119232770189)) (node (lf 1080978823360086160) (lf 999881586957287446) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 3326247)) (node (node (lf 7674638256168252833928) (lf 9150611967044938924060) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 20669964338) (lf 16107044940) (lf 20669964338) (lf 20669964338)) (node (lf 123709957996704) (lf 936849888703545382) (lf 123709957996704) (lf 123709957996704)) (lf 3391851)) (node (node (lf 12684861595) (lf 12080070708) (lf 12684861595) (lf 12684861595)) (node (lf 106115691372719) (lf 8781325793804024987656) (lf 106115691372719) (lf 106115691372719)) (node (lf 62129856897071) (lf 891817186803892286) (lf 62129856897071) (lf 62129856897071)) (lf 12214919222)) (node (node (lf 12013854883) (lf 963870382929657910) (lf 12013854883) (lf 12013854883)) (node (lf 1646665) (lf 738667311682322444) (lf 1646665) (lf 1646665)) (lf 16712122552) (lf 819738700165857304))) (node (node (node (lf 42334217805837) (lf 8855256896282189807644) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228259887) (lf 1026930672914759752) (lf 4228259887) (lf 4228259887)) (node (lf 135254830145734) (lf 747685506053357600) (lf 135254830145734) (lf 135254830145734)) (lf 3408183)) (node (node (lf 1482909) (lf 8264961094718503436332) (lf 1482909) (lf 1482909)) (node (lf 105015777091763) (lf 136353804124246) (lf 105015777091763) (lf 105015777091763)) (node (lf 1603338648727339044) (lf 8781650069469870669862) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3506553)) (node (node (lf 10805829783) (lf 1035926877187440692) (lf 10805829783) (lf 10805829783)) (node (lf 106115691323553) (lf 6272640657369000624136) (lf 106115691323553) (lf 106115691323553)) (node (lf 1657386792662138960) (lf 999907975907491910) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 13422878792)) (node (node (lf 15369412773) (lf 12214681654) (lf 15369412773) (lf 15369412773)) (node (lf 14027399305) (lf 101164465848332) (lf 14027399305) (lf 14027399305)) (lf 3482023) (lf 8412616101106624823320)))) (node (node (node (node (lf 286739) (lf 117657945423896) (lf 286739) (lf 286739)) (node (lf 12416589989) (lf 1080981565829988410) (lf 12416589989) (lf 12416589989)) (node (lf 7449862223) (lf 6493992586751244533782) (lf 7449862223) (lf 7449862223)) (lf 3293455)) (node (node (lf 1302663) (lf 105563585773596) (lf 1302663) (lf 1302663)) (node (lf 11216124826914795126800) (lf 8855473093253559795784) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1818826) (lf 87967910264864) (lf 1818826) (lf 1818826)) (lf 3408201)) (node (node (lf 48930482233367) (lf 117659287601196) (lf 48930482233367) (lf 48930482233367)) (node (lf 106115288719513) (lf 131956697071716) (lf 106115288719513) (lf 106115288719513)) (node (lf 131407143297191) (lf 891809490222497840) (lf 131407143297191) (lf 131407143297191)) (lf 1116976279532273688)) (node (node (lf 106113677910173) (lf 136351522422836) (lf 106113677910173) (lf 106113677910173)) (node (lf 13624729795) (lf 999900281473581064) (lf 13624729795) (lf 13624729795)) (lf 1666396739890462770) (lf 15436177510))) (node (node (node (lf 1105927) (lf 10201415704) (lf 1105927) (lf 1105927)) (node (lf 783720904639398026) (lf 900825483691229248) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 62128917192777) (lf 101165136936982) (lf 62128917192777) (lf 62128917192777)) (lf 3211553)) (node (node (lf 5436088337) (lf 8855401011470265925660) (lf 5436088337) (lf 5436088337)) (node (lf 1466419) (lf 15033172044) (lf 1466419) (lf 1466419)) (node (lf 14967038159) (lf 101166076461092) (lf 14967038159) (lf 14967038159)) (lf 3244383)) (node (node (lf 10404098780955983101962) (lf 8264961099116549947444) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12953559213) (lf 5682272789415183171592) (lf 12953559213) (lf 12953559213)) (node (lf 66528037642313) (lf 114361558040656) (lf 66528037642313) (lf 66528037642313)) (lf 98965106819124)) (node (node (lf 8265006124671624773784) (lf 9150485880549023481910) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 127007083520195) (lf 1071931485487562760) (lf 127007083520195) (lf 127007083520195)) (lf 16577781943) (lf 774702703892070424))) (node (node (node (lf 13490069641) (lf 8412526031313100505116) (lf 13490069641) (lf 13490069641)) (node (lf 103915728511117) (lf 8486529200181396406336) (lf 103915728511117) (lf 103915728511117)) (node (lf 1761367) (lf 1071939182069088278) (lf 1761367) (lf 1761367)) (lf 3178801)) (node (node (lf 1269907) (lf 9150620974244193681436) (lf 1269907) (lf 1269907)) (node (lf 12148170917) (lf 9150593984532266614870) (lf 12148170917) (lf 12148170917)) (node (lf 6913040483) (lf 1071957877524906022) (lf 6913040483) (lf 6913040483)) (lf 3309935)) (node (node (lf 1302559) (lf 8855301945472603127860) (lf 1302559) (lf 1302559)) (node (lf 105565935550622) (lf 6051252706886319079432) (lf 105565935550622) (lf 105565935550622)) (node (lf 132507192058063) (lf 999903577189843006) (lf 132507192058063) (lf 132507192058063)) (lf 900825487650652224)) (node (node (lf 8338730055520019054755) (lf 8486511180285328752694) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57730333745223) (lf 7305676342096147333132) (lf 57730333745223) (lf 57730333745223)) (lf 1941693) (lf 83567984459800))) (node (node (node (lf 95118293082253) (lf 963856087936090140) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228243495) (lf 1117002666804346952) (lf 4228243495) (lf 4228243495)) (node (lf 1108007568553853078) (lf 855785095008075808) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3440955)) (node (node (lf 84022336846697872777953286) (lf 94563100737580) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 135802505339063) (lf 125359358771296) (lf 135802505339063) (lf 135802505339063)) (node (lf 15369789605) (lf 792726999885283370) (lf 15369789605) (lf 15369789605)) (lf 3416479)) (node (node (lf 12819095707) (lf 8412679166894570913844) (lf 12819095707) (lf 12819095707)) (node (lf 106115557105825) (lf 747672310840082440) (lf 106115557105825) (lf 106115557105825)) (node (lf 132507192107217) (lf 114356189331536) (lf 132507192107217) (lf 132507192107217)) (lf 1105996)) (node (node (lf 10846928735012479320070) (lf 900825483422728250) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13893198019) (lf 936825694213242892) (lf 13893198019) (lf 13893198019)) (lf 3178761) (lf 9150485864056349065240)))) (node (node (node (node (lf 1335431) (lf 8855446045267516456984) (lf 1335431) (lf 1335431)) (node (lf 828759099600830600) (lf 15033172026) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 16040730831) (lf 747680007421476886) (lf 16040730831) (lf 16040730831)) (lf 3227927)) (node (node (lf 1695903) (lf 8486403079600620503068) (lf 1695903) (lf 1695903)) (node (lf 12953460911) (lf 9150666034429723279432) (lf 12953460911) (lf 12953460911)) (node (lf 794653) (lf 828753601907441700) (lf 794653) (lf 794653)) (lf 3178833)) (node (node (lf 10330573015638421454856) (lf 1026915280154820652) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 12953526453) (lf 131956831289446) (lf 12953526453) (lf 12953526453)) (node (lf 1071983720075411622) (lf 1071953475720118320) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 810733703893778460)) (node (node (lf 123708011454623) (lf 100062672142390) (lf 123708011454623) (lf 123708011454623)) (node (lf 15369576643) (lf 855758701897170952) (lf 15369576643) (lf 15369576643)) (lf 16510632114) (lf 16644137080))) (node (node (node (lf 581639) (lf 6715389547731715719196) (lf 581639) (lf 581639)) (node (lf 1417261) (lf 963875879145537600) (lf 1417261) (lf 1417261)) (node (lf 132505178595529) (lf 8191210135125922136086) (lf 132505178595529) (lf 132505178595529)) (lf 3326241)) (node (node (lf 11879456909) (lf 8486511165991677591580) (lf 11879456909) (lf 11879456909)) (node (lf 12282405043) (lf 15301640268) (lf 12282405043) (lf 12282405043)) (node (lf 53332690018385) (lf 90166933520420) (lf 53332690018385) (lf 53332690018385)) (lf 3391845)) (node (node (lf 1286173) (lf 9150404814656219037748) (lf 1286173) (lf 1286173)) (node (lf 12684992669) (lf 6493929528659879837704) (lf 12684992669) (lf 12684992669)) (node (lf 1630363545429098538) (lf 122058139484248) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 1116991672695062580)) (node (node (lf 1335331) (lf 1026920777310109750) (lf 1335331) (lf 1335331)) (node (lf 118211393151171) (lf 6272568601973985820684) (lf 118211393151171) (lf 118211393151171)) (lf 1693419988264484952) (lf 9150359763266782461976))) (node (node (node (lf 221195) (lf 98966515908636) (lf 221195) (lf 221195)) (node (lf 8707709976289488486564) (lf 1035933474525855808) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 48934106488855) (lf 101165405372442) (lf 48934106488855) (lf 48934106488855)) (lf 3309873)) (node (node (lf 12013756563) (lf 9150666010240467468316) (lf 12013756563) (lf 12013756563)) (node (lf 846777897163571364) (lf 125358687682646) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 15504023779) (lf 8781505954281794551846) (lf 15504023779) (lf 15504023779)) (lf 3359091)) (node (node (lf 6375612447) (lf 8412616116499787612212) (lf 6375612447) (lf 6375612447)) (node (lf 1581121) (lf 7010483398720960593928) (lf 1581121) (lf 1581121)) (node (lf 131957436039342) (lf 7674755370644922777670) (lf 131957436039342) (lf 131957436039342)) (lf 963880280480464968)) (node (node (lf 10773132750418740527108) (lf 8486529194683838267446) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 48933703852041) (lf 7010555458514021908492) (lf 48933703852041) (lf 48933703852041)) (lf 17249018049) (lf 7896071238244798824472))) (node (node (node (lf 94568470126730) (lf 1080949679992553500) (lf 94568470126730) (lf 94568470126730)) (node (lf 12819243183) (lf 8486466154184659615816) (lf 12819243183) (lf 12819243183)) (node (lf 66526426882121) (lf 101165808025632) (lf 66526426882121) (lf 66526426882121)) (lf 3350935)) (node (node (lf 100615985504407) (lf 105564659515436) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015642742935) (lf 1117015860944126048) (lf 105015642742935) (lf 105015642742935)) (node (lf 61029942616135) (lf 101166479114282) (lf 61029942616135) (lf 61029942616135)) (lf 819738704125280280)) (node (node (lf 14966841503) (lf 8855446060660679245876) (lf 14966841503) (lf 14966841503)) (node (lf 141300197630113) (lf 828755799051681800) (lf 141300197630113) (lf 141300197630113)) (node (lf 132507057660081) (lf 122052770775128) (lf 132507057660081) (lf 132507057660081)) (lf 1080981567373705302)) (node (node (lf 15503515811) (lf 109958276907066) (lf 15503515811) (lf 15503515811)) (node (lf 5167996941) (lf 693636811892932630) (lf 5167996941) (lf 5167996941)) (lf 3293449) (lf 1026904284635693080)))) (node (node (node (node (lf 1597579) (lf 1026904285038542872) (lf 1597579) (lf 1597579)) (node (lf 101166882275464) (lf 15301640250) (lf 101166882275464) (lf 101166882275464)) (node (lf 14966972615) (lf 765694405930991638) (lf 14966972615) (lf 14966972615)) (lf 3408153)) (node (node (lf 1140957193) (lf 1026906483658948636) (lf 1140957193) (lf 1140957193)) (node (lf 11879686289) (lf 1026938369496236108) (lf 11879686289) (lf 11879686289)) (node (lf 12913153249393488019486) (lf 765702103586127908) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3342673)) (node (node (lf 12416393367) (lf 8855473077860397006892) (lf 12416393367) (lf 12416393367)) (node (lf 16711688377) (lf 136355548954736) (lf 16711688377) (lf 16711688377)) (node (lf 66527500755045) (lf 104465953521726) (lf 66527500755045) (lf 66527500755045)) (lf 1035913685262712860)) (node (node (lf 123705863938193) (lf 8855301946572114755638) (lf 123705863938193) (lf 123705863938193)) (node (lf 1630279) (lf 8191246156226359771144) (lf 1630279) (lf 1630279)) (lf 8121147447) (lf 8264843990133075312664))) (node (node (node (lf 1630343) (lf 8412490002516081475612) (lf 1630343) (lf 1630343)) (node (lf 26941055082509) (lf 12885524544) (lf 26941055082509) (lf 26941055082509)) (node (lf 132505178546321) (lf 891795196571336726) (lf 132505178546321) (lf 132505178546321)) (lf 3211559)) (node (node (lf 14026940553) (lf 123155772080156) (lf 14026940553) (lf 14026940553)) (node (lf 12282388627) (lf 15435874380) (lf 12282388627) (lf 12282388627)) (node (lf 141302345490641) (lf 792724799788285990) (lf 141302345490641) (lf 141302345490641)) (lf 3457383)) (node (node (lf 1279039888305635340) (lf 1008905279020417076) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 35738356211759) (lf 7453160220494521352200) (lf 35738356211759) (lf 35738356211759)) (node (lf 15906676909) (lf 1071978769453793374) (lf 15906676909) (lf 15906676909)) (lf 100064618446902)) (node (node (lf 11476967587) (lf 1116992771199696950) (lf 11476967587) (lf 11476967587)) (node (lf 8486430125394151096454) (lf 828752500785184780) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 141303956299961) (lf 8486313005409049673752))) (node (node (node (lf 1269899) (lf 8264961085922410414108) (lf 1269899) (lf 1269899)) (node (lf 8707709976289488437388) (lf 131954281152576) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 103367511405016791359471638) (lf 738678305724858400) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3424565)) (node (node (lf 1482899) (lf 8264952087519248678956) (lf 1482899) (lf 1482899)) (node (lf 65424633159703) (lf 1080981565830152278) (lf 65424633159703) (lf 65424633159703)) (node (lf 15504007331) (lf 936839987864404006) (lf 15504007331) (lf 15504007331)) (lf 3408249)) (node (node (lf 4228112407) (lf 109963242962996) (lf 4228112407) (lf 4228112407)) (node (lf 175926222913568) (lf 8781370829800298774536) (lf 175926222913568) (lf 175926222913568)) (node (lf 62129856913489) (lf 936857581124190278) (lf 62129856913489) (lf 62129856913489)) (lf 1035937874518523976)) (node (node (lf 15369281699) (lf 125356540198966) (lf 15369281699) (lf 15369281699)) (node (lf 12101532535098593320968) (lf 792710507210866700) (lf 12101532535098593320968) (lf 12101532535098593320968)) (lf 1157561459784024256) (lf 105563317338136))) (node (node (node (lf 1187979) (lf 864776895462899740) (lf 1187979) (lf 1187979)) (node (lf 16040452267) (lf 8486511190180933402696) (lf 16040452267) (lf 16040452267)) (node (lf 53332287234073) (lf 855771896036704288) (lf 53332287234073) (lf 53332287234073)) (lf 3522881)) (node (node (lf 118209782210711) (lf 9150485875051465343020) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651925158) (lf 136354475212896) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 108203214782563847118798918) (lf 891813893100847152) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 963853892201398296)) (node (node (lf 53330676293661) (lf 9150611980239078457396) (lf 53330676293661) (lf 53330676293661)) (node (lf 9445602264933595480224) (lf 765686710423339016) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 1085498367919390896) (lf 15033524320)) (node (node (lf 127005875298467) (lf 117653516156986) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436465223) (lf 828750302432985110) (lf 5436465223) (lf 5436465223)) (lf 3244301) (lf 1116976278525280280))))))
set_option maxRecDepth 524288 in
private def p25032 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b1636a86ca8d7f1b5435f46938daa1a4a35dc6d50d751aae37886aa8d871bc436246778cee1b0a35ac6770d691aa633b86a88d3f19dc34f46b38d661b3a360c6b30d811ac636686b08d4f1b3435346338d9a18ca31cc6ed0c71163e36c858e8d571b5c2c7449b8d56126a1a1c32502b609b41a14e07806a381a74ac5a70b813a4e2d485c49bbb01846ee422d80c208b2122c061048901de02e807687e3018c1f84201807a080211ac061046908be030822e84630184118423380c208ca1dfc03f077d040601d8100820f00ec083410980760422029c03900a5041601d8104820700ec081413580be04d21e0c03f07810f0e01f83c2877b00fc1de4db38b4e37ba6c1c38f1b65192601e8d8280e7052403942298c9208a2748c113030d38460b3803b02363842024c4bd07ae0122747c5d51d1b16a42e04e8b84ce02b41ac828c81df056c01a82dd01dd19d60598e1a80e7017405a8072878b00fc1e243818d6619d21bcc3810b9a0de2311c6eb0c453a2602a80a3047e00b40344e8780be05c473e4e8582ce026a741c3b508d9364e0308d929c0b08fc306c0a31c0907c601a81f080fb183403e4e818166388273fc0c50826026a73ec0c51cf7105404d4e79852e026a73bc299013539d621d85849ce71a0c2f74dc980623722738c31305fd39be11b828c8c1301f434a86089c0f09ac70346958dda1a52736c0c10359389e03e8e2701e139ae17b835480930124734ce410315399e06084cc9ccb0b743224e63805201b26e4c2911b92381a308c61100f9181e03e86070dd617bc0234da78976369a730c60700f9382e70581f08ca717cc3294e5f814e397601880489cb7043405382650c8938c61ac82909c1f12ec2194645806238c4359864503de003c0038e0e9c6300c42fb861b1c6119ce36686729c0301f4700818a8c9b1acc3264e5984f2156a120c1bf0481395e0df825a8d1b19dc3464da780fa10cc6d386069cab09e42bd427b80c209ea729cdc706bd09060308241046539462f985fe81df032c0774227864a089a727c27706a11bbe02c82268cdb1bbc33646058d3e19dc30246038c9a1acc3014e4d834e13326e3c6e10cf909ee0e2827b04691b8637186e08c1f183c03e466b85660b1a324c6491b8e0a322f6c35b0bda19aa725cdf5058939260d0837e9c8f0acc1624e4582de0d526c8c51f1b21387e05a8e1e9c87105c04d4e3f856638fa320c6db0c81390631885f38db617ca71fc2c51bd20ca271ec6f10cd538e618683549c47025c1aa4e03858a37de6fa85b88d170acc325cdf70b7117f637685fc8c7f380c14741bb80b200d40dd8e39045218fc376864a8c7b06841c1407580ba02e403a45e3806a38e2038c05d00e1178631e86450bc2178c2f7868b1c45182e305807c9c47388c02346878db61a1a71dc657051d38e60dd81f09c6f08945114e35861a0862719c0cb1c4938c6021800501dd38be034828d1c5b17f437686509c57018c714c41101353896712807c8c2f1b6c30b4e278c2e1b6c3054e258c1a36e407746578bc6195a711c009074d388602e80749c3f01740a480708c271bac30946278d9a189a70ec3e10739386e02e80729c331bac31e46258dda1892341c6eb0d05385e0b48e1584ee0d9c1a84e019c0218b2709c35504ee0e0a708c0cd0201186630c86cd0c85383e07780430c261bac2f74e0980c23822706c1a109951b1e37786c69c17191403e85e30c1d382613e82309c0f06ec0f74e05851a380e03e864f1c031bac3034dd781061b4e04283548b870c542e145e78bce1b4a334c1e71bad0d3e20f84c4869b0d3c04a834c8bd717ac3344de99bd219aa0e3c1c70392165a6ffc04b025137f607c83009bc7378c3354dfb856637e62dd8df7858e37d636f865d8dde19726f9c17706a237c604c84b2862316ac2eb83110b8937be2e985c08cf3070c01345ed8bda19e26f6c18306b937ae1ae82e30ccb19e432fc6f10cc9179632f835d0bca19f26f4c6f10cb5379e15882c69bcb01441f4462181da0b8a2f4c5e90c41378e37886dc9bc3068426646a18de21a82315c62b05571b8c32f429b85560a6c04d4ddf8042008c270422d84fa08b26eec27b045d376e2c8844d8baa1702221c443010e1132122c1bf048a08b26ecc2cf01a203a26ebc3171bab0cb416b4dd38236374606680e8956b2ad46e7cdcf0a3a14a455e4dcf958a147c55d4ab5956a2acc2918ab09b97372c5d383cb173937362ea85c89b9737045d483cf1735372631e8dc78dd6193a6e2c32f0ba1370e0438097035937061ea83c9174136fe01f83bf0b5a0ef26dec0390176048c0294dbb8012001400083ff0792115c1d280f10d1236e636686189b6f02340498026838707040e185969b6b16b4234803f08320efa6d9c03f08320ef26d8c423013536be2eb85c88d5b169c2e341b58dd61ab20d7c1b5010606ba6d6c415089536ae04a81b09b5310c43418da78dd61a5a6d2c2790ab1368e26185d09b4312fc2e84d9f88d611a42d68d9d882600fc1f08389077d366e01c841307ca0efa6ccc039017e0f9c0294d97866e17426cac3310ba1364e13f82309b2316e42738d8f8dbe1ade37786b69b1b10d421e809a9b17167423d85ba9b13167c2dd4d87851615b26c2c2b5067a0c9a6c1c1c504f608026c0c471085235f26bfc42b085e2ab26bec3a307b9) (q (ReplayFast.packedGroup 6 0x3eb65c6810f167135ee01c8b549ad306cc19881ac99cf024c040844499cb35a46728cdb09ee339a6b4cd7b1ace13e46b44d7b89f613f46bd474f8eb61bec0c1874e9f5713ec6014fa9807e00ec01c8c27171204346384fa7807a00ec15b83009f4b00ec01c8c29171604346394fa3807e00f47d0c4d70a313e7e2fa8689079a0e9400480448bc317840f84deb82b2056c6f546658cca0d7274cc1b904e207c2735c4311d321a6a326c0b300a518a66db83be8c4f10841df4603850239aa113c087010a156a007c3250476089c0968005001e180a113c6290c4e19343008227000e01a21a2c16304e60d12301c2630c05183e01981610c1d3e76040807f1f370e2c0134f998236040a2c1c3e9073915fe2bf85cb0b053e5e0cf85bc9f2b051c79646c38d86196a7c9c6df0d6e13927c8c5b10b2d37162ee8dc48b8716ac2e14f8f89a21392701c5b108d5161e29684e489cf3e3c35d84e70b0e162c7014f8f8cc21b9416485890b713e362608d6d092139262e785cb1c913e2e2d884669e4b134479285349f13151426a8534872f0e5c01346b98d721b420e6c5a703993e1e26884e71e3b3c7435e41e980ba018429f81e904b93e160f182549f0733dc5f3823b1a0d2f3611f8bcc9f03069c1c14f7f80a204a27bec53b0ba13dee36f8f798cba19aa7bbc6bb0cc13dc6198805d00be3dc2741c5ad1d053dd632e82c699431534359860e97af08f411c8bd697832f0411d8ca09ee713442734f7183420532310c5a50c413dbe18e831701d11b1629e825a8ce3089419585370d8a19c22f5c59f05c616ec2f586e88d9b00a40228e510d99382e2cf82b5058e382c1714f6d8b3e0ad419e8dea9ed7017402f814c9e670cbc7994f6980c6017c2494f678b5207362eb85c48397072c0e685969ecb01d419b8e1a9ec712cc04184489ec3032c7134b21814602b459041d78372075a7afc11101e53d760608f5b82d2026a7acc0c102d6026a1a5c27706ce0d2a547c52d0a522a3a7abc5230a4e147c5444f559af2338c27e8d629ea714a42758f519b1e16e27a7c46107213d1601d8f449e9b13442744f4b9df214da7a4c5690bce1b927a3c19f1b111aa635485f89e8b00fc2344c41987e310427c8c14997700a41fa806a8c0708ec30146ef84d232ea301c0690c061bba7a1c27706a53d06030827d0135389e0198e269e7f137479ec5af0b2d38b6716828e9e77107c1e14f2988323ca279cc2ab0cf93cde79b83829e4f069c7934f379d82133279ac4cf09cd3cce14e83829e630c7c6d74f2f83c60b5a796c0cf02693cae21185589e530e3c1df4f27899a13241c18ec106f93c9627286b90d913c8e2e985d09e4314ec2c24f1f8b8216442794f1d8cc60b1278dc5b108dd3c662ed82a70af93c5e2ee84c49e2b17642e84f138bb210ec2664f11865a1742337c66f055619aa787c49d09213c360d0837c9e1716c407c846a9e13173c783c5cd0af53c162ed82a707053c0e13e83509dff3bfc1634f0189b613640134eff8b1216ea6e3c1910995067e6e3835c8323067c0c8809a9dfb0acc1954efb837e08ba02dc05b00b23bca77cc6e10d913bde14e837a9deb1054220809a9de7134429c4e4584fa3912778c05d016a026a777c0b91c353b0e0618ec28d0b17f43424bdb8156027c0548bda9ddb0e9c73980469dd705ac0618e7a9dd312bc2474ee782da034c09a4ee5810e02142ab4ebb80d23aec0c340d781ae04d2771c11f02013ac6252848e9adb033c0b281410269356e1c484631d61355e6ad84010816355a6adcd6d07fe356a285c5050a16165a770c4e10b2d0e461c885969dbf0ddc1b785d09d97104c1df467382923b2a1a1c67306853b7615b82d69db7107c1e24ed988021a0276bc03b02e6026a76ac4c103653b4e1b585d09da3047c0744ecf82ea0402766c66506b53b2e08d81aa9d0b00ec7424ec98af215dc2e84ec7899e13a2762c09908893b0e26081b09d8309dc0bb8e7c9b6305dc6d84ebf897a10c275ec0cd02113aee2fe862e9d7307c400983a69cc7108c7314eb785f60bcc2cb4db1850a36c275ac3d7097a3974759ce41030d3ac620f83bc9d5f0acc1934ead88260ef2755c4bd030d3aa620984449d4f0a142ab4ea5810a020c1a8425184a609442e84ea3804a0e72750c02103d5036e06d8e9f83ba009a74ec38907893a6e0e181ea9d3317cc0234e97884239fe1c483be9cc70a142ac4259819a040212ac2590b9e0952730c5f30085396e1c4839c8b1f17ac2c742298476098c02c86f1000e08a2718c0c3035938be1c6859682bb05743404e0f850a0d4a705c65f0cb538162e985c89b93028c016823f0de1370606184449b6b040c181c5b105fd0bf617e85930605012601880488453098c11446f180aa38ba376c0551c091bae01a8e0a8dc709946e445e1806e178236dcdb508d5089e02c82268db3100470746d784ce38c236ac03f1cfd1b3e0a98e5a8d9b015473141bb84d606ea365c3d71b81011e0188046808700c4021404580620112096c057025907be01a81ee80db0154036412f80ae04ba1d3c037074d01a602a8068874b00dc1d243ab806e0eaa1d4c037075107ce01a81f281e300cc07840f3806603ca1f6c05b07d901ae02a806a8d231b8c34846b98dc61ae2352c6db0d4918ee36d863a8d031bac730467f8d0219fa331c6810cc5) (ReplayFast.packedGroup 6 0x12fc6b783c707a20f4c169803f0c2e174431c8f350122023c040803d00760dac1078cb7191e338c624802b014e04340a980430bde17d470c8633030e093c15685751af213f474c424f849e3e545f8813918b912fe07781d907a20f347b082d3097e1bac69781d309991bae7b080ef03b20f4425f863907a600fc01e803b1e6a323c6718c491a2a029c08681530d9e099473282d9180a354231cc4c103a634da275c1d505963ddc27544bf85a60d841e383ab8c2e17421b0c3d104870f4c1e68d6e83b303bc01f8ce71ec203bc1d582d3078e023c01f803d0076130425f8d251876336464280a7021a054c6b186170ba2076468682650d9e399416c8d4306c2383c2be85171aca13e42b0878883b300fc1b5820f196600ac01f803d19b2024404080430bde17c470c863903b20ab42ba8d6509f23a620ecc1b9046e090c0ec8cfb0a42178e13585e2897f03bc01f8f3501de0f6c7b083ab09820b4c1e3803f190e12fc30b85d10dd630146a346eb807600fc61f8153021a029c01e8faf19b9185e0498081191a111a25fc03b007e30fc0a9810d014e00f466e809301020b643678d0f088e00fc01d8c3f007a33742ba8d6b04e219121d5c03f07550b4e01f82d3074212fc1d5cd6107b6359a1d0c03f19cd0b4e1e683d307a235dc25f8d6e81df00fc01c80ef1b962e8401f80391b962eb401f80391b960f245d441d3824a0054169814b01d103be7b08b9f007600e426080ef025235ec38840ef9ec22e7c26084bf0d820f1c049808f010200fc01e803b0072005422381d307420f3c59e8b6d16b23ef40878c8d165203bc2ba8517174613e438480e30e3e04e409a8b4881df00e401f8da109822d64047801507563ee40778b49028e04d2077c0a1007200fc01d8b3d02a600f45b68091011e04e40c386310c2e03bc1a88b94875700f47d843a1878e12fc1d080810126111c01c8fbd16590e8601e803916e2074c01f803917420f1c0408093088e32346d08055098200ec01c802f168a2d7422b810f02a602841d58575176609c420684fd07410eae01c803b168a115c5c283ab0dd62dfc11d84a50e491bae0488017045d0eae01c84c116ba00ec5a28457011e0cdc7ca8b4d0272129438e43a19c4e002c00883aa83a700e425f8081078e024c2238fbd165600641ce8bad097e3efc16984c100722d6c050803b1682054c047801503a608dc19b8f9501d22d2c08581391d7600b40f28b6483a700f401c8b6f007e2e7427d84c116b6028402a803b1682054c1d08b810aea145c5d7820f0e4e1cd4138840d16ca074c37543a1807a00e45b7803f173a13ec050805500762d040a98091002e09941d0823b045e2df21d0c55d005e1c9c31f8eed07413efe1e38c8d0ba13ef60408f6500ea3eee29e85d0970300fc01c8b809f730b5400a8da106623ede18e80e897032e145c083cf17053e8e2cf8bb19bee379a5d5c23d16e92e7e01c803f173e2eac1e78bb087430e843924f618d821df26aec6df0cba379a673cce707ae0f646b14ce79aba0f6c6af400b8d121a1c6dc860b001603c2360c4b50d81336e00a85db0ba23c4419880e88d833d843608cdb1f460f1c01c8ce7174d3ed626b84f29f6716442364fb18072086a7d7c26f1cc93e8e23e847f0e1e038c24b8722980f1de42d68c069ec3336c1e3803f1ec23e8c1ed8ce71ab93e8e1e38093010200fc2228d5e9ec30f441e383d30126020466d84451add146e32e82ca8a2f146c2c885169e6b3cd41ed83d11a513cd669283d31a7133861e38ce699b700fc01c8cdb19c22e241eb8d2499c333841ec83d719b600fc6b1445b8b1a162422d4eed8b5a3e8a670ccdb0d8200fc01c8ce108fa11fc25e870f024a2d62670ccdb007200fc5ce4cdb879a0f2c1e480391759323600c853b0739182630483ec989b0e1c1f64c3d82b23d82602c091011e0d841a94b8f899e13925a1cf7b0b79004e0ea84ea800f004c0038eec8e9f17bc34183a48d0b1a1403547018a7e1742360c7010d821d3c7d7803f00722eac1e68d608e9f1b042128c471f6a1c04047808100761bec5c7831f062a06cc3a7873d180a32340768b43180e1d5a380c6c1084a3ed46238c3d0b521c02623c03f00720fa2621cf1d1e69194e01f8039175e13f45ce428f8ca60a3a360cfaf0d8130f66038700983300f401d803916de305c0868c648e031c0460c877108fe1d5a60cc47508f21d6a380c7010df611c437f4c07807e00ec2364b438126023c2d484b28d833ec418f803d0d82338401d8c471f662d0c7d88091011e02047da81b3191a043418a86f705ba0d4c6a746c19f663ec401d8cdb18863edc1908b43007600fc61e83d1011e02040d98c07014e044c01d803f187a00f460c85b50126020472e8c4d0bee13ec36084490aba14c27dbc31f1f61336e7d8831f1f66115c5a181111f623ed418a803f011e00f466d80910dee0b741a98d449f6b0c847d84b43807e00ec01c8bab1686115c5cf4fb3807600fc234877a9f633ebc01d803f08d200f469b8d27185a332c22b85c70b4e1dd427d8d3c9f5f024c047803f007612cc2d4846c971f024c04780810076042c5c78fb10222044c6168faf17fd3ec65c7810b0126023c040803b1a6e30ac0868c751f5f06cc2eb8e9309652e3e0858093011e020401c8d7b0366175c74984b3171d35ee6bd803b0072))) (q (ReplayFast.packedGroup 6 0x166c4f25005805e1d6e3aa84950eb525a624a8968a0070df4107837ea00314bc4ac4fff890211cc23e87e29a9b01fc04481b31ed529ce6a6847b090629ca6a6c7e508ee200a640cfff1a9a12f46404fff897212dc63e4ffd98fe352c25d8d4e9ff7136c0e74ff9892a1fca7fbc275045d3fd620d8ff09fe712545644ff187160fc2719c0331c653fbe19086ac9fdb16bc0fe8feb89ae14527f4c53b1e453f9e28c85151fcb10841de4fe3840e145a6facdf505952aa62a1857c91472aa424b849511452aa6554849911713f8624b88d29fbf071c14c82169fbb16bc26f85969fb70ac46fc42c988ee2b2a155c2ab05913f666c785b69faf0e2c1ce4fd589b6077c2794aad8b5a165a552cfcd1e99229e55288a7092a22f2552c499092e2ab245ac8b5113f125424b889e916b2a9424c88b49fa716bc37948a991522abc24c88be9153125424b88a892c72bbc24a8ab6909b212c4b184991099212e24a84971095213e4b28499109d3ebe29d8fae9fa315fc28b820b07d13d467a88f8e9b2310ec2bf44ff8746149c23b85bb0dca1afc27f46ab899e166c6c845a38562168c3554fcf854e0dea7e6cf770595395672a85849cb339642c24fcb8b5e0c027e4c5a91bdd3d8e2d78f629f8f02540d54fc583aa392e7258d889f87174c2e14e77855239da7e0c5ad076a119a7dfc1d5099e13a61588f1d09d13ef60d384c89f7307547d8c2b105893ebe2e9857a9f3f3ed428b82030afd3e6621d857a9f270a1c12b4f65882213127b1c1fd0a313d861508ef89ebb19d412f4f5788220fc27a3c43b1cc93cd615085849e3716b42894efd871e10641f84ef983ca095a725c2b11c952c1658284689ac30cbc6b0451b8a3616ea776c06307163b8e06e80269beb37d42de4ed38a5214b44ad4ec38a5214b444d4ebb81b2009a75ac09706a53ace0bf87a49d5f0c3417e4ead819e03a274ccd6d09913a4619e8f468ec700bc3b14e7582de0d42735c5d50ba1394e72985ba9ccb17642624e6183fa145a6f4cde91d5d2a462cd8a911f11341620e855698d30a7467147279a0231a425d8d048a37146c36f46cb8e4e1b2a70cc0fd1e35383e79c835e9bbb17642654dcb9d7a04a26bdc0950365359e77e8de91c8d1b261d184fe8a731b2429c4d61853a097a6aec663058d34566ae8d889a1f05fc7a34cfb82ca026a673c52715d11cb6017872c99c7079412f462b8c560b2a670c3e30435337613f8556988714746214cb7815639aa007c267001d32ce0508eba991b02ac75a404981560122378c0a30de107be28f81ee97af02ac7cf4bc197ae2f0261fc0a71d21301620a8f628453028c11446e381521b8a121c02d04852a3e28f8a8e84ef09dc7ae4b9f8bb239d236cc0af0db11b5e05686d69737059c7cc460382e6180a590c0a916412e1605c8f6484fb05ac761424584fa09120f4c33303d12e062ea8e92969b13f40034b4980ae016477e4b2d86763922594c3210b912c167c58e1095233be42dd4a878b2a14623f4c0a9000d178605c8070800f001c2f047758b42167458c47718a5614942978b048e6b2a4c2a28a948e631fbc29187e88e4f0d846e546cb86c22ea43658bac86c30d8467347258a3a14ac2948a908e3f2a2c7ab8a8681e71864079471d82e23cb2379c5971c5e1bae26f80268ce70e2475645818bb61602322c1c51bb918ee0b380b50ce518e619b85ff8bb23eea2aac0cd05d23b8a2a9c1bd040112fe2a980990aa90eae0d68dc5035507be2cd84cf1f2616e20ebc23f037209946e483ab06ae17fc31d864103ae07bc16182d906450eae11f806887430a2c1af4373841e13ca16fc15f1f5d010e053804285a73984318424f807e00f42d68518808704347598042848708fc03641d986e63b4a0e9c2251b0903be2ce85ba805f076401d824305a60f4c1e88c49078e03bc1d08243049e338416983d307a20b7c24e8f451a2a185c0e9802f1b46043464742df807a338a169c243007e00f41698cd907b63372169c243007e00ec1698c3b07b630fa169c3a1048600fc1698d0d07b6343a169c0ef0486093c670849d078e00fc1698111021a32140e986171b450b4e1328243015203bc0b0824f19c212747a286451cca0b6416f82db05a60f6c22a86ff06420c6c3bc864b0e610b4e1e3803f1a86074c1d58091011e17741a9402f881600bc0b084590de602a413286811c4e17bc0028042849f12fc121c03f007218e467080ef007e00e41218b9d00762d0422c803d16de12740e98f45078e2eb427d87750c2e145c2e885710baa0b4a121c0ef093a074c7a283c70c2e093c01f803b00722cf45d085d108aa17542ec824283a717340e984c88d8317742e8836d09910e8607783a103b200fc3608f350b9a12741e380930102074c26484448d83173424e8f45078e024c040803f007600e436081d30992112c2ba86eb173a2cf45ac845509721dc2375c03d007e145c24e8f45007600e43758b4116de194c22c87748dd700e422983cf0ee212e45ae46c1807e00e431ccb89171a0f3c5c844bf807e3cd21d0c1d9078e024c0408ec9088d0b4e077849d1e8a00ec01c824f16822eb422c8242849f03bc229877a84871ddc297877883b300fc01c81d90d96090c1d08b9a84870f3c1e88ba883b3076412183a083b300fc01c8dcb175903be3608f6101de07641e683d307a2) (q (ReplayFast.packedGroup 6 0x119a714c16500be030c71446078062181a73dc0bf007205dc73d50e5880a0e1c1d250e38972055c61f4c11821a3042870ccc905ba347286fc59d1bf543762a190caa1b7074410e50d9892e1df286bc39b03de1e1a86ac1d104351dbe3b7877c8e37125c24a871a9c830acc194476f892a1dba0c2c0a7030a390402250d3863a04a2002c00501e1434601e803b0b2a164418050cf8a7a176c151857ca19b386c12f4fa78b5e3e9a865c03f007a145a861c1cb046931a61978c6897af0ffc5eb4407893a101a825c32d209538362ee8e0c8487028c12150bb8a7e42ea5cdc0cd1735075e04f81d69c4b00cc7124deb82a237aa793c5dd1e4d002e019800a987b015c61e4e0f9c1e19aa797c3331e5d42c67ea83969f670ccc2e84f618186390a784c53b09e5067e0cf85b89e0f2194765c4991375396613c8f589a6f39642bd406f81ce01ba696c0fd1f651d9607e846d214211aa3adc5cd0b091c0e69b84591a4903d607a8300828f0a642a8857e80df14ec7ea8147066e07941508f611f6a13cc12f806109b201bc78a8ecb002a3b8a2b9c4d7049f16bc0fe8fe6801f028c00741478a76051c12785730bb215f42a78f068ae714ec1cc81471faa430c2b990bf1dc515ce03f90bd0b9a423a127c24f028e14ec2ec8585087215f47ea83990ab6022c0488ee2849f051c29d8fd5049e1734858424f8a76430c85e900507323b8a0a3c53b0552051c7da84d7073238840ef82110406083c2b985cd049e03740a58db7099a15d4804424f84ea093c85f80dd01c63b8c7768db7088a0ef43658d2d14e61d92127c24f213d1bf6381847d09021bf2381c70309061d722b9c53b028e3ed40ef8399054e3c5485e85d10ae600fc771414784ea051c3ad84db03be07d415e81ce8eb714ec3ad839901ba36dc783cff119d23c523adc14704ea0a6415482a70732432c1df84451e1242f406e80e300a61b2c3ad908d1e0e009a865c399011a024c8468f0701260e640468ee29e13156c2228f089e0f136c0ef81f5039d051e865853b1e0e3c540ef839901ba051c6db8ff109253c1e86582a7217e077c14c82a90a760e640718ee3011a35342ad84451e0d432e14c82a9054e14ec27984db0402038c1918053043943262868596a18f16c407c846ca18b05dc1a84d2d9a72349467a8be5171a34b4664840507a613ec04f826b000d430e19885db0ba13ba624784931dd205c404d50c18b5e146285fc02f0ecd42f60718d4ca177136c0f084f2a173154411a45738a763b242b98f9ea16f02146bd509f9ed23b8a834d09f14c13e6e1208235010a026413f84450afd1dd63ba9068852b097412f8295046933b615b8f3e99d3051c2494c99894a1242361ccaf17ce08f467b45378d8614da5e6cce9179a3262652c2270afd32760318f9a97a317342be4bc5978a33b45ee823d19492f165e28239047e2f425e2cbc50476327285ad08d1f2142ce20a84b284eb09d41185009a0be4022812c083204942c684782270af942be113908ea15b32b45f2823f1a0542ae0b68102a15305b406981009aaf0a8c12f4407880e355a853c30105fe42960b981028bcb1794162500da01a124a851c2850ab5428620f83bea127424c495509f945a0cf44f6509d856e3e426dacdb505f93b2e6db8027088a024484446279d96189c2bf50998266426484dd01b09254266247849107e204cc6db413182621242367cc2b171a340c66486cf18e9423e2c2908f0af9425e2d7908d0b2d425619e8a269fff0e248484a739ffe29ca849cb1d044a28b2848c2b90576009a846c2bd211941b601e809120d9423e20b8444a11b0afc013508b882a1112844c55b0afd421e0a28492991b044c64650859a3612f46375083947e125452650818b6241fe15f85969bfb16c46fe507d81f20bf283dcd1d1a060d6463a5079867a1f4a83bc0d10b2d41d60438097036541ce15f82fea0e305ac259506f85660ac44c9506d8076023c1a882fca0d701bc0a650698b362b72833c4a9098d41960cd8f12a0c728d423b8a429eff03e41898f7ea0c3107c1f448fb8d6e3e3a3d6c7ad11f6120c3d847ad88ee11ec3d6505f8b5a145282ec46d1d9e119a2c3c4d10b0d416e2ce8ae4a0b3167c4f550578a3e14a44c1505598ee341c1ac8d1ea0a702140418352a0a30e241e0495d931614ac4ae453589a214d2827c053043d2c562908b14a09b10ec1f4504b862e3c12824c5dd0a823c42823c0ed1855411674f82d68d9315143645043924e07544c550418b4e113281fc81108f62b2a81ec4730902201281dc5db05360e0a375c4dd0dd5405626f90149f9f3f7401346f38b5a1bca7a6c5db1f9d13a60ea84e89e3b3c747a643af8b5e07f426e83af0a3140e618e8f04a06f03b46245035855210fc2bf4d8f8b6e363c7b946b180fa1ac424f501da03a2bf2819c1d5205140c619085c6a05f134429b4f8783aa3e1a79ccded1e720b1a30fc65d0c3d40b67eb8492a05738bc1ce50298562310a813c0870965409604b8444a047030c0d99021812e112280fc3150b8d15a61458568a03b151457a501b88360fc280cc3f10925405e1da83e8a02b07dc28c50118b5e4042809c53b1f6940461da85189e7b135c79e4f4b9e9616e2807c2b10b3e0b826cfce111b3d403620d84b2a01700bc37d4d779ade323c25d8d76a0130ef428b50078b3e) (ReplayFast.packedGroup 6 0xd5c25a837f06d63b241e3839b0452150411b80690c0218cc0c4815502a62cea114c10d0c4903260bc85dd0662400c09681790bba1334264841501420d5c25a8365040a0c9414682370a7a0924064818900f2054c753822900521bc2114cb35167e08a45a340c9849208dc19280a10c5e17f4064806904c609940148b66851b13c40f58025073a09367898540819318d432b8325014239ba021c0a122323c9c0c6812d02f2042c2ee84c9099a04f41ab84b5008608dc1978dc501922cc412682d509160c941bf80e902ee006c00a80cf1b1a2cbc1308151051a0b4e0c486330ca90326050802d00d218043198189029e05447968b2e80874464793818d025a010c0648b30825b3eb4089810d1855010e096818d1e4e17740bc84c9099a04f488c84b500860d5c01682d3047a042c20a913306d60cb4074871d00422cbc7fb815116d22dda021c4b506ae028488c813d02f2177426684c91e4e0634096802d05a608f4021839b1e2619cc086810f171a07662a081d88ce7042c3128b3516720c5c07480211fed18961ab811318560d940238c350bea05545b242d381421c4c38a80691d821804319818902aa054c59d8113186904b60c68f27027a44641ab84b5064a2df40bc9119031a042c2ee84c901920e0c1bc832d02ee03a40109125043e41dc14082f906a903260c6810b05aa03a4067913b0925010e0bc80a122323c9c0c6810b0bba13342648415027a0d5c25a83c70192010c1c48dbf0ce60c943128153031204b431782d30bfa3a245984625896a0f1c1c48dbf0c4a042c5a0848316720b4c598823f1d1e2112312c10b022604346158b7905a62cc2192c3250226043461143258e162cda169c2d51bb2070c8928596825b0d5c05081890c5e17f40bc810b07060de45b4832d01d22d2c01090771756449459840c9878e042c20a80a106ae44cc1b582d3065a03a438e802101922cbc0a881890c5e18940968b691fee2ddc1928b8689db1894097404389da0f1c2ee817909920d5c25a80430b9e0e0c2458b7d96f22cc6598811318212de60508e891b92180403c8b658c660622021c10b01420d5c788871d01d22cbc0108151031218d432b823317ee010a276c4ed021a1c2e0878b8280871c2c01481130086307a598cb65021e2cc25b4c0290226010c615470b96fa2de41e78b7e8e0b008407443a7882a44720c6c18d227605e41d344ed98462cdc1e88c2089170b542788fb6874f1774264871d09250bbe0148068831b17740bc84c900ca44dc266818d082a0cc489985d11c920e0c177853d088e02140b88e3885df05e42ee84cd031a0cc42e886171ee2037407382ef09e23a8c17b42ef8bba05e42648065226e13340c68415066205c489985d11c920e0c7b891190c2e0bbc140821a85df3bd41aa854105de0b9c2768596836f032c078418da2760d5c25a813d0142063431885f31e4e05e42ee84cd2232019402a83c7072a0e6c1f0912d21a612d41ab818d0c621a941e3913102f23c4c31a86570c821a1c31685dd0992133489e8f71226e05c41d3870d0e1620847718d8d036e09845ce848b0a3e07c4414829103f60a5c5b443a79ee20cc425a83c7226205e42ee84cd087a13241d387070e0a3b8c6c68261173a122c291881d052e07dc28b8db106fd2e765a08b9d174a054c2028680874f14a428e848b173a0e9c5d2513d8f421e9c2948f310f5144c65a28bad22622e8289dc5dd02f210442665139a0ee03a27cac0cb025d3c9e2ee8179099213347ca84111e4d3e560ba80cd023e44e2793c5dd099205d4066803b1d623da424981031f2a3c9a5d5c02d1d122eac0345139894a040a89bc331029944d60e5822e97ef08ec131828c9697072c1164b2f965e2d2c0868bf685a70d8c899418b85a6062a7dbc39d00463eda1b5c36b22673b240628446800f13ec003513188ae121a897c3e10ce53b460668ed0874f0e1c20283a6a25b00a40224b2f8226043c597512b8106025c223441188223fc2478c3eb091d0ca615a832891c3238433588f0826b05c409a512982ea041a17bc027073207aa178c2f705e20de288cc1790bba4464893c0bf09992ef602c80571779449627781eaa247008c1ce5121873a14ce0128023058238ba114c5330451447e1318290a23317740bc9119099a038c18e84c9082a0f9c01c911f06f23da438e8db10926111c8858fd6a23f10541f3911d854e111a88dccc305ba346288ccd990999407e2d5901ea22f22dc3d18183110d445605d816703653ff62ea84cc9d5702bc7554c8199023ff2855c0d32155444e05d81b2883310641c783c4a22344440c1817f0f3944463eb817d1101443e8878a4d0fbe05f4447510fa21e22fc0bd881aa21f060c0bf87aa9d7f0f2475f510d89263fd4248510b8a763c62884c64d042d441e18e8f4ca20b047c881c0cd02093d960b98106894f129c7b2848ea20303e4094428f81520a3c023503983320cc481c50ff887e013c1f450fd8a9e14522e3c5a90b8d43ee1c48ebaa1f3145c1f2821ea1ef033418050f58726165a879c4dd077214621c9c49109260e4c80d50f18b2611aa35cc5670d721392877c19321db0d241bc4307865a0c1a875c1fd043143a615385db202616142be84170ab6089c141821904360c741f38052860f0c1c76e50e789fa13e469447e984ca1fa2775ceeb0826)))) (q (q (ReplayFast.packedGroup 6 0x16b423651939b6a0402098c4b1026130361b58254976f105c1978f4d1e0a030c6774b7996f216125dacc0d176a2eda36dc4a519323ac41c58ee70db542168428d1c9b3f13146cf84c8a323135c556518f818206ca8c6c46d019a41728c5c5a920610b9607682e4a31303b430f518798c2304c0868b6aa303085c8bfc281040143462eb832d06320b5c2c985c4a1470e74011838d0712119c2368175023e04042aa8f90a077068c7724cdb806600c408b46d78536176c64f42d385a61b5a00cc28502ee00641aa42e78a5614a454d401980324604142817722fe461c19880cf00be108c66d915d0bba46142d786eb0b2e0b9c772c2a50705336e142817722fe461c19880cf0032460402f84231dca0a1481d82e70ab61bac7c84019a30e00fc01c8019050a108c2ab90a319b615bc29d8582a14700fc01e8177050a108c1aa830f21a243048515187850a43128c2c4232145460e0a98186a30305dc1428db100be45fe89b8350872f0afc15e83969fff377c0744c1d807e3ffa606c065176a303411f8c1ca2fb019411d8bcc9f8f02147e3517b816a01c28bcc12105f9307e20584b908a60e9460f8486a2ef0cf451a474fa27a0ffc3a7517580fe02240d84dfd83ea37f28a4d1491d5d37fe0d18dfea2e712ac263841308d13f3e15b8ced1f9d3eee1978fba8c3f045430f8de6962b0e441e04b0d9f8627523b8d10f035e31d225dc4bb0ee22c34296852716052c363b88b15161945c62548130962b138c3b88b14a2df0cf40bd819ea2db176c29e82a30b093e5e0bd8f96a2d70ed473051698b7a04542f486e6a2cf13741dc851286170adc1858dfc97bf120c69c4bd38666078c3174bc7804603a2547ca8f17be2f1c11c8bd2a2cb172c2e7837a8e27059438951639b8612ca786c5dd06623c328b0c05504c608ec31f515f8a7a111a35cc51d099e1ae26d6c0c51b592d560968b54a2bb05dc2594f5b8a7e07947da4ed98802058c3404cef850a3d6a653c0391dc5327e198837e951f2a3c677823d194d2a3e11f823b193d1c9613c857505591c7e0578ed889771c7c5478725152d128e25d84a2a2b70e241de513d879a44f275cc26507fe0f2c27d913b0d361a1c3208eb8a2b30ffc0a9810f0792115c8ac800d1c4d456608783c922b1451620e8279228945660a984570015390e0628e42a2af14242888596a193141c8644da782ae369a8aac40304e6182a721c2791c85454e053915182260112005c00b074903ce16e80f303e54536134914c8c3b187434683a8a29f11641d4514d8ac20a428a5c17302113a160608e84a293082c1bc514781aa165a6d3c4011b4d451601c80bd0135450e7178026a28305d4081513f805644f60558046a27702c42b284328d6702c413883cd0bd91a76359869c9c8319bc7204e8b9d160b4e1ac815505a544c61258074a24b0aa42c280bf044138e629e82a11c71447652d8a25067a279288cc9df14aa0cf450f50e991ee23b419e88f2a0f31f3483c87de981f154c1104b5598ea2d540888bfe977304b46374bb5976a08f411c8bb8976b2ed411d8c0ea1a703fc701500382ce040a136c05904d91b3604f86cc9f273e4c12e4e279c4e002c00883a49653174c5944a119422272c19e8a4290bb26cc24c885c9fb3105481284b29bc72a1424a8a7090b3268424c88589b1307f410f46c5803a07ac7c986c49b0b36246f18d849f6f079c8094c698a7e31a27c9c01d1f251b1619b86c49f5b039c0d64f118bba3c427c9c2a103d538962e68d4c84db09b47124ba3854215f2146c22505191b1602e80610d892d8e29d90e8964f13ec5d14b258aae145a591cb2516c62c8c11c8b2696c708ec11e8b62950f164c54346478cee191a7a5c08b01120d42793c08b011a156a77bc139030d2dd600f839c88bf1a3422f4b61865e3bda28cc1fd0a32165417f4b25964a2d8411f8b749e47023404585571b66156a76ec5cd0b9e3cd2739c02500460b026aec0bf00a51af629e8f228b133e3c7a886bd0b12357209ac493026a123a737cfd91f1d21c624a849910e1396612e80b71c3538e619981e304ad37de05d80529bb312942624dc98a3e20a26d4d05712f6148c4be4cb7826e1a12610c59f1bee3ec260fc6830d45304673990e49757068426441f183da086a0dcc1b904ca07c25d2cda921c9168e26785a28d0b029487283f50d092e761fa8cb6833f167c0cf4b7f8a4620823e0c7c103aa208a5bec29903f2087a5bcc70b0af52dde2a88f6096d316bc1824b67844a0caa5b2cccd185e0b7468f4b4d89aa15142918f4a96970c5c7a64b3f867a36141ad82231f252cde83b8026966b124c38e848e89cf0754273479f8fea12643cf4b2f83ca1c5629f84f28e2702ec0d6470b88463962378c53b0af51b2610c821b00a20c8a339c5250d9101f601880a904c601f232ac4231d4d18d606784908c5f0c2476e41f384de07ca312c11d1b3118062d6901521e6009a2f6c40d1699122e04f804688bf0554057861086d709fc11a436588260f0a146cd85067a17b2114c30d21d506362c6845e8313131406184c8819300ac022404382f217741ab84b500ca446409e84c91e4e0634096804301ce0cc489b85d1091a0324598818906ca2de4192418981424464793818d027a010c07381790bba0cc42e884c900ca44dc24680c9166200b4266812d082a) (q (ReplayFast.packedGroup 6 0xc6c2b58017073607ac1078d4f0edd15ae1cd870301c60b2c13e831b064215ac38b872309321db238bc59f0b721b7c32e8de70e2e1264397456b807e00f401c821b07d20a1c212856b0e4212643b5456b807e00f439c8de70cc2179c2b585430a2e1cfc3c287478a461e0239fc5290a3a1e2a39cc7370a521cca38dc1ef0f051c0e071803f00720fa421d871b0ef90b2e071871884fb1d1c388827d011e020401d80390252038c0d8427d859600e401d90bf02521dec0cd803f007600e413e846885970b2c0728738859740ec01c803b217e04a40cd8179007e0b2c6938c2d0e7e1c0a616c03f0076309c61584531859349e01f803904fb09f41f4473f8ea605e439f803d0e8e00fc01c845708aa2e246618d2704fa348c05582de8e7f00fc01d867d23a23092165c753007a00e419d82ca8e331c6424c873ea07740ec3ca474982ae061a3a3d03b0f2a00ec01c8b550122023c01e803b0e8e0b641a9874921c230aa3a4c091011e1d1c16c8353007205e43a9803d0e9204445c382dd16d51d1e83687469edb17647aa47499eda1d22165c35d0cf6197486d82caa0d741ac01f803d22360b7422b8cc8a0d700ec8358c2508ae3472835c03f007a00ec88d8c32a07737343b7501d8b3e3d227aac53d1f6538ce01f803d1ea9389e2a285669b3711646254d739a8a30d267dc4cf0a3a1392649c19d20d52f562ce859f0e81068e18e903a8303068c1c141198302394c0548118979b008c00a80db0c5d2efe13d825695e3017c67d47278e4e2f8c0588bd48e4f028c0528d008d3b17742644627992612f46b9400d841a003471383e307120efc043811d00a500361f18389040e0034105869d1c4e192482890a1077e366c74b86270132025c10080e308d60d542d4812322e63a8c33a90bb0e4e244c3618be9203a465c578852715291c9e1bc8c810e4e43a48be8bcd04722efa713c69d00720e2428880d9038e3da4013469d87c60e24029807f010e36fc1df850903ee2cda006c3e3001a014c1f1838903fa41448508f0a801b0e241f1803900fe021c84683bf077a14247c8400b9c4e0034005405780ae38ca30ec61d01e11536219869d0a9946e620683a88a9b100c13485630a9918162ce91b880db0ff41fa84310c0a01b26a7c53d173d35166a2845908aa350a6a2cd4508ae353a8e9c27b04b5474622b8d188867100c2b1843284db057c1364c95824e34ca633cc95190e13f463351cf899a05ac2624b4d8b362d32063c1a5018d3246241847710151f464fc84830fa131960888c909557044463248bb9dfa123a452c8bb114a125c55551cd883a0fc20aec05702b9472e22a81b6a39305bc06b487b813e17b240ac81510f5322e8e48c8b096e35da59bc039166d472625c8d7694cf299c24c8894a38f12ec69c51c596322c7c28e8b10a3872484493851d123547061a68d1a8897031422551bf889e29cc54184750fdd29ee539880d14f611fc56751af88a6115461950fb8b26165428a4ba38b9a173c5d14b8f8a422e3a46dc33711b50c9e2e685cf05420c9c2be4f398b5246ba193c3370b9a07941934e3d867a3ce271dd0c71e160e2485048a1a1f6431a30dc49511410ca60f282a10afa0c9e85d8f211dde3032132c59f067a0ad470582c70c96196c32e865f1c7a19ec807832906ba0d6c1328deb0196043c05680f1064e186c2918e3aa37b12b48695157a026135c1cc8effa0ee19e2769c1db004d205640a888e948f071c8ab81fd05811b860c481ab099119f61ae867b0cfa19743708efe9403173474c8a4690e321c4500849710d9291e19b88a8942b285424b88789177125424c88ba92bb0cf419440f382be03ca45cced312b9205619e88688fb31f6452388b902f62052761c59308d93a6664c84a51d3118662c990c28bc73b0c462432786520c9c0db86190bc5452e06a914aa37716542c981cb04f60dac28a51b98b3e272a77bc1511ded33be0618cee9bff0c746ff514f8816453a8acc0af22b12fde0518bf680fb016403e4e5d8152397276ac16b1da942660109098801f056c0074c4d880a313289fc3d9227d3ef62ee8fbc975717745d54fbb8bb63eea8b3c5ad22cd451603191448e4b03143924dd1823a3742896c09f2259122e014848aa22b048488a50f38b5a43ca66ec41d19b943be18790ee8eeb16d43ba4d578a7a355a5dec055177946de01c86789f3706fc7cd42958a7a0a528dac59d09fd012608980489aaf0cbc6ab4fdd857a3f727cfc53b1f3d303e607821e9d530f847544ef781423bda0dbc159036d064e0c98378a367049c6ae42ef84760bba116c1bf045938b60b78f4099430d8c1b485d084ff09fc77d4069814638b4034416382c632828d8c4370a76153c1d98f9e9d6717542624b158b22165458a4e1d81ba1baa444c3891c391f663ec817d030622223ecceb30fb146be8518e92a35b14f46cb51ab867a468a8b4c0ed22d146a619882a5033a0e0a5dbd0cf176e45b28d3ce9d07d1458e0b59162a34b0cdc35e45c58baa17128d1c2b50c41468606681029e6f17741988f371e193d267a485b8a33f108c2ab519d83fa3aba8cdc3211b994666208848e99df105c677504788f6411a169c0ad05a53be629f832f053a3be267cc189088e1312621c1d518852fa667c8be9047634228cbcb19163e151458e4b9398f230c40868b92a32b) (ReplayFast.packedGroup 6 0x317c0888bf88f272cc45a7479195161f9c23d8a748f1b269424a89a08f170c946364665867a060c33291a28f130acc71e478794da1254540408f811e29fa3c2c955092a254a3c1c21d04321e0605e8052812302444fd45158ece14520ecc09503b1061601481848e530a94394477d835213323bcc0b700e1001e0038efe8eef001c5784773800e228233cc0070cf11dbe0038ed28edb001c75d476b800e455a3b3c0071c391d8e0038cee8ec3001c716475f800e3cda3abc00716f11d560038bb68ea7001c73b4397800e0e5a375c0070dd51bce00386f28e8f001c7e746d7800e1b5a3a2c0071c551d0600391428e7b001c7214737800e425a396c0071e011ca60038e7885ef001c17b4601800e1802391c00716ed1c860038f608e33001c7144711800e3baa385c0070e151c3e00390b08e1b001c84f4709800e3ba2383c00719391bfe00390b48df7001c77146f7800e424237ac007211919ce0038e9e8ca7001c7e94617800e3bb22f5c0071eb1126e0038f4084ef001c13b444b800e3bc20c8c0070321109e0038ef481b7001c06d431f800e36c216dc0071d810a6e0038e8684fb001c73e426f800e0a6a04dc007013509460038d8c804f001c01341d9800e025c8958dc6825f0ad44ae833d0bd637ac1ae80cb027604bc311849a81272f4c4d3409193ea14a44fc408f892a29a2040c0072089019e8df8a7a807f0c741bc403d82ca05040d540398bb23e6200cd1470205001e13e8007063e09f46d78006802f1354339401588f6437a003c00704fa005400c829d054e0e6c0ec4015800e0e6c00c827d053a00f401c8017002a1aaa017c5dd1bc100560738014800f09f400a8007034217741988019012644cc26640078ec609f4329877d000e0c5c186802f20161cb439e803b89023452003c6530e2200bc00c809304fa0a9c225877d0ec2001c1b380671f49001e3be87630902005401e803b05fa1cf42cf8007184a330416d80e71bf21cb2003c763007600f417e873d0b3e006413e82a70ec2024c225877d050e00fc01c8081184e304c59c8c2904de02ac21385ed000e3d22040c77d007600f417e873d003209f415387610126112c16e8cc700cf10b43aa40158ca6005437a90d900ce12947a2401584fa005418b803b00722d54329801504fa02440478081007e00e40d68f110c2e1b2c3b3409184fa005418b80670ca6023c040803f007600e47a28b55035a13041f44015802a194c0744067802a194c074827d062e006415380930122019c1838fa70ab21e541288d4100ce09f401e803b1d5e0c5c00c830706ce3e9c1288081003209f414e80710ca61c4401c86fb005e3ea45f386f717211bee01e803b0072461a37bc27110f5019e329827d062e020400c829d00e200ec37b870f0e521c8c3bc874501da2eec033876c8def194c13e831700320a9c14386ff0df61c64386839b0e0e07bc294870921ba1bda38cc6530df6006413e82a7007a00ec01c847b16aa1d043bb836707361dcc2948b648dff2f542dd86e70bd21c64329827d062e020400c829d00e21c8437a86ff04fa00ec6158be520d60d9c09e8c748e4309f418b8019007600e45aa827d007a05e41b390e102291c6e23d91688d5707ac10e465384fa0c743a9876e84a3079c13e82a70ca609443a386538a3e14a43c4425184fa0a9c0f387828033006413e803d00720c7410f4019807a00e410f827d061a00643a2876f00721d5c01e821b03a20e6c3c2875f0126024432987910e361cda00cc7570ebe1dbc13e830d0ca609f42ee8039007a086c0e88015002e0e6c0f5876b04a203a413e803f007a06845d58e490032145c80387210d561e1a3abc75f0eae09f401e8039002a086c10f81d1061a00bc3b1872d0e7a392c37d876f1e8a03a430b83311b411dee2ed8f208ed709f46e2876e8eaf311c3ab47378f1640a439b475f84fa00f401c8317043d1d5e802827d0bba00f401c84cd03421d7c10f46fb8df6120c23b86fe8df71bec23d87568ebf09f400a8f6e8c7b1774198863c8def1c3c37b901d0e191d4e13e803b0072069c094473f96a62ff40888c6c8e672c8c5e2811117691cbe2ec8f7c8e0713c42e8456b8a8a15a2202c5230ad50b2e29f8d9684fb09f41658091007e00f428b80930aad0b2e165878c84fb0b2c13e802f007e00e438187670f1a1c441f48653219615d4208808f04fa02040d9877d059600bc3a98183080a120423a8c06880b00fc01c8c1916b632146448c6d080a1fa2381c02f1b661cfc3af42cb805e0b2c39f876685971ccc3c3876b05961c0c04884f501261564397827d011e020401f803d0076319c71981b31d1e1e043bd8c1b09fa313a3bdc4570ef51e0601f803d007600e45d0811118811cbe28e87928597024427a80930ab200fc01e803b00721dac165872f1882044c5a284fb16651dae13e87108597043c08682ca8e071c0c3ca473f8ca61dba39cc3f31e491cce1cd90be8e5f00fc01e803b182e30ec27d8c488e2f355466b84fb1a911c0e86b90be8ca700fc01c904c859700f401c865316dd09f613e8313059515ae2cd856a85970b2c85f456b8a8a3d22190cd45186d0b2e38182cb0ad60e6c13e83210636074404980910e2e1c6e2ab90ca8e2f1c5c2cf87210e363d4c2918c210e651c863c48f530f011c5e39b87910f0a40a43c5470384fa))) (q (q (ReplayFast.packedGroup 6 0x12e0fe85af1ed20c34153875504523624075804b0f2237dc82581ea80970c341538d8903fa16bc7b480f5012643bc02586eb068e43f404d40eb861a07f42d783af00a22e5c3c881ea81b703ac157885314e6036a077c2b70612146206dc2c501b603ba162c95f0a5a260207bc1fd0b5e0adc184830101ee0bfa157c0eb055e25e41848bb4855f03ac2d781fd182e212c15b8309178a0c046f98c4e81df0c243b840eba10603ac12780ef15ae14b453e424f95de14b454240ef90a603ac539859d01de227c2968497113903be7b487671bf2093c1578f3e81d7214c7b483af01d60b140778c171156126454e40ef89022f3407742c590a603ac239847b182e1e7a077c4970f3903ae42980eb067603bc887867c81df0cec00a82c511662b4457c80ef0a2a1b7c2a1854f0d8e14d48ae88f0916722cc5db880e916703bc374867f1bda1eae24a8800858b2bbc5db882481d70ebc42981fd1ed20b1402086f516d203ac60b910f116603bc37385e9022e206c24b87aa858b214c60b910f058a22ce568849711650b160fe859d01de394c36f86dd050e1974350821b03a20b142c682af16d203ac8558f0f08b922e656884951545214e00a8093062607f42d780f51ed2038c42983010dd63ada429d1c91be61242164c47d0a5a0b223c8c021057a0bfc5fe83008a330bfc1808ea502e6393c82740f782e6393c1a88d890aa2051c1f28e6081270c4c0fe85af1ed239c428c82fd21f6108407b855101361d4c0258d88802b16d400a87910976319c04987910a3e14a457985b5092a373a3c8c01503fa43cc61a839c802b024c28f8529002a16d442987911199214e00a809310a6039c82b4853812614a400a851f20b62b6c429882908f637ec5114853812614a400a851f01c623342da84991b9d1df6128877d013500564298015026e07f42d78c37056e0c2417f8c1b0601214e42980930b6a0c4c0fe85af01ea3da460c88b9056e1bac5bc4853802a214c16181370b5e30da429c1fd0b5e3da418980f51832178e3758091849e0e248604015812614a42968f69002a22bc6038a78802b024c2948977002a178c0488c2d10a5024629487a708f616746fd8876802b024c2da8f6901b6005460388b8802b024c294852d0b6a305c3f68015012125de07180930a5230642f1451583fa16bc7b4851492d325a4566847b102d25a62408473101506964b48976832b03e418980512202069c0d2819518be07e417e8e4f043d317e7b4825101360ec46f2409398da024c62f8c8983fa43cc1ce4c6d92c6024c2da84bb18cf3ac453a83b1075a0fc262fc093186b0ed42d88f69075e2ddc80a8d2d004d29d62528f8a85cf037c0134093961e148c04982e7118216d43c8c4991569024e2d7852f05ce3da4049879114ea07f418683af186a317a540c4cd099212a412847918b3a024c2d7852f05ce16d47b481fd061a2a0463380910f2237ec4ab8ced172d319e7b4830d0b5e07f41d78c5f972e30da540c09305ce258c5408c358b5e07f418680f51ed20ebc02886790439024e1738c3518be14bc17385b50125317e0fe85af062603d47ee870702691d1e2d781fd062603d43a34c4f9dce1242623c3950ed930d62d782e7183230d461bc0e9019e0e4c83b4c35983230b60fe85af056e0c241808bc5183705cc8d04c19875e07f42d78f690626014460c821c81eb0afc07a4c1981b219e2173c2e7161e148c58342e7961e14bc2da82e7182f0ebc7b48bcc980f0ebc5e6cfdd0df50cd6159847b1bf107fe071881081c307fc86040db8b5e038419a82b71ed22f34184862f03fa036c17f830121e642925ddcf6917752ff61a4810297f3125455a4bd5892a1fda5e2c1fd0b5e0bfc7b483af0de92eee3b38b76976f060c33e4bb5875e07f42d78f69056e0bfc18081731c9e08640668672972f0adc87b8b6e96f343041c8824e96ef07f48084b6f8ce60c1a5b2c3b5218d2d6e0d48ee494d729ac24c889896a70c743af49fb863a27ea5a7c5ad21452d2e41d849911f12ce66f389889667192c54d4b3182d22c8e36981ac95e30cb45a5403f834e00fa544c4a508d5192e53f8a890c962bc45918a8b95162a12591ca8d1362039c4af8fc51f762402578ca890c963da42ed81a101c62eac266844101ce03746ae82a7145e05dc18f8427219e0a0410d8ea305ed2a264f789b1151a2a2451a4a8b8902038c3f84a8993fa0ad407187f1151211ec073895f1c16099408781d50bc92a2615a859f1bf2039c4af464b8c962a6a540cfbd0e3a40b2325c2e7150227f44d882b50b3e192c4af4a8181ce29fe44e849914e129ee7eb813494c7177474c4a31853a44246b04a2f8bba068464f49fb8bba3e023afc1a11ee21d7c5d542e7951a0b9c54c49ef93f6266c4fd917713dd27ee4fe833d136127d661a8b97021a31fa4f9cbc72035187e0bd861e935f125c3f249a393e6254c00a8a6289d3134427448fd82fa11d48c448a19142226a3e2c9af0f8a362c4d14895a24603a23f3cecd235518d631a80e881271e444fa8a8b151228c444a8a750fce362c2ce817b13f61ba4729867f05160d7447e833d012527ee5458a7521be255a448c8910932125c532489191261254448429f85260a7c04d49a7810a0a0c4d2c0530435228624c8a6c90f702146d547e9893228ba3cac087012e06aa3c9cb310f26) (ReplayFast.packedGroup 6 0x12c406b4c35893226d241fc9c1093221a2239c473091d07fe41f80e303fe03de00a8477090603dc2d68c19873a2f161dc918c83ff07fc00a852d109f2f144ef483f83fe213c29680e5107e120c60d483f8a5a306461a883f118622145db8872986b126455b4b4f893228e2427cb4f183214b42ec8015109e11dc61a8c2d115930d6296801509322a7c616c4a51b3d2d3e29688b493e712444f9849283ff07fc0728015054e412c578831702d22e5a0ffcc2d08ee120c61a81ff01c61d7c5a780f683ff11f4241852d03fd30d661684770a5a005461a4c1b98361e8261acc37093230d44564c37953e30d62d69120985b0b1468a8c2c913f227c5094c2d8a5a00544ef484f9a2a213a60dc4990fed30662968015182f218424c89b6980f02648044bfd8afa080c2bd8bd1a25e145a5e6c34d223234725e2ca551616247450f8bb7844a36125dac1e3063638e48dd82d6972f0d545bbc08503f6413a0c9c31d1ed2441c153875b0bc60de40c987228777153c1dd851696d303348a04a2387321bea4fcca230a4e27e2550c795098d1cc639887ec93073d7410d495b89ae3e841c48fe685d70884175821a8f3f0e642b9c6f51f221d9439640398072148c800403992b6149c4c14015802a0e6c01c879f0a5e148c00a83990ae62a4a4d3c4990ff10e5e24b881280731e7c2978523007200547b4839707360e6453486f5134e1bec26d8f90934f126444b479f802a0e6c3cf48af95421264457479f8072269c3cf8039162d29d624c8aba934f149c54c49678bba3652317c1e70c5d1c3e7588efd14e90e5e2d88f6909ae07f47f68b771f4243cc1dd9081072e254c387855692a7077c013470f84f2269a1cbc5b103fa3e841dd8fed06263a9c83e40fb86fa132416d84cc807f021404c84488073005429d8967007e2e7c21d80391ed20e5c2ec8e5501f61764154c9531a6d03ee154853b0e1e16bc80991b103fa083c07d809a807f259c2ec80150a7600fc79a80150a76259c01f85b500de110470d82a1064e338a4a9c423098900fe00a89670b6a01bc29d8b690a7600fc424c3391e291d8e4a98499109103ee07d8300807f17647b4830d054e442c01f8f21050a1d8c1a480f50705259e00a839b12cd2de67778e1b016e32925b4cfd51ed2079c2798a9d89b20b9a3b2c5b10ec9289688b817b02fe204a4b3c0150b6a01bc448879f002a16d4037861b8a4e146628c861a90a3386c12d477b854e1dea3cfc1950029060626b81808363021c04b81b0832b135c7b4818187321cda025c8510932259a00ac0150f3e17640c0804b1e26129c1ca81412031012e0258a25153906060ca8a250f3e00540c0804b0ea62da20caca250f3e012c00a819501c60d3c5b4cab10a4e299a558c8c109322ac2512c04b0a3e2da407380e316f21dd456e882b130e0cd45124b79802a1e7c296851f0bb2012c549843b1bb12da6296851f0f3e0604025801516d22a9c3a9c5d91ed210ec78991cf0f2a1d4c21d8f130afe3f1c2ad4b69802a012c3cf852d0a3e06541a78aa7912e12645344195832a38ea1a7c43b0bb237941a78e9c916f14b4673479f8f3e258a44fc4951405214e0fa86fa8c37186c45b479f8a3e012c57a804b0a3e1c823aacaf50e43125455f461b89322a9a28cc4970c35060600a85db00963da40c08519068e0d2418682a701ea3c140d4809b087215fc8c284c481eb0a9c7b485cf0eb63c6420b80f48a33060400a803f9ed20c34153889d10a60de401f8417018610ec0cb809b0506413a0ccc1a71e2506060c083470332012c2ad830f8846107424741818302066400a804b061a0a9c7a6837910a60cc46e180c3035a02542ad4181833200542ed8f69061e0394390834706921d5415390390f3e060428c84211bc91e7e7b4856f082e026c05f9125043e07d40f547218332005415390ef061e0de43908b7d050645e2390cf6910a61c841bc4199802a176c44f83491e320c3415385cf070615fc061879f03323eb23cfc015061a227c1a482a70afe3da43cf85db1e32173c1c180c3219e066482781ad03ea36f406e82f70441066644f8015054e15fc2ed8f190b9e0c341c18f690f3e066428c4a9d951a149c583441b8922106c59a497797360bf244fc30d113d23c66ce8b049167388489b489f802a0a9c44ec5db22ca15f2137c4451b8203141bc41818bb63da4137809b0eb60602429c5db0eb60dea3f1cf691e261f8c73245138a9e0eec289484b8106409a3f1c1a906ce0c7c2bf479f86920d1c3b8475b8b9e1d6a3c8c96d092a25e23b8c437087e026a33ed0c90afd178e2e78bd08a6b280412e4519916a14b444844dd89ba0b9a28ac5d91ed2109c04d8e670afd11ce259818982e2124a07ac441013503be2208439013502462ec81888097012c0488c88812715fc6cc821a8123005402581fd076a45ac0758551012212c400a8f6921fe026a048c1fd076a3da470c8600809700540258091012603d407782c4855f24ec296894081df07f42d780ee81230b0c0498091112a03d6049831303fa16bc07a8f690bc502460fe8f690ece024213bc48314f903de3f1852d1009036e1508d4e8127005402580db012603dc2d78c37002a012c06d8f690876051c0fe80eb0453064478940eb8a9e0ecc28b40938876051c7b48313012601446f28d8907660aa413b8ed70251)) (q (ReplayFast.packedGroup 6 0x176c7b4843b1e26473c0a3857f0352064a05cca390932221201cc03901ce02e43b1803901ce14bc05c8527116d02e601c80e71ed200e405c853b1faa079c54e8f0881730ca405c8aa70a3e299a194c0390172144c07383288a27005418dc3330a7a38e40f182a10c92097c10d821906361932194c5270a5a00e405c80151ed22ac429d839911c21bdc334804b0932218c4658841110e2edc43a408f8b3a167c4e2404b9572186c4dc403981720ca401c804b0a26167c00a85b516661e3404787a70a46038c3e287310b9630b43c38a788f4f02e40258329002a16d4599878d011e00e4289859f01c61cc43e285cb185a29dc3c3c47b1fb5023e04785230f0d1e36194804b0ec702e43c688a10932148c534432981720ca402589590a3e255c29d8fd507323da437d832900961d8a194c3290f4e22be29d87c587323da43e2432981720ca447287a7809622ba194c04b1ed20ca4466853b07321e9c158894f0bb22d2c53584d50ba2266c24c8fd50eda27cc43583390256442c2a1867093370e640258f691faa1db43f08e991345253e02588908f4f012c3d348cd8652147c0258a668653012c05c8aa6809702e47b4852d0a4e0ca401c897b0a760e647ea86fb0a4e012a194c5270a5e02e419488cd129e120c0718828929f14bc29380b9002a278c2cf8dfb13f123362978527065222de05c8a7511990ca619485b500de0ca405c85270a5a038c40e8483002a34544eb47c59faa1bea30dc90714762edc50243298c3622dc2ec83290f8922de05c88b711cb14f4150832703ca2de412f48b78a4e14b44608497116d186e05c87c50a76186c470c3990a4e3da42418fd50eda269c3d1461b81721f1430d88e10bb214ec72581d116c60ce42e848e18a4e005444dc863093226e230dc0b90c351f1605c852d0a4e2ac2194c53d06511e3644b85231135144e00a89a90a4626b205cc0b91eb62382170c0b504b5064e2a7809a8173253c0738193017200542da8b330a26253c071895f056227bc191859f1ed20e6406e82c70cb6197c17081ed12a61e0a3c2c1c70f05064e3c280b90a2616d400a894f032623944d6899b0516038c8b8878d0f8a1ba433f89ef06b51e362d6825915111e1605c8015129e1e143c6494f817229fa289c0b9002a16d45998513137a00540c9894f0bba2eac6f08415088e44ac0628a13810a284a4dec0b9129e26f43c2c785151634524dec0b9002a26c24a7c94f12fb1774253897c8327238480981e7017223842da806f137a064c44849bd8b6a238403790130a76176c61b8bfd0a9e25f67f88b34929f02e444848e1817222be00a82c48fa3153c2bf47a7802a2162162c5b50c9502e6296852f01720b143d387d108ee120c7ad894e8fa31e9c7ad80b90a5e14b400a89db115e1f4446248af89322aca416ca3d0932222a3e8c0e71a2a25f23d3c7a7058a02e4297852d002a16d47b488e108ee120c4a788af01c61f4464887db0f6a20b43e580e7044a16b419e8323069a03741cc8cf10396009a457c0b90a5e0b1447084770db622ba4a7cad51042038c36d48e1802a1e9c29780b90a5a26f44a290590b761b7c32e88e113d5251626b8f6903ce0e6437b82e703ee073c6c98c070461238668a88e11312253c5db8944937b2c244ed8919143a2edc52947a7937a0b1405c852f0f4e038c5318c908f4f02e429789bd079e0f6c24182c5002a2cfc3fe84990f4d2cfe2ee8e4d1f7a069c8958415088e02fc18e8dff1b96118c5c449bd8a5e02e42968b0f0a2602e429789bd1a2a2632509c355145d26f629780b9002a416449a8dfb133121264de849910cd146e0ef82f68a273da433482c987321bda162c0b90a5e03de57e8495158d03d624a89bc817303d47ad80f50172176429e852d002a3da47dd82a10afa16142a785510882026c15786051eaa0b240ed851301ee277c68a82c48a27074400a852d22320d347b4876d0712144c109851b07b60f3c5ca451b8a360b12289d119069a34641e78bcc8593176400a853d054215f47aa85b50592093c1918c0d03ee0862164c5d90a7a0a842c284410afa038c1648025095b386c60642c99ed23a8c3b642af895a367a05cc0f51eb603d405c81e301ea02e4199853d054238e45da825f04f6193410d42a3956e1264464424f864607fe3268220817303d405c80150a5a07fc16486050b761b7c32e824f03a2277c7d882c4849f005430285bb0dd219fc36f866d223214f452a89df143e093c19b8b3e849f005452a824f1192343c4ef41ff8a5a03d400a80b9054214f411b844f03fe11f452289cd12ea099450941ff8b6a005450081ff03b616b41a6911905460c8c4ef8b770b3e430c2dd825b0dba193432f821f03da403c17082b5055d0a8e7b48d1d040a43cc3b641ff84ae09ec10c821b024e0c8a05cc0f50172176c8d680f5219e15448b682a3065e14f40ed82351dde096a05cd0cf0a9e45b46ab80b9088903d60ff90130a2603d40f381938a7616d4037884881eb144c0ff8fb7202614ec2ec85b500de30dc5fe854f0aa23fc40c985d913e61744247817101e9064e2ec8f691c9a3ef4220831f0325144e2da81ff00de0e6462784d70a2530d624b8c34989f313c2a78c67091e105420f8f9e98cf3bf47ab8f9e989f3fc42394c379ed2135c80983990b5a001a289c5ad0a263fc424784930b2e) (ReplayFast.packedGroup 6 0x394364850d0bc616d459985b320920d6a2d9c4770906203a1adc605007216dc427873113ce2974374867f0dba197c1ad85b28e6300e473746c98bc6143432ac0e70db5178e07388a88b770ee482e45b391ee23cc3dc91ab121d0d6e145909506b50636076818d0c41154e01c8329116a167c7a888a28a1b3da4075c3950dee0dac26f81dd03ee03ac0e7436b872a0b9a151cbb712ba0cf4748813b107a468c3cc42658342033c89b40eb9b2609d467085168077273c24a89b88073143400a803b0a52277c13282a30a1a00ec294836b007203ac2a9458d97aa20422a9c553092a34544b245539a2a25d2075d03d207d00e6398850d002a00ec29482a30a4603ac01c85b50dae2fe4574436b81ce154c151c2650072143401d8529002a0a8c1b5854d0a9f209423d8ad686d70dac2918529103a11ec56984a519324664274c141098d0dae01c8529002a0dac2a68c1b08f611762f188ac854700e4286803b0a5200542da84e90a9a440c151873108ba0c8c412904715ad11762cf85bb0dba1a8432f8039002a153429480eb104a117456b42a38a52039c15144e98a1a00ec075836b01ce34546d44335856a2d9a01dc03b04cb038c39841a5961e147c58b403b81d6005413280f50a1a09940758039066a069400a854d0b6636a401d8794834b03ac1328335034a25a468a433581ce1b2207ac0f513a1099636480eb0072005482c80e70a1a09943e5854f126a1b5c4e483351331099600a8265094a13a4854849089d311a477e8eb084cb03ac4198015220603ac28685b50d92039c2c683230fa2411c56f8ad512e213a468a8265141d16360758039002a1b24073850d20b23da42ee833103422eac6f0858d08f62b7c3d38ad512e213a4486829d06fe05dc32a825105022f422c6c5bb0dba197c350845d1a2a25c222ecbab093a1774076845d1b2a16342a08621053a2cb23e8c5b506461f6c8238a408f8b1294758919915420fc23d3cad50a3e2b6a253c4a7166a0e541f847959b9220823c3c86711a2210c44581d310ed1d8e75689f28e6300e41cd86c90a520a8a364c0eb158e126446c46758bba3932338c4a51f81178e24c8a9e8b672bac28f8af28aa703ac01c88a50a520e6c45a454f802a276c28f89e28a1b0e6c01c450795661264462443f865e0a744fd436b8a4614a4558434f984a04445c340eb86d6039c00a80eb069e19c41b5c03901d60d3c7b485b5002a14f4150843f22da3b742bf876303b612b4113836a887f03ac7dd80eb05420d3c29e8039002a16d47b4843f066e1e1c3b1443f807203ac150834f0a7a00542da8f6911ca14340ed843f14020f946ef85b320ed10fe07585b5002a00e429e834f0542141c28681db087e0dae1b588508a1b1d8c3648649170a0952283c0eb00720d3c21f82a10a7a00542da8f690bc6153c4288649188e0c8c1f3821e869f03ac150853d069e3b742bf85530a0e078c2f280e70ce9141e0758039069e3b74150857f0aa614f48b680150b6a3da439881db188e0c8c283850d2192087c3c6c395194d143673986fa8a0f3da433a83e5043e141c2869076895b0e5437d43e5988e03a21a7c0eb0a7a00e421f83e5095a433c2ed8d95065e0a8429e834f0a9e42e21f2c33307c912b601c80eb0b6a0a8429e80151ed212b419b87310f0f03741ca876e895b00540758039087e16d47b484ad03b6311c5e38f57166912b6150853d0e621b245d181f709591dc61da860087cb14f415081e31c72179413d83e50a2e15c47d946638ee2198c37485bb0b3e166c4eb47719c8e3ec44ca47638d92192412b475387ca3f8a338c2a10a7a0ccc3388e388e632efc36446718c92078c4c145e5977e086a2a9c2a10a7a097c12d81db2171153e0ed90cc869f0cbc29e88508507147c402419989aa19c2047c59b011d03ae01c839b033203ac01c80150b6a0a0c2a790651e261cc40738179064638842a98015069a0d3c28f891d143e260452a9119056a383c5f0823f0bc9153e07585530332039c2a7434f869e248a2a7c9630a9e147c1a747318bb210ec0d08e0d054e327c8c2857e869f2c1c58984e9130d06660cc80eb1152176401c843b1ed2399478991cf05061d4c0288de5069e0e542308c5f0eda036433c81251fbd06664548039087606643f18af0833300e445481990bb210ec262871d13e5154e00a89df0a3e2792141c227206908a61538221043e154c14182811139064e0b78f2c81d700e40c98f69045200e40c980150dae3da41ca86fb03ee03ac1f884728daf038c2a64669872a1bda30dc993092a26422a7c90b092a244a2a6c5ad076a4632114c43b045114be4008aa323562832296ca3f067a2832293c8bb0a2d14560bb846e8453051c114854f07663f4215dc2bb20b9103e15385db1e9a0e0c0b483550aa207ec87c8146835302140418087033a0d5436b419380723da40d48193115210ec2ec8e651e2603940a391cf03561e5428a804f07d230742854329986a0ca20d1c0b10a99058e2078162832706a401c8015065a412c18b8af102d2068c0c98b2283470a9c2ed8f6900a2068c10f81fb0ee21f4404d41a980720e6c0d4851392da126442b432990b6125442f41a9865200540d488c9108e13a446a41a990c221940d48836865312644858329156e13a45614329893200544db89bb035307545524193854e))))) (q (q (q (ReplayFast.packedGroup 6 0x21248da85d9050e14ec554411590d2012e02d811509ba023c01c8117009606bc4488119025e074c29d807707323f546478bf10272317402f82e6825f06bc01c8499191e05fc0bd87f482331374047804b112200e42db86e50d26046444188871102360443f4119809606bc08b805b03ce045426e808f007216dc372831b03da22947848c8f162a358c1d191111155012e08b805b022a137404780390b6e046409787e903ce1374047803903a614ec7848fd5162a126402589f1046623d451b8225074633f20e9c0390b6e1b9435f8499105a28ec00b8a36825f1ba433f86e50bce00e424c82a3025e074c47c856b14d90a8e0f380390a7601dc7ea823305461f3c5db87ae854745bc0bd88ef06be0a1c54741d38dbe126436e865f0dca1afc33682a3025e282400b89fe825f1fe40bd83408233045c08a84dd011e00e42db86df0cda046443e883b03a621aa08bc039025e06bc08b43418dd219fc55d83a1120d0466447811500b604bc0f384dd011e00e42db831b02323c2458a80770dba197c37286930dbe19b4151886d10de0e8c6be83f917d9046601c85b702321b9218dc6df0cda21040e98874825f297446a84b509ba023c01c85b70dd219fc36f866d093204bc503428995b2209c52b91ab1441045e3ec8c8e80b720fc08a84dd022e016c1448b4f049f023c398405b8512126455b8039011e16dc36f86dd0cbe1b9c2f486e90cfe0a2424c86c70cda1adc7b984d305461f3c02d817b1f2e0d7c66d8341067e093c8744289811e00e42db86df05120b1401c85b70dba197c36f86b7171e1012144c6b7112e161c460424f851208e4779902f0812182208cc11903db179c35f8545002e15a441e4119807216dc36f866d0f0d045e26e808f007216dc36f86b7022e28cc52b8b8f14a1045e04780390b6e045c36f86b7023200e48b78a2103de286a08cc8270fd62e3c40f41178dbe1adc44c88cb171e230a08ac4dd0b6a045429e82a1022e0c9c0f2825f0636093a08bc11909ba023c01c85b70dbe1adc2da8b33022e07b41c085510932023c6fd89908703218c0f7886083db26246fd8996822f16d408a8b3302320c8c26e808f007216dc36e865f0702116c08b81d11b1e198c4a0896f129646ac3de41179a2a16dc24c82a10dce17a437286bf09fe135428081ed042e01043268255044625246c287bb02f63e5c16e81168a03140c1d1896089ff25343df916f1285116e29384058f4222b444291ab10e50e0601c83458b6e1b7c32e8b38823304547b688a8822b16d43a383230a0e079426e808f007216dc37385e90dba1a8437286bf0ea6140444d84d5080a26b44cf893510ce27243e58743074613fc7cb8dfb02f637e422d8549068a152c08a81190702183a280c0390b6e1b7c32e85011bce2632280c1e5007216dc37286bf080a34544c3440589aa2d342a2840504461404143825503da44223a9c9891a2a279a3a3c50703d307a41cc90bb05cd141e2da80390c960b1426e808f007216dc37286bf0a0e1d1c4ed89d713b2005c4e14747811e00e42db86df0d6e3e3c4f34507858a137404780390b6e1b7c35b85071f1e00e406f810518920b1404785b70e8e03b40f788268a0f00e43a7808f0b6e1b9435f845d0a0e005c558474f8072230c40f8a5122de286a3a3c6df0d6e2e3c56c467d813219f2219c32f192502c6058843285df027c17744a38802128a2d0c0af0b410abe8de82ae8e3f030c76a471180464262364c2f32295075e01481d68147028c8b0467d811a1c42339c3cd0e9d19a618691488bdb055c38f44a382ae128a056c0ad1d1509c613885ec8b430ffc75f40178b42005a083d12b020d134e26984e48cab16d4325c3231a7116ce2158d868aa3161c49845278b7a23ec36f44dd81d60eee2da81e3864600e469c4173862e0a740f1827b02e50d6e241835a86a3120c23b880886671fec24c87a48657097c12e829304690c2601c882f11aa279c52e916f144d078e79781e3042e19340298f85010a18620ffcb3507e2025c796841a826b0a4c10c40eb81d63d6c09a80df01ce29ea0b9c1e303fe3e1209ac0eb03c60ccc09a853d1c720a8413d80e71305051e2d68146826b3da41ca80eb03c6037c0738669004e1bac0fb81cf045604d480d8d050a4d051e1da905c81d7051c4a280ea828f0e6c075c0eb028e412c1958309054e36240fe82b70b5e0c045cd83bb05fe0d1c05d8ed700c6039c59a4147865603ac33982b70b5e0c240fe82ff060205cc0fe83511c9e15440a38b7d16ee1d4c10c432b81ca03ac195832d062e412c7a68169081d129e0d680bb018619f410f440f9e9a0a9c2078b9686b711dc3eb432b865603ac2da835b094e192c073883f09ba154e4478499147d137601c86050b6616dc36e865f109e14bc24c8e6f11a9129e07385d9094d0d6e2d6854d18310cae07385528277137c26e40eb81ca03ac2d782b703fa0c2418080cd056e16bc18481fd05fe0c040b986c9234103ae32a8f6906b6416401c80eb0b6e1b7c33680e711b22124419803912522b945158b1b0e360ad4112813b065519561ad854d0caa2bf424b80e711b103ae2da8c9101d6192a339c3090b5e07f415b82ff1e961d1a1adc35b056e16bc18481fd0602033433946c99ed21bca339c2b70bc73da4329450d856e16bc18481fd060203f479f867286b7) (q (ReplayFast.packedGroup 6 0x16c418b819304060bc41bc846f1cc60fbc204419382760adc0408f910b620c5c17f8193072507a618380810a1a018c59a413b862e04ec7b3808083cf42841df840f08d504ee09d8f6903ce07741c482e683cf04ec7b48317183a375209dc13b03d20a5c1998443062e0aec0f384bb0d960b1418c8d328577375410e82b9040104ee7b4808105760ee409d86f715590aee7b4808102762ab42d680e505750b5e1dd8d4083d3039418b81e905720b3c10b82d722fe152410042d783d23da437b859301be020407285ba83d3037c7b480e5062e020419682d70de607740f44333854e03941994291891617dc32b829117ee1bba28cc0290ce50cce19685db062e0e0c0408333056e16c46b690f486670cb42ed831706650b7e6858c23197e1e2c16f4501899a13240628ec909ff105422344a7863e1602207c09704b10fbe1dd8b928103039c040431b970634441e68d0c86332a5c537842d1505020618b808085931fb43f0842d0fc903ae0218c8e8103039419680eb00a601fc06f82c9004a0ae404042c981ca03ac0298083054a02ec03f8379010a0b9c1aa832d01ca03ac02982a501760d0418c839900ce412c15b8f3f238d07a610f83a1181e45fc2ee854882e7146440b842b0fe903ae0b980eb03d237547b48f11059213fc2a042f987de026a0f4c0eb01ca07a417c82a70636087a1b0c50116d50c6e825819715e20774196840f22fd0be60f480eb0bba0cb415b8f7d073a2bc4153838d0b2e0be410f41e981d607a42788f1083d305cc82480eb81ca0cb407583071baa0ae47b482e70636176c1c482c921a22ccc3658ec903d20e0a199c38316620dea18dc0eb1baa0ae41838f6905ce0e2416490d106362cca075c0e501d6412c57882a7080a370c0b48dc10afe156c16784a683d3370c6e040eb81ca03ac0f4806703ce110c25d8bad0a4e41441b041cd80ce471a075c0eb039a229a033c33300cd05ce07281728a9310141bc452780ce12fc1dd8d788a3310a421787fc866729cc19945139992044460945078bba03ea281c50309f213ec6954503998613dc66744d389a62db427b8b728a03330c1e68cc686330cb418c85d7070513fe153822089d3323c5d6810d189113766d18e3089a713e459343979baa0ae41cb445d8142380222dc6d3088d10264d7879a880b021404a81ac87e739ec26443bb8e6a2a621d0c21f22fe0dea1cbd18106f50e0620a84c886bf107c8ad4345840a3f9a1a0c5dd16b50cce199847f08e22032199c81908f22b3a18dc4430d950c2671b891e85c72034567817d11610ad636a84ca854710a45624289888634ba12ec0991c45093e0bb915d01320d52119c0c3089107b67f08af683d30c646d741178e5a1bfa047ceb11932129436d841109d1005e08b801700b63c1a00bc08f002e038c0f1c39903fd023e00b80e5011e045c00b80e3182d023e01c8117011d074e030805d04b904be29e806100ba3e4c12d4117822e04ba0cfcf5b11c904be00b819f01c6144a08cc07f01160ab208bc0e5002d045684d849080b7038c00bc01700b604543e4847b0906271c4d5854d073627840f789d8822b016c08a81190665045608a80170906016c54a854d0736045a08cc05b0b3e00e40738bb11311045600b847b15c2016e02d87cd022a005c241805b02320e6c42c4119822a005c241805b007204644d8854d200e3d4460b411988f6217208ac01700b6120c08a839b13610456073803900b6277c047c5891271016e00b805b022a023c08c839b0db622a208cc39b025d045602d81150932074c3fb411580b6023c2cf80391ea21e8202dc017090600e402d8119022a0e6c4fe4115802e120c162859f007216e436f86b7022a12647c78ab683a700e42cf8f50822b00e402d80170232074c23d808f022a21ba0e9c0170902120c047803903a60e6c53284991125074e2cf8f511169067e2cf8039176104be09784990fe611dc3f0412f8f3a11dc3cd408f81ce023c2cf80390b721b7c32e8de70f8504662cf85b90dba197c15a833d05c6043c0cf408f802e120c2cf8039011e16e436e865f0dbe197408c839b13de067c0878de705c60ad449d41198b3e00e42dc86df0cba1adc6f38f8f1301023e3ef805b802e120c02d839b1469016e2cf80391ea2295200bc05b13ce074c08c808f025e005a0e9c05b011e00e42de86df0d6e3e3c60b412f87361b6a08cc05b011e0ca208bcb1303de2c2a02dc05b0612039c01c859f068a016e08c80390b3e045c2db86e50bce016c1dd80eb011e005c097839b0db622944488519152215ac71383f3085e240a097c08f0aa5046602d81e90775045e02d83bb03ce3c2429d8fd509b23da4173405b8776005c073805b022a1b6a02dc3bb01ce016c45a4115872a1f1202dc0390b3e39ba00bc0170736016c08a89d909ba07bc4f0411580b6023c60b84dd049d02e62a28f8907e6159a02dc05b011f00e42da80e70c95016e00b839b09ba023c01c805b022a39bc05c41158072137402d808f022e0454881811909321fdc0bd871a823340dc3d041179cde117208ac08f1cdd016e3a781ef09ba023c01c85b70dba197c1448e6f1561012e1cb87a2802f16d40f180e70072195426e805b0096045400b84991339005e04780390b6e1ba433f86e50d7e3b2c24c89a10f8e26cc4dc849702f6005c26a89b506be) (ReplayFast.packedGroup 6 0x38340ec845a8af714642ed91ad0b6e15ec2cf87911ea216ca2bdc57b127116de28c85db235a14640d08f13054e28bc7b890390bb606a41d3816f06aa30b402982810c0a09dc2db86df21aa1adc32e8f7313ce3ec44c445df9a8e13f466a45b389ce24922bdc4e711d915ae75181ea8a930a9c6c88f47173e46148b2413b803e04ea27fc2f9148d06362d2818c84e70be474d416384e6058a26dc0af1b4d12767e088f088ef0d5c512445f97761b5a02bc15900ad0b2e24e8c8a855b059424842858bc245ec33140139eee004a063c45f0749013621e804d018d095e142837e80b7075c7ad805b03ae095c1cd85af2026135c0fe8fed0596256c840811700fe0ab44d242cb8626404c87581fd1fda087405e82ac84571c1c24741d7873608ac28c82570b6a01bc2ef82cb0a320aa42da806f00b63da40eb871106b73da408b42a981c61462115c39b045509c65cd9141099108ae12b805b0a32038c138853f066e074c1cc86f50e2245c4886872d004e07d47fd822b1e060cd41b9814504bd09c6154851901c611dc7b481d78eea095c2da80390b721b942f3835b0732414425f8519026e016c37d86f50042136c0fa81cf1c1208c413a8085012a026471080531b6a111c2a4827103ae0fe42b58ac686b70d6c30787ad20c60eec2b444778e1e016a036c0a500d90aa628c85b50a7601bc21d85d9055215ea1adc48306b611dc27f4381870213320ebccb5174e075c66f419f833e0ce227fc80b0f6216cc3f9427784ee11ec23b87f084ef09dc40742578736095a19ac27b0c3208d40108db484af0cd412b85190b6a01bc27f805b01c617a227fc02f09fe2eaa08bc399022d146628c8b348bd31bf4539839901ba045a19ac257053a0cd412b805b04ea3da41cc8a230dea19ca1d3c1a111650cd6454805b066a095c809830d074e3ef433a84ff818a13fa1d3c1fd0f050cd612b829d04ae016c1d382f90c360cd413a877900721b0c2f443a784ae22a47de8675018a0e9a331c5dd0999095e02d8663066219b429f825704be09ec186821701c61932336c66300b60cd47b480e307321bd43368053010a08c406e80270ce707d47fd466d8732214c10b466392fa22a22f4c7750bd237ec471461b978e1d940744335861a016a0f1c1750921063e0c790ec80b700e417c805b0cc6078c1cd861b1ef616f44ea847d1361078e4968495125d016e19a81e300b6443429f81451ac10cd633182f9007244340958fa31312167c2dc86df0cda19cc24a88dd066a24f2339c8df066a24fa331c1e300b62eac0178415034217741988663073614048958a13088d198e0f1872f0662016a32bc0bd04bd195629f825e8c97257c215896c8c5f2a142158aae8c53105c2118f168c1f324453c847b0fd9182650889ef074644722fbc171013515ae4858a3f157e15ac56145e991de126441c45bb810640822c7ce2f0b01161e00e801f09c116168bd85e1099916060e18ee08aa70c6c262455184a213322a5c58f2355125e4228497122111ae1d187ee863741848d3430180fe014a17cc0e705f207fc012830085f3078c17c42cd859a165a164c027019a11aa0b9c173059109c668b8b831a1a0c6c65f8bdb04e115265f98bdd16562fbc5f586b31795149e015913c8a4739d486284908a330e2c0ff45158f66125c3cc417b830605ec45e4317862e14240c188bc8a1b3ca424790a11e9e3cea284c7dd062e2232283c5070226043c59d450796ae044460044ef821a30e2237c29f0435103e0fb821a82ff05fc3d44409802e41a21f7c053042211042c243b9817e111a1dbcd3918ee043c61742ff869a0bfa1d0c0991d690e5e27c84f719a10e4e50b8a4d067a27521c8c085010e1562156c27905590d3e392821e8667396412b43199afe0c620d2c1a523890cb61a78d1c862f05f40bd8a4a8617147441843019ed20daa0bfc81902fe1f7217fd069232e348217ccfd716690bc604a808305590b9e635856518f90b5e28e8920834b06942918529160d0b3e0898c76837b06f449542c592ee0de215cc545160d07a6806849083bb2bb424b88c6837b465c5f4413b82620be438440df972231dc0868c2e81030c5c06f808102760c1c15b85b1040e0c2c180805301fa077403f8740827704ec07280df042236f41bc8dd700a504ee7b48dd501be1bdc15c85931b7a020409d821906f245fc140860306aa0ee428a413b81be02f4072805281bf039c09d8307010216c418b82b703d20c040de81fd01be11b4717862883d3020418385b1056e03f47c881c30e8213bc5ba413b82760b3c0f4832d062e17741c18e11010207741d085ad05890b3e09d8f6905ae0a5c196813b062e0d042ee808106fa065c04d84ab1b3d07a609d831701020b3c6ea8593065a17741c181e91c220b16162846c859f0c5c09d8f69059e0d9c196850685af0cb41b385dd0a010b3e14b8317065a375415c813b06823da42c985dd01020df4708819708da026c1db82e6858b08841678aad0a12087a0f4c32d072d064e8cb8d4082770c5c0408f670276064c15b80810b620e4418381dd03d218a485080cd1c050aee25f82d68327039409d832d0c5e0ccc0f484bb0666110c09d86cb17a601dc06f81931b8610142ac82bb00fe02240d642bb8102113c5b7838507762fd46b58d750a322eca0c9c13b0666110c36583070102))) (q (q (ReplayFast.packedGroup 6 0x15c02c8015005601c413d86d303ae087c3af828517ce13c40218edf18ed01c602c8015061a0c440774059805601642ee80a900e214ec1f78b6280e30c34015805904f601c2054c30d0056015c02c827b043e0a9c038c75f0331015e01580570736081c10581fd0c9a0c3463481d700b218f45b1819880af00ac1cd8311061a01c400a80ef0ebe0c34015831103fa01c400a80ef04f619140fc81d70406181402b83fb03e6026c29d8f1508821d6a02bcb91006233dc1ab82d90c0a341c8d08f2d0152098c6178c5702b2015c07d8e1f01bd03be0338d3880e300ac18680590ebe0c34015805904f601c4153819880e300ac02c81f9061a1814038853b1e2a03bc3ad4071861a016413d819880b30c4418680670daa0a8c1444035802a34e2015c30d006a177425a802b06220f1c3af86b300b219b42a480e9019a0bf41a383490aa209443be8367098a18a420f8071232e00546668d071a66439c0d140719a12333c6a08d2b1d7234d202cc30d005600d43af85dd03f2016410580e90c0a033c20d877c80b300d401581fd03f217742a98251032e2a0201ac02b061a00d41d781fd0dea19b201ac035061a016414e82a7041601c417e8541194101c68558b9b1ba23a0489b4059861a0164162834900e20cc40818f051ada07a2081c30d005601c4081860f0959040e0388059061a0c4410c81d1058a0d241a38efb03d20aac0a281bd002a040a07dcd07177a3e0c3068be680e3016418680fb05890166015803503ea016425680fa80b307d4256830d06f2458c3898490806b0c3401a85af03fa36242d9829d0d5500d60388035054e0a7409e834906d201642a08d94827b0c340f182fc80e300d410181f5053a00ac32284ad054a0a740388311054e0f1c18683570316078c0c7801518ee061409e8be6831f0c340c781dd03da0faa0c7cc770d8619fa0c5c30f1cd9050e3e087b6806b0c3401a821e82071dd42dc86df0d6e0d240f4812b06761ba47b98962806b07d401584ad006a03ee1a480599e5a07a201ac30d06f225dc1868379006a063c18740358056102c197830d03f245941bc803502920cd412d40359b8613748d3402b8056040c0a185dd042e0d1c1f984cc80570c3401581430bba085c081803506c603ea01ac30d1b1100ae08181430622085c01a802b054a014a015c03500560c342ee8f3306920d1c24b838300b2449c25340598c9a12ec8278ccd0432341c0438391017e09141e18d411a6633dc7c190e70ac60c240dd403580560d2418682d9043e0a9c39484bb07f6333410e8b9118ee00d412080a719ee0164703826b0c82182c0a98151185e42ac62b402b861a17747998349068e0d5c3018645005619341058207092e062c89284a6831712ec5f38c7719ee07cc6838c2f195e098c01981530dd900ae18685dd1e66180c0fa84b504420d5c1538203097631dc5c88c2f01be32bc053802b02a6062a10bc14303422252081c1430bba0c4418682d916c2040c1bc82a7052e1334264827d053605d48ce82fd0cd22d5425d864518ee2e4462b81f31a3e30bc67b80a7019609b2081cdbd0286065c2ee830d16c2040c76f82a70a81040e2ee830d16c2102c17e82171d42040a205c30d03ea08860f582208687330c2058cca83e70fec1e185591a5210346a0414386220c340338343066207cc0a18673238d050e1a4834706620c342ed82a71e0a46a404d81431bee2e320a1c3fb1a06176c2ae8357028633d48d68e08828702a4018813705b201643718263223e3324328864f0c0617f43408c2b05de05645f2814318a907ce18681f31e9a471a1a1c31100ce0c341a191c7054e17a424b86928bd3458c31a4343861a14e407441f3861a07f466485af0b6613d41ab82d91a3a46742f481f321560a747fb864318aa0d0c67a46e9931238fc51346e78406096a170c2e110a11b6e86383ad0ed91b5e3b7825484f714fc0f28ef904f628c2253c09b0872129c6ee44198832123a2e2c5ab0b89066636985dd0b86465c886812b0dae126446988cf10f221540cc88448daf25ac5058abd12122b040ccc2b303311b5629d83990dea3cf434946d389ae3fb40fe90c108421b4c14b85568da707f426b85af20fe430436990ea847b08f467546d38712254a336c5af0cd91afe7ee87728d670af415f84ad01d10b5e16b89268d270a9c2ed90af1e3119fe48887b702fa211224bc5cb0b9e0e0a187d16305590aae1878ea683db07b4155849683c742ac0f181e88ce716bc2d981fd0a72429c0138389150d14e615f80cd0ce5134647f852112410fae4c5851d13090c6648081d512bd0a8e18c8afb05462a5a199c1cb06650aae26881d5166a28541f582b3044a0aac29c46759fe62bfa339c1fd1f9519b67e580cd214d198e15e8dfc8c37018402e825a8c1f07d40ed8218826b07e409a4605832e43b22f4c1fd0b5e0de48ce90732005178604a80970ab516ce01082bd03ea429a2bdcf651a3d076617c803903b110fe2ed91ac86fb384c1be418598ee2e4406f8c2f17ce054c0c241d983b227042cf8f511585076624a81d913aa167c7a88af883b314642ee81a11ee216cc14e843f145e0764264802f02ee09441408711072a36643b7821a83b316cc14e857b0a3228bc12e81d902ee0d5404285b7888e00ba2d9c57b09c6150422dc9670a31076612e8f710bba) (ReplayFast.packedGroup 6 0x1ac2f78613036e09aa035cb6b0512397a018c031009b00242c9807f009a11b41c486f51bad013600482f31bad01262fa8e5e8063021c042807f198201245e4803118c202ec2f58cbd04ce01340ad8d6d18a101365b5802900aa0a2404e8606806333040bc803116d602f41bc8cc900622dac05e8cbd06b2099c0aa804917920154227800905120944663808300fe12f4026810b021e304c231825919861bd401b8385018d013602a845d0ea21d3402686f8806305540248bc900aa113c1448251198e02740188029199212f4089806b22a617bc2fa86130d0218cc19f8ef7187e3d7c62881371dce304a024c251198e02cc05b80b516d632f4630835902aa0124664406b897a044c73491528013002403c8bc88013057403f8087000202140358c610bd632f40048b6b051201b415586cc80db057403f8087000202140358c610bd600245b58251198e020c08585132342033423284631c5e19e40368cc282bb09441fc8cc680d700245b58029199200041448251198e12f48a981130be217d42fc85fd0c661a7c77b8c5100d602c61fa80b080d70a241288cc7013a01ac21883fd04fd00260048cc3017a32f4000828904a2331c1c483e32142333428585650afe2a62004c0b3179200041288cc70012055e1fa804f9fea3312004c251198e0ffc05d8c611992000414480830b421a6c34c86870d2a17f40278009074a113c22b8c13023a4682027c0b3179202ec0278c6080db32f464b806d1ca2090a060cc5101631234662404f813a01ac626827e808f02dc10f400184a2331c6658001096e3322000cccb0002330c03c8bc9008e318405d80b1009e3312058c0871fe1011e0588251198e10040608b6b017a32f402386990d2a055c662838707ea0fb20abc38b239903061288cc708020a2404e80c10d360fe421840c180520a242f9822c8163333c0588cbd017a2dac0608c61006e0a241288cc7010605740ab86d90d361a5c2f981b5225a128c0859187089e46820abc0b1197a03046308157017a2dac1288cc70802151c0b086af0941058614480830d0e17cc8dc914f225a113c609810b234105765b5802918c201541288cc7051217b42f7822c8163015401b8251198e1004144809d010609a42b180b109b61a6c34b8c610be61a0476c815d017601b40b08cc118a22dac0278c13225a3314069810b02020bec0e1870680f302dc059821e80db2dac2938c968003332c000806d198a0e3c03c8bc9016e098a03ccccb000201b4662838f00f22dac05e8263997a09a48e68cce80f30944663840104c632f4060807884c70a24023869b0be6122a03cc07904a2331c20082630bde06d4250426398c200a4144822c80db094466384010512000c34d86990be617f40368cbd016e030405e8bc918c22dac014822da2a63322036c28904a2331c133826904c633046678cb900da2f241fa8243192e06fc2458b6b010e01fc1c483e3004e0efc6df850520ed01b665c8251198e02cc5b58ccd227e325c123822c80070a241288cc7013a10c41fa8bc9016e01b465e400184a2331c665840100022f2405980b7016a32f40238b6b18c209446638289013a0914018869b0d2e17cc2f680030089011e144825100da331a000c251198e332c200809d00aa0004609803302c2184435a849f08aa3322000c251198e332c2008289013a021c042807f0002318405d8e8516d632f401480470bf21a7c036d13b1999013e5b5802904a2331c20082891739000602a8251198e332c2008289010a0a64227829b0bda00c40008b6b017a32f40278cc500da0aae11b823f0476325c77d8cb8809f00c45b5804f1b050a6e1448251198e02742f7869708620fd46628d8319920f8c5b5802922a10a66665815700aa09446638401013a1ac40bc828904a200c45b5804f098e1d62144c251198e3324142c3d5199909fe1368cc484f733241ed8ccc84db04e4135c48d18a1094e3668243046e08ec64b827f1971094605f80c5043d09160898cc884831bd4181422b83ca0caa112c30d1e6501c60388d72844336640718eee842f025c22286392255016602c80a884070fac4bf41f98e7a108c26541f39bd219aa0f6c65b1bcd07a62d481e78732079c8c641e389ae169c1a241dd837a30820ebc2250a6e19aa0e6c1e500b506f60e8805a8377114c22c8c48834716e42cd8a928333336422a8c14831f3da40c5818f03fa43041c48736831f3da43b3418b83b2005a0c2c10f02222d720a1c1d5028505ee0ea8ec682870be449b413d88ca070a081c461038503ee5c2807504a63682077c41f214236fc7f540dfa0ea0e446bd85588153141c4fa4071a35e0c82033c4b91005016639990e880af02147624043819613b201ac0350056015c2d785b30a72010a02bc0350056407c03381cd05b2078c17e85231d4a025414c805303661b3a021c1e3045637cc17e4035808629cc01a4043808600ac02c8fc3054214f40fe805703ea0cdc30b908723a5015e0338057178e0f04692405980863f0c03381fd00b2082c103864d1a7242b4268891a80b3010c7e1806703ea07ac65681431fae078c2498d6d16a9015e03381af18ea1424171817b08d611da021c1fd203e0732015c02b07360c3402b802b00e2010c2ee853b16c60a9c1f7821e80870c340388059002a02a43268df717ce010c63b40a9861a)) (q (ReplayFast.packedGroup 6 0x12dc00187e5023a123c5b58d831992028c66383d70052330c0278003089e118c66584b70fca121c08d86a700923182014c0b1089e33240518cc707fe0e7c027800300023da40148c1308d212c4257809b04c245646308dbd16d602ac61e8c51009b050438e40299ed202c40278cc90146331c00080b7097a12dc6308ccb1b7a05ac026811b1c2212bc5e481b30052026c1a38240816f02c42278cc90146331c1e4804f00061f94243811d0d4e2f5c5b540b19992028c66383c9009e29f422b8c131736318425e8a8480f7115c03d811d182501b6001912d0bea17e4319869f00da114c22b8ccb18262e6c63084bd1dee16840588c5080db000c89685f50d4e17bc3098055090e331425e84b718c2332c5cd848d00da304a027c2a91992028c66380030736013c05b83e301a603541d980d7097a12dc63090711995035e4088819031e146206acccd1992000c8d3831b006e025c66591a108aa304a069c6ad017b0c6c20c40b7999a33240518cc70006330c03d87f3100610b44058e050072203203dc45308ae332c5b48c12809f028c1cd8ccd078e33246638003089e171c03d80d319860fa417c8dd108d2465405b80bd009d034e0008e1b1792000c1da80b7018f0fd477e8cc480f7171c051839b199a3324663800300f60fa480b80b71dfa33141fa8bc900e6318425e88111026147c40c407b81ba171c22780a3072a0e6c6668f69078e3324663800307c6180466180b7017a33141f88ccd083a00e403d9197199d02f600190e507ea1a245e486a700e6121c25e8c60816f1fdc3ff851f0ff102d605a8b7f104502d628f830a8147104405183e716d60f1c0008ea91986332466280b51996105422480b7089e062485940b78006439402a868d179217e45c28e5d1d9232f205ac3870006114c60f805518c201cc5e440a380023aa42218445082e01ee6668e050a2e140c01c8b1880ab0f4402a406d836e314202acc11225900de40382831019000e0018c61006e331c0368b6b0a262e6c70885b100aa01ec33e8dc080f7000c6308037198e01b45b58513173638442d880550002042c0b380cd00f6052c26184c10cfa119c67c872f1cb501ee0d5808101d101e664c8b9a80ab00dc663800318c23e34000810b0006318401b8cc700aa2f240368b6b0a26059c03d8cbd01462e6c70885b100f1028e1e3809f0aba10ec21b81b31ad20d5c2ed85d106f615bc24d829080f701b45b5800318c2144c0b38037198e042c000807b087615dc2bc81ad1b2a06ca03dc00318c201b45b58513173600dc663807b0982127203dc00318c201b45b58513173638442d88037198e01e633e823280db00dc663810b1b3101ae20e8cc4806f00dc02ac00300e63182026c1490c7602046e940378006318401b816b055900de0268c13006e2f240018c6100d633242898b6b1b7a33341e383e300aa0d2c66040559986115c7b480090066029402a815f00da332c3858ccf0a06455434391b880db330c0528055096e01b48a28cc507ea2e92036cccf0a06157c0b1406b8006318470b82fc809b01340018b9b18c101360018c6102ce042c026825880532dac014844f084a0e341c58389213a33146618361196e374a026c0371792000c6308ccd1ed200540238025071a0e2c1c4909d198a330c6e983f50796171c2568a6e808f059c70a8240806f32f45e480a500aa000c630810b00020be410f8ccd209e08642b283e3198600dc1ff8047182601340748021019e0e6c62881eb02b208dc051863f1972099c1248cc102d20eaa026c00318c20f8c66183ff006e33342b28f69179205046288159014632e40df878c808f042c0018c6105f2087c000904f04323da4018c3e31736374c582813d0f1900661eb8cc88013100c2008ccf0e16332a001c04d199a042c00190a9002a42ac2d8816d01a6017c1228b6b0002171c17c80530ee22c641f185030d66119c18f9192800709145b5810b0002033417c805301d20f8c2488ecf2282407c1ca8ccd1ed2005422f824116320c7c2814001800233240018b6b01662f24004806d18c2020c00c81370272035c62840198032000c5b580b317920024018806d18c201ac1288cc71d5618dc34f8079008e0e241c58cc3198a0fd42d0407984a2331c00c806d18c20024018806b097a000c5b580b3179202f465e8079196501ae0aa815319821b24609404781662f24004859300fe00b464b80d1236d00660368c61006200242ca85930106042c08780191825000e0368c6104a2331c020807b016a304c0a98cc9097a01ac2fa85f90c661a7c61f8003198a09b40238bc88007094466383fd000502d600480310106035408482bd0d9233040368c611f3a332405a8137166902d60aa8251191a331a03dc06d006200242ca85930106042c00c918680db00c400485950b26020c05d8b6b00da01fc04380850bd632f4041844b179202ec5b58251198e055c03d40798012021411b823f00f101ee144912d0be217f400480850d9a090c11b80798476325c65c81c1045d01b608580190a250136664810f182500c62278251198e00c403d83ff07fa330c66284631826013417e807916d6144c036407999820a2405e80bb07c60de44f7406d999a00242c9828904a2331c0438083010a01fc5b5806d18c2112c2f58bc9197a00a42b2828f046e08ec89a8cb880db) (ReplayFast.packedGroup 6 0x2f12078cc0302262cf2075cb4502263022009c0131f7103863e181f30fa5035e82886ca81ab14742908a988127005c2ee80b50072024c02d80d506da1c0a06ac0d70bba161406a40d79ee2077c511409381ae005c28c80e701c20cc40178f71175606842ee8075226e365428081710a8228bc2b78427050215ac04940e1834209344b340d7863a005a06ac0eb17e1034e17c898c816b146407180b50a9e0e6c13b40b58a32039c0718039031607bc06980b50b1225ca05ac51901c63da41a88ad914fa1d9c05a40d388f616743e1868b0fa5032e33587d2819319ac50b40c785f225e2060c529163100c60188bfa816f2d7c6328c0a816b16bc7ee859706d61aca058c2f9064502be00a85b881570e6c04d81e8814b3f340bd40658baa0192005c0c30015028e26f80e08143135c38a409f8626198a04dc39b0f3d024628884fe80ff0334138407d80fe06a203dca8d1362407c54d81cd00f6005416185b903461da42ce84d700b629f4840851a80f71b7c32e89fd037a391a03cc72d165d01b68d18a7c80d716b41da9015095901962eb8392809f013c47540558a3201542ec84cd0a763c5421c8ff119d1018e16f8b8280ab14ec2ec805509823da43ab40559cca015429d8da280ab01540cd81a705f2067a02ac0630a761764262843b087202440298055032e0dbc2be80651ed21c8c114406596fa36242ad405580aa07942ec84c50876019417c833880cb019403740638bb2131421d806500aa0b441b6832700c5019629d806b0bb217446d980651b9a130436083730afa1784594814b0dc101ae29d85d91f5e3c8c3ab8e6480cb17642c885c080ab01947c690130a76176402a8f8d0bb21bc2032cf8d1cc9018e037833880ab3c9c3ab404f82862772026cf8f1311012602d839912a5011e067814501d1010e6d48202806f2e642778c8280632aac5a840299402195200cc2cb0c4e35da008d06918dd002e260908a800708fc134856100d10006664800b005212d40018001198600446638eef179200646628031006e2dac89680550bea114c22b86331996304c260817518c23bdc7968c50806f00c40008cc3003200446638cc900520f9c3128c1308ae3ac453e40318002330c66483cf199900660088411198d00460008cc3003200c45b58cc9079200440368bc88063330c66483c907fe109401484b5000601ec53e84871b9a0e6c35186a5199a1a0c34d913b21ca0ea465e8cc509ea140c01b91450246419a00cc42500521294004cb05098d0006664802900020e240048b6b07c6014c6de811d182602c400c8cc7098e0a142528a7c80130024663801987c2367489785ad0826000444484471ed21daa004c0111792031c0018cc907ae44b42fc869f0bea18cc2f885fd013e00a425a84310802100c1fe8ccb199e3314246806304a6314465e8ef700123182008c0011c36002e0058bc9029231840a28c5102a204dc01480010022011c00c822116d5006666184b50006029c0c386310c6617cc00c8c9701920f44664401980ea44c412380fb197a32e41a1807c8023002c5e4814918c205146288151026e00a425a8003198e02bc0c386310be600640088b6b06c2397a008ccc70032330c1ff800b17920524630814518a2054401484b5000604dc05781870c621a9466484c707920044609811d02ea468422784868033000400c809b16d500660058bc9029231840a28c5102a200a425a8003026e331c05781870c6217cc72f8019198d002e0148137096a002c5b5803118c2010c6638019013e000c89680490bea332c31987488087010c628803118c2002c5b580291992017c04f8137096a000c000804719860f4489685f10bea17f4319818721c605546658cc1082a1d8416d8cb905de32f2023c3e1225e104c5c0888900de111a021c03118c2002c5b58029096a000c77b86310be609ec8964031801604dc014814118a200c403c8c128063000c0ac80310982332c66491cb00861852018cb6b198e33340ac800307b244b42f786231f29002e09b802900063324026804f198e019463081411b7a31441e383e3199a330c7b483ff0062304c22b81590196002c6dd861d04c21a14281806b032100c617c8dbd1c222e6c0188395008e0862032c04f198e00a402680011992019409b84b5000605e426384cd1ffa17342ec814d00be033c0b8809b19860f241ff8011182604748d08259022e33343008015016a2c62008c1532306115c008862c81370f8c0718052809f038c6cc404d814a02846638c6103363662008c6830c260e9400880f0809302bc001912d0be217d42fe863319763bdc06040298006028c6638cc9009e00a4661804918260a1404d8b6b01560e2402687e501ca038c0948955112605e405884870d461a9c30985f5036e44b4064862b027d02c62278455077a107c665404d8052330c1c480a3198e026c5b580ab1992013c0248c13050a000c00084bd096e3184665841f02d60ef4227804d18a206dc6dc85f5225a03245e48c9700ba0524081876d0359026e0518cc71992013c0148cc3050a36f463084bd0eba000402980d90712333404d82110162333c2af8a991c0a00e454140b187121d7474b8fe50d7e1ab4541805b1665026e6668cc7197a08642b291b7153236fc210857e809333240518cc7050a33240518cc7009e00a46618d5b1996)))) (q (q (ReplayFast.packedGroup 6 0x1c044808a950516047414689fc823b01ec06ac0d5023a26c415882c306323c7454a411d8b96170c02640d581aa378a01ac315006903565388a950b9e013435e8a99009a410439a8a9301aa1ce435c411b9e62013654d82f90072046c546818b01161b7c35b804d1536046c546818b01161b7c32e86b700723e3c33589f682372a6c08b84e30072077403d411785f2257a081c21309e5040613c825681ff327c7b487288167134c05940fd88a6366a07cc07115ba039e073871681d303a429d85d31e3e083c2e440e98a76174c2be80551b66089c1cd908e8113022404684b281cf0e5c2ef40af9aa612e4641408b81f20054057859b003e022c3c7892305f2261c273809b160d022e04581951d6219c47eb408b811603fc073408b81fa00542de847d090203fc0748b650116209207fc19501fb00542de80af0b3616643c78af5011611f42408b07152620ac02d81c30db503e600a80b50b7903a60458a8c81cf022c577409981321a02065c3250e7d032611d823f193502ce5b88ba109fa2eca055c4150bed028605b810f02262d1a04fc2d50ec5026604f80990e95027e17c873a813319bc5a4408b915207bc045818f0e41022e0f7818f15e901e606587c280e703244bc40318012023a014c0091fae3ac4045401194020024071802900e600c400f80790162005c41a834d20d234745c3832d02263844008407980f2280400480e3005201cc06e8031003e10cc04c839907122ccc3658217088e110c08081a122e5026606e8f69004e002485d8ea280f3280400480e3005201cc018801f087e02c400b8a9b069a41a468e8b8707b6347a039cdbd00a602cc0a6403181c6007c2d4918d0712037479880e70012027c2ea8e250cf2448405080aa8053038c00f805f215203740a280290b5211b41c4809f004e19e42e581168053039c0a280dd00be002400f80290b5a1bac55682c10382072c29a853f224100a601880730282038c00f90a9001200a403c84bb076e1fc43c08e5b140211a43658dad018a10548af8da080f3037402f8078805300c40398141028a038c00f805f0012280404c802903c2288a04cc4bf215212ec1db809906f2005c0c940999c8a096c24b8017106900c6004808f01c6007c0588145001231a414e807301ba017c01886d704aa110c10983890d962cca018c0e3003e02c40a28c69053a01cc073814101ba017c5008e4506fe172c6b080310ede081410990f30012007c16082351666021404c84470a1a1b2a039c2a10a7a0514500825f04b63eec00f8d970ba60744073812b002e088c039409f940200243808f388013007c154854d05f20aa40048762808f033c886400980120a7406e800905f20e54154801f14023da4886870d008e050401885cb193e391436b40319cae097a004c0311d6212942088efd001100c6018808b81160aa400f80b1013e06bc08d8011869a004204fc08b0552007c05880dd026204048868d6d069a41a46378c251a3a043c41a408b803e005a018c2f9072a0aa400f8a011e6216a4747918d07620f8c00d80310e0a076c0e3813108dd00c650082a9072a0be47988e8f1d1a006c2d485cb07361bec08e80d101d241da00ec4f90061006e00e801b0239007e097801f0206027c1ca85b10386163c74180fd0e8236dc045851901ce1b1409f409f8206007c2d880ff01f204ec7418135013e1b6a09dc0ff02063a8c5ba877281ff040c00f85b1027603fc09ac5870b2d03fe0978519072a037401381f5025e03fc7c590d307620f8c23740ff825e007c2d880ff060a11b40bb83b107c60a7c17540ff825e0e5409e80ff08c604d41208143052609f410a83e8828704bc28c839501ba009c2d88ff50396421c36b413585da04d4862413f8aae45aa09ec12f003e04ec0818f910b0e0c1c7ff84ad03920a7471a413b825e3a0c07e801f0bc504be081801f0b6240aa08bc1cb0a69040e1cd801f23223e4426c8a010a7e07940e9857281d313842c0833280e728b46b3898e803f0af415f801f00ba009c1ca8389218e193408b85b108da428c17a821f04961e0a00fc70f0b620af415f801f004e0e2423682e905ea01cc1ca8443025e407c87984bb238e040c69483c91a65007e09782b7057e007c5008b7502763dac074413b803e3dfa097c2bd140214fc1154073857a280414a81e5057a280414a853d056e0afc097876f05420e547cd825a803f007c74c8072820712ec15d4073857a3da42d88073020614fc3b981af095a42dc851801f1d2601cc081853d057a3da43b981af095a408c83a853f0aae04ec25d8d331a820a8c0b98bdf077504ee15e82bf22ce009a081c0731ed2280400f8d97035e21ec0d88f0b0c3217ac17040739ed20af415f82b70ee603a414e8f69057a0674500801f061a0afc013837b068e04ea00fc70f0b96280400f86f50c360ddc09f401f8b960af4500801f0ee601cc76f8103080a18641704103857a35b430b849280e70af400f8773027a172c50081af00e60524081809501fe05a430c86e705f9040e0d9918f010a040a039c2bd0b962804039413d857e0af45008375027e04f4013407380e60caa09fd0bd22e904f615e801f06ea1dcc0d784ad057e16c408b90a28253193432b8052823b009c6a680e882370c5c0bf40eb89d20614075410999fe34641ac8c708207186412d40fb8b5a) (q (ReplayFast.packedGroup 6 0x2cbc031409d8982030c01e849080c701d40978e8f220a46cc17c85d5096a36741c08447010a0274062839120a6018c278821b0402071438280c9026e02b43da4063825e3da478f8fd5040a0bdc05980e7019e06dc62c8c8517d6018c09c82d2813706340c0809b025e01540ae81a705f23da420885dd2256124c24784a5082a1304756802b088e375c07f409b831a0604097805502ba069c090818f07323da4058809b1faa009c06784110925026e02a818d1b3a14fc04d841100ea059c0da81b3037735641fb8bea834f015409780e302b712640ad4181831a00bc00a410780aa060408341219b3200347b48dcd031e069c5c681c31a4a104c1c4912f1cfe36fc0908b5508c6033416486790f09069e6cc800d1ed237340c781b7037e2e242098389225e39fc6df812116aa118c8cc41218982130c6cf8fdd059100366e6818f001a36645c88d391f1a0b3a006cd33001a2e440dd8d38801b34cc6e6818f00a602ec0068d39098e0edc0e684631a510036699800d1a52073469c40f3839634ca006d05122b60d7c69e808709ea10846998d39098e06ec5c88053001a048408581a7000243ec7e58c2f074211540798d1e808b0f1c022416f878e05ba0b6c3c702d905661e38158809b0f7402641d987be01320e9c3cb009907361e4804c83970f3402641c987a201320e1c3d3009907061ea804c837f0f3c02641bd885e01320ddc3d7009906de1ed804c836b11e402641b3874601320d5c471009906a6295804c811b025c0464003805a000a055c021074d017e02f80aa811b02340fc41a38c72061a0cfc055002a07540cdcf1d007103260cd80c9179e08e45ec40c9819208f20cec2f9004906666a88457187103f607e819d033231020cec4f7037503f607e8c4108aa35920ccc19908aa13e46b140d781ae01320cdcc9b178608ec651413f827e25e20cbc5a50a9505e60bc85fe832b057c0ea8160832710a40264015802a2c420c8c0152385063e00a8834809f0054027418d802a2c620c5c01505ad062600a83ea830f005433a4185802a410a0bfc015054505e600a88da82ef00548cb4175802a424a0b9c0150f2d05be00a848482db00542444167802a2b8a0b1c015137d058600a890882bf00544b5415d802a2b120adc01511ad056600a853082af00544934155802a24420a8c0151255051600a872a817300544e940b5802a298204fc015163d024e00a8ac8811f0054516408b802a2b9a03dc01515fd01b600a89ec80b700545144049802a27a201cc015163900be290804c804b263c00ac0150a31005e03d806c802b00bc0128a1f004a00bc08b80250072005c04f8015168500e600b804d005e11f424180b501c6023c40840258e223da40244017804a002405a839b00b600bc0aa80db007216f437285e70dbe1b1c00b82f91ed2022c256898d131225947ee80b912f5022e0128009016a0e6c02d802f02aa036c01c85bd0dca179c36f86c7002e3da42568fdd1686280c50d8a1d01722862012c39b028a0e6c02d801701161b7c7b4802f05f21b942f386c7007212b48868fdd1ada3c4c049815702a2286c012898882a3016c00b808b0dca179c01c802f057205442b48a3882af00bc587415180b6005c04586e50bce1b7c3638039005e0ae405c8569149d024e48c8905122a02e448b405b8126055c02d808b0dbe197417c807280b7024c0ab802f05f2016c04586df0cba125444f866b12c9016e0ac8f6902a20be402d81df0e220bda0acc15702b60564438415b82ae0be44264159804a024a0abc093061a05363af85188127055c2ee8e9902ae0544049814d0a31055e04f8155873605120a8c02f039a14640108962829b06842ee83311e1a0d041be816f074d05164b1802f8316005404586df0d6e13942c582f91f1e3dd44c440259ef6022a010cf710342177414e8a2f029a13240bb802f070212b421e849b0042009408a81450dad05360d085dd044a0a74517825d03421774112829d145e375c31c85b682873b3431040ad8152032c39980ad190a300c0888b58814b0754052413f9c82285a09ec5a505c904ee25f801701620bfa04fc13b073207fc071804d02760be409e8039002e027c09f89890f86120c2de86e50bce192c713856d0ace261c143854309ae24e401c85bd0dba1a8432f87910c7a28bc102833b0a2e417c1cf818d12e504fe09d803903ba013409e803903a237d424187cc813f027c17c813d007207444c690590b721b7c32e8e471332027c17c898d0072077409d413d80b604ea04fc017027614ec78c877b082e0a9c2ed8055211e04f409d85b500de04fc04f8b62827f0c7429d80551e32176c3bd82a7082e423c09ecdd704dd04ee00b813b03b2277c2cf80390b721b7c7bc8a1e827702040ec8980826b34a40dd8d3c82630e6437a412f8a4a013208ec47f0099046e215804c822f0be44c040d589ee2b72060c51d018101ee5858545161d01b658082b9160501360268de30baa3a540368a9280570be4015406d823601b406a804d1bc639ac19b8a7e80db01b44fe890105f2257c15982d9009a3f0c03d8c43153101b64d889011bc60be44af8a35009a01b454680e923362a6474787f1051629f44f787e713f901b602690331f722a6432d8b290cbe3a3c3f889ef00da27f206ac117023628d42e7804d01aa2a347f48a990b96) (ReplayFast.packedGroup 6 0x1540548793002e447428e81d5131901663e187d320f23902025d0e901521ee200ecf31003e0be42d4918d1d1a171c1f18007001209cc1d8854d1d1e3f2476880770e0a06bc02c82f104123d0c6d2801d0096145200ec0eb00aa02a4032911d102a05f400e404b8f86012c45a8fbf065101660d7821b0c9245fc02c87c30fa641e40f98bc10a29001e003918b073616a400f81e6800f462c2d48f31003e1ab474a84d701f6172c2e685d509e60b3400d8006808f05d45bd401f808e0d6c17c901f0a32037402d801f1ed212b400a81f50ee201ae0c68025014a054202dc5b12146016a031c15509d625e202dc01f0a32038c2d88e5b0ad611b481582f50f05010e0ea82b3033500ae79882f9005605341868519145e0cec6eb80ab02560094720808e8057016c0218297054a14640558f0d02e200ac1aa405b80c61a72021c04304120dc47b4805b054a177426481710156146202dc2970bba1ca40468517083e0ad2021cf31008601ac0c6839b025e0a9c14e815705f226340c6805b007205dc26a81d680d7010c79882a7097e05dc22d85cf0bba35041b8839b0a01010e798829d054e0be40358015031a0644052804280d7005401284eb02a100ae0718f71061a18f439484ab0055018e0d0851880932f8c680823f195500c6018839b06020e640038785166d00c61cd80530176020c04283010f02040c2e585cf0b2e04c42e080b106aa0dfa011c02309ae169c17c8fef2271008e26b85a70b2e008c26b85a707323da401885cb000e3ed2018c5a707363a344ad80d10121008e2d383991ed2405437d40218042002c01883e123321ab42d38def089a16ec7b48c0508da033408f85550ca6051a010c00b0062169c2268def0885002e010803109ae0e647b48737004200c47ad807507360e640118f690016031405f806b004e1db4024806280d7077c20740638046017e05881208017002c010839b00623d6c03a84d70732008c7b484470826105c28b8f1b03ee009c3b681071b32017c024818f081202c4196405f804601d41d0804984ca1462010c021002a01240d4851907c20e54011843d07ce00c47b486fb01c6028c0fb851700c6068419885dd01562eac080805e80c702c41a74021802a012401081a88093002c04f402180620f841f380231ed2146425680e3004207dc0ed80a301620872011c00b088600c4011803b9ed201ac28c40238046104423940238062104c20b851703fa104c04b800b01360054018803b031e366412c9195004606a402480b302cd008e1ca8097007609646cc818f0062104c20b8517010e13d47b481f70df63bbc0d6802300aa2d541ab820901961584590914d02b219dc32c403b8062104c20b851700163da407280e301b2110c0fb83e48047063c0d7803a80171464457806305f200c404e81fb03fa07dc06085ad016e008c1c581a300ea07ac117800b054e40e4881818f1b321ccc0a8400b88120d3400580e3031e366408280b11771002e005848e818300c404e81fd00c60be429980b7915e0e7204ec8af111200c428b85710ade17446ca8031150e3da43b380e321822ab406e814b031e3664082803a80c700c47b483e707c2146425680e303ee028c28b85750ae215bc10f8d95016100ee0588b54806300ec018818680770274031803b006202dc57a82f912f23efc48991a5115102de050809d00c63cc42e9803b016e296c17c8b2912a21f7c47e888f235a029447b40b78142018c2e98e8d00760be459480b71bce01e43328946816f196c32f84950a5d028603185d31d1a00c445c409d80c63cc42e98e8d007600c40748b290b1a2b5c52a8aef0cca287a031c03100c603da04dc39b088500ee031901f007600c407a403b9f8603a44ef80310076026c2e9832905f246b424a892d014a242a04dc5d301d227344da82f912f2126442f91ad014a239a01dc031203e00ea031c55d0062110c018839b12c614743aa4055814202dc625810d175d00c66ce805507ce0e6c03180310136045c28e82f9130d026e21d80d2806310ec21a80310baa3a3404d8b0703da175474682d91b9a44147988ad723360274412409b85620b6404d851d15ba379c32d919b0cbe20ac3108f312239026e16c8dcd220a3cc404d8a591486466c3ed81ed013b03b4158865f027a027427d80f11875026e16c8dcd220a3cc42ea8ae5162e0294494919b1bce196c32f82b11ed2027426484a9053e20cc06580ed0c4204f41ac8faa80630b640c6801505f2062406082b101363efc0c5803102ce0aa4881818f016203b41638c2b184e196c22885a2813700540608ab501362d4c0ad409b85f200540c482b1018206340c780a50316002414e803902ce379c32d8aa50cbe07440f8813c80c701541cd8063203e10ec0d24063887627944ef851d13d5015604d919b1b3a026c6e691b31d1e11342d591051e620be47b4806300aa22547eb91231d46469417b807501922094017882a8193015406480cf036a039c49989d711d207541a6911d1961039e01781b3037626da067cadd005e270a064c0b315ba00bc56b406381363734747844d0b5644148d98d9d00c62b744f2882b016706d40768c3b03862d02031c09b1e62373422685ab1bb6027403140ad94be2b9451589eb067a01c2031c5d5070200bc09791b3088e0e445878063037e13dc0e18bae80c7))) (q (q (ReplayFast.packedGroup 6 0xedc25e881a802f005c79540638006414403181c1039a34a2031c00320a234940e98d3880ab000c024806f00c6013c838804f00f6123c24881650e3201548d380d680c701bc024800300d2048c048801101c6018c11940918886035a047c01f0066011c024800300d20e6c013809b0002023c032819300fd023e68c81cd1a39023601980f900ba01ac07e8ce480eb01d4221407f80fe2702045c0351392202c50787891599020e20f80071d39002e050800a803b00740564081803a293203fc01d0a5901f600e860880f7007485b406580ca002a03bc1e3001501d62e2800a80df171c005406d803a0e4a035c01d142101a6702800a80c700740d8403d803a00f2030c01d1029017e759800a80bb007488e405b803a41e202cc01d221d015e00e871e80ab007488940519ffa002a027c01d20e901365c0800a80973a5400540499b9a002a023c5c9001501162e0800a8087175400540418b7e002a01dc5a7001500e62e9800a806b00745214033803a0d32018c01d148900be00e8352805b00743ea402b803a2922014c01d14b500960058e8d0635005600e801480230044005400f808a1aa40b640018016407c00e800f000241e48e0401fa03e002a009c00b0b8e1ab405e83e8801f002c00780118b8e014435680bd1bc9003e697800f1a4606fc699400f804e000e356800a8003002c0008b8b0b8e000c5cd8c29022234ba001c00117160044639400180160004639810b1a5e043c6148007203e440a000c00b203e002c6e6801d021606bc0a4801d0016042c889816b1a62445461480bb17c6000c01680531956171c1f182071a6634bc3568d230002115427d8adc800700745f19115185200cc085911302d2346c0b58d3120ea02ec85b877718a6053c0d7813700260004103820b1a6632ac680872700923a240018267001e01a42fd8d3519e6157404c80df0a1e33742034013803a002c085911302d2346c0b58d31222a30a416e8d2f08aa171c4e54011822634ba004c00b001203a45778011005e36cc57a40118016001c17c8979001200440128b0d0016007440d800715a203a457785d3149a004c07689130c3e14f46cb88be8023002c594800985f2285c454800915de2bf40d480e3000e004435b8f8f15f1004600e800b10362b44526877f0cce46ac01a89d4801300744548afd149a038c0088009050e0a2c48983370a7e079409485e4802304bc00f8af48013002c00388a901c6009457e862f01362b442b686d10d22004402681d915ea01042d3895b001208246894027800e4142012c025101e06ac40d4025836a047456840238c8e056200fc02300150076798800a803730c469f84551a7500560a081ae801b06ac692400b8a32061c7b4800d221a04cc396800b002a13ca005c0e3031e00341cd910d115e172c6b68381099a0ee4005801e802b00341cc8f6901ba254c006c519001a009c00d807b05f2009400e808f002a001c0458173095a19ac330865b0d76197c8d5806d1fba06340bd8cfb02a2036c04f4027830e0be4012808f0566009c28c813702f2067c0a840278a32038c0c78027002a001c0458093013e06d40d4811b009a1a3c35b802a803b007405a4027830e001c28c802701c6022c0b9801d016a063c047819d026e0e7c00a866b0cc2196c35d865f235601b40bc809f19f600a40c6402b9f1e00e2014c7671ec5009e0478151033a010c00a401f800e01fc075401d8056061a00dc4950125005e04a8df0802306cc097804c801b038c0c740098012070c0e98b8a801303cc5c840078a32005c0048007001a060400f80e301f6006a006c01d001a005c00482f90ad5003617c80070012009c008800d005605fa006c2a9002e001c014801f000e02c400b8011031e009c00a8009006200340314031837a04740c28cac80230aa4008802b000e0be400b80111f76009c00a8009003e00c40038fbb002e005400f816302c2057c1588f87007100c60c9803b0171004600f80070162005c17c818f004e109400a800908120d3465480310022013c02385d9055e133412c8dbd0659011e0ca803b832625e40098154804f009c004801f0076015c2219025008e146403e908b0e8a123a023c02700761464004902500ae007c1a9800701c602c42048d1e8077009c0038009003e00ac28c80e300bd00c600b80091129009e00b8009004e35bc72d8d5f039232545d44027800e005c00a8009003e063c69980b1010200ac6b78895023a0044031401d8022146200dc01700120e7200bc51901ba005c1cc8f6912a5005e28c800701c6063c004806f002e007c00d80270162110c037817f0039009e003800900de006c06e80111ed205fc221872d01c6063c00b8399004e0074018803b000e07140fb8177097e011c62281111ae100ee10d829704ea3fec8788ec3233e03ba018c053041a021401882310b263fea00ecc291a5e04440878b8b1b7a31ca00dc02b01ba0e640038009002e0044071806f0036009c00f80b1027616b43c2401b831e018402e83011ee2051408c8732802f0aa4066801f21523b3c2484009873600ec003800905f201ac00a4007803e001c2d4801705f2448200bc5a920623f2400482f9000e16a4798801f1d1a4634747854d0b9a0eb41d8827300360f8c00e84ad038e086c1788f431b4a463c12c83f1092604ac025805901d6) (ReplayFast.packedGroup 5 0x940418af52206206c00a80190052133c0768197002211446194001800e010c00f82a905f200044bc806520de01cc32d865f15a2206c31089d48003007c019801b00020aa4005800722060be40218039005e1eac054803d003200d40c18c8305ce022c4c6403d815211d400a801900520f8c008402f803e008e24a807e80370004154800b000e007c8818043007216ec602803f07c23664010802f01d6016c0388d531906019c6a84013990204fa000c013004e000472d401380260aa40148007003e440c021803900a60214043884b0aae2c940464013803e0be400d801300024482009c007008600e404840018b96001c1cd8fb507320002008ccd31a9635446588d0b1a8613ec0dc85650045002e1ca80070016004c00883c51b3a3b6c02f804e80230e540098011017600f408a400180ee0002018d1b3000100ae882800080530834000401d824e000200dc0410001006610a8000802b084c0004013824a0002008c001001a0e541cd81250b06030c02b803d0921003600082f9001a36f409280070016124402b80d6801b000409281411d59002e01d804500860aa4003804f20e2000e00a8490800300440008003001a34e4009800a801b003400f804900de00440008055000601a4009800b0b76301475e83e718ee34f40968dcb00cd004e00f804900de0044000808f00d216ec60288891d7a008409a400d802200040348075000e004c0018029002600d40d9804900220004009803500060d940068008802701a40098dd70022000412e84468027004c034801100020134221401380220004001836500aa004c084907b037e415200bc0430991004e008800100aa01a40628443088e010c1c04011800e007c2128055011e01a403180490022004c00c80171036006c00e80310a3a00aa00ec055003e018c212801100260be4034808f0092006400b881b003625e400e89cd15962bac158856502850076034851d15f9006e2bd83b6802f007c2128013002e01540198c80802f007c2128063002244a403480030092005c127801300aa347463790851a3e3094690810f0abe205a00cc01300c601a4024801f084a00440018b172206006412780171a3e157c690401980d2000c0318b1715ba006425f801a80331094008804900aa000c03480190abe0eda00cc4251052204c2af801880270cec0318047003e1094008806900260f8c03d849121520174032801d084a01540478019085a147455b405d803e000c02e407b80d20124001801700f6349469c8d3b09ee157c58b407b803e10940318011225201a40018049002e011c02a807b00ca12f46388c7917fe115c06a407b98ee)) (q (ReplayFast.packedGroup 4 0x401e84950059000600680050066000423a818318fd0006002800b0012001c01984b50056003400d82a90112000402582f900f2038402280250cba088c2c98591002a00a433d81cf06ba12b402c400d800e0014004802b0002012c0418033006a01ac56e800d05523fe2006c0a9030600a46418c7b09f6318a004c0050066002401180048013320401080088017001425a8001000e011401d80270056002c06b801d003200a40298085010e212c84485590119002e00080450076009c00284b50066001c7ec8021001201ac03e81ab1ac500260578d50800b0014036800d00a2002400380310056005c0088001008a00ec03e8021190e03ac02d80e31dde018438e8bed0272316a004c00500da00340288007005600841f380eb0552016a002c00d000a00cc0048011006200845cc8d510392351a004c051000e00245684005800e0024002800b00a22b42002c0090066001c015800b00420f9c01b8d5118722e64641816f014e054c351800f0c260012004c033000e0024009802b00370f84010801a802700240198001000e011401d80270042004a00dc1991a8d004e6a3802b03310046003912e80130024006c00b0019002602880c700a200cc161800900a2124409580128013020450b906f0066001c000800913aa0e6c02582a915de) (ReplayFast.packedGroup 1 0x3e001c00284b500020aa40279071096a000a000c00500460034003800b000a00ac019801b0552))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25032 : (runProg 6 (evenMask 217) (s25032,get4 s25032 0) p25032).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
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
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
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
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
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
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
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
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h63 h64 h84 h93 h102 h106 h108 h109 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have u98 := (R (R (R (R u106 (R Z2183 u105 105) 106) u108 108) u110 110) u122 122)
  have u74 := (R (R (R (R u106 (R Z2185 u105 105) 106) u108 108) u110 110) u122 122)
  have u66 := (R u98 (R u74 (R u65 Z70 65) 74) 98)
  have u10 := (R u74 Z440 74)
  have u34 := (R u98 Z1712 98)
  have good : Claims4 f s25032 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4858 u63 63) u102 102) u127 127),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z969,(R (R Z5535 u93 93) u102 102),Z969,Z969⟩,⟨(R u7 Z1986 7),Z7193,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3376⟩,⟨⟨(R u71 Z319 71),Z4982,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1172 71),Z5690,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2261,Z7458,Z2261,Z2261⟩,Z3620⟩,⟨⟨Z540,(R (R Z5257 u63 63) u127 127),Z540,Z540⟩,⟨Z1391,(R Z5853 u117 117),Z1391,Z1391⟩,⟨Z2635,(R Z7692 u28 28),Z2635,Z2635⟩,Z4022⟩,⟨⟨Z775,(R (R Z5407 u63 63) u127 127),Z775,Z775⟩,⟨Z1657,Z6832,Z1657,Z1657⟩,Z2928,Z4674⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4891,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5577 u93 93) u117 117),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u71 Z2022 71),Z7241,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3437⟩,⟨⟨(R u7 Z336 7),(R Z5007 u102 102),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1221 84),(R Z5722 u102 102),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z2425 u45 45) u63 63),Z7513,(R (R Z2425 u45 45) u63 63),(R (R Z2425 u45 45) u63 63)⟩,Z3716⟩,⟨⟨Z577,Z5305,Z577,Z577⟩,⟨(R u84 Z1440 84),Z6716,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2669,(R Z7740 u28 28),Z2669,Z2669⟩,Z4110⟩,⟨⟨Z800,(R Z5443 u102 102),Z800,Z800⟩,⟨Z1770,(R Z6867 u116 116),Z1770,Z1770⟩,(R u57 Z3032 57),Z4745⟩⟩,⟨⟨⟨Z141,Z4932,Z141,Z141⟩,⟨Z1103,Z5622,Z1103,Z1103⟩,⟨Z2076,Z7277,Z2076,Z2076⟩,Z3501⟩,⟨⟨(R u71 Z368 71),Z5042,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1282 u93 93),(R (R Z5748 u102 102) u117 117),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2489,(R Z7588 u28 28),Z2489,Z2489⟩,Z3799⟩,⟨⟨(R u74 Z679 74),(R Z5334 u93 93),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1559,(R Z6760 u108 108),Z1559,Z1559⟩,⟨(R (R Z2821 u102 102) u117 117),(R (R Z7768 u28 28) u116 116),(R (R Z2821 u102 102) u117 117),(R (R Z2821 u102 102) u117 117)⟩,Z4334⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5463 u63 63) u102 102) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1815,Z6950,Z1815,Z1815⟩,(R (R (R Z3118 u108 108) u116 116) u122 122),Z4797⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4960,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1129,(R (R Z5652 u63 63) u127 127),Z1129,Z1129⟩,⟨Z2232,(R Z7413 u28 28),Z2232,Z2232⟩,Z3568⟩,⟨⟨(R u74 Z478 74),Z5205,(R u74 Z478 74),(R u74 Z478 74)⟩,⟨(R Z1363 u28 28),(R (R (R Z5813 u63 63) u117 117) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2556 u117 117),(R Z7627 u108 108),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3860⟩,⟨⟨(R u7 Z723 7),(R Z5364 u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1633,Z6794,Z1633,Z1633⟩,⟨Z2885,(R Z7827 u108 108),Z2885,Z2885⟩,Z4502⟩,⟨⟨Z897,(R Z5499 u117 117),Z897,Z897⟩,⟨(R u98 Z1845 98),(R Z6992 u28 28),(R u98 Z1845 98),(R u98 Z1845 98)⟩,Z3318,(R Z4838 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4872 u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1001 84),(R (R Z5539 u93 93) u102 102),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u7 Z1993 7),(R Z7200 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3384⟩,⟨⟨(R u71 Z324 71),(R Z4987 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1196,Z5695,Z1196,Z1196⟩,⟨(R Z2266 u42 42),(R Z7475 u108 108),(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3647⟩,⟨⟨Z545,(R Z5266 u102 102),Z545,Z545⟩,⟨(R u84 Z1422 84),(R Z5857 u117 117),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2655,(R Z7696 u28 28),Z2655,Z2655⟩,Z4030⟩,⟨⟨Z782,(R (R (R Z5414 u63 63) u117 117) u127 127),Z782,Z782⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z6841 u28 28),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,(R u57 Z2941 57),Z4698⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4895,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1046,(R Z5584 u93 93),Z1046,Z1046⟩,⟨Z2041,(R Z7252 u28 28),Z2041,Z2041⟩,Z3447⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5011 u63 63) u102 102) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1227 84),(R (R Z5734 u102 102) u117 117),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u109 Z2431 109),(R Z7522 u28 28),(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3732⟩,⟨⟨(R Z597 u108 108),(R (R Z5311 u63 63) u127 127),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6724,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2677,(R (R Z7752 u28 28) u116 116),Z2677,Z2677⟩,Z4246⟩,⟨⟨Z804,Z5449,Z804,Z804⟩,⟨Z1790,(R Z6876 u116 116),Z1790,Z1790⟩,(R u121 Z3047 121),Z4749⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4940,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1109,Z5635,Z1109,Z1109⟩,⟨(R Z2080 u102 102),(R (R Z7288 u108 108) u116 116),(R Z2080 u102 102),(R Z2080 u102 102)⟩,Z3517⟩,⟨⟨Z387,(R (R Z5046 u63 63) u127 127),Z387,Z387⟩,⟨(R (R (R Z1312 u10 10) u28 28) u58 58),(R (R (R Z5752 u63 63) u102 102) u127 127),(R (R (R Z1312 u10 10) u28 28) u58 58),(R (R (R Z1312 u10 10) u28 28) u58 58)⟩,⟨(R (R Z2503 u108 108) u110 110),(R (R Z7593 u28 28) u108 108),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z3805⟩,⟨⟨(R u74 Z689 74),(R Z5341 u102 102),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1585,Z6772,Z1585,Z1585⟩,⟨Z2837,Z7781,Z2837,Z2837⟩,(R (R (R Z4418 u63 63) u93 93) u127 127)⟩,⟨⟨(R u65 Z853 65),Z5478,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1823,(R Z6961 u28 28),Z1823,Z1823⟩,(R (R (R Z3123 u108 108) u116 116) u122 122),(R Z4809 u117 117)⟩⟩,⟨⟨⟨Z268,(R (R Z4965 u63 63) u127 127),Z268,Z268⟩,⟨(R u7 Z1139 7),(R Z5658 u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2237 u105 105) u108 108),(R Z7434 u28 28),(R (R Z2237 u105 105) u108 108),(R (R Z2237 u105 105) u108 108)⟩,Z3579⟩,⟨⟨(R u74 (R Z487 u66 66) 74),Z5217,(R u74 (R Z487 u66 66) 74),(R u74 (R Z487 u66 66) 74)⟩,⟨Z1370,Z5838,Z1370,Z1370⟩,⟨(R (R (R Z2585 u34 34) u54 54) u58 58),(R Z7633 u28 28),(R (R (R Z2585 u34 34) u54 54) u58 58),(R (R (R Z2585 u34 34) u54 54) u58 58)⟩,Z3864⟩,⟨⟨(R u71 Z739 71),(R Z5370 u102 102),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1641,Z6807,Z1641,Z1641⟩,⟨(R (R Z2900 u54 54) u64 64),Z7831,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,(R (R Z4512 u63 63) u127 127)⟩,⟨⟨Z908,Z5506,Z908,Z908⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z7000 u28 28),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,Z3337,Z4844⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4883,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z1008 84),(R (R (R Z5558 u63 63) u93 93) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u71 Z2007 71),(R Z7211 u108 108),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3390⟩,⟨⟨(R u71 Z328 71),(R Z4991 u102 102),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1207 u20 20),Z5700,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R Z7485 u108 108),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125)⟩,Z3654⟩,⟨⟨Z555,Z5296,Z555,Z555⟩,⟨Z1427,(R (R Z5862 u63 63) u127 127),Z1427,Z1427⟩,⟨Z2659,(R Z7723 u108 108),Z2659,Z2659⟩,(R (R Z4046 u63 63) u127 127)⟩,⟨⟨Z788,(R (R Z5420 u93 93) u102 102),Z788,Z788⟩,⟨(R u65 Z1701 65),(R (R Z6846 u28 28) u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u121 Z2955 121),Z4722⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4901,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5592,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2052,(R Z7256 u28 28),Z2052,Z2052⟩,Z3471⟩,⟨⟨(R u7 Z344 7),Z5027,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1239 57),(R Z5738 u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u109 Z2440 109),(R Z7535 u108 108),(R u109 Z2440 109),(R u109 Z2440 109)⟩,Z3754⟩,⟨⟨(R u109 Z629 109),Z5321,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u126 Z1542 126),Z6750,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2691 u20 20),(R Z7760 u28 28),(R Z2691 u20 20),(R Z2691 u20 20)⟩,Z4278⟩,⟨⟨Z808,(R (R Z5453 u63 63) u127 127),Z808,Z808⟩,⟨Z1796,(R Z6881 u116 116),Z1796,Z1796⟩,(R u121 Z3060 121),Z4775⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4947,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1119,(R Z5639 u117 117),Z1119,Z1119⟩,⟨Z2191,(R Z7322 u28 28),Z2191,Z2191⟩,Z3546⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R Z5051 u117 117),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1325,(R (R Z5801 u63 63) u127 127),Z1325,Z1325⟩,⟨(R u57 Z2512 57),Z7598,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3828⟩,⟨⟨(R u7 Z707 7),(R (R Z5351 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1603 u93 93) u127 127),Z6780,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2858,(R (R Z7792 u108 108) u116 116),Z2858,Z2858⟩,Z4441⟩,⟨⟨Z864,Z5491,Z864,Z864⟩,⟨Z1827,(R Z6978 u108 108),Z1827,Z1827⟩,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R Z4823 u93 93)⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z4972 u93 93),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u7 Z1148 7),(R (R (R Z5662 u63 63) u102 102) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2247,(R Z7446 u28 28),Z2247,Z2247⟩,Z3594⟩,⟨⟨Z515,(R Z5232 u93 93),Z515,Z515⟩,⟨Z1375,(R Z5843 u117 117),Z1375,Z1375⟩,⟨(R u98 Z2605 98),(R Z7643 u28 28),(R u98 Z2605 98),(R u98 Z2605 98)⟩,Z3881⟩,⟨⟨(R u71 Z746 71),Z5387,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1649,(R Z6816 u116 116),Z1649,Z1649⟩,⟨Z2912,(R Z7845 u108 108),Z2912,Z2912⟩,Z4594⟩,⟨⟨(R Z940 u20 20),(R (R Z5510 u93 93) u102 102),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1920 u102 102) u117 117),(R (R Z7032 u108 108) u116 116),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,Z3352,(R (R Z4848 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4887,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5572 u93 93),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u71 Z2016 71),Z7224,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3427⟩,⟨⟨(R u71 Z332 71),(R Z4998 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1215 84),(R (R Z5706 u63 63) u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z7502 u28 28),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3690⟩,⟨⟨(R (R Z572 u10 10) u28 28),Z5300,(R (R Z572 u10 10) u28 28),(R (R Z572 u10 10) u28 28)⟩,⟨Z1433,(R (R Z5868 u63 63) u127 127),Z1433,Z1433⟩,⟨(R Z2663 u116 116),(R Z7734 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z4062⟩,⟨⟨Z796,(R Z5428 u93 93),Z796,Z796⟩,⟨(R u106 (R u98 Z1746 98) 106),(R Z6854 u116 116),(R u106 (R u98 Z1746 98) 106),(R u106 (R u98 Z1746 98) 106)⟩,Z3018,Z4734⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4923 u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1077,(R Z5602 u102 102),Z1077,Z1077⟩,⟨Z2064,(R Z7263 u116 116),Z2064,Z2064⟩,Z3489⟩,⟨⟨(R u71 Z364 71),(R Z5038 u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1270 121),(R (R Z5743 u102 102) u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2461,(R Z7568 u28 28),Z2461,Z2461⟩,Z3778⟩,⟨⟨Z654,(R (R Z5326 u63 63) u127 127),Z654,Z654⟩,⟨(R Z1547 u93 93),(R Z6754 u28 28),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R (R Z7764 u28 28) u108 108) u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R Z4310 u63 63) u127 127)⟩,⟨⟨(R u1 Z814 1),(R Z5459 u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1805,Z6906,Z1805,Z1805⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z4783 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4954,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1125,Z5644,Z1125,Z1125⟩,⟨Z2207,(R Z7379 u108 108),Z2207,Z2207⟩,Z3551⟩,⟨⟨(R u106 (R u74 Z470 74) 106),(R (R Z5055 u63 63) u127 127),(R u106 (R u74 Z470 74) 106),(R u106 (R u74 Z470 74) 106)⟩,⟨Z1341,(R Z5807 u117 117),Z1341,Z1341⟩,⟨(R u121 Z2541 121),(R Z7614 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3841⟩,⟨⟨(R u7 Z716 7),Z5358,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1614,Z6786,Z1614,Z1614⟩,⟨(R Z2876 u127 127),(R Z7819 u108 108),(R Z2876 u127 127),(R Z2876 u127 127)⟩,Z4485⟩,⟨⟨(R Z887 u20 20),(R Z5495 u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1837,Z6985,Z1837,Z1837⟩,(R u126 Z3304 126),(R Z4834 u117 117)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z4977 u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1165 71),Z5677,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2251,(R Z7452 u28 28),Z2251,Z2251⟩,Z3614⟩,⟨⟨Z529,(R Z5247 u102 102),Z529,Z529⟩,⟨Z1385,(R (R (R Z5849 u63 63) u117 117) u127 127),Z1385,Z1385⟩,⟨Z2620,(R Z7651 u28 28),Z2620,Z2620⟩,Z3997⟩,⟨⟨Z758,(R (R Z5402 u63 63) u127 127),Z758,Z758⟩,⟨Z1653,Z6822,Z1653,Z1653⟩,⟨Z2924,(R (R Z7851 u108 108) u116 116),Z2924,Z2924⟩,Z4614⟩,⟨⟨(R u84 Z948 84),(R Z5529 u93 93),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u46 Z1939 46),Z7188,(R u46 Z1939 46),(R u46 Z1939 46)⟩,Z3359,(R Z4854 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4869,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z997 84),(R (R Z5536 u93 93) u102 102),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1987 7),Z7195,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3378⟩,⟨⟨(R u71 Z320 71),Z4984,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1174 71),Z5691,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2262,(R Z7459 u116 116),Z2262,Z2262⟩,Z3642⟩,⟨⟨Z541,(R Z5261 u102 102),Z541,Z541⟩,⟨Z1392,Z5854,Z1392,Z1392⟩,⟨Z2637,(R (R Z7693 u28 28) u108 108),Z2637,Z2637⟩,Z4024⟩,⟨⟨Z777,Z5409,Z777,Z777⟩,⟨Z1658,(R Z6835 u108 108),Z1658,Z1658⟩,(R Z2929 u116 116),Z4682⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4892,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,(R Z5578 u93 93),Z1023,Z1023⟩,⟨(R u71 Z2023 71),(R Z7244 u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3441⟩,⟨⟨(R u7 Z337 7),(R (R Z5008 u102 102) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1223,(R (R (R Z5724 u63 63) u102 102) u127 127),Z1223,Z1223⟩,⟨(R Z2426 u63 63),Z7515,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3725⟩,⟨⟨(R u74 Z583 74),(R (R Z5306 u63 63) u127 127),(R u74 Z583 74),(R u74 Z583 74)⟩,⟨Z1443,Z6717,Z1443,Z1443⟩,⟨Z2671,(R Z7749 u28 28),Z2671,Z2671⟩,Z4114⟩,⟨⟨Z801,Z5445,Z801,Z801⟩,⟨Z1773,Z6868,Z1773,Z1773⟩,(R u57 Z3033 57),Z4746⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4934,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1104,(R (R Z5624 u63 63) u127 127),Z1104,Z1104⟩,⟨(R Z2077 u102 102),Z7284,(R Z2077 u102 102),(R Z2077 u102 102)⟩,Z3503⟩,⟨⟨(R u71 Z369 71),(R Z5043 u117 117),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1288,(R (R (R (R Z5749 u63 63) u102 102) u117 117) u127 127),Z1288,Z1288⟩,⟨Z2500,(R Z7590 u28 28),Z2500,Z2500⟩,Z3800⟩,⟨⟨Z680,(R Z5335 u93 93),Z680,Z680⟩,⟨Z1574,Z6761,Z1574,Z1574⟩,⟨Z2825,(R Z7778 u108 108),Z2825,Z2825⟩,Z4359⟩,⟨⟨(R u65 Z847 65),Z5475,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1816,Z6952,Z1816,Z1816⟩,(R (R Z3119 u116 116) u122 122),(R (R Z4798 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4961,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5654 u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2233,Z7414,Z2233,Z2233⟩,Z3570⟩,⟨⟨(R u106 (R u74 Z479 74) 106),(R (R Z5207 u63 63) u127 127),(R u106 (R u74 Z479 74) 106),(R u106 (R u74 Z479 74) 106)⟩,⟨(R Z1364 u28 28),Z5814,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2560,(R (R Z7628 u108 108) u116 116),Z2560,Z2560⟩,Z3861⟩,⟨⟨(R u7 Z725 7),(R Z5366 u102 102),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1634,Z6795,Z1634,Z1634⟩,⟨Z2888,(R (R Z7828 u108 108) u116 116),Z2888,Z2888⟩,Z4506⟩,⟨⟨(R u84 Z901 84),Z5500,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u98 Z1848 98),(R Z6996 u28 28),(R u98 Z1848 98),(R u98 Z1848 98)⟩,Z3326,Z4840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4873,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1002 84),(R (R Z5540 u93 93) u102 102),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1995 7),Z7201,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3385⟩,⟨⟨(R u71 Z325 71),Z4988,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1197,Z5696,Z1197,Z1197⟩,⟨(R Z2268 u42 42),(R Z7481 u116 116),(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3649⟩,⟨⟨Z546,(R (R (R Z5267 u63 63) u102 102) u127 127),Z546,Z546⟩,⟨Z1423,(R (R (R Z5859 u63 63) u117 117) u127 127),Z1423,Z1423⟩,⟨Z2656,(R Z7701 u108 108),Z2656,Z2656⟩,Z4037⟩,⟨⟨Z783,Z5415,Z783,Z783⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z6843 u28 28),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,(R u57 Z2946 57),Z4702⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4897 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1050,(R (R (R Z5585 u63 63) u93 93) u127 127),Z1050,Z1050⟩,⟨Z2042,(R (R Z7253 u28 28) u108 108),Z2042,Z2042⟩,Z3454⟩,⟨⟨(R u7 Z341 7),Z5022,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1228,(R Z5735 u102 102),Z1228,Z1228⟩,⟨Z2432,(R Z7526 u28 28),Z2432,Z2432⟩,Z3742⟩,⟨⟨Z599,(R (R Z5312 u63 63) u127 127),Z599,Z599⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6727 u108 108),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2678,(R Z7753 u28 28),Z2678,Z2678⟩,Z4248⟩,⟨⟨Z805,(R Z5450 u117 117),Z805,Z805⟩,⟨Z1791,(R Z6878 u108 108),Z1791,Z1791⟩,(R u121 Z3048 121),(R (R Z4750 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4941 u102 102),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1114,Z5636,Z1114,Z1114⟩,⟨Z2081,(R Z7289 u108 108),Z2081,Z2081⟩,Z3519⟩,⟨⟨(R u1 Z398 1),(R Z5047 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),Z5796,(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58)⟩,⟨(R Z2504 u110 110),(R Z7594 u28 28),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3806⟩,⟨⟨(R u74 Z690 74),Z5346,(R u74 Z690 74),(R u74 Z690 74)⟩,⟨(R Z1600 u93 93),(R Z6775 u108 108),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2838,(R Z7787 u108 108),Z2838,Z2838⟩,(R (R (R Z4419 u63 63) u93 93) u127 127)⟩,⟨⟨(R u65 Z854 65),(R (R Z5480 u63 63) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1824,(R Z6967 u108 108),Z1824,Z1824⟩,(R u126 Z3201 126),Z4810⟩⟩,⟨⟨⟨Z269,(R Z4967 u93 93),Z269,Z269⟩,⟨(R u7 Z1141 7),(R (R Z5659 u102 102) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2238 u105 105) u108 108),Z7435,(R (R Z2238 u105 105) u108 108),(R (R Z2238 u105 105) u108 108)⟩,Z3589⟩,⟨⟨Z493,Z5220,Z493,Z493⟩,⟨Z1372,Z5840,Z1372,Z1372⟩,⟨(R (R (R Z2586 u34 34) u54 54) u58 58),Z7636,(R (R (R Z2586 u34 34) u54 54) u58 58),(R (R (R Z2586 u34 34) u54 54) u58 58)⟩,Z3866⟩,⟨⟨(R u71 Z740 71),(R Z5371 u102 102),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1643,(R Z6808 u28 28),Z1643,Z1643⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7832 u116 116),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,(R Z4542 u102 102)⟩,⟨⟨(R Z915 u66 66),(R (R Z5507 u63 63) u127 127),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨Z1871,(R Z7018 u108 108),Z1871,Z1871⟩,Z3339,(R Z4845 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4884,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1010 84),(R Z5566 u93 93),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u71 Z2010 71),(R Z7217 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3422⟩,⟨⟨(R u71 Z329 71),Z4995,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1209 84),(R (R Z5701 u63 63) u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R Z7486 u116 116),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125)⟩,Z3656⟩,⟨⟨Z564,(R (R Z5297 u63 63) u127 127),Z564,Z564⟩,⟨(R u84 Z1428 84),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2660 u116 116),(R Z7725 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z4054⟩,⟨⟨Z790,(R Z5424 u93 93),Z790,Z790⟩,⟨(R u65 Z1704 65),(R Z6847 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z2957 121),(R (R Z4726 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4902 u63 63) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5594 u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2055,Z7258,Z2055,Z2055⟩,Z3472⟩,⟨⟨(R u71 Z361 71),(R (R Z5028 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1242 57),(R Z5740 u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2452 u127 127),(R Z7548 u108 108),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3756⟩,⟨⟨(R u109 Z632 109),Z5322,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u126 Z1544 126),Z6751,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2735,(R (R Z7761 u28 28) u116 116),Z2735,Z2735⟩,Z4290⟩,⟨⟨Z809,(R Z5455 u102 102),Z809,Z809⟩,⟨Z1797,(R Z6883 u116 116),Z1797,Z1797⟩,(R Z3069 u127 127),Z4777⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4949,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1121,Z5640,Z1121,Z1121⟩,⟨Z2194,(R Z7357 u28 28),Z2194,Z2194⟩,Z3547⟩,⟨⟨(R u65 Z424 65),(R Z5052 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u74 Z1326 74),Z5802,(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨(R u57 Z2515 57),(R Z7601 u108 108),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3829⟩,⟨⟨(R u7 Z710 7),(R Z5352 u102 102),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1604 u127 127),Z6782,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z7794 u116 116),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,(R (R Z4466 u63 63) u127 127)⟩,⟨⟨Z869,Z5492,Z869,Z869⟩,⟨Z1828,(R Z6980 u116 116),Z1828,Z1828⟩,(R u126 Z3301 126),(R (R (R Z4825 u63 63) u93 93) u127 127)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u102 102),(R Z4973 u93 93),(R (R Z295 u66 66) u102 102),(R (R Z295 u66 66) u102 102)⟩,⟨(R u7 Z1149 7),Z5673,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2248,(R Z7448 u28 28),Z2248,Z2248⟩,Z3610⟩,⟨⟨Z518,(R (R (R Z5234 u63 63) u93 93) u127 127),Z518,Z518⟩,⟨Z1379,Z5844,Z1379,Z1379⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z7647 u28 28),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3939⟩,⟨⟨(R u71 Z748 71),(R (R Z5389 u63 63) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1650,Z6817,Z1650,Z1650⟩,⟨Z2913,(R Z7846 u116 116),Z2913,Z2913⟩,Z4598⟩,⟨⟨(R Z942 u20 20),(R (R Z5521 u93 93) u102 102),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u46 Z1926 46),(R Z7033 u108 108),(R u46 Z1926 46),(R u46 Z1926 46)⟩,Z3353,(R Z4850 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4888 u63 63) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5573 u93 93) u117 117),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u71 Z2018 71),(R Z7225 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3428⟩,⟨⟨(R u71 Z333 71),Z4999,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1217,(R (R Z5707 u63 63) u127 127),Z1217,Z1217⟩,⟨(R u46 (R (R Z2370 u42 42) u45 45) 46),Z7505,(R u46 (R (R Z2370 u42 42) u45 45) 46),(R u46 (R (R Z2370 u42 42) u45 45) 46)⟩,Z3691⟩,⟨⟨(R u74 Z573 74),Z5301,(R u74 Z573 74),(R u74 Z573 74)⟩,⟨(R u84 Z1434 84),(R (R (R Z5870 u63 63) u117 117) u127 127),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R Z2664 u116 116),(R Z7736 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R Z4078 u102 102)⟩,⟨⟨Z797,Z5431,Z797,Z797⟩,⟨(R u106 (R u98 Z1752 98) 106),Z6864,(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,(R u57 Z3020 57),Z4739⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4925,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1079,(R Z5603 u102 102),Z1079,Z1079⟩,⟨Z2073,(R Z7274 u108 108),Z2073,Z2073⟩,Z3491⟩,⟨⟨(R u71 Z365 71),Z5039,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1271 121),(R Z5744 u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2463,Z7577,Z2463,Z2463⟩,Z3780⟩,⟨⟨(R u46 Z656 46),(R Z5328 u93 93),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1553,Z6755,Z1553,Z1553⟩,⟨(R u126 Z2809 126),(R (R Z7765 u28 28) u108 108),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R (R Z4311 u63 63) u127 127)⟩,⟨⟨(R u1 Z823 1),(R (R Z5460 u102 102) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1808,(R Z6907 u28 28),Z1808,Z1808⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z4785 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4955 u102 102),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1126,(R (R Z5646 u63 63) u127 127),Z1126,Z1126⟩,⟨Z2210,(R Z7381 u116 116),Z2210,Z2210⟩,Z3563⟩,⟨⟨(R u74 Z472 74),(R (R Z5056 u63 63) u127 127),(R u74 Z472 74),(R u74 Z472 74)⟩,⟨Z1355,Z5808,Z1355,Z1355⟩,⟨(R u121 Z2542 121),Z7615,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3854⟩,⟨⟨(R u7 Z719 7),Z5360,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6789 u108 108),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2877 u117 117) u127 127),Z7820,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z4486⟩,⟨⟨(R u84 Z891 84),Z5496,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1838,Z6987,Z1838,Z1838⟩,(R u126 Z3305 126),Z4835⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R (R Z4978 u63 63) u93 93) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1167 71),Z5678,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2252,Z7454,Z2252,Z2252⟩,Z3615⟩,⟨⟨Z531,Z5249,Z531,Z531⟩,⟨Z1386,Z5850,Z1386,Z1386⟩,⟨Z2623,(R Z7669 u108 108),Z2623,Z2623⟩,Z4002⟩,⟨⟨Z770,Z5403,Z770,Z770⟩,⟨Z1654,Z6824,Z1654,Z1654⟩,⟨(R Z2925 u116 116),(R Z7852 u116 116),(R Z2925 u116 116),(R Z2925 u116 116)⟩,(R (R Z4618 u63 63) u127 127)⟩,⟨⟨(R u84 Z950 84),(R Z5530 u93 93),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1977,Z7189,Z1977,Z1977⟩,Z3372,(R (R Z4855 u102 102) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4870,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z998 84),(R (R Z5537 u93 93) u102 102),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1990 7),(R Z7198 u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3380⟩,⟨⟨(R u71 Z321 71),Z4985,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1175 71),(R (R Z5692 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2263 u42 42),(R Z7470 u108 108),(R Z2263 u42 42),(R Z2263 u42 42)⟩,Z3644⟩,⟨⟨Z543,(R Z5262 u102 102),Z543,Z543⟩,⟨Z1393,Z5855,Z1393,Z1393⟩,⟨Z2651,(R Z7694 u28 28),Z2651,Z2651⟩,Z4025⟩,⟨⟨Z779,Z5410,Z779,Z779⟩,⟨Z1659,(R Z6837 u116 116),Z1659,Z1659⟩,(R Z2930 u116 116),Z4686⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4893 u63 63) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1032,(R (R (R Z5580 u63 63) u93 93) u127 127),Z1032,Z1032⟩,⟨Z2030,(R Z7248 u28 28),Z2030,Z2030⟩,Z3443⟩,⟨⟨(R u7 Z338 7),(R Z5009 u102 102),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1225 84),(R Z5732 u102 102),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u109 Z2428 109),(R Z7518 u108 108),(R u109 Z2428 109),(R u109 Z2428 109)⟩,Z3727⟩,⟨⟨(R u74 Z584 74),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u74 Z584 74),(R u74 Z584 74)⟩,⟨Z1461,Z6719,Z1461,Z1461⟩,⟨Z2672,(R (R Z7750 u28 28) u108 108),Z2672,Z2672⟩,Z4218⟩,⟨⟨Z802,Z5447,Z802,Z802⟩,⟨Z1787,(R Z6870 u108 108),Z1787,Z1787⟩,(R u57 Z3034 57),(R Z4747 u117 117)⟩⟩,⟨⟨⟨Z163,Z4935,Z163,Z163⟩,⟨Z1107,Z5632,Z1107,Z1107⟩,⟨(R Z2078 u102 102),Z7286,(R Z2078 u102 102),(R Z2078 u102 102)⟩,Z3505⟩,⟨⟨(R u71 Z370 71),Z5044,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5750 u102 102),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z7591 u28 28),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3801⟩,⟨⟨(R u74 Z683 74),(R Z5337 u93 93),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R Z1579 u63 63),(R Z6762 u116 116),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2826,Z7779,Z2826,Z2826⟩,Z4362⟩,⟨⟨(R u65 Z849 65),Z5476,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1817,(R Z6955 u108 108),Z1817,Z1817⟩,(R (R Z3120 u108 108) u122 122),Z4801⟩⟩,⟨⟨⟨Z247,(R Z4962 u117 117),Z247,Z247⟩,⟨(R u7 Z1135 7),(R Z5656 u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2234,(R Z7419 u108 108),Z2234,Z2234⟩,Z3572⟩,⟨⟨(R u106 (R u74 Z482 74) 106),Z5210,(R u106 (R u74 Z482 74) 106),(R u106 (R u74 Z482 74) 106)⟩,⟨(R Z1365 u28 28),(R (R Z5815 u63 63) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R (R Z2581 u34 34) u54 54) u58 58),(R Z7630 u116 116),(R (R (R Z2581 u34 34) u54 54) u58 58),(R (R (R Z2581 u34 34) u54 54) u58 58)⟩,Z3862⟩,⟨⟨(R u71 Z733 71),(R Z5367 u102 102),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1637,(R Z6802 u108 108),Z1637,Z1637⟩,⟨Z2897,(R Z7829 u108 108),Z2897,Z2897⟩,Z4508⟩,⟨⟨(R u84 Z903 84),(R (R Z5502 u63 63) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1851,(R (R Z6997 u28 28) u108 108),Z1851,Z1851⟩,Z3333,Z4842⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4874,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z1004 84),(R (R (R (R Z5541 u63 63) u93 93) u102 102) u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u7 Z1996 7),Z7203,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3386⟩,⟨⟨(R u71 Z326 71),Z4989,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1203 u20 20),(R (R Z5697 u63 63) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u109 Z2336 109),(R Z7483 u108 108),(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3651⟩,⟨⟨Z551,Z5282,Z551,Z551⟩,⟨(R u84 Z1425 84),Z5860,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2657,(R Z7714 u108 108),Z2657,Z2657⟩,Z4038⟩,⟨⟨Z784,(R (R Z5416 u63 63) u127 127),Z784,Z784⟩,⟨(R u98 (R u65 Z1695 65) 98),(R (R Z6844 u28 28) u108 108),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,(R u57 Z2947 57),(R (R Z4706 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4898 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1070 u93 93),(R (R (R Z5586 u63 63) u93 93) u127 127),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2044,(R Z7254 u28 28),Z2044,Z2044⟩,Z3469⟩,⟨⟨(R u7 Z342 7),Z5023,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1232,(R Z5736 u102 102),Z1232,Z1232⟩,⟨Z2434,(R (R Z7527 u28 28) u108 108),Z2434,Z2434⟩,Z3750⟩,⟨⟨Z620,(R Z5316 u102 102),Z620,Z620⟩,⟨(R u126 Z1539 126),(R Z6729 u116 116),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2680,(R (R Z7755 u28 28) u108 108),Z2680,Z2680⟩,Z4266⟩,⟨⟨Z806,Z5451,Z806,Z806⟩,⟨Z1793,(R (R Z6879 u108 108) u116 116),Z1793,Z1793⟩,(R u121 Z3058 121),Z4772⟩⟩,⟨⟨⟨Z185,Z4945,Z185,Z185⟩,⟨Z1115,(R (R Z5637 u63 63) u127 127),Z1115,Z1115⟩,⟨(R Z2082 u102 102),(R Z7290 u116 116),(R Z2082 u102 102),(R Z2082 u102 102)⟩,Z3524⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z5048,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u74 Z1317 74),Z5799,(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨(R (R Z2506 u108 108) u110 110),(R (R Z7595 u28 28) u116 116),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,Z3823⟩,⟨⟨(R Z702 u110 110),Z5347,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z6777 u116 116),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R Z2850 u63 63),Z7788,(R Z2850 u63 63),(R Z2850 u63 63)⟩,Z4421⟩,⟨⟨(R u65 Z856 65),Z5488,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1825,(R Z6972 u28 28),Z1825,Z1825⟩,(R u126 Z3203 126),(R (R Z4812 u63 63) u127 127)⟩⟩,⟨⟨⟨Z270,(R (R Z4968 u93 93) u102 102),Z270,Z270⟩,⟨(R u7 Z1143 7),(R Z5660 u102 102),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2239 u105 105) u108 108),(R Z7440 u108 108),(R (R Z2239 u105 105) u108 108),(R (R Z2239 u105 105) u108 108)⟩,Z3591⟩,⟨⟨Z503,(R (R Z5221 u63 63) u127 127),Z503,Z503⟩,⟨Z1373,Z5841,Z1373,Z1373⟩,⟨(R u98 Z2592 98),(R Z7639 u108 108),(R u98 Z2592 98),(R u98 Z2592 98)⟩,Z3868⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5372 u63 63) u102 102) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1644,Z6811,Z1644,Z1644⟩,⟨(R (R Z2904 u54 54) u64 64),Z7834,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,(R Z4546 u102 102)⟩,⟨⟨Z917,(R (R Z5508 u63 63) u127 127),Z917,Z917⟩,⟨(R Z1893 u45 45),(R Z7020 u116 116),(R Z1893 u45 45),(R Z1893 u45 45)⟩,Z3341,Z4846⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4885 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1013 84),(R Z5570 u93 93),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u71 Z2012 71),Z7220,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3424⟩,⟨⟨(R u71 Z330 71),Z4996,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1212,(R (R (R Z5704 u63 63) u117 117) u127 127),Z1212,Z1212⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z7488 u116 116),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3663⟩,⟨⟨(R (R Z569 u10 10) u28 28),Z5298,(R (R Z569 u10 10) u28 28),(R (R Z569 u10 10) u28 28)⟩,⟨(R u84 Z1429 84),Z5866,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2661 u116 116),(R (R Z7728 u108 108) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z4056⟩,⟨⟨Z791,(R Z5425 u93 93),Z791,Z791⟩,⟨(R u106 (R u98 Z1740 98) 106),Z6849,(R u106 (R u98 Z1740 98) 106),(R u106 (R u98 Z1740 98) 106)⟩,(R u121 Z2962 121),(R (R Z4730 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4903 u63 63) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5597 u63 63) u127 127),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2061,(R Z7261 u108 108),Z2061,Z2061⟩,Z3473⟩,⟨⟨(R u71 Z362 71),Z5036,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1248 57),(R Z5741 u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2454,(R Z7557 u108 108),Z2454,Z2454⟩,Z3757⟩,⟨⟨(R Z646 u93 93),Z5324,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u126 Z1545 126),Z6752,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7762 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4294⟩,⟨⟨Z810,(R Z5457 u102 102),Z810,Z810⟩,⟨Z1799,Z6903,Z1799,Z1799⟩,Z3071,Z4781⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4950,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1123,(R (R Z5642 u63 63) u127 127),Z1123,Z1123⟩,⟨Z2196,(R (R Z7358 u28 28) u108 108),Z2196,Z2196⟩,Z3548⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u74 Z1328 74),Z5804,(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨(R u57 Z2518 57),(R Z7603 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3830⟩,⟨⟨(R u7 Z713 7),Z5356,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z6783 u28 28),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z7796 u116 116),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,(R Z4470 u102 102)⟩,⟨⟨Z882,(R (R Z5493 u63 63) u127 127),Z882,Z882⟩,⟨Z1835,(R Z6982 u28 28),Z1835,Z1835⟩,(R u126 Z3302 126),(R Z4827 u102 102)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u102 102),(R Z4974 u93 93),(R (R Z296 u66 66) u102 102),(R (R Z296 u66 66) u102 102)⟩,⟨(R u71 Z1158 71),Z5674,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2249,(R (R Z7449 u28 28) u108 108),Z2249,Z2249⟩,Z3611⟩,⟨⟨Z522,(R Z5236 u102 102),Z522,Z522⟩,⟨Z1381,(R (R Z5846 u63 63) u127 127),Z1381,Z1381⟩,⟨Z2613,(R (R Z7648 u28 28) u108 108),Z2613,Z2613⟩,Z3974⟩,⟨⟨(R u71 Z749 71),Z5397,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1651,Z6818,Z1651,Z1651⟩,⟨Z2914,(R Z7848 u116 116),Z2914,Z2914⟩,Z4602⟩,⟨⟨(R u84 Z945 84),(R Z5526 u93 93),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1928,(R Z7036 u116 116),Z1928,Z1928⟩,Z3355,(R Z4852 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4889,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5574 u93 93),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u71 Z2019 71),Z7227,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3430⟩,⟨⟨Z334,(R (R Z5001 u63 63) u127 127),Z334,Z334⟩,⟨(R u84 Z1219 84),(R Z5718 u102 102),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2401,(R Z7508 u108 108),Z2401,Z2401⟩,Z3694⟩,⟨⟨(R u74 Z574 74),(R (R Z5302 u63 63) u127 127),(R u74 Z574 74),(R u74 Z574 74)⟩,⟨(R u84 Z1437 84),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2667,(R (R Z7737 u28 28) u108 108),Z2667,Z2667⟩,Z4086⟩,⟨⟨Z798,(R Z5432 u102 102),Z798,Z798⟩,⟨(R (R u98 (R Z1761 u66 66) 98) u102 102),(R Z6865 u108 108),(R (R u98 (R Z1761 u66 66) 98) u102 102),(R (R u98 (R Z1761 u66 66) 98) u102 102)⟩,(R u57 Z3021 57),Z4742⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4928,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1082,(R Z5605 u102 102),Z1082,Z1082⟩,⟨Z2074,Z7275,Z2074,Z2074⟩,Z3498⟩,⟨⟨(R u71 Z366 71),Z5040,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1276 121),(R Z5745 u102 102),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2472,(R Z7578 u28 28),Z2472,Z2472⟩,Z3783⟩,⟨⟨(R u46 Z667 46),(R (R Z5329 u93 93) u102 102),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1554,Z6757,Z1554,Z1554⟩,⟨(R u126 Z2813 126),(R (R Z7766 u28 28) u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4322⟩,⟨⟨(R u65 Z840 65),(R Z5461 u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1813,Z6920,Z1813,Z1813⟩,(R (R (R Z3097 u28 28) u58 58) u64 64),Z4793⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4957,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1127,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1127,Z1127⟩,⟨Z2212,(R (R Z7393 u108 108) u116 116),Z2212,Z2212⟩,Z3564⟩,⟨⟨(R u106 (R u74 Z473 74) 106),(R Z5197 u102 102),(R u106 (R u74 Z473 74) 106),(R u106 (R u74 Z473 74) 106)⟩,⟨Z1358,(R (R Z5810 u63 63) u127 127),Z1358,Z1358⟩,⟨(R u121 Z2547 121),(R Z7616 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3858⟩,⟨⟨(R u7 Z720 7),Z5361,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6791 u116 116),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2878,(R Z7823 u108 108),Z2878,Z2878⟩,Z4488⟩,⟨⟨(R u84 Z892 84),Z5497,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1839 u34 34),(R Z6988 u108 108),(R Z1839 u34 34),(R Z1839 u34 34)⟩,(R u126 Z3306 126),Z4836⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4979,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1169 71),(R (R Z5679 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2259,Z7456,Z2259,Z2259⟩,Z3616⟩,⟨⟨Z535,Z5252,Z535,Z535⟩,⟨Z1388,(R (R Z5851 u63 63) u127 127),Z1388,Z1388⟩,⟨Z2632,(R Z7671 u116 116),Z2632,Z2632⟩,Z4004⟩,⟨⟨Z771,Z5405,Z771,Z771⟩,⟨Z1655,(R Z6825 u108 108),Z1655,Z1655⟩,(R Z2926 u116 116),(R (R Z4670 u63 63) u127 127)⟩,⟨⟨(R u84 Z952 84),(R (R (R Z5531 u63 63) u93 93) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1981 7),Z7191,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3373,(R Z4856 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4871,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z999 84),(R (R (R Z5538 u93 93) u102 102) u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1992 7),Z7199,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3382⟩,⟨⟨(R u71 Z322 71),Z4986,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1182,Z5693,Z1182,Z1182⟩,⟨(R Z2264 u42 42),(R Z7472 u116 116),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3645⟩,⟨⟨Z544,(R Z5263 u102 102),Z544,Z544⟩,⟨Z1421,(R (R Z5856 u63 63) u127 127),Z1421,Z1421⟩,⟨Z2652,(R (R Z7695 u28 28) u116 116),Z2652,Z2652⟩,Z4026⟩,⟨⟨Z780,(R (R Z5411 u63 63) u127 127),Z780,Z780⟩,⟨(R u1 Z1672 1),(R Z6839 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u57 Z2939 57),(R (R Z4690 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4894 u117 117),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z1044,(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),Z1044,Z1044⟩,⟨Z2038,(R Z7250 u28 28),Z2038,Z2038⟩,Z3446⟩,⟨⟨(R u7 Z339 7),(R Z5010 u102 102),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1226 84),(R Z5733 u102 102),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u109 Z2429 109),(R Z7520 u116 116),(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3729⟩,⟨⟨(R u74 Z586 74),Z5310,(R u74 Z586 74),(R u74 Z586 74)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6720,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2674,(R Z7751 u28 28),Z2674,Z2674⟩,Z4234⟩,⟨⟨Z803,Z5448,Z803,Z803⟩,⟨Z1788,(R Z6874 u108 108),Z1788,Z1788⟩,(R u121 Z3046 121),Z4748⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4936 u63 63) u127 127),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1108,(R Z5634 u117 117),Z1108,Z1108⟩,⟨(R Z2079 u102 102),(R Z7287 u108 108),(R Z2079 u102 102),(R Z2079 u102 102)⟩,Z3506⟩,⟨⟨Z386,Z5045,Z386,Z386⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R (R (R Z5751 u63 63) u102 102) u127 127),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z7592 u28 28),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,Z3803⟩,⟨⟨(R u74 Z684 74),(R (R (R Z5339 u63 63) u93 93) u127 127),(R u74 Z684 74),(R u74 Z684 74)⟩,⟨Z1584,Z6763,Z1584,Z1584⟩,⟨Z2832,(R Z7780 u116 116),Z2832,Z2832⟩,(R (R Z4366 u63 63) u127 127)⟩,⟨⟨(R u65 Z851 65),(R Z5477 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1818,(R Z6957 u116 116),Z1818,Z1818⟩,(R (R (R Z3121 u108 108) u116 116) u122 122),(R Z4802 u102 102)⟩⟩,⟨⟨⟨Z267,Z4963,Z267,Z267⟩,⟨(R u7 Z1137 7),(R Z5657 u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2236 u105 105) u108 108),(R Z7421 u116 116),(R (R Z2236 u105 105) u108 108),(R (R Z2236 u105 105) u108 108)⟩,Z3574⟩,⟨⟨(R u106 (R u74 Z485 74) 106),Z5215,(R u106 (R u74 Z485 74) 106),(R u106 (R u74 Z485 74) 106)⟩,⟨Z1368,(R (R Z5816 u63 63) u127 127),Z1368,Z1368⟩,⟨(R (R Z2582 u54 54) u58 58),Z7631,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3863⟩,⟨⟨(R u71 Z736 71),(R Z5368 u102 102),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1640,Z6806,Z1640,Z1640⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7830 u116 116),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,(R (R Z4510 u63 63) u127 127)⟩,⟨⟨(R u84 Z905 84),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u98 Z1857 98),(R (R Z6999 u28 28) u116 116),(R u98 Z1857 98),(R u98 Z1857 98)⟩,Z3335,Z4843⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4875 u63 63) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1007 84),(R Z5556 u93 93),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u7 Z1997 7),Z7204,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3388⟩,⟨⟨(R u71 Z327 71),(R (R Z4990 u63 63) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1205 u20 20),Z5699,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R (R Z7484 u108 108) u116 116),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125)⟩,Z3653⟩,⟨⟨Z553,(R (R Z5284 u63 63) u127 127),Z553,Z553⟩,⟨Z1426,(R (R Z5861 u63 63) u127 127),Z1426,Z1426⟩,⟨Z2658,(R Z7716 u116 116),Z2658,Z2658⟩,Z4042⟩,⟨⟨Z787,(R (R Z5417 u63 63) u127 127),Z787,Z787⟩,⟨(R u65 Z1698 65),(R Z6845 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4708 u63 63) u127 127)⟩⟩,⟨⟨⟨Z88,(R (R (R Z4900 u63 63) u117 117) u127 127),Z88,Z88⟩,⟨(R Z1072 u117 117),(R Z5587 u102 102),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2047,(R (R Z7255 u28 28) u116 116),Z2047,Z2047⟩,Z3470⟩,⟨⟨(R u7 Z343 7),Z5026,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1235,(R (R (R Z5737 u63 63) u102 102) u127 127),Z1235,Z1235⟩,⟨(R u109 Z2438 109),(R (R Z7529 u28 28) u116 116),(R u109 Z2438 109),(R u109 Z2438 109)⟩,Z3753⟩,⟨⟨(R Z621 u45 45),Z5320,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u126 Z1541 126),Z6748,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2683,(R (R Z7759 u28 28) u108 108),Z2683,Z2683⟩,(R Z4270 u102 102)⟩,⟨⟨Z807,Z5452,Z807,Z807⟩,⟨Z1794,(R Z6880 u108 108),Z1794,Z1794⟩,(R u121 Z3059 121),(R Z4773 u102 102)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4946,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1116,Z5638,Z1116,Z1116⟩,⟨Z2189,(R Z7292 u116 116),Z2189,Z2189⟩,Z3545⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z5049,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u74 Z1322 74),Z5800,(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨(R u57 Z2509 57),(R Z7596 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3824⟩,⟨⟨Z705,Z5349,Z705,Z705⟩,⟨(R (R Z1602 u93 93) u127 127),Z6779,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2857,(R Z7791 u108 108),Z2857,Z2857⟩,Z4422⟩,⟨⟨Z859,Z5489,Z859,Z859⟩,⟨Z1826,Z6975,Z1826,Z1826⟩,(R u126 Z3208 126),(R (R Z4815 u93 93) u102 102)⟩⟩,⟨⟨⟨Z287,(R Z4970 u93 93),Z287,Z287⟩,⟨(R u7 Z1146 7),(R Z5661 u102 102),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2241 u105 105),(R Z7444 u28 28),(R Z2241 u105 105),(R Z2241 u105 105)⟩,Z3593⟩,⟨⟨Z514,(R (R Z5224 u93 93) u102 102),Z514,Z514⟩,⟨Z1374,(R (R Z5842 u63 63) u127 127),Z1374,Z1374⟩,⟨(R u98 Z2596 98),(R Z7641 u116 116),(R u98 Z2596 98),(R u98 Z2596 98)⟩,Z3875⟩,⟨⟨(R u71 Z745 71),Z5384,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1646,(R Z6814 u108 108),Z1646,Z1646⟩,⟨Z2907,(R (R Z7844 u108 108) u116 116),Z2907,Z2907⟩,(R (R (R Z4550 u63 63) u102 102) u127 127)⟩,⟨⟨(R Z938 u20 20),(R Z5509 u93 93),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u109 Z1908 109),(R Z7027 u108 108),(R u109 Z1908 109),(R u109 Z1908 109)⟩,Z3351,Z4847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4886,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1017 84),(R (R (R Z5571 u63 63) u93 93) u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u71 Z2013 71),(R Z7223 u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3425⟩,⟨⟨(R u71 Z331 71),Z4997,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1213 84),Z5705,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z7491 u28 28),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3689⟩,⟨⟨(R Z571 u28 28),(R Z5299 u117 117),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u84 Z1431 84),(R (R Z5867 u63 63) u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2662 u116 116),(R Z7729 u108 108),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z4058⟩,⟨⟨Z794,(R (R Z5427 u93 93) u117 117),Z794,Z794⟩,⟨(R u98 Z1741 98),(R Z6852 u108 108),(R u98 Z1741 98),(R u98 Z1741 98)⟩,(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R (R Z4732 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4922,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1076,(R Z5599 u102 102),Z1076,Z1076⟩,⟨Z2062,Z7262,Z2062,Z2062⟩,Z3475⟩,⟨⟨(R u71 Z363 71),Z5037,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1265 121),(R (R (R Z5742 u63 63) u102 102) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2459,(R (R Z7562 u108 108) u116 116),Z2459,Z2459⟩,Z3776⟩,⟨⟨Z652,Z5325,Z652,Z652⟩,⟨(R u126 Z1546 126),Z6753,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z7763 u28 28) u108 108),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4306⟩,⟨⟨Z811,(R Z5458 u102 102),Z811,Z811⟩,⟨Z1802,Z6905,Z1802,Z1802⟩,(R (R Z3092 u58 58) u64 64),Z4782⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4951 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1124,(R Z5643 u117 117),Z1124,Z1124⟩,⟨Z2198,(R (R Z7360 u28 28) u116 116),Z2198,Z2198⟩,Z3550⟩,⟨⟨(R u65 Z430 65),Z5054,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1336 u122 122),(R (R Z5806 u63 63) u127 127),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u121 Z2535 121),Z7604,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3833⟩,⟨⟨(R u7 Z714 7),Z5357,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1606,Z6784,Z1606,Z1606⟩,⟨(R (R Z2875 u117 117) u127 127),Z7818,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,Z4478⟩,⟨⟨(R Z885 u20 20),Z5494,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1836,Z6983,Z1836,Z1836⟩,(R u126 Z3303 126),Z4829⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u102 102),(R Z4976 u93 93),(R (R Z298 u66 66) u102 102),(R (R Z298 u66 66) u102 102)⟩,⟨(R u71 Z1163 71),Z5675,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2250,(R (R Z7451 u28 28) u116 116),Z2250,Z2250⟩,Z3613⟩,⟨⟨Z525,(R (R Z5246 u63 63) u127 127),Z525,Z525⟩,⟨Z1384,(R Z5848 u117 117),Z1384,Z1384⟩,⟨Z2619,(R (R Z7650 u28 28) u116 116),Z2619,Z2619⟩,Z3990⟩,⟨⟨(R u71 Z751 71),Z5400,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1652,(R Z6819 u28 28),Z1652,Z1652⟩,⟨Z2920,(R (R Z7849 u108 108) u116 116),Z2920,Z2920⟩,Z4610⟩,⟨⟨(R u84 Z947 84),(R (R Z5528 u93 93) u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u46 Z1933 46),(R Z7184 u108 108),(R u46 Z1933 46),(R u46 Z1933 46)⟩,Z3357,(R Z4853 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4890 u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R (R Z5576 u63 63) u93 93) u127 127),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u71 Z2021 71),(R Z7234 u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3433⟩,⟨⟨(R u7 Z335 7),(R Z5006 u102 102),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1220 84),(R Z5719 u102 102),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2423 u45 45),(R Z7510 u116 116),(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3696⟩,⟨⟨(R u74 Z575 74),Z5304,(R u74 Z575 74),(R u74 Z575 74)⟩,⟨(R u84 Z1438 84),(R (R Z5872 u63 63) u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2668,(R (R Z7739 u28 28) u116 116),Z2668,Z2668⟩,Z4102⟩,⟨⟨Z799,Z5440,Z799,Z799⟩,⟨Z1765,Z6866,Z1765,Z1765⟩,(R u57 Z3022 57),Z4744⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4931,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1088,(R (R (R Z5607 u63 63) u102 102) u127 127),Z1088,Z1088⟩,⟨Z2075,(R Z7276 u116 116),Z2075,Z2075⟩,Z3500⟩,⟨⟨(R u71 Z367 71),(R (R Z5041 u63 63) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1277 121),(R (R (R Z5746 u63 63) u102 102) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2488,(R Z7584 u108 108),Z2488,Z2488⟩,Z3789⟩,⟨⟨(R (R Z673 u10 10) u30 30),(R Z5333 u93 93),(R (R Z673 u10 10) u30 30),(R (R Z673 u10 10) u30 30)⟩,⟨Z1558,Z6758,Z1558,Z1558⟩,⟨(R u126 Z2816 126),(R Z7767 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4326 u102 102)⟩,⟨⟨(R u65 Z843 65),(R Z5462 u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1814,(R Z6949 u28 28),Z1814,Z1814⟩,Z3104,Z4794⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4959,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1128,(R (R Z5651 u63 63) u127 127),Z1128,Z1128⟩,⟨Z2213,(R Z7407 u108 108),Z2213,Z2213⟩,Z3566⟩,⟨⟨(R u106 (R u74 Z476 74) 106),Z5201,(R u106 (R u74 Z476 74) 106),(R u106 (R u74 Z476 74) 106)⟩,⟨Z1361,(R Z5811 u117 117),Z1361,Z1361⟩,⟨(R u121 Z2548 121),(R Z7623 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3859⟩,⟨⟨(R u7 Z722 7),(R (R Z5362 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6792,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2884,(R Z7825 u116 116),Z2884,Z2884⟩,Z4494⟩,⟨⟨(R u84 Z894 84),(R (R Z5498 u63 63) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1844 u34 34),(R Z6990 u116 116),(R Z1844 u34 34),(R Z1844 u34 34)⟩,(R Z3315 u127 127),(R (R Z4837 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R Z4980 u102 102),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1171 71),Z5688,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2260,(R Z7457 u108 108),Z2260,Z2260⟩,Z3619⟩,⟨⟨Z538,Z5256,Z538,Z538⟩,⟨Z1389,(R (R Z5852 u63 63) u127 127),Z1389,Z1389⟩,⟨Z2634,(R Z7690 u28 28),Z2634,Z2634⟩,Z4014⟩,⟨⟨Z774,Z5406,Z774,Z774⟩,⟨Z1656,(R Z6827 u116 116),Z1656,Z1656⟩,(R Z2927 u116 116),(R (R Z4672 u63 63) u127 127)⟩,⟨⟨Z958,(R (R Z5533 u93 93) u102 102),Z958,Z958⟩,⟨(R u7 Z1984 7),(R Z7192 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3375,(R Z4857 u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25032 ok25032)
