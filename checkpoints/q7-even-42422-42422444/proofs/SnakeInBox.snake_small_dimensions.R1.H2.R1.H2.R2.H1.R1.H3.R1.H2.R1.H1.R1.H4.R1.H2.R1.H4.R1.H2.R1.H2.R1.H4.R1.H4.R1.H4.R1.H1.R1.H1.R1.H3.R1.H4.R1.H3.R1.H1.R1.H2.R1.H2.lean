import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s34040 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522875) (lf 999907981276201030) (lf 90117)) (node (lf 2214846491) (lf 1035951066443415563) (lf 2214846491) (lf 2214846491)) (node (lf 1548461) (lf 1008906378532274230) (lf 1548461) (lf 1548461)) (node (lf 12986944728738332016672) (lf 6272568606372032331796) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 10268778629) (lf 3359091) (lf 10268778629) (lf 10268778629)) (node (lf 12148056227) (lf 9150485864056349065240) (lf 12148056227) (lf 12148056227)) (node (lf 1646789) (lf 9150666034429723279432) (lf 1646789) (lf 1646789)) (node (lf 136905372803303) (lf 7305649325995941199894) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9731940489) (lf 1008892087766876188) (lf 9731940489) (lf 9731940489)) (node (lf 26941055131685) (lf 1026906483659030556) (lf 26941055131685) (lf 26941055131685)) (node (lf 1663171) (lf 5903633718300100444168) (lf 1663171) (lf 1663171)) (node (lf 1859795) (lf 936849887898239002) (lf 1859795) (lf 1859795))) (node (node (lf 48929945346069) (lf 1008906381418037302) (lf 48929945346069) (lf 48929945346069)) (node (lf 12282405043) (lf 7379517383576880857140) (lf 12282405043) (lf 12282405043)) (node (lf 1720516) (lf 6493920523659648335884) (lf 1720516) (lf 1720516)) (node (lf 3293453) (lf 936838888352776228) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597573) (lf 3342663) (lf 130857454469230) (lf 1597573)) (node (lf 14966579355) (lf 126452293746699) (lf 14966579355) (lf 14966579355)) (node (lf 12819341489) (lf 1026920779055136822) (lf 12819341489) (lf 12819341489)) (node (lf 15369789635) (lf 1044923084412551188) (lf 15369789635) (lf 15369789635))) (node (node (lf 1155085) (lf 3441023) (lf 1155085) (lf 1155085)) (node (lf 10846928735012479320070) (lf 8486529178191163850776) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 98531217785703672605851654) (lf 1117019159478976598) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040681643) (lf 936849887629803542) (lf 16040681643) (lf 16040681643))) (node (node (lf 3422740499) (lf 94567328596012) (lf 3422740499) (lf 3422740499)) (node (lf 846773498580123788) (lf 1026906485403975708) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 7449747535) (lf 7231844327605877866504) (lf 7449747535) (lf 7449747535)) (node (lf 16712130743) (lf 8781397864592202580000) (lf 16712130743) (lf 16712130743))) (node (node (lf 101715631349909) (lf 123154631229498) (lf 101715631349909) (lf 101715631349909)) (node (lf 846776247694688404) (lf 8043681235024925491252) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 53332287348761) (lf 7305586270103599759372) (lf 53332287348761) (lf 53332287348761)) (node (lf 3293463) (lf 855775194571587622) (lf 3293463) (lf 3293463)))) (node (node (node (lf 4630618117) (lf 3424599) (lf 936857580050448454) (lf 4630618117)) (node (lf 10805829785) (lf 8486276976612030644248) (lf 10805829785) (lf 10805829785)) (node (lf 1153025970829459632) (lf 1026943867054456890) (lf 1153025970829459632) (lf 1153025970829459632)) (node (lf 125909249589412) (lf 999900282278887444) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 253963) (lf 83572212318232) (lf 253963) (lf 253963)) (node (lf 15637733541) (lf 6715425576528734748700) (lf 15637733541) (lf 15637733541)) (node (lf 44535120453641) (lf 9150666044325327929434) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175194343) (lf 1044943975268007958) (lf 16175194343) (lf 16175194343))) (node (node (lf 10268876947) (lf 819754091852234763) (lf 10268876947) (lf 10268876947)) (node (lf 12819243183) (lf 819749698637578284) (lf 12819243183) (lf 12819243183)) (node (lf 16040845519) (lf 792708307113869320) (lf 16040845519) (lf 16040845519)) (node (lf 69826438225983) (lf 8781505950983259668512) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 120407194820755) (lf 1026930675532202056) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015642841239) (lf 8855419039062914973748) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245001371) (lf 7674566187574735667212) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162407) (lf 936849888971980842) (lf 3162407) (lf 3162407)))) (node (node (node (lf 73735) (lf 3391845) (lf 73735) (lf 73735)) (node (lf 3422871587) (lf 819738703521300504) (lf 3422871587) (lf 3422871587)) (node (lf 13624729795) (lf 8265123239698251857992) (lf 13624729795) (lf 13624729795)) (node (lf 128108608413863) (lf 6051225692985136201750) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1695879) (lf 83572212875288) (lf 1695879) (lf 1695879)) (node (lf 15637880969) (lf 819740902544556060) (lf 15637880969) (lf 15637880969)) (node (lf 128107132035269) (lf 5903588682303826657288) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789224625) (lf 7453205266386399789082) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 47832447049751) (lf 1035926877187244043) (lf 47832447049751) (lf 47832447049751)) (node (lf 11879702701) (lf 1035922479141011500) (lf 11879702701) (lf 11879702701)) (node (lf 16175079633) (lf 7674737322161552801800) (lf 16175079633) (lf 16175079633)) (node (lf 3350935) (lf 828755800930730020) (lf 3350935) (lf 3350935))) (node (node (lf 10477894764999764770828) (lf 9329164374) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 136901614297241) (lf 1080962875072053300) (lf 136901614297241) (lf 136901614297241)) (node (lf 105785658223678075989245982) (lf 101164465717260) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3211569) (lf 1044943977012838448) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 155655) (lf 3350935) (lf 111063023157322) (lf 155655)) (node (lf 2080595991) (lf 1117015860944044043) (lf 2080595991) (lf 2080595991)) (node (lf 12684992669) (lf 8412697182392592056374) (lf 12684992669) (lf 12684992669)) (node (lf 141302345375905) (lf 675621313871790100) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 13490069641) (lf 3408249) (lf 13490069641) (lf 13490069641)) (node (lf 12148121765) (lf 1026904284635775000) (lf 12148121765) (lf 12148121765)) (node (lf 125907571875973) (lf 1035947767908483158) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638257865) (lf 747680007421476886) (lf 15638257865) (lf 15638257865))) (node (node (lf 10805715081) (lf 1080949681804935196) (lf 10805715081) (lf 10805715081)) (node (lf 1351106279510458404) (lf 8412697168098940895260) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14027415693) (lf 828744803935240200) (lf 14027415693) (lf 14027415693)) (node (lf 2023543) (lf 1071957876719599642) (lf 2023543) (lf 2023543))) (node (node (lf 18143619751945) (lf 1035927976698888203) (lf 18143619751945) (lf 18143619751945)) (node (lf 12282388627) (lf 8412535051706494795828) (lf 12282388627) (lf 12282388627)) (node (lf 1605780) (lf 7305577262904345001996) (lf 1605780) (lf 1605780)) (node (lf 3244303) (lf 828759099599880230) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335435) (lf 3490121) (lf 1044943977952362558) (lf 1335435)) (node (lf 8191210140627843104918) (lf 6641530511643681980440) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17248542905) (lf 981894675969933370) (lf 17248542905) (lf 17248542905)) (node (lf 15504007331) (lf 7305658332095684329492) (lf 15504007331) (lf 15504007331))) (node (node (lf 95118293082253) (lf 100064618266635) (lf 95118293082253) (lf 95118293082253)) (node (lf 88859811120685952352403462) (lf 9150620972045170425880) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127007083520195) (lf 136347898544214) (lf 127007083520195) (lf 127007083520195)) (node (lf 15973564586) (lf 1071957876451164182) (lf 15973564586) (lf 15973564586))) (node (node (lf 12013707411) (lf 981879286095626284) (lf 12013707411) (lf 12013707411)) (node (lf 3288719403) (lf 1080949680932519964) (lf 3288719403) (lf 3288719403)) (node (lf 6375989319) (lf 8191075019440519381000) (lf 6375989319) (lf 6375989319)) (node (lf 206716307161176) (lf 792721501253402656) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 828746454143238280) (lf 136348502523962) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 30239992635415) (lf 8855337974269622157364) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769417) (lf 5903651734897633214476) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162395) (lf 891803991590617126) (lf 3162395) (lf 3162395)))) (node (node (node (lf 9463472261) (lf 3391835) (lf 127556637098054) (lf 9463472261)) (node (lf 10805813393) (lf 7379508360984463310872) (lf 10805813393) (lf 10805813393)) (node (lf 1153024871049330848) (lf 123153758814266) (lf 1153024871049330848) (lf 1153024871049330848)) (node (lf 61029808136231) (lf 7453367392674450538516) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 647215) (lf 83571944112152) (lf 647215) (lf 647215)) (node (lf 12416508041) (lf 8264952078723155656732) (lf 12416508041) (lf 12416508041)) (node (lf 48933166948361) (lf 8855464099248444571744) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911023) (lf 1044949472826228758) (lf 16040911023) (lf 16040911023))) (node (node (lf 10537345173) (lf 900818890849321012) (lf 10537345173) (lf 10537345173)) (node (lf 16040452267) (lf 1035922479140782124) (lf 16040452267) (lf 16040452267)) (node (lf 12396716465226540187664) (lf 936849886690279432) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 17249018097) (lf 891800693055733792) (lf 17249018097) (lf 17249018097))) (node (node (lf 981870491076804746) (lf 109960223506504) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 7010591510958326464662) (lf 8486511179185817124916) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 120410617757850) (lf 828752500785184780) (lf 120410617757850) (lf 120410617757850)) (node (lf 3309863) (lf 8781505956480817807402) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1122439) (lf 3539301) (lf 1122439) (lf 1122439)) (node (lf 12013838499) (lf 1008889885857628184) (lf 12013838499) (lf 12013838499)) (node (lf 8338874188302428700867) (lf 9150566955237920948296) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805726941383) (lf 7453178242589612261398) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 7600842271574581133446) (lf 810733704162213916) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1044936279761125512) (lf 1026906483658801180) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1044949476249747652) (lf 7231754255613330292744) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1085498367650955440) (lf 6493992588950267789338) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 84023517546408279848181766) (lf 1116991672963498036) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11879686289) (lf 8855419034664868462636) (lf 11879686289) (lf 11879686289)) (node (lf 132505178546321) (lf 909801897425715208) (lf 132505178546321) (lf 132505178546321)) (node (lf 3547567) (lf 7305703376888051138596) (lf 3547567) (lf 3547567))) (node (node (lf 86322065875085) (lf 1026940571136852058) (lf 86322065875085) (lf 86322065875085)) (node (lf 12416622745) (lf 1008906378532044854) (lf 12416622745) (lf 12416622745)) (node (lf 1008928926708908190) (lf 855760900920426508) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3391797) (lf 127555160703024) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 286739) (lf 3227973) (lf 999913478834339920) (lf 286739)) (node (lf 6375596055) (lf 1035953265466703883) (lf 6375596055) (lf 6375596055)) (node (lf 69823216705583) (lf 8412724203990356328502) (lf 69823216705583) (lf 69823216705583)) (node (lf 1153045214564843680) (lf 6493947549655459119124) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 106507) (lf 3506553) (lf 106507) (lf 106507)) (node (lf 15369412773) (lf 8265123213309972791320) (lf 15369412773) (lf 15369412773)) (node (lf 15369543813) (lf 1026943867054456918) (lf 15369543813) (lf 15369543813)) (node (lf 15638241481) (lf 8191120063133374562326) (lf 15638241481) (lf 15638241481))) (node (node (lf 14027071633) (lf 85771236130844) (lf 14027071633) (lf 14027071633)) (node (lf 97318390292621) (lf 981870489130188828) (lf 97318390292621) (lf 97318390292621)) (node (lf 114362766885004) (lf 675614716802023432) (lf 114362766885004) (lf 114362766885004)) (node (lf 8121147447) (lf 1044943975536443418) (lf 8121147447) (lf 8121147447))) (node (node (lf 10330573015638421454868) (lf 100064618856502) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1387137825643986964) (lf 900818886352912436) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232641470487) (lf 8191020978444014092300) (lf 52232641470487) (lf 52232641470487)) (node (lf 3178773) (lf 882806693175001126) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597603) (lf 3293515) (lf 891820484265033796) (lf 1597603)) (node (lf 87046200935750735069642768) (lf 9150287705672744402968) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12685090993) (lf 1117002666804314170) (lf 12685090993) (lf 12685090993)) (node (lf 195719848542276) (lf 765693306419363860) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 10537246853) (lf 702645113813434392) (lf 10537246853) (lf 10537246853)) (node (lf 12282355879) (lf 6715389547731715719196) (lf 12282355879) (lf 12282355879)) (node (lf 1035937878814244998) (lf 9150593986731289870426) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 69826572574823) (lf 1044939577221431318) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14161207443) (lf 1035922479140667403) (lf 14161207443) (lf 14161207443)) (node (lf 3154468903) (lf 8855247897879028072492) (lf 3154468903) (lf 3154468903)) (node (lf 14027448519) (lf 7305649318299359805448) (lf 14027448519) (lf 14027448519)) (node (lf 141303956185273) (lf 936849888300892192) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 32437539397651) (lf 8456192011) (lf 32437539397651) (lf 32437539397651)) (node (lf 11437512784544503578646) (lf 1008905279020646452) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12691792317210438467608) (lf 7305604284502109274124) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3293467) (lf 936839987864404006) (lf 3293467) (lf 3293467)))) (node (node (node (lf 10000375941) (lf 3211615) (lf 999910174259609674) (lf 10000375941)) (node (lf 15100813465) (lf 8412526029114077249560) (lf 15100813465) (lf 15100813465)) (node (lf 5570601027) (lf 131949851967546) (lf 5570601027) (lf 5570601027)) (node (lf 13208400238163494748198) (lf 891794095985967124) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1302673) (lf 1026904286984699928) (lf 1302673) (lf 1302673)) (node (lf 11879620745) (lf 9150395794262824747036) (lf 11879620745) (lf 11879620745)) (node (lf 12101460473106039095304) (lf 1035951068054077536) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 202317723713616) (lf 1044957169407737878) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 10537312389) (lf 981883680853491723) (lf 10537312389) (lf 10537312389)) (node (lf 8781505959783715651750) (lf 8043681230626878980140) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15101206735) (lf 1071957875511640072) (lf 15101206735) (lf 15101206735)) (node (lf 2105585) (lf 1044949473497317408) (lf 2105585) (lf 2105585))) (node (node (lf 18143888236557) (lf 123154631229526) (lf 18143888236557) (lf 18143888236557)) (node (lf 9076653869361651826838) (lf 8486529193584326639668) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794653) (lf 7453232280287582666764) (lf 794653) (lf 794653)) (node (lf 3244331) (lf 127555698294832) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1122313) (lf 3162479) (lf 1122313) (lf 1122313)) (node (lf 15235113123) (lf 1116976278525132824) (lf 15235113123) (lf 15235113123)) (node (lf 1459221259681833026) (lf 8855446071655795523656) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 9076870068535266394310) (lf 7010483406417541988374) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 3288473613) (lf 85771235573788) (lf 3288473613) (lf 3288473613)) (node (lf 90067113590792198824411146) (lf 8043681221830785957916) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1044949476249747592) (lf 5903624711100845686792) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 974899) (lf 7305658335394219212826) (lf 974899) (lf 974899))) (node (node (lf 6715326495144419672198) (lf 100064886734902) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1450129) (lf 8486511174787770613804) (lf 1450129) (lf 1450129)) (node (lf 6107619411) (lf 127552476348424) (lf 6107619411) (lf 6107619411)) (node (lf 3227913) (lf 101166076330020) (lf 3227913) (lf 3227913))) (node (node (lf 103914654638221) (lf 1117012563415990362) (lf 103914654638221) (lf 103914654638221)) (node (lf 16711622809) (lf 8043681236124437119030) (lf 16711622809) (lf 16711622809)) (node (lf 122610177917086) (lf 909804096448970764) (lf 122610177917086) (lf 122610177917086)) (node (lf 3359031) (lf 999903583229689918) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1106053) (lf 3211591) (lf 15570763864) (lf 1106053)) (node (lf 12819112095) (lf 125352782102539) (lf 12819112095) (lf 12819112095)) (node (lf 12819292335) (lf 1008906380545622070) (lf 12819292335) (lf 12819292335)) (node (lf 6778806339) (lf 6272613642368306118676) (lf 6778806339) (lf 6778806339))) (node (node (lf 1155211) (lf 3416479) (lf 1155211) (lf 1155211)) (node (lf 8412526040113556504708) (lf 8412724187497681911832) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 47834058006599) (lf 123153758814294) (lf 47834058006599) (lf 47834058006599)) (node (lf 16712016073) (lf 855785094336987158) (lf 16712016073) (lf 16712016073))) (node (node (lf 1543675923) (lf 819749699241558060) (lf 1543675923) (lf 1543675923)) (node (lf 97318390243469) (lf 9150593952646429409308) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 7305604282303086018568) (lf 1695823) (lf 1695823)) (node (lf 7986798679) (lf 7010510433512864399392) (lf 7986798679) (lf 7986798679))) (node (node (lf 88520954929289) (lf 9328836666) (lf 88520954929289) (lf 88520954929289)) (node (lf 101716973625493) (lf 1026919677798334516) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151126) (lf 5903633720499123699724) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3162391) (lf 101166210547750) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2483101701) (lf 3244369) (lf 127556502880324) (lf 2483101701)) (node (lf 10625756950164750401552) (lf 774702704563159064) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 17248493745) (lf 1008926169741606970) (lf 17248493745) (lf 17248493745)) (node (lf 195719848296484) (lf 891813891221798932) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 139275) (lf 810731504870522904) (lf 139275) (lf 139275)) (node (lf 8486322024707295297670) (lf 8264916049926136627228) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120453701) (lf 9150612001129799385178) (lf 44535120453701) (lf 44535120453701)) (node (lf 69826438291503) (lf 1044942875756363798) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 29139004465171) (lf 1116987274648551468) (lf 29139004465171) (lf 29139004465171)) (node (lf 7449468967) (lf 8043600165833586163756) (lf 7449468967) (lf 7449468967)) (node (lf 14966972619) (lf 747672310840082440) (lf 14966972619) (lf 14966972619)) (node (lf 136905708339384) (lf 1071957877122252832) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 85232590831888008332066826) (lf 981894678989979720) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015777091735) (lf 98964502921268) (lf 105015777091735) (lf 105015777091735)) (node (lf 6376087579) (lf 828750301761896460) (lf 6376087579) (lf 6376087579)) (node (lf 3244321) (lf 828759099868315690) (lf 3244321) (lf 3244321)))) (node (node (node (lf 13221666949) (lf 3440993) (lf 127558247759960) (lf 13221666949)) (node (lf 2617548835) (lf 810731504266543128) (lf 2617548835) (lf 2617548835)) (node (lf 13356277955) (lf 1035937872303800392) (lf 13356277955) (lf 13356277955)) (node (lf 135805726957799) (lf 936830092259754004) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1433739) (lf 1080947482513244184) (lf 1433739) (lf 1433739)) (node (lf 15637717129) (lf 8264961085922410414108) (lf 15637717129) (lf 15637717129)) (node (lf 110514274869385) (lf 1117018060370149476) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507192074449) (lf 6493974574551758274586) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1237015) (lf 1008905279020367883) (lf 1237015) (lf 1237015)) (node (lf 1369121227842879504) (lf 9150485875051465343020) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 132506252353743) (lf 882780299661443080) (lf 132506252353743) (lf 132506252353743)) (node (lf 3195139) (lf 1071944679627096096) (lf 3195139) (lf 3195139))) (node (node (lf 18143888187405) (lf 131950455947350) (lf 18143888187405) (lf 18143888187405)) (node (lf 12416639129) (lf 8855473082258443518004) (lf 12416639129) (lf 12416639129)) (node (lf 69825498701915) (lf 828759097855049740) (lf 69825498701915) (lf 69825498701915)) (node (lf 3440941) (lf 7305793455477668479024) (lf 3440941) (lf 3440941)))) (node (node (node (lf 9740205138888510980100) (lf 3408241) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 55528894341157) (lf 8265042148516679974936) (lf 55528894341157) (lf 55528894341157)) (node (lf 13490495683) (lf 8855464086054305038408) (lf 13490495683) (lf 13490495683)) (node (lf 9076870068535266164902) (lf 720658409657204758) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5435957257) (lf 981870489734168604) (lf 5435957257) (lf 5435957257)) (node (lf 11611234467) (lf 9150485866255372320796) (lf 11611234467) (lf 11611234467)) (node (lf 12175256455500754599946) (lf 7674512142180183867400) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1666396739890462770) (lf 7305703371390492999706) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 819742003734659206) (lf 100064618528822) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3691421747) (lf 8855473077860397006892) (lf 3691421747) (lf 3691421747)) (node (lf 1728659) (lf 5903624713299868942348) (lf 1728659) (lf 1728659)) (node (lf 3178765) (lf 8781505953182282924068) (lf 3178765) (lf 3178765))) (node (node (lf 846764701413228684) (lf 119855828156506) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1414164371814563866) (lf 8855337975369133785142) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 53332690018337) (lf 5682272796012252938260) (lf 53332690018337) (lf 53332690018337)) (node (lf 3359035) (lf 127556503666756) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 155653) (lf 3162431) (lf 127556637884486) (lf 155653)) (node (lf 2214846487) (lf 1080987063388209159) (lf 2214846487) (lf 2214846487)) (node (lf 1548445) (lf 1026920777310191670) (lf 1548445) (lf 1548445)) (node (lf 141302345490641) (lf 828744804740546580) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 110511187370117) (lf 3473779) (lf 110511187370117) (lf 110511187370117)) (node (lf 15369281699) (lf 900803496814116888) (lf 15369281699) (lf 15369281699)) (node (lf 15369576645) (lf 1080973870188331080) (lf 15369576645) (lf 15369576645)) (node (lf 16175145191) (lf 738672808166719510) (lf 16175145191) (lf 16175145191))) (node (node (lf 10805715085) (lf 1026906486276390940) (lf 10805715085) (lf 10805715085)) (node (lf 26941055131661) (lf 1116978477548617756) (lf 26941055131661) (lf 26941055131661)) (node (lf 1794251) (lf 6051207670890045292552) (lf 1794251) (lf 1794251)) (node (lf 1859763) (lf 101165405241370) (lf 1859763) (lf 1859763))) (node (node (lf 18143619768329) (lf 1026920779659116598) (lf 18143619768329) (lf 18143619768329)) (node (lf 12148170915) (lf 819754093999734836) (lf 12148170915) (lf 12148170915)) (node (lf 1720468) (lf 828743704692031500) (lf 1720468) (lf 1720468)) (node (lf 3326221) (lf 999889283538681892) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1204359) (lf 3408201) (lf 7305793463174249873470) (lf 1204359)) (node (lf 12819095703) (lf 1117024658043895920) (lf 12819095703) (lf 12819095703)) (node (lf 12819341473) (lf 9150620988537844842550) (lf 12819341473) (lf 12819341473)) (node (lf 15369789603) (lf 7305649324896429572116) (lf 15369789603) (lf 15369789603))) (node (node (lf 80999653353768227677749252) (lf 3473791) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 10847144907794593103878) (lf 8855464059666025971736) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98531217821735768226848774) (lf 126452293746774) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15235375275) (lf 101165136805910) (lf 15235375275) (lf 15235375275))) (node (node (lf 5570224147) (lf 94567060389932) (lf 5570224147) (lf 5570224147)) (node (lf 846771849111306380) (lf 9150620974244193681436) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5302214727) (lf 7305631303900850290696) (lf 5302214727) (lf 5302214727)) (node (lf 16577781943) (lf 828755800662294560) (lf 16577781943) (lf 16577781943))) (node (node (lf 6789122479188201341064) (lf 125351036928011) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 846777897163456660) (lf 8265042163909842763828) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 66526426882121) (lf 675616915825278988) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326231) (lf 7305793449980110340134) (lf 3326231) (lf 3326231)))) (node (node (node (lf 2483200005) (lf 3178841) (lf 8191291226307494019142) (lf 2483200005)) (node (lf 15100813471) (lf 8855211858086892765208) (lf 15100813471) (lf 15100813471)) (node (lf 1153025970829459616) (lf 1035951066443415610) (lf 1153025970829459616) (lf 1153025970829459616)) (node (lf 127558718357668) (lf 127555698065428) (lf 127558718357668) (lf 127558718357668))) (node (node (lf 385035) (lf 900803493189844999) (lf 385035) (lf 385035)) (node (lf 12416589991) (lf 810733698726395932) (lf 12416589991) (lf 12416589991)) (node (lf 48933166964745) (lf 1080983765792981082) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175194319) (lf 909809594007109654) (lf 16175194319) (lf 16175194319))) (node (node (lf 99516339626131) (lf 98959939239947) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040468655) (lf 900814488306401324) (lf 16040468655) (lf 16040468655)) (node (lf 1712209) (lf 882806691161735176) (lf 1712209) (lf 1712209)) (node (lf 1720444884563640414) (lf 7305793446681575456800) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 711654513434574986) (lf 1035937872303685643) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 105015642742935) (lf 9150566944242804670516) (lf 105015642742935) (lf 105015642742935)) (node (lf 122060489244874) (lf 720652912099065868) (lf 122060489244874) (lf 122060489244874)) (node (lf 3211559) (lf 101166478983210) (lf 3211559) (lf 3211559)))) (node (node (node (lf 188423) (lf 3424613) (lf 188423) (lf 188423)) (node (lf 6644097059) (lf 900803493190123544) (lf 6644097059) (lf 6644097059)) (node (lf 14161600707) (lf 8412697192288196706376) (lf 14161600707) (lf 14161600707)) (node (lf 131407143526599) (lf 828747003898052630) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1433759) (lf 774704906874748956) (lf 1433759) (lf 1433759)) (node (lf 828759099600830600) (lf 900805692213379100) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 114912455598217) (lf 6051162634893771505672) (lf 114912455598217) (lf 114912455598217)) (node (lf 141303419117745) (lf 720660608680460314) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 84022336846697872777953286) (lf 1080962875944468532) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1450159) (lf 94566456410156) (lf 1450159) (lf 1450159)) (node (lf 15101206673) (lf 891787498916200456) (lf 15101206673) (lf 15101206673)) (node (lf 3449251) (lf 7305676355290286866468) (lf 3449251) (lf 3449251))) (node (node (lf 88521223397525) (lf 1008926169741606919) (lf 88521223397525) (lf 88521223397525)) (node (lf 1515701) (lf 1116991672091082804) (lf 1515701) (lf 1515701)) (node (lf 123710025195727) (lf 999900281742016524) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244337) (lf 909823887658270768) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 155659) (lf 3547567) (lf 127556906319946) (lf 155659)) (node (lf 4228112411) (lf 1117015862219309152) (lf 4228112411) (lf 4228112411)) (node (lf 1564735) (lf 8855419040162426601526) (lf 1564735) (lf 1564735)) (node (lf 140752589668560) (lf 8191029990041315360788) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 13490135177) (lf 3424633) (lf 13490135177) (lf 13490135177)) (node (lf 11611185285) (lf 1080947480969527320) (lf 11611185285) (lf 11611185285)) (node (lf 1876165) (lf 1080983764853276758) (lf 1876165) (lf 1876165)) (node (lf 16175145189) (lf 8191102048734865047574) (lf 16175145189) (lf 16175145189))) (node (node (lf 11879456905) (lf 1116978478555529244) (lf 11879456905) (lf 11879456905)) (node (lf 1351104630041640972) (lf 8486484144393913319452) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 13624713357) (lf 7231799291609604079624) (lf 13624713357) (lf 13624713357)) (node (lf 8523817079) (lf 7305793443383040573466) (lf 8523817079) (lf 8523817079))) (node (node (lf 48930482233365) (lf 1116992772206690358) (lf 48930482233365) (lf 48930482233365)) (node (lf 1482805) (lf 8486322028001467220020) (lf 1482805) (lf 1482805)) (node (lf 52232775721031) (lf 7453151215494289850380) (lf 52232775721031) (lf 52232775721031)) (node (lf 3260687) (lf 7305703377987562766374) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597579) (lf 3162443) (lf 936853182003937342) (lf 1597579)) (node (lf 1318945) (lf 702645108646051864) (lf 1318945) (lf 1318945)) (node (lf 12819243169) (lf 1008916274136809530) (lf 12819243169) (lf 12819243169)) (node (lf 1859779) (lf 747678907909849108) (lf 1859779) (lf 1859779))) (node (node (lf 10537279629) (lf 9060401163) (lf 10537279629) (lf 10537279629)) (node (lf 11745419427) (lf 9150666008041444212760) (lf 11745419427) (lf 11745419427)) (node (lf 127007486173379) (lf 8412724223781565628506) (lf 127007486173379) (lf 127007486173379)) (node (lf 15168258218) (lf 7305766419586253045782) (lf 15168258218) (lf 15168258218))) (node (node (lf 14161191059) (lf 1008900880973791243) (lf 14161191059) (lf 14161191059)) (node (lf 3288719399) (lf 1116978477951549468) (lf 3288719399) (lf 3288719399)) (node (lf 7449731143) (lf 1044923083607244808) (lf 7449731143) (lf 7449731143)) (node (lf 25233924214) (lf 855785095008075808) (lf 25233924214) (lf 25233924214))) (node (node (lf 828750302635278472) (lf 136347495383051) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 34638307581975) (lf 9150485879449511854132) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287234073) (lf 6051225687487578062860) (lf 53332287234073) (lf 53332287234073)) (node (lf 3195163) (lf 8191246172719034187814) (lf 3195163) (lf 3195163)))) (node (node (node (lf 10000343173) (lf 3440987) (lf 1044957172628963398) (lf 10000343173)) (node (lf 123705863938193) (lf 810731501582188568) (lf 123705863938193) (lf 123705863938193)) (node (lf 1597507) (lf 1117018059967332410) (lf 1597507) (lf 1597507)) (node (lf 65427854647335) (lf 8781532965983954173972) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 81605370723245044590002182) (lf 981868290710913048) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 15637880999) (lf 8412526031313100505116) (lf 15637880999) (lf 15637880999)) (node (lf 48933703852041) (lf 9150612004428334268512) (lf 48933703852041) (lf 48933703852041)) (node (lf 1080995317645164718) (lf 999881586957287446) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 10268876933) (lf 98965106901044) (lf 10268876933) (lf 10268876933)) (node (lf 12819226791) (lf 1080958476085575724) (lf 12819226791) (lf 12819226791)) (node (lf 12396716473473078771728) (lf 101164197281800) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 17249018081) (lf 1044943975939096608) (lf 17249018081) (lf 17249018081))) (node (node (lf 981871590588432522) (lf 119855827861590) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 9076653869361651925158) (lf 8855446060660679245876) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 999919527894007962) (lf 738667310608580620) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326247) (lf 909828291610361904) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1237127) (lf 3359079) (lf 1237127) (lf 1237127)) (node (lf 15235063971) (lf 1026904284635545624) (lf 15235063971) (lf 15235063971)) (node (lf 1613893) (lf 981894678385999944) (lf 1613893) (lf 1613893)) (node (lf 135805726941351) (lf 693636811892932630) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1187857) (lf 819740903148535836) (lf 1187857) (lf 1187857)) (node (lf 1044936280432230536) (lf 1116978477548388380) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 936859236700815496) (lf 7305541231908302716936) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1153054011731607728) (lf 828752501724708890) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 84023517546408279781031942) (lf 98965107228724) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16174686381) (lf 9150566939844758159404) (lf 16174686381) (lf 16174686381)) (node (lf 132506252353681) (lf 936823495189987336) (lf 132506252353681) (lf 132506252353681)) (node (lf 3383707) (lf 792723700276658212) (lf 3383707) (lf 3383707))) (node (node (lf 103914386186389) (lf 1035947770123173978) (lf 103914386186389) (lf 103914386186389)) (node (lf 1515673) (lf 1026920777309962294) (lf 1515673) (lf 1515673)) (node (lf 123160269373598) (lf 8781505939988143390732) (lf 123160269373598) (lf 123160269373598)) (node (lf 3424565) (lf 1071953475720118320) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548883) (lf 3260741) (lf 127557308973136) (lf 548883)) (node (lf 6375858207) (lf 1117018060974129252) (lf 6375858207) (lf 6375858207)) (node (lf 69823216705567) (lf 8486511180285328752694) (lf 69823216705567) (lf 69823216705567)) (node (lf 140752589553824) (lf 828747003763834900) (lf 140752589553824) (lf 140752589553824))) (node (node (lf 221195) (lf 3539321) (lf 221195) (lf 221195)) (node (lf 15369281669) (lf 8412697165899917639704) (lf 15369281669) (lf 15369281669)) (node (lf 1630279) (lf 1035951066443415638) (lf 1630279) (lf 1630279)) (node (lf 136905372803273) (lf 7305703369191469744150) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 14027202705) (lf 810742499986800684) (lf 14027202705) (lf 14027202705)) (node (lf 103915460059301) (lf 8412724189696705167388) (lf 103915460059301) (lf 103915460059301)) (node (lf 13960298636) (lf 8191029983444245594120) (lf 13960298636) (lf 13960298636)) (node (lf 8523800679) (lf 999883785980543002) (lf 8523800679) (lf 8523800679))) (node (node (lf 88520954929301) (lf 109960223064122) (lf 88520954929301) (lf 88520954929301)) (node (lf 169328347742228) (lf 98961818337332) (lf 169328347742228) (lf 169328347742228)) (node (lf 47834326425623) (lf 1044916486805815308) (lf 47834326425623) (lf 47834326425623)) (node (lf 3195157) (lf 891813892429758502) (lf 3195157) (lf 3195157)))) (node (node (node (lf 7158066364012550996100) (lf 3342667) (lf 1044943978355015748) (lf 7158066364012550996100)) (node (lf 10625756950164884652056) (lf 6715389545532692463640) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12685090977) (lf 109959619084346) (lf 12685090977) (lf 12685090977)) (node (lf 195719848542244) (lf 828759098391920660) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 11610988677) (lf 702645114081869848) (lf 11610988677) (lf 11610988677)) (node (lf 15503581351) (lf 774704901707366428) (lf 15503581351) (lf 15503581351)) (node (lf 1035941177416278150) (lf 1008926171754922074) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 62129856897103) (lf 7305793441184017317910) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 12013756563) (lf 1035922481624170540) (lf 12013756563) (lf 12013756563)) (node (lf 4228243499) (lf 810742499382820908) (lf 4228243499) (lf 4228243499)) (node (lf 14966989007) (lf 738665111585325064) (lf 14966989007) (lf 14966989007)) (node (lf 140754200477928) (lf 101165807894560) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 50031738724379) (lf 109956934729735) (lf 50031738724379) (lf 50031738724379)) (node (lf 11437512780695877238806) (lf 1026919677798563892) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12691900403601495359512) (lf 693631314334793740) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3440925) (lf 999890383050309670) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11074117765) (lf 3277151) (lf 127556905533514) (lf 11074117765)) (node (lf 15100813457) (lf 8486313005409049673752) (lf 15100813457) (lf 15100813457)) (node (lf 5033746499) (lf 981894675970048072) (lf 5033746499) (lf 5033746499)) (node (lf 13208400242012120989734) (lf 8191246162823429537812) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 1433745) (lf 1026904287253135384) (lf 1433745) (lf 1433745)) (node (lf 15637815461) (lf 810733703289798684) (lf 15637815461) (lf 15637815461)) (node (lf 12101460473106039078920) (lf 1080987064327864416) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 202317723713584) (lf 6051252716781923729434) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 12147990677) (lf 981883684142137396) (lf 12147990677) (lf 12147990677)) (node (lf 1450033) (lf 8265042159511796252716) (lf 1450033) (lf 1450033)) (node (lf 16174948559) (lf 855758701897170952) (lf 16174948559) (lf 16174948559)) (node (lf 2105569) (lf 8781587015776552484896) (lf 2105569) (lf 2105569))) (node (node (lf 15944730714125) (lf 125353386082390) (lf 15944730714125) (lf 15944730714125)) (node (lf 9076653868811560468630) (lf 8855464075059188760628) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 191321466421276) (lf 747674509863337996) (lf 191321466421276) (lf 191321466421276)) (node (lf 3260715) (lf 7305766433879904206896) (lf 3260715) (lf 3260715)))) (node (node (node (lf 40133852209157) (lf 3285391) (lf 40133852209157) (lf 40133852209157)) (node (lf 8338730055520019054755) (lf 83571339903000) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1459205866317692932) (lf 9150593976835685220424) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 9076870068535266394278) (lf 7305631311597431685142) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 5435957261) (lf 900805696441352220) (lf 5435957261) (lf 5435957261)) (node (lf 10994466657705893576714) (lf 8265042150715703230492) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1044949476249731208) (lf 6124985639985762959368) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 811091) (lf 828755800259641370) (lf 811091) (lf 811091))) (node (node (lf 711652314142883974) (lf 900819985864507399) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1974449) (lf 8855446056262632734764) (lf 1974449) (lf 1974449)) (node (lf 6107586627) (lf 1071931485487562760) (lf 6107586627) (lf 6107586627)) (node (lf 3260681) (lf 127555698196516) (lf 3260681) (lf 3260681))) (node (node (lf 103914386137229) (lf 1117012562409111563) (lf 103914386137229) (lf 103914386137229)) (node (lf 34638576050203) (lf 8265042165009354391606) (lf 34638576050203) (lf 34638576050203)) (node (lf 1843297) (lf 936825694213242892) (lf 1843297) (lf 1843297)) (node (lf 3408183) (lf 127556101013566) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1138821) (lf 3227975) (lf 130854232637528) (lf 1138821)) (node (lf 14966595743) (lf 1117019160485757030) (lf 14966595743) (lf 14966595743)) (node (lf 12819292319) (lf 8486529194683838267446) (lf 12819292319) (lf 12819292319)) (node (lf 6778806307) (lf 828750302298767380) (lf 6778806307) (lf 6778806307))) (node (node (lf 1269899) (lf 3359103) (lf 1269899) (lf 1269899)) (node (lf 1368103) (lf 8855446045267516456984) (lf 1368103) (lf 1368103)) (node (lf 56630151028807) (lf 1035953265466703958) (lf 56630151028807) (lf 56630151028807)) (node (lf 9150666052579048063176) (lf 882806692101259286) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1812111379) (lf 819749693805658123) (lf 1812111379) (lf 1812111379)) (node (lf 103915460010125) (lf 1008892086894460956) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465227) (lf 693629115311538184) (lf 5436465227) (lf 5436465227)) (node (lf 7986798647) (lf 7305658338692754096160) (lf 7986798647) (lf 7986798647))) (node (node (lf 101715631349911) (lf 119852807700491) (lf 101715631349911) (lf 101715631349911)) (node (lf 103915996881045) (lf 1035926877187293236) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511432038389123694614) (lf 6124994649384040972300) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3211543) (lf 999900283486847014) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4630585349) (lf 3293521) (lf 1071964470836396100) (lf 4630585349)) (node (lf 88521357631641) (lf 8043555118842196099096) (lf 88521357631641) (lf 88521357631641)) (node (lf 17248493729) (lf 1026940568519524410) (lf 17248493729) (lf 17248493729)) (node (lf 128108474179749) (lf 909828289731313684) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 253969) (lf 810731505138958360) (lf 253969) (lf 253969)) (node (lf 11879637157) (lf 8486276978811053899804) (lf 11879637157) (lf 11879637157)) (node (lf 48933166964805) (lf 1026940570264436826) (lf 48933166964805) (lf 48933166964805)) (node (lf 13503521126143398363182) (lf 7674737329858134196246) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 29139004497941) (lf 1116987273641295883) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449600047) (lf 8264961094718503436332) (lf 7449600047) (lf 7449600047)) (node (lf 16040714443) (lf 8191102041038283653128) (lf 16040714443) (lf 16040714443)) (node (lf 140754200363192) (lf 7305766425083811184672) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 85232590957989897410068490) (lf 1008916274136809479) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 101717107859607) (lf 8265123228703135580212) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232909840411) (lf 7010483400919983849484) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277089) (lf 792726998811541546) (lf 3277089) (lf 3277089)))) (node (node (node (lf 13221798021) (lf 3490145) (lf 130857453863000) (lf 13221798021)) (node (lf 2885984291) (lf 7379517368183718068248) (lf 2885984291) (lf 2885984291)) (node (lf 13624713411) (lf 1080973869248593992) (lf 13624713411) (lf 13624713411)) (node (lf 131407277777095) (lf 999880487445659668) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1695883) (lf 1116976279532273688) (lf 1695883) (lf 1695883)) (node (lf 12416589961) (lf 8412535038512355262492) (lf 12416589961) (lf 12416589961)) (node (lf 128107132035271) (lf 1117019159881777254) (lf 128107132035271) (lf 128107132035271)) (node (lf 141303419363537) (lf 828750302701420570) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 30238247673875) (lf 1008905281906409524) (lf 30238247673875) (lf 30238247673875)) (node (lf 1369155862660497452) (lf 900814491930394668) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 15101206729) (lf 8191237149027105013768) (lf 15101206729) (lf 15101206729)) (node (lf 3227907) (lf 828753601907441700) (lf 3227907) (lf 3227907))) (node (node (lf 2214830101) (lf 136348502523990) (lf 2214830101) (lf 2214830101)) (node (lf 16711622839) (lf 9150620987438333214772) (lf 16711622839) (lf 16711622839)) (node (lf 69825498701911) (lf 7305703363693911605260) (lf 69825498701911) (lf 69825498701911)) (node (lf 3457325) (lf 882802289893998640) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9740205143286557491204) (lf 3441009) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 55528894275589) (lf 8412616101106624823320) (lf 55528894275589) (lf 55528894275589)) (node (lf 125907571876035) (lf 9150611991234194735176) (lf 125907571876035) (lf 125907571876035)) (node (lf 9076870067985174806694) (lf 8191075027137100775446) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3288604689) (lf 981870490002604060) (lf 3288604689) (lf 3288604689)) (node (lf 11745452195) (lf 900805695837372444) (lf 11745452195) (lf 11745452195)) (node (lf 14698537163) (lf 666607517547266056) (lf 14698537163) (lf 14698537163)) (node (lf 2023651) (lf 792718202718519322) (lf 2023651) (lf 2023651))) (node (node (lf 1253401) (lf 981884783653765174) (lf 1253401) (lf 1253401)) (node (lf 3959857203) (lf 1035922480751755308) (lf 3959857203) (lf 3959857203)) (node (lf 14698569923) (lf 6051198665889813790732) (lf 14698569923) (lf 14698569923)) (node (lf 3195149) (lf 7674737337554715590692) (lf 3195149) (lf 3195149))) (node (node (lf 846763051944411276) (lf 119856096591962) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1414162721943142426) (lf 9150485880549023481910) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332689952801) (lf 5903633724897170210836) (lf 53332689952801) (lf 53332689952801)) (node (lf 3391803) (lf 1071964475802632260) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 286725) (lf 3277119) (lf 1071965575314260038) (lf 286725)) (node (lf 4228128799) (lf 1080987064931844192) (lf 4228128799) (lf 4228128799)) (node (lf 12685058221) (lf 100064014549046) (lf 12685058221) (lf 12685058221)) (node (lf 123710025113761) (lf 7305586274501646270484) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 13490004101) (lf 3252619) (lf 13490004101) (lf 13490004101)) (node (lf 99517413499043) (lf 981868287690981400) (lf 99517413499043) (lf 99517413499043)) (node (lf 15369576645) (lf 1117002667207360584) (lf 15369576645) (lf 15369576645)) (node (lf 136904835915977) (lf 828753600967917590) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11879456909) (lf 1035913683047514123) (lf 11879456909) (lf 11879456909)) (node (lf 24741897609229) (lf 85770363387932) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893198019) (lf 6124994647185017716744) (lf 13893198019) (lf 13893198019)) (node (lf 1728691) (lf 999900282681540634) (lf 1728691) (lf 1728691))) (node (node (lf 48930482233367) (lf 1026920777309929483) (lf 48930482233367) (lf 48930482233367)) (node (lf 12148170899) (lf 8043600170231632674868) (lf 12148170899) (lf 12148170899)) (node (lf 14094467220) (lf 7010429357724455305228) (lf 14094467220) (lf 14094467220)) (node (lf 3162383) (lf 1071946878650351652) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1335431) (lf 3424585) (lf 882809986475393086) (lf 1335431)) (node (lf 14966579351) (lf 136348502573176) (lf 14966579351) (lf 14966579351)) (node (lf 12819308721) (lf 9150666024534118629430) (lf 12819308721) (lf 12819308721)) (node (lf 1892579) (lf 828753600833699860) (lf 1892579) (lf 1892579))) (node (node (lf 9887580933094851559428) (lf 83571943604235) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 10847144912192639614982) (lf 9150611964845915668504) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 98531217821735768159698950) (lf 1117024657037197398) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15973761226) (lf 999900282413105174) (lf 15973761226) (lf 15973761226))) (node (node (lf 10134659219) (lf 94567328825388) (lf 10134659219) (lf 10134659219)) (node (lf 846773498580074636) (lf 1035913684658733084) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6375989323) (lf 7674566185375712411656) (lf 6375989323) (lf 6375989323)) (node (lf 136356019617974) (lf 765699903489130528) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 720660063086346376) (lf 126450682773515) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1499191) (lf 8412616116499787612212) (lf 1499191) (lf 1499191)) (node (lf 48934106505241) (lf 1044917586317459468) (lf 48934106505241) (lf 48934106505241)) (node (lf 3408153) (lf 882796792335859750) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630683653) (lf 3277145) (lf 1044949476047454278) (lf 4630683653)) (node (lf 10805813401) (lf 9150359763266782461976) (lf 10805813401) (lf 10805813401)) (node (lf 1153025970829394080) (lf 1080987063388209210) (lf 1153025970829394080) (lf 1153025970829394080)) (node (lf 1892455) (lf 1071957876316946452) (lf 1892455) (lf 1892455))) (node (node (lf 385055) (lf 900803497418096664) (lf 385055) (lf 385055)) (node (lf 11879637129) (lf 7379508363183486566428) (lf 11879637129) (lf 11879637129)) (node (lf 48933703852101) (lf 1117012562812010586) (lf 48933703852101) (lf 48933703852101)) (node (lf 16175194287) (lf 936831191771381782) (lf 16175194287) (lf 16175194287))) (node (node (lf 10537312403) (lf 98965375107124) (lf 10537312403) (lf 10537312403)) (node (lf 11745452199) (lf 981879282807029804) (lf 11745452199) (lf 11745452199)) (node (lf 62128917192777) (lf 891813890416492552) (lf 62128917192777) (lf 62128917192777)) (node (lf 1720444884563640382) (lf 882793493800976416) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 8043492070650799079562) (lf 1117002667811340360) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 135802505322663) (lf 981883683269722164) (lf 135802505322663) (lf 135802505322663)) (node (lf 122060489244826) (lf 1044923083875680268) (lf 122060489244826) (lf 122060489244826)) (node (lf 3227943) (lf 999900283755282474) (lf 3227943) (lf 3227943)))) (node (node (node (lf 319495) (lf 3457381) (lf 319495) (lf 319495)) (node (lf 11208532131) (lf 83568655548440) (lf 11208532131) (lf 11208532131)) (node (lf 15235342531) (lf 8486484168583169130568) (lf 15235342531) (lf 15235342531)) (node (lf 131407143526567) (lf 7010456384819777716246) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1695903) (lf 774704907143184412) (lf 1695903) (lf 1695903)) (node (lf 1044936280432230564) (lf 981870486714007580) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 128106595131529) (lf 6272523563778688778248) (lf 128106595131529) (lf 128106595131529)) (node (lf 1153054011731804368) (lf 1044923084815204378) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 84023517438318590189256710) (lf 1116991672695062580) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16174686383) (lf 8265123224305089069100) (lf 16174686383) (lf 16174686383)) (node (lf 16174948497) (lf 8191246156226359771144) (lf 16174948497) (lf 16174948497)) (node (lf 3482023) (lf 765702102512386084) (lf 3482023) (lf 3482023))) (node (node (lf 88521223397517) (lf 1008926172358901850) (lf 88521223397517) (lf 88521223397517)) (node (lf 12416622745) (lf 900819985864540214) (lf 12416622745) (lf 12416622745)) (node (lf 123710025195679) (lf 127555697999884) (lf 123710025195679) (lf 123710025195679)) (node (lf 3309873) (lf 936845485422542896) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 286731) (lf 3178821) (lf 1071967774337515594) (lf 286731)) (node (lf 6375596059) (lf 123154363039840) (lf 6375596059) (lf 6375596059)) (node (lf 34638576148527) (lf 9150566945342316298294) (lf 34638576148527) (lf 34638576148527)) (node (lf 123709957996704) (lf 6051225691885624573972) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 7379382255801213173892) (lf 3449251) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15369347237) (lf 1116976278525362200) (lf 15369347237) (lf 15369347237)) (node (lf 1613957) (lf 1117012562409111638) (lf 1613957) (lf 1613957)) (node (lf 136904835899593) (lf 828755799991205910) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14026940553) (lf 1116978477548142603) (lf 14026940553) (lf 14026940553)) (node (lf 1351106279510409228) (lf 8855419025868775440412) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14027366541) (lf 7305586267904576503816) (lf 14027366541) (lf 14027366541)) (node (lf 8121147495) (lf 7453376403172240179226) (lf 8121147495) (lf 8121147495))) (node (node (lf 48929945329673) (lf 1116992771199516683) (lf 48929945329673) (lf 48929945329673)) (node (lf 169328347856932) (lf 8855256909476329340980) (lf 169328347856932) (lf 169328347856932)) (node (lf 52232775720983) (lf 7674512144379207122956) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293455) (lf 792724799788285990) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1335443) (lf 3195211) (lf 127556100227134) (lf 1335443)) (node (lf 53328528777241) (lf 7379400274593406222360) (lf 53328528777241) (lf 53328528777241)) (node (lf 17248542897) (lf 1026930672914726970) (lf 17248542897) (lf 17248542897)) (node (lf 1859747) (lf 828755799856988180) (lf 1859747) (lf 1859747))) (node (node (lf 11611021453) (lf 123154362793995) (lf 11611021453) (lf 11611021453)) (node (lf 12282290339) (lf 1116976278928293912) (lf 12282290339) (lf 12282290339)) (node (lf 927851487757353094) (lf 8486511200076538052698) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 130857051963562) (lf 855766398478565398) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 10403111059) (lf 1008900883859898412) (lf 10403111059) (lf 10403111059)) (node (lf 4228259887) (lf 8043591158634331406380) (lf 4228259887) (lf 4228259887)) (node (lf 7449862223) (lf 6272631650169745866760) (lf 7449862223) (lf 7449862223)) (node (lf 206716307161176) (lf 891813892027105312) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 828750302635262088) (lf 136348770959418) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 65424633159703) (lf 900818889976905780) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526963769369) (lf 6272586616372495335436) (lf 66526963769369) (lf 66526963769369)) (node (lf 3244315) (lf 1044943976341749798) (lf 3244315) (lf 3244315)))) (node (node (node (lf 11074084997) (lf 3539291) (lf 8781650087062056714310) (lf 11074084997)) (node (lf 15100813469) (lf 8043591147639215128600) (lf 15100813469) (lf 15100813469)) (node (lf 4765294659) (lf 125352782102586) (lf 4765294659) (lf 4765294659)) (node (lf 13208400242012121219142) (lf 7453376399873705295892) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1187979) (lf 981868290979348504) (lf 1187979) (lf 1187979)) (node (lf 15637733513) (lf 8486313007608072929308) (lf 15637733513) (lf 15637733513)) (node (lf 12101460473106039095364) (lf 1026943868799320160) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1974385) (lf 127553415872534) (lf 1974385) (lf 1974385))) (node (node (lf 12147957909) (lf 98961818288139) (lf 12147957909) (lf 12147957909)) (node (lf 16040452263) (lf 94566456180780) (lf 16040452263) (lf 16040452263)) (node (lf 101553901350691461298454544) (lf 999900281473581064) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2105593) (lf 7674755349754201849888) (lf 2105593) (lf 2105593))) (node (node (lf 1286173) (lf 119856096297046) (lf 1286173) (lf 1286173)) (node (lf 9076653869361651925142) (lf 9150593965840568942644) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 794715) (lf 828753600296828940) (lf 794715) (lf 794715)) (node (lf 3162411) (lf 101166881636400) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1368199) (lf 3424615) (lf 1368199) (lf 1368199)) (node (lf 11476983971) (lf 1035911484024504344) (lf 11476983971) (lf 11476983971)) (node (lf 55530236715075) (lf 8412724213885960978504) (lf 55530236715075) (lf 55530236715075)) (node (lf 131407143297191) (lf 6272613643467817746454) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1140957193) (lf 819740903416971292) (lf 1140957193) (lf 1140957193)) (node (lf 1044936280432214152) (lf 85770363158556) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 8560226109437932765320) (lf 630578720528236552) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1153054011328954544) (lf 7305649328194964455450) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 100615582834835) (lf 98964502642699) (lf 100615582834835) (lf 100615582834835)) (node (lf 11879686289) (lf 981879285223211052) (lf 11879686289) (lf 11879686289)) (node (lf 8855446076609906933904) (lf 1044949471886704648) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3178761) (lf 855785095276511268) (lf 3178761) (lf 3178761))) (node (node (lf 88521223348365) (lf 1035947767908483083) (lf 88521223348365) (lf 88521223348365)) (node (lf 2039993) (lf 100064014319670) (lf 2039993) (lf 2039993)) (node (lf 1008928926708908190) (lf 891789697939456012) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3473717) (lf 891817192172601406) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 548899) (lf 3342661) (lf 1071971072872398928) (lf 548899)) (node (lf 10805829787) (lf 1117018059967332363) (lf 10805829787) (lf 10805829787)) (node (lf 11732412989545260630046) (lf 8855446061760190873654) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1859683) (lf 7305604288900155785236) (lf 1859683) (lf 1859683))) (node (node (lf 352267) (lf 3187075) (lf 352267) (lf 352267)) (node (lf 99517413499013) (lf 9150566928849641881624) (lf 99517413499013) (lf 99517413499013)) (node (lf 47833655337027) (lf 1080987063388209238) (lf 47833655337027) (lf 47833655337027)) (node (lf 16712081641) (lf 792716003695263766) (lf 16712081641) (lf 16712081641))) (node (node (lf 7674638256168252833928) (lf 810742494416699403) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 95119232770189) (lf 8486511165991677591580) (lf 95119232770189) (lf 95119232770189)) (node (lf 13557596300) (lf 1044917586049024008) (lf 13557596300) (lf 13557596300)) (node (lf 8523800663) (lf 738678305724858400) (lf 8523800663) (lf 8523800663))) (node (node (lf 84122774184073) (lf 9060401210) (lf 84122774184073) (lf 84122774184073)) (node (lf 99517816152213) (lf 981883680853540916) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232641372183) (lf 8781316788803793485836) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227925) (lf 909828290939273254) (lf 3227925) (lf 3227925)))) (node (node (node (lf 872488965) (lf 3178833) (lf 936856480538820676) (lf 872488965)) (node (lf 10625756950164884652048) (lf 774702702684110872) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12685025441) (lf 123151745466426) (lf 12685025441) (lf 12685025441)) (node (lf 1603336999258325028) (lf 7231916391796985692180) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 11611119757) (lf 774702707851493400) (lf 11611119757) (lf 11611119757)) (node (lf 15503646887) (lf 7379472334386467536924) (lf 15503646887) (lf 15503646887)) (node (lf 1035941177349128326) (lf 8486529214475047567450) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129856897071) (lf 882787996242837526) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14161240211) (lf 1080958476085460999) (lf 14161240211) (lf 14161240211)) (node (lf 7449468971) (lf 819749694074175532) (lf 7449468971) (lf 7449468971)) (node (lf 16040730831) (lf 828753600028393480) (lf 16040730831) (lf 16040730831)) (node (lf 1153058410315186360) (lf 999900283084193824) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 50031738740763) (lf 109960223178824) (lf 50031738740763) (lf 50031738740763)) (node (lf 101717107957911) (lf 1035926877187522612) (lf 101717107957911) (lf 101717107957911)) (node (lf 12691900407449987383320) (lf 6125039685380314759180) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3178785) (lf 127554489614374) (lf 3178785) (lf 3178785)))) (node (node (node (lf 13221601413) (lf 3318163) (lf 999913472794493008) (lf 13221601413)) (node (lf 8264866511433774596240) (lf 8855247886883911794712) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 5570617411) (lf 1008916274136924232) (lf 5570617411) (lf 5570617411)) (node (lf 131407277777123) (lf 1044943975133790228) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1695889) (lf 1035911486239457304) (lf 1695889) (lf 1695889)) (node (lf 12416491657) (lf 7379517370382741323804) (lf 12416491657) (lf 12416491657)) (node (lf 114912455614661) (lf 1117015861346893920) (lf 114912455614661) (lf 114912455614661)) (node (lf 202317723467824) (lf 6125039693076896153626) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 12147925125) (lf 1008905279020367879) (lf 12147925125) (lf 12147925125)) (node (lf 62125695688749) (lf 8486403088396713525292) (lf 62125695688749) (lf 62125695688749)) (node (lf 123709085573321) (lf 8191210127429340741640) (lf 123709085573321) (lf 123709085573321)) (node (lf 3162371) (lf 999887084515426336) (lf 3162371) (lf 3162371))) (node (node (lf 1946378261) (lf 126452897726550) (lf 1946378261) (lf 1946378261)) (node (lf 12416639157) (lf 9150611980239078457396) (lf 12416639157) (lf 12416639157)) (node (lf 1826911) (lf 828755799320117260) (lf 1826911) (lf 1826911)) (node (lf 3309867) (lf 855780692129726512) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9739988966106397196292) (lf 3309935) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1351717) (lf 900803494129762328) (lf 1351717) (lf 1351717)) (node (lf 11953940559313576148996) (lf 1008916276150272072) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8781695141208057757862) (lf 7453205264187376533526) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 2214731785) (lf 85770967367708) (lf 2214731785) (lf 2214731785)) (node (lf 10994520702000933650442) (lf 8412616103305648078876) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1486230763019452426) (lf 828743704423596040) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 811059) (lf 7305676349792728727578) (lf 811059) (lf 811059))) (node (node (lf 819738705199775878) (lf 900819990092513334) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 16174686353) (lf 9150593961442522431532) (lf 16174686353) (lf 16174686353)) (node (lf 1794259) (lf 5534689831825006821388) (lf 1794259) (lf 1794259)) (node (lf 3293449) (lf 7305766427282834440228) (lf 3293449) (lf 3293449))) (node (node (lf 720662262378037388) (lf 1117012563684425818) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1414164371814629418) (lf 8412616117599299239990) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6510338129) (lf 999876089399148556) (lf 6510338129) (lf 6510338129)) (node (lf 3424567) (lf 891820490707484740) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204357) (lf 3260743) (lf 127558248497246) (lf 1204357)) (node (lf 10671579287) (lf 1117019159478976523) (lf 10671579287) (lf 10671579287)) (node (lf 105015575691422) (lf 8855464076158700388406) (lf 105015575691422) (lf 105015575691422)) (node (lf 15504023779) (lf 7305631310497920057364) (lf 15504023779) (lf 15504023779))) (node (node (lf 1400971) (lf 3383707) (lf 1400971) (lf 1400971)) (node (lf 30239724199971) (lf 9150593950447406153752) (lf 30239724199971) (lf 30239724199971)) (node (lf 56630687899719) (lf 1080989262411497558) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040878283) (lf 891813891356016662) (lf 16040878283) (lf 16040878283))) (node (node (lf 5570207763) (lf 819749699509993516) (lf 5570207763) (lf 5570207763)) (node (lf 846773498580123812) (lf 8486529180390187106332) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 5436465223) (lf 828750301493461000) (lf 5436465223) (lf 5436465223)) (node (lf 7986667575) (lf 7674593220167616217120) (lf 7986667575) (lf 7986667575))) (node (node (lf 101715094462601) (lf 119856096297018) (lf 101715094462601) (lf 101715094462601)) (node (lf 846777897163571364) (lf 1080962874132086836) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 53332287348809) (lf 828744804203675660) (lf 53332287348809) (lf 53332287348809)) (node (lf 3227927) (lf 127555698212902) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1409392645) (lf 3342673) (lf 909835982286176326) (lf 1409392645)) (node (lf 10805829789) (lf 8264916047727113371672) (lf 10805829789) (lf 10805829789)) (node (lf 17248428193) (lf 1117012562409111610) (lf 17248428193) (lf 17248428193)) (node (lf 127558718603460) (lf 936849887495585812) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 385041) (lf 819738704125280280) (lf 385041) (lf 385041)) (node (lf 12416508069) (lf 8855211860285916020764) (lf 12416508069) (lf 12416508069)) (node (lf 40136939708425) (lf 9150621008329054142554) (lf 40136939708425) (lf 40136939708425)) (node (lf 110621361578709332299202606) (lf 891795195497594902) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10182728842672787832836) (lf 1116987274916986924) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11879702699) (lf 8486322023603420708908) (lf 11879702699) (lf 11879702699)) (node (lf 14966972615) (lf 7231916385199915925512) (lf 14966972615) (lf 14966972615)) (node (lf 2105533) (lf 7453340377673756033056) (lf 2105533) (lf 2105533))) (node (node (lf 120407194837147) (lf 1008916276754251848) (lf 120407194837147) (lf 120407194837147)) (node (lf 135802102669463) (lf 8412697181293080428596) (lf 135802102669463) (lf 135802102669463)) (node (lf 12765570287405265141786) (lf 7305631306099873546252) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3326241) (lf 891813892698193962) (lf 3326241) (lf 3326241)))) (node (node (node (lf 7231862348606289805445) (lf 3514795) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3422855203) (lf 8043600154838469885976) (lf 3422855203) (lf 3422855203)) (node (lf 14161584323) (lf 1117002666804428872) (lf 14161584323) (lf 14161584323)) (node (lf 131407277777063) (lf 127553281654804) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1302663) (lf 1116976279800709144) (lf 1302663) (lf 1302663)) (node (lf 15637881009) (lf 8486322014807327686684) (lf 15637881009) (lf 15637881009)) (node (lf 114912455614601) (lf 5460866824533992112136) (lf 114912455614601) (lf 114912455614601)) (node (lf 132507191877809) (lf 7010483408616565243930) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 30238650343447) (lf 1026919677798285323) (lf 30238650343447) (lf 30238650343447)) (node (lf 11216124826914795126800) (lf 981879282807259180) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16174948553) (lf 1044942874816839688) (lf 16174948553) (lf 16174948553)) (node (lf 3293443) (lf 7305658340891777351716) (lf 3293443) (lf 3293443))) (node (node (lf 2214830093) (lf 9060728918) (lf 2214830093) (lf 2214830093)) (node (lf 12416639129) (lf 1035926878798266420) (lf 12416639129) (lf 12416639129)) (node (lf 69825364451415) (lf 792710506137124876) (lf 69825364451415) (lf 69825364451415)) (node (lf 3522861) (lf 7674737344151785357360) (lf 3522861) (lf 3522861)))) (node (node (node (lf 9740205143287027277830) (lf 3457393) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 10773348927598900822020) (lf 8486403077401597247512) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1614019) (lf 1026930674659786824) (lf 1614019) (lf 1614019)) (node (lf 128108608659657) (lf 8781370837496880168982) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 5436088337) (lf 1008892084880637959) (lf 5436088337) (lf 5436088337)) (node (lf 783720904639398026) (lf 981870486714236956) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1695947) (lf 8191020976244990836744) (lf 1695947) (lf 1695947)) (node (lf 2023635) (lf 891813891624452122) (lf 2023635) (lf 2023635))) (node (node (lf 18143619768341) (lf 1008906381149601846) (lf 18143619768341) (lf 18143619768341)) (node (lf 3557187603) (lf 1080958477025542188) (lf 3557187603) (lf 3557187603)) (node (lf 14698569875) (lf 6124985642184786214924) (lf 14698569875) (lf 14698569875)) (node (lf 3244301) (lf 891802892078989348) (lf 3244301) (lf 3244301))) (node (node (lf 846764701413179532) (lf 1026943869403299936) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 11584834533905444192282) (lf 900819989488533558) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 6510288929) (lf 6051207677487115059220) (lf 6510288929) (lf 6510288929)) (node (lf 3440955) (lf 936857586492899398) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 548869) (lf 3309887) (lf 936859785516154954) (lf 548869)) (node (lf 6375612447) (lf 1117015861950873696) (lf 6375612447) (lf 6375612447)) (node (lf 12685058205) (lf 8265123229802647207990) (lf 12685058205) (lf 12685058205)) (node (lf 141302345490593) (lf 7453160227091591118868) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 110511187435657) (lf 3375481) (lf 110511187435657) (lf 110511187435657)) (node (lf 125905692565667) (lf 1008889885857857560) (lf 125905692565667) (lf 125905692565667)) (node (lf 13490495621) (lf 1026940568519524438) (lf 13490495621) (lf 13490495621)) (node (lf 16712016103) (lf 7305658333195195957270) (lf 16712016103) (lf 16712016103))) (node (node (lf 14026940557) (lf 1035913685531148316) (lf 14026940557) (lf 14026940557)) (node (lf 26941055082509) (lf 8265123215508996046876) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027415749) (lf 6493929528659879837704) (lf 14027415749) (lf 14027415749)) (node (lf 135255098540210) (lf 127555698114586) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 48929945346057) (lf 1035927978913873974) (lf 48929945346057) (lf 48929945346057)) (node (lf 12282388643) (lf 8264961099116549947444) (lf 12282388643) (lf 12282388643)) (node (lf 14094467220) (lf 7231790286609372577804) (lf 14094467220) (lf 14094467220)) (node (lf 3211535) (lf 828755801064947750) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1204363) (lf 3457353) (lf 891817185730150462) (lf 1204363)) (node (lf 14966841503) (lf 136347898544139) (lf 14966841503) (lf 14966841503)) (node (lf 12819308705) (lf 109956934729786) (lf 12819308705) (lf 12819308705)) (node (lf 15504007363) (lf 7231871355800711905300) (lf 15504007363) (lf 15504007363))) (node (node (lf 9887652990688889487364) (lf 94567060045835) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 10847144912193109417990) (lf 1026904286380720152) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 113812943986883) (lf 131949851967574) (lf 113812943986883) (lf 113812943986883)) (node (lf 15973761194) (lf 127555698081814) (lf 15973761194) (lf 15973761194))) (node (node (lf 10403094675) (lf 981879282806915083) (lf 10403094675) (lf 10403094675)) (node (lf 1433647) (lf 9150666010240467468316) (lf 1433647) (lf 1433647)) (node (lf 7449731147) (lf 720650713075810312) (lf 7449731147) (lf 7449731147)) (node (lf 2039929) (lf 7305703374689027883040) (lf 2039929) (lf 2039929))) (node (node (lf 828750302635278484) (lf 131948912001035) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 34638307680295) (lf 8486403092794760036404) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526426882073) (lf 8781325796003048243212) (lf 66526426882073) (lf 66526426882073)) (node (lf 3490073) (lf 7674737338654227218470) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630814725) (lf 3342681) (lf 999907975236354118) (lf 4630814725)) (node (lf 123705863938201) (lf 774702707247513624) (lf 123705863938201) (lf 123705863938201)) (node (lf 1153025970560958624) (lf 1117015860944044090) (lf 1153025970560958624) (lf 1153025970560958624)) (node (lf 56631493189671) (lf 7305793440084505690132) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 647199) (lf 900803493189845003) (lf 647199) (lf 647199)) (node (lf 15637815463) (lf 8043591149838238384156) (lf 15637815463) (lf 15637815463)) (node (lf 44535120437257) (lf 8486529217773582450784) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911055) (lf 8191291199919214952470) (lf 16040911055) (lf 16040911055))) (node (node (lf 12147925139) (lf 900818890580885556) (lf 12147925139) (lf 12147925139)) (node (lf 12819226795) (lf 1008900880973905964) (lf 12819226795) (lf 12819226795)) (node (lf 12396644407632502259728) (lf 909828288926007304) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1720444884563509310) (lf 7674737335355692335136) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 981871590655615114) (lf 1117002668079775816) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 135802505322647) (lf 8412724202890844700724) (lf 135802505322647) (lf 135802505322647)) (node (lf 122060489179290) (lf 8781370831999322030092) (lf 122060489179290) (lf 122060489179290)) (node (lf 3260711) (lf 127555698245674) (lf 3260711) (lf 3260711)))) (node (node (node (lf 581639) (lf 3506533) (lf 581639) (lf 581639)) (node (lf 11476967587) (lf 981868287690752024) (lf 11476967587) (lf 11476967587)) (node (lf 14161633475) (lf 8855419050058031251528) (lf 14161633475) (lf 14161633475)) (node (lf 127008828350631) (lf 7305604289999667413014) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1695919) (lf 810733703893778460) (lf 1695919) (lf 1695919)) (node (lf 1044931881714614408) (lf 1008892084880883740) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 128107132035209) (lf 828739306377019400) (lf 128107132035209) (lf 128107132035209)) (node (lf 1153054011731804336) (lf 6272631660065350516762) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 84023517546404981246148614) (lf 1116991671687872523) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1450157) (lf 8486484153190006341676) (lf 1450157) (lf 1450157)) (node (lf 123709085524113) (lf 1044943974328483848) (lf 123709085524113) (lf 123709085524113)) (node (lf 3514795) (lf 828759099465662500) (lf 3514795) (lf 3514795))) (node (node (lf 103914654638235) (lf 1008926172627337306) (lf 103914654638235) (lf 103914654638235)) (node (lf 16711622837) (lf 981884780365168694) (lf 16711622837) (lf 16711622837)) (node (lf 123160269373646) (lf 7305766414088694906892) (lf 123160269373646) (lf 123160269373646)) (node (lf 3375413) (lf 999895880608448560) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 548875) (lf 3195205) (lf 114361558040656) (lf 548875)) (node (lf 4228112407) (lf 123154631475296) (lf 4228112407) (lf 4228112407)) (node (lf 69823216705591) (lf 981884782781349942) (lf 69823216705591) (lf 69823216705591)) (node (lf 140752589668512) (lf 6272586620770541846548) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 1138699) (lf 3473785) (lf 1138699) (lf 1138699)) (node (lf 12148056197) (lf 83571340132376) (lf 12148056197) (lf 12148056197)) (node (lf 15369543813) (lf 119855223881814) (lf 15369543813) (lf 15369543813)) (node (lf 16712016101) (lf 765694405930991638) (lf 16712016101) (lf 16712016101))) (node (node (lf 11879587985) (lf 1116978478823964700) (lf 11879587985) (lf 11879587985)) (node (lf 97318390292645) (lf 9150566931048665137180) (lf 97318390292645) (lf 97318390292645)) (node (lf 13960298692) (lf 7674521149379438624776) (lf 13960298692) (lf 13960298692)) (node (lf 8121147479) (lf 7674737332057157451802) (lf 8121147479) (lf 8121147479))) (node (node (lf 48930482233353) (lf 1116992772475125814) (lf 48930482233353) (lf 48930482233353)) (node (lf 169328347856916) (lf 819754096684089396) (lf 169328347856916) (lf 169328347856916)) (node (lf 48934106488855) (lf 666609716570521612) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326223) (lf 855785095410728998) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597587) (lf 3244363) (lf 1071961172301512766) (lf 1597587)) (node (lf 10625473221738958618640) (lf 8412417942723020161048) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 17248542881) (lf 1080973869248479290) (lf 17248542881) (lf 17248542881)) (node (lf 1876069) (lf 7231889370199221420052) (lf 1876069) (lf 1876069))) (node (node (lf 95118293049477) (lf 136348502523915) (lf 95118293049477) (lf 95118293049477)) (node (lf 15503515811) (lf 6641602571436743295004) (lf 15503515811) (lf 15503515811)) (node (lf 8486430125394151096454) (lf 8855446081551400173658) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1957999) (lf 8191210135125922136086) (lf 1957999) (lf 1957999))) (node (node (lf 12013723795) (lf 1026915279751708683) (lf 12013723795) (lf 12013723795)) (node (lf 7449485359) (lf 8486313016404165951532) (lf 7449485359) (lf 7449485359)) (node (lf 14027448523) (lf 7231862342004387381256) (lf 14027448523) (lf 14027448523)) (node (lf 25233924184) (lf 909828290536620064) (lf 25233924184) (lf 25233924184))) (node (node (lf 1269787) (lf 9060728890) (lf 1269787) (lf 1269787)) (node (lf 11437512784544503578662) (lf 981883680853770292) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526426767385) (lf 828747003226963980) (lf 66526426767385) (lf 66526426767385)) (node (lf 3277083) (lf 909818390100131878) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13221568645) (lf 3277149) (lf 1071984267951456326) (lf 13221568645)) (node (lf 123705863905425) (lf 8264952076524132401176) (lf 123705863905425) (lf 123705863905425)) (node (lf 5033730115) (lf 1117019159478976570) (lf 5033730115) (lf 5033730115)) (node (lf 13208400242012121219110) (lf 7674737328758622568468) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1187975) (lf 1008889888475185176) (lf 1187975) (lf 1187975)) (node (lf 12416589989) (lf 8855247889082935050268) (lf 12416589989) (lf 12416589989)) (node (lf 12101460469257547055112) (lf 9150621011627589025888) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 62129856716849) (lf 1071939182068957206) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 99516339626117) (lf 981883683873701940) (lf 99516339626117) (lf 99516339626117)) (node (lf 16040583343) (lf 900814489246040108) (lf 16040583343) (lf 16040583343)) (node (lf 14027448521) (lf 127555697967112) (lf 14027448521) (lf 14027448521)) (node (lf 17248952545) (lf 936836689329520672) (lf 17248952545) (lf 17248952545))) (node (node (lf 18143888236565) (lf 123154362794070) (lf 18143888236565) (lf 18143888236565)) (node (lf 9076626847213796245654) (lf 1008905281033994292) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 745501) (lf 7305658327697637818380) (lf 745501) (lf 745501)) (node (lf 3195179) (lf 999900284157935664) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1630343) (lf 3457383) (lf 1630343) (lf 1630343)) (node (lf 12013887651) (lf 1080947480969297944) (lf 12013887651) (lf 12013887651)) (node (lf 55530236715013) (lf 8486511190180933402696) (lf 55530236715013) (lf 55530236715013)) (node (lf 135805189808295) (lf 828750302432985110) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 2214731789) (lf 85765799510027) (lf 2214731789) (lf 2214731789)) (node (lf 1400875) (lf 900805693153017884) (lf 1400875) (lf 1400875)) (node (lf 1044945627757707400) (lf 5534689829625983565832) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 974947) (lf 828753601236353050) (lf 974947) (lf 974947))) (node (node (lf 100615985504407) (lf 98965375664180) (lf 100615985504407) (lf 100615985504407)) (node (lf 16174686381) (lf 8412724198492798189612) (lf 16174686381) (lf 16174686381)) (node (lf 1728595) (lf 999873890375893000) (lf 1728595) (lf 1728595)) (node (lf 3211529) (lf 936849888569327652) (lf 3211529) (lf 3211529))) (node (node (lf 103914654638229) (lf 1080983766396960858) (lf 103914654638229) (lf 103914654638229)) (node (lf 16711622809) (lf 900819986804178998) (lf 16711622809) (lf 16711622809)) (node (lf 123160269275294) (lf 1044943974596919308) (lf 123160269275294) (lf 123160269275294)) (node (lf 3522869) (lf 104465953390654) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162439) (lf 122058139484248) (lf 77978150488493595035746308)) (node (lf 10805829783) (lf 1117018061242564708) (lf 10805829783) (lf 10805829783)) (node (lf 11732696719070564040734) (lf 9150593966940080570422) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 6913040483) (lf 6051252713483388846100) (lf 6913040483) (lf 6913040483))) (node (node (lf 614411) (lf 3219847) (lf 614411) (lf 614411)) (node (lf 125905692565637) (lf 981868290106933272) (lf 125905692565637) (lf 125905692565637)) (node (lf 56629748359235) (lf 1117015860944044118) (lf 56629748359235) (lf 56629748359235)) (node (lf 16175145161) (lf 8191147084731138834454) (lf 16175145161) (lf 16175145161))) (node (node (lf 1204243) (lf 810742500255236140) (lf 1204243) (lf 1204243)) (node (lf 103915460059277) (lf 8855446047466539712540) (lf 103915460059277) (lf 103915460059277)) (node (lf 13960249484) (lf 828747002958528520) (lf 13960249484) (lf 13960249484)) (node (lf 8523800631) (lf 828753601639006240) (lf 8523800631) (lf 8523800631))) (node (node (lf 101715094462613) (lf 5771837451) (lf 101715094462613) (lf 101715094462613)) (node (lf 103916265447573) (lf 1008905279020417076) (lf 103916265447573) (lf 103916265447573)) (node (lf 103367511432038939215151174) (lf 5682272791614206427148) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3277077) (lf 936849888703545382) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1409359877) (lf 3211601) (lf 999906875724726340) (lf 1409359877)) (node (lf 10625756950164884619280) (lf 7379472332187444281368) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 12416589985) (lf 125351037157434) (lf 12416589985) (lf 12416589985)) (node (lf 1603336999258325028) (lf 7305703368091958116372) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 6346382602072256233604) (lf 774702708119928856) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 127005875298467) (lf 8043555121041219354652) (lf 127005875298467) (lf 127005875298467)) (node (lf 1646665) (lf 8855464095949909688410) (lf 1646665) (lf 1646665)) (node (lf 69826572574767) (lf 8191237156723686408214) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1220629) (lf 1080958477897957420) (lf 1220629) (lf 1220629)) (node (lf 4228243495) (lf 7379517379178834346028) (lf 4228243495) (lf 4228243495)) (node (lf 13893198023) (lf 7305658325498614562824) (lf 13893198023) (lf 13893198023)) (node (lf 140754200477880) (lf 127555698163744) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 85231410240267290920763402) (lf 109956934729739) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015777091751) (lf 1080962874132316212) (lf 105015777091751) (lf 105015777091751)) (node (lf 1794139) (lf 6272613637970259607564) (lf 1794139) (lf 1794139)) (node (lf 3211553) (lf 1071947978161979430) (lf 3211553) (lf 3211553)))) (node (node (node (lf 11074183301) (lf 3342687) (lf 127557308186704) (lf 11074183301)) (node (lf 1335331) (lf 9150395792063801491480) (lf 1335331) (lf 1335331)) (node (lf 6644359235) (lf 1026930672914841672) (lf 6644359235) (lf 6644359235)) (node (lf 128108608643271) (lf 8781541973183208931348) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1302667) (lf 1035911484024225803) (lf 1302667) (lf 1302667)) (node (lf 15637880997) (lf 8043600157037493141532) (lf 15637880997) (lf 15637880997)) (node (lf 128106595147973) (lf 1080989263351119972) (lf 128106595147973) (lf 128106595147973)) (node (lf 141303419363561) (lf 6272613645666841002010) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 6641530511650192507012) (lf 1008905281637974068) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 62125695672337) (lf 8855337969871575646252) (lf 62125695672337) (lf 62125695672337)) (node (lf 132505178595529) (lf 7305793433487435923464) (lf 132505178595529) (lf 132505178595529)) (node (lf 3187075) (lf 127554086961184) (lf 3187075) (lf 3187075))) (node (node (lf 1946378253) (lf 126450683002891) (lf 1946378253) (lf 1946378253)) (node (lf 1515703) (lf 1026919679543509044) (lf 1515703) (lf 1515703)) (node (lf 53332690034775) (lf 765688908372852748) (lf 53332690034775) (lf 53332690034775)) (node (lf 3391789) (lf 8781505959779352690736) (lf 3391789) (lf 3391789)))) (node (node (node (lf 79791760533807327459983364) (lf 3375473) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 55528894275619) (lf 8043681219631762702360) (lf 55528894275619) (lf 55528894275619)) (node (lf 1459221259681832964) (lf 8486529204579442917448) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 9076843046387410583718) (lf 7674566193072293806102) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 3288473609) (lf 85771235803164) (lf 3288473609) (lf 3288473609)) (node (lf 11745468587) (lf 8855337961075482624028) (lf 11745468587) (lf 11745468587)) (node (lf 1486237360290619402) (lf 7305577260705321746440) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 679987) (lf 828759098794573850) (lf 679987) (lf 679987))) (node (node (lf 819742003801809030) (lf 900819985864507403) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 1466419) (lf 1008900882987483180) (lf 1466419) (lf 1466419)) (node (lf 1728707) (lf 5682263784414951669772) (lf 1728707) (lf 1728707)) (node (lf 3326217) (lf 855774095059959844) (lf 3326217) (lf 3326217))) (node (node (lf 846764701413228692) (lf 119855223881735) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1414164371814629402) (lf 8486403093894271664182) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332690018385) (lf 127552744783884) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522871) (lf 107764488273988) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1335429) (lf 3293511) (lf 1071978769453793374) (lf 1335429)) (node (lf 12819095707) (lf 1117019160754192486) (lf 12819095707) (lf 12819095707)) (node (lf 12819341497) (lf 9150611981338590085174) (lf 12819341497) (lf 12819341497)) (node (lf 1876195) (lf 720657310145576980) (lf 1876195) (lf 1876195))) (node (node (lf 1663115) (lf 3408255) (lf 1663115) (lf 1663115)) (node (lf 56628540203047) (lf 1008889887871205400) (lf 56628540203047) (lf 56628540203047)) (node (lf 98530627489893313900199942) (lf 125352782102614) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040878251) (lf 909828289865531414) (lf 16040878251) (lf 16040878251))) (node (node (lf 1812127763) (lf 94561892663307) (lf 1812127763) (lf 1812127763)) (node (lf 792728653582860428) (lf 9150611967044938924060) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6376005711) (lf 7010483398720960593928) (lf 6376005711) (lf 6376005711)) (node (lf 16712130791) (lf 747685504979615776) (lf 16712130791) (lf 16712130791))) (node (node (lf 88520954912905) (lf 123154362794042) (lf 88520954912905) (lf 88520954912905)) (node (lf 846777897163571348) (lf 900818887292551220) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 66526963769431) (lf 7010438364923710062604) (lf 66526963769431) (lf 66526963769431)) (node (lf 3277079) (lf 1071957877524906022) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2483134469) (lf 3359063) (lf 1044946177512521798) (lf 2483134469)) (node (lf 123705863954589) (lf 8412490000317058220056) (lf 123705863954589) (lf 123705863954589)) (node (lf 855787295642878112) (lf 119855223881786) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 127558718603428) (lf 101165002588180) (lf 127558718603428) (lf 127558718603428))) (node (node (lf 647185) (lf 83571943882776) (lf 647185) (lf 647185)) (node (lf 11208532105) (lf 774704906270769180) (lf 11208532105) (lf 11208532105)) (node (lf 48933703852103) (lf 1035947769519194202) (lf 48933703852103) (lf 48933703852103)) (node (lf 13503584176538181550126) (lf 8191246163922941165590) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10182836931262867980292) (lf 819754097288069172) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11879702695) (lf 8855256905078282829868) (lf 11879702695) (lf 11879702695)) (node (lf 16040714439) (lf 7305703361494888349704) (lf 16040714439) (lf 16040714439)) (node (lf 2097340) (lf 1044939577892519968) (lf 2097340) (lf 2097340))) (node (node (lf 120407060603027) (lf 1008916274136809483) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015642841255) (lf 8486484157588052852788) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610245066907) (lf 7453205258689818394636) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195173) (lf 909828291207708714) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1105927) (lf 3375461) (lf 1105927) (lf 1105927)) (node (lf 2886000675) (lf 8412535036313332006936) (lf 2886000675) (lf 2886000675)) (node (lf 15235326147) (lf 109959619199048) (lf 15235326147) (lf 15235326147)) (node (lf 135805324288199) (lf 5903651740395191353366) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1433735) (lf 83571944439832) (lf 1433735) (lf 1433735)) (node (lf 15637815433) (lf 9150404801462079504412) (lf 15637815433) (lf 15637815433)) (node (lf 128106595147913) (lf 5534653800828964536328) (lf 128106595147913) (lf 128106595147913)) (node (lf 141303419314385) (lf 7305631313796454940698) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 47832447000599) (lf 1035926879402246196) (lf 47832447000599) (lf 47832447000599)) (node (lf 1369155862660497424) (lf 1008900880974135340) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 14027399313) (lf 7453376393276635529224) (lf 14027399313) (lf 14027399313)) (node (lf 3318163) (lf 747687704002871332) (lf 3318163) (lf 3318163))) (node (node (lf 1946329101) (lf 8456421387) (lf 1946329101) (lf 1946329101)) (node (lf 16711622839) (lf 9150666023434607001652) (lf 16711622839) (lf 16711622839)) (node (lf 105784551419033653416149022) (lf 909828289194442764) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178801) (lf 891809489148756016) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9731907717) (lf 3482023) (lf 9731907717) (lf 9731907717)) (node (lf 11611185315) (lf 8855337958876459368472) (lf 11611185315) (lf 11611185315)) (node (lf 15369543875) (lf 8855473093253559795784) (lf 15369543875) (lf 15369543875)) (node (lf 15638257893) (lf 828752501456273430) (lf 15638257893) (lf 15638257893))) (node (node (lf 5436219409) (lf 1008892084880637963) (lf 5436219409) (lf 5436219409)) (node (lf 1417261) (lf 1008892084881113116) (lf 1417261) (lf 1417261)) (node (lf 14698504387) (lf 1044916486537379848) (lf 14698504387) (lf 14698504387)) (node (lf 2023603) (lf 909828290133966874) (lf 2023603) (lf 2023603))) (node (node (lf 13745439023113) (lf 1008906378532012043) (lf 13745439023113) (lf 13745439023113)) (node (lf 3959873587) (lf 1116987274044571692) (lf 3959873587) (lf 3959873587)) (node (lf 14161584277) (lf 6272559594774731063308) (lf 14161584277) (lf 14161584277)) (node (lf 3260685) (lf 1044943976207532068) (lf 3260685) (lf 3260685))) (node (node (lf 1302559) (lf 1035951068658057312) (lf 1302559) (lf 1302559)) (node (lf 1548469) (lf 981884780365398070) (lf 1548469) (lf 1548469)) (node (lf 53332287299617) (lf 6124994653782087483412) (lf 53332287299617) (lf 53332287299617)) (node (lf 3473723) (lf 108863999901766) (lf 3473723) (lf 3473723)))))))
set_option maxRecDepth 524288 in
private def p34040 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x479608991e4a3cf2064416c8971059479604e833d01d1478e03080cb0f0a22543b68079000a448a8f0c10f04a917863a085e0a29f17cc2a3481b8196453c0b2478981961e143c48895110a1db440d8077000e127a8eac0cb0f0a1e2444a88850eda206c8ea849ea3bf0f0c20e51dd906a151a8edc06d067e03a28ecc4c70a8d473610580932399475e3678548a3ab001c03c51d38be615328e8c5330be1473e1d59132a39b047c1d59188a39700d405351c78a36018422991c6a39301848e3c4c1094144a689480ca8f1f1e3c06551c581961e1444a876d00f1470e030818302c946ce2fd91b2a383225441a8548a37f1dc441c51bd8f0a032a891d1230545205e40b8895101a11ca8b8d1710f9146de03091b6a3771dc43f151b981ea01f6030807ca36f00e403a51b5830603d41959132a2af17ec2a6513380c2455c42a87c9054200440029132a2af01843ba87a122ad45368a682a6882f1d0420b480590e6201289bc017019644dc3ac4811910a2042410c8091041459e8b380ca8f0f1e1c065508f8196423c2a351b381961534847d08f0f0946c68c6822ea35f1dc43be42f187e60bc28d6c09505e146ae44f87fb91321fea8d4c79d0f711f4e43987d28fab1f548b8c8550f010c6604c8105063245c28d3c2510c251d7e3af883c8ebb21543ae484991322122445c88d11151e363c680caa1770dec1c747cd8f9a42ec1ac51a5a1f20e328d1c5610dd5468638a85db0e8d467e1bd838ca33b087c20e519b8c2e41ca8ccc37f081e0fda8a2c1032289226e44e889b2201465e1bd83f70ff31fe444e88870e55465629a80e8a32715042f651498202452288ac0d101ae44528c3c37b230d464606591370f9d463e44a87cc8f8b22143e2518d8f721dc64428770a2f301948bc518b830608ba8c4c0630196453c0b55187871a437c1fb5185913a1fe28c1c091060e029a8c0c0e5083945fe1c6917da1f21caa8bdc7cf0fc20d72856c04b215945e601b8074a2ef0dec87dd0fb0e551dee44b877aa237446c1ae5175a0da217a895c6330df244ac42f517388d616028b8c053016d456e04a806504be456c179916f8f8645b644b87cea29b45343e2516b849a11228b4c06522b5459e3c288950ef1452604c8049016d1f0655d8acd04f22c723b0c8210ebf032c3b0878e8eaf1f043e487570ebe1db440f9148a2cb1e240655149a29201e28b1c0cb09421e248b0c8851035457e2728580a2bb1f2442a881ea2b7097c151515988a61654252515780ea000c0b1515581460d643bd87e1912e1f828a9c09f22a314bc074514ba296032a3cec8850f39453e3ce914d910a1e228a5c78b2152058a3f2c75f0fc9452600384a0a28f11fc31e5145813207b488a5143912a1e628a0c063007203d40c1913f80ea446606591190ed944be89787c0a27b08240b1513b912a1f023d5c8970f5544e644a8816a26f225c3c351358f6a08c2894d1290f19071e04d81c68f3f1e7c43987c6a267058c03a91318f3244be44a876ca25b225c3c9512b913a2202894c2a1224f1d7c3e45125849a1842891c7c901961d7c3c641cb8136072a890c25f0541072e09681caa23f1a4431e511d86b2446e06587df223322543c2511785a6112288ac051016d444e06880d3083921f61ef87348ecb1d9443e51118e161dac3a2510f891618f2886c2912185442e04d81caa21314f42f8506f8e1641ba3fbc70b0e551da63b487f6a1bf437c3fc50d188064342883c6850e654416871876b8ed6226a881c70d0e5144063858746a1ff0dec87ec72d21f70e3c87cc8890fd322643f450f78aea43ba41fc83f0ed71dac443872ca1eb1c6424e8596a1e70e041cf50f18aea160a877c4810b0143b609b838ea1d704dc2c150e98e421d34873c3db0e6d1a063a48680a1cb1c2c39647398d321ce2852d0a50065438e38b87468fe322743f850e18292160a86fc89d0fcd43761bc838ea1b7057c1d847a78e9a0fb439b47678ece1e9a340c6810e6543662b58612a1af1a4c39950d5849a184a3b1c7630fea0ec2869c89d107d1ece3d987eb911a1faa868c249015607e2867c15f0b3143361a382fca1971d2c39950c98a06143a863c7430da2226c44e88768627099c18982fca18b0e540948156a1870f8c860c3ff073942fe3a5873aa17b1f0485dc8950fbd42e606880d50bd942de29e90b5844a17a2401c895100542ce200873ea16303540728254a15f12fc6b344ad80de12b2856c0690212067c04650ab903a42a6439879e8cbf12bc32bc6570cbe1c1a853c0db01c200ca852c26904d61c1a851c06f0a6e12b2850c39902ad427e2a080e89c17396c705858f1ca5427610d85e8a1371d3439d50998e3e1ce284bc109042e066412a50958c0a424e299856ca123151c40b908f912a20d2846c3430d95422e304873ea113180c39f50878ea61cfa2f5c53100de135422c84ae8bcf17ac07285e6a0fb14c483e508584361814841c5330bd94206034810d09c6023283fc53109ba12b283ec4dd0ad941ee38885ad0e5941e6204873ea0ef100c39f507584da0bf2839c72b0c6641c64448861913221822b3c7050dfa087410f83cc8aab15542b380e8a0df1cac3a2888720db227444d506b8e1e169c39650698e96419e1f08736a0cb04d40e250638e221cb2830c5770af200ca82fc26d068a0ae282ec49d0999) (ReplayFast.packedGroup 6 0x2640fc52b5894247a403c52b38a7a085483285bf049617a2958c21b022247b2442c0630b2a2214855816aa55f00f403180ef255a220c8a18778a55b076405152ab8c4a1a92954d1e900ed3f669538fdf09923f62953c4bd09863f6a901c12d24054a9610e812d038541962df9064a4b7028c92d8230a54704cc0e152a187ba05e294fc20f0756058a94ec127042a078c0e1529b88b2493294cc1c3038e04d42e1517b8602096c8bd51298126019419b820b22514a5e11385eea41f02d40fc46698c5a483a331c6630cd21c1a94ac5b70be14a4e2ba85c888cb11942318706a523101c1ce5191812a0ccc1f99190a51f44bc1515217887a10d439f4805900a485a93bd2771a8d4a36240808ca51709648db912f05414a261c0839ca50f14f425a528589ae12ba941c51f10b94a06035822301d149fe218873ea4fb456403b527b83a2029293cc61f0c7949de16d82df201549d61b39148a3ef01ac8fb5273806a492a938c6e30e7d49be076803500e949b61f983330f52463c936801105e949b61f9820b036d49ae1a0822723dd49a6113909ea4cf1b2c932c6250d55498e2ff8546a4c3113424f46c38d8603a292fc12502f14856111806b24294976052925b8ef61eda92cc03503a2486292bc5412441427e1a7909ea4ab187c35552538c4a19da928d1bf0a8d493e8c68230a49b14f425651c381f6076401e91c2a497456403a524986f60fd28e1c3032385491e0e9813ca48b14c425652438bfe08c2920c79f055148fe36f873ea47b17242f8523b8eda482a91cc31b0e7d48ae08f922aa46f10a439f479182ca450c3c85235a1021622919c59502d544d642e9134a4631204287522f8d56187c3168298a45b116425a522b8b9a06e2914c6450969489e3b880788a9303dc2658548a44b18ec17552238eb61f9a910c34f0d9511462288630a43f1134250521d8a6212d290dc12b21dd45ee194917b05e547ee0298103063647d60f880b6a3e300b4097839f053147663b8807ca39b1dc403a51cb8402073c01b9218a39300dc3c98074a387028c3ea82f2a37b1e5409e47cd812a0c0412d87cca36b044412a445f88be11743835197841a21728b3c075226244f22a4c6cf0a4215228aec7f10fcd456e195915581e200fc1839154a2b31dbc3bd80a487a3060c89e43c987921bfc1e85157a2ba12823e6c3290f9945560489154a29b02448fa51418122459a891c065224542be032914c913b1c448cb465f80de197a3b0c5230ec11d5e03387569133080c8a042f1812a0bc23c5c06b0f15225e07c91d8912b147c8ab45e18a5a1782446c3372399221629291589107080c8fd488180de47c243fc203238521d610191b490e714748e448718122472a437c33122b521b626590ae80f3018403c407580c201d203dc06100f501de0308076836f024c0db42a180ca0a82053c091014d0bce04a82f28373024c0dc41bb812606ea250c0670941028e04880a289eb025c27a449f80ce127a252c0670949128e03384a2854b019415242a980ca0aa2153c065054d05ae031816a82cb018c0b2416780c6059a0b4c06302d1058e031816289ef025c27b40a58122029217ac09505e913e604b84f890d722344364841911a2102412c88d10491fd644687f490c7223443147d791321f5a00bc885002d1e56442879490bb22548de4755912a1d52415c89510e1202e44a882a9003202c40047ef90161fba3eec80b0fb9216e42e885a90532174414486590fe21ba413c87f104d215e43f88648eb722743ad4855913a21aa404c80910ad211e4048846907b202441e481590122052429c85510e9174e43985d2909f21cc429484590e621123ddc8730f751d6644b8758901f225c40747bf912e1efa37cc8830df11d6e44086f88ba7213c2e940178eb6005a3acc759002d1d563aa8016a43303d48d8c0612361485e1f9820b06661052890c065224144f608f80632279433604e90cca1af1d2486b50c580ae4312189c09d062541fe037907ea0fb043483e50958222425215cc06d05710bf604e82fca0eb027483a44af80de12ba0b8c06b02e105de035817682f301ac0bc408d80d2023205bc099016d05d6035817482e701ac0b95065813641920e2c09b0389070e04d81c28393026c0e444b180de12c2259c06f09651a0638f8680a1471184851505f80da417a90ac34f23291f363e682f2a427063c118521180d6085c0cd8170a36346c403a520f8c5600ca906c03722f303dc8bc87938ede225c3c9813c8fb721fc3ed520b81ee45e2904c43b0e7d481e200831ca40b201c12a520380d6085c0cc8170a403101418e47e1865a03ec1ac47cf8fc21f3a403c753216512d603784b48fa7086c2f847af8fa61eba223c855100d10fe223873d087d44ce107913296bb176c5ae4833901220ca8ffc55d0a1d1ea644a87a8a3fb02440788307007e028a3e4c2a10ebb005c3ae87c8a3f704640be8162a3f3026c11091eea3ef085c0745191a3220bd2840c04f210147d618380f122390a8e03282a28f170664344808c81971e2c06551f380ca0eac8a651f1822614c407451ef822647b629980e8a2cf459c05351eb86c603a21b2c36501d11e5e43987968f331e6444a87910279470604a91888f0b032c8e08784a3d344e43b6476180c2025c3b091c6a35346a411b514da29a032a890c3312241)) (q (ReplayFast.packedGroup 6 0x22ca6d5c9811b2f383c2e6897a91a7100c9049350916722cc21992089167009c1f5801b07c6055c1f6893d269e027c04e88d311da23a4459871106fe365c6d583f324aa240c13c919f0fce1fc41d8815f11ed36ae45980270036055c04e8dab1c3238040c28e309b5722cc04e8dab1cda06047924dab82fa062c7474d97813e027492a88e905fe006c014809b0532240c13c8e0d1da605f473048d3804e0fac00d83e302ae0bfc9a7809f01320274014809b1b5a385c7088ed91b2e36a40be88bb24aa0a6446982791b55385e1f583e30366383c4a981b3004e006c0ab82ff013e026404e8029119a495409d829913d209e470b81d11af53b66181830503b23b641678ed29c23026404d8d7706060c1470882cf1c194a4e207906ea1b722243f4919e9dd3027c04c85610a2536b604e8dad1dd207440e98e189dd336b404c809d1afe073c6db49ad849a07e24b4c13703f51c7638e90da927b26b449e8969121e06cc773c9f51c1f027c04d929292d3100c04f809b26a2093450585cd26c924f604c809b1c1e243c20183e312d24d9c9b1893d26c2027c04e8ee704f2495450b4ee78132027404d8dab1dce0c0c774536787c6027c00d809d00523b5c92a8298a6cb4a4c4fa53638806026404e809b063e4d8621b81f89c1f4d849b181cd0132009c00d809d01360fac1f188dd02ae25a409d8d771c1a0c147075363839a0264013801b013a026c1f582cf07c623740ab8969027635dc70883031c1d4d8649e8099013a4d7449e8401013202741678320a6bb0d9c18f46558caa1c1a76bc401013202749ae4dad8132027404d8dad1dae0764707535f93f6103c4bd535d86ce0c823b1c76311414d6e1d8876911253b8e77181d91b654d5e2e79356a6b315b428953578b9a24029aac75124ce1aa2987c035261e01da9a9c403048a07e28aed15d07614d4604c809b03f125862008960a69f035c013817884df09bc1388706a69b0254194878ca697019412c8754a50b116494253498a4e114c32484a4a68f19242515345812e149442e5343866e084c8b24ce181e203ec6705341843e070a99fc7130e894cf610c80e8a677043c10d80e8a67314fc2595337867a0c3c99ac26705f94cce026808c9137226c44353318c7241c4395532f8da64cb63b2888ea5534aa424f532b9b1e061c6ba532982fe063474a53278222040c6c653258b7613e2991c4cb098e3ad2990c4590a214c7e3bf80a4a63b082408f81b6a37b46f43be531b806a029298cc04502794c5e04e834701d11e4e264879300ed4c5608c811f1aed4c4e3828582a62301d4987c76f0ef621c240dc06310354c3602d8032a617189c3918706a35b0db420080ad06411f3e19483590f9e46b2984c32904b60c0417953038d9e0d7a980c21d025a05e2399c5370e654b961c08407073d44162079104a5a302d40fe4a1d943a1122964c541211944ae16f81aa900309444004a1da4d6184a508c6170c65280632789ed90aa217a4d2c617225525861b38448920b0fb484d484b85120e721f2c14d07ca0e7a31bc74d0e7d0fe61fc89050b9e18dc4f643f9909628041fc8a1d12631d2c83b484b909618de87b863691af15d42c0484d8e9a4c0a399c461095d18de1fc8a1d0e661d2c50086370b0215d4425c5cd13d92006309860f089249ac22147338e7e18dc4008a110ffa0fe450e868f0e65200631b88d7026e0fe450e85810dfa4c0439b884b109a0e5c3f5880112c20e4c964827912611ff637e85808c6f235c09b83f9143a18dc49892d10e961cfc96484050ffa26949728960a5a318dc4988a0125a21cfc20485d112094b461fc874d1439288605a83248c6f18dc46b49d78e921cfa31bc46b026e0fe450e848b142218dc4b08153120a4bbc3a585d11401270e13a90c28c6f024404a827906161f643f5886307221bd431b48d791ae270a4c4c7ef0719235e87889ed1442160c2b7930113ae212c38a85dd10824c242cc92d10dfa0fe450e874b0e6e0fe450e930b11ae057c1ef8988a6170fe41f78a1ca6131bf41fc8a1d0b3a169450088d7260f1d2c981c3ef0e6d0fe698183f91386168c4eb43f987f24c162408588a6072884981888921c94c0e42483f90b064c065108093012e15bc2ba89ed13ae16f62ee85bca5ff11ac86452fd8aea161a979c70b0c3e140c2e192f30d494bee3a883730dcd4be61ff829107454bde3a9860aa5eb1d3c39f52f38d5e17543a152f189061622977c3ff0e7d4bae1ff839ea5cf140c2e443f9a5ce0fe44f685750a064baa976c48b0c814bae48285d114020fe44f685c30b921794974c12703854b9e0a989610292235c09b92e711121fa485d89a487f304dc2e685cf140224140a9896107f22692973d06b13ad0fe61fc87fd25cb1fac85d43f99442024c04a83fb23320fe41bd8989081625841ea84070ea64b8e1268442a5c3140c2e152df811613ca96ec75106e6112296dc80f106d4b663a8873ea5af11ac31852d582a2161a969c6230c4200ca968c5cd14014b3e2ba85c2a593024c04a8405259108fe125823f01d10e860a983a0a59b122c2c052cb8c3e18fa964c9a512c24b1e1bd83faa58b0d9c22052c391161cb2960c5330ad603a295fc37f081e0ff28cec34723394af6032881f22c2449c8b2800d05454aee04b852710b94ae604c810301d14ade868840301d2) (ReplayFast.packedGroup 6 0x36c66d88edf03a636f26d8c1d9039e36c29cfd0f10bd14e369cf84cb01c203742f7938ca4134dbc90453b3830638229d8c06f00d639cc0bf8e1ca75f1c2c3a153ad8a061a929cfd37d273e4eae2d4859d13b54e7e9cf806900de358a9d4c5c10bd94e9e05a8516a74b15d42f453a384b24d729d0c0691ae14e7e26084bf01c20374034939d8bde35ba9cdc45309f14e6606e802322154e5e49c896504f2284a9cac7e907194e4e30b8630a72309e431c51bda37a029295ac015000a4ad29c7c40106de11229bac06b00d24dd289bc69513b1056e0ae815b226d0f6e39083db0e694e3603780691ade1304823538b80de01ac2608ebd03063d229c4c8cf0a8a236269bc06f00da01a425f84cb1a6d4e1e4a28630a70b2624508538380de01a46b986491ac537fe20583d29a0b01b403580691a723a240c18f1e99e701b4035806919e634140c68dfe99e701b40348187030233ca9bfd37f2706273c2d589b4a70716842d289bca6ff233c462859d11911a1607080cf0d021a142b6537d87da4df26aac06f00d601a46b78d130b1e3592694c06b00d2344c1f783db119225e40c28d55084e34a29bec06926fa35349be937ea0871c4c9c04ec780d601bc07080cf0ada415476390430986163c4da53818d62431a9bfc06b00de405c8008ea50986163c4da869920394df6070937b81ba17ba9bccd4b030a34229bace1b26ea33d4035806926ef05f4684537580d6386c0348d1c9c37386c0c181891c05386e70d817f1cdd4dce154879f02d54dc60c18f34a6df0374067936d880609529b5c0dd019e095420180e1247e15b26aac06b00d2344c1d58d54a6d301bc80053678b9a232a968c40925a14d96037806b00d23a746a281831e594d8e036806b07020f3a9b0c61d0ced245e07080cf122d4d7e3b9881d0982127c0038076a6bb0cac89147578eae0a8a9aac7010e0a09ca9a9c44d0976127a9a8c259269f0ce415152278a8e489c41c528f809204040465265a0c2161292cd0a7095d48be29f84aea3bf1b1c312867090630d2c8ef45bf8b7e442a35dc4f50d76214c418521d8412047c0b5517780c608443c650e7832605ca83dc33105513fee0f492e88923124402b86409dd707ac9744ee78e9e15843094ed980d601a412881a49da701ac0b9802701d13a4644488610c6139b6277921d09e5398639090e69c631bd41c84e199c32215c31986ef0dea1cac87c83909c331fb444783910de21caa70bc5750c0a171494e90f09c27086498b4e0d8a06145233ec61d0cf936ae27e85128913102405a832088f711ec2448032941f027c04e9264941711044e8c3530da527367fd8d51097a4012431c86310f51cd63a687349313262443449998fd20e424bdc099013a4d72492c13707210c7e4598099013a0d9c144831e91e30a241d148b3916625ec4d0896911e2173c4924981a51e01e24bdc5cd124b383c4ce491d81160bb2466cfc71bca0c0c7e848b7a1a61662459c8b3119a1d4c45b8737013e027437d86aa916f233445b8ee712d2173c48748cd916e23345058e0f0b9a27d233ec67d0c7923de1838dd4919b22cc466897b11ee100c06d80d70132027404d8e0f03f224942f48de31e0a3f141f983031fe210ac7e748f792f623344598e0f11ee036c06b809b139a17a448e497b813e026c2ea85c7119a27344e885d913c1233646685d512f6238604f809b0b8d23364c088e11199263e100925891c3100c459874d269e036c06c80d7083a17bc2218245013a026c7828ff1081e0fcc470815f1d21260646688b301b6036406b809b1c1e17a420e897b1e0a3fc4207935f036624424bdc97b13ce176c4fd497b8bae1774507491d83663c1248bc6d90ad923b634c8734919b36ac45b898f116623343a6896911da06cc706891c919b383c4bd48b79166245c45b88cd133223b44c087531c1e25ec0d98e0d813e026400d809d01363bcc6d783051dd64bbc9174999922e22dc46687111c1e26642e789e70ea61cfc1ff8e0f12a6027c04c851508d6122c70689e89c2309440d3499993321c4404f80990e7e0ffc474851508d6122c4818e0d84f24cc26fcc251089136b604581aa9b2f41b43a248cd92d2260438889690806026404d81fb026e054c8bb895a916f026404d85d11b2e22dc9a985d11c1e233245bce0f116e23362e688fa916f383c04c809b080607ec09b81530b9a23344a988b720f5266606d80d9013e02749aa497186e61bb249ec09901364d4a496ce1b1c2607446c149179c1e24a42e785cd11ca25a449648b791121fa485d48b3a69e22cc49e8ed7123a383c49488b712d2173449648b79c1e24a41f1891707d622dc04d88e51b5a04ec0d98df902be24924a2c8570fd924f61f6893d12e21c444a288890e552516459892107da24f44b8899911e21fa44a24e078802026404e836f064125161f583e311822514700c37902760e3a6d6c027003626b61f583e302ad26664b49363134209d44cc8137073225141bc83910fde224c83d83eb1181266620088d38132026c0fd48b387da24f49a788b311a625c24b4c4030132026c4d648d38e22027c013801b013a0fac1f188c1128a0de4469815711e204ec1c787e721a6383c4ce89990b4e057c2b885991c02381c2dd8e1091a725141bc88c10132026c2019351049a268483d88890fd225a41c748b391a6))) (q (q (ReplayFast.packedGroup 6 0x201c489449b86560964183849a9227033c00c93b489374504053849b0efa1f1415146038246056c70a8d291c8e338c302860300de01ac0348ce51a1a348c6988d57030a011c39f806900de359c16e8d3f01f601ac68682031a620e5c4038913039a07cc675891924b5244e034806f1ace0b7469f80cf004600640ab80b719d60c1c4894ce58c0a01ac03484bb1a1634846978d5d030a0b7469e9089100e033c034801919ca0c1c9da8ce899cb0fac45a4ce38732008c00c90891273100c1f581569233037c034802505fe0bf46968ce306023392489c91307e20f7449c89191c9f1c44725d17d21b9391e0ad8e151a52141c69d90889a5b0c0c1838d2c9a77037477580e10afe48f2694c0691a9a1d4c0348d6f1aaa01b469d860f034223242d78d2913b538be87f88be9c2b385409184b701c2037471784c11c8e27fc42c85ef0d063b1a723c49d139d38be07080dd00d238bc9ce4e159c2a038406e806f1c5e411c9d285809c2b048c0ad806f00d238542a18d371c5e41246b18fff05ae356c16e8fdf1c6e4e2c1f588ce9c6f0374067806f034209540e681ed22b637b270ac12302b64df45038e1501c2033c25b856d08d601bc7178fff099a41244118827247e1fa444783970e52255c378838e9c5f048c9be8e2f140d387644487e921b93856503806f1c5e410269bc06f00da3ea469b8fa69ab73df42658f7a875b4114265904882b7056c037806919ee0eb433cce4f099639421d6c06900de056c67b8e5300d6381433c86051ca206940c384c91c8e43c49cc850d00de385470e81f5075a362233cc12302b619e42a184b701c2033c9be8a070ada1a0c4ff8d5b1c5f168c4e74d5ba6fa281c3868729111e221c41390d3099a11ac2c3856f21ea273a67ec4c3098239620adc15b0986396c371c0e101ba115e87885f0875b0744458415b80d233f425b815b075a4dfc67d43ad80d201ac67786e319e21efc67d426384c609843ad43a98c920ce48b29161094a004c22b845523120eb41d4872919f31d6c44347bf830a163c46446e38c0a134e67d84bf19f1056e0348cfd00d633bc091815b19e233ec25f858f19f218144e7415b80d201ac11581a4824701a42f987bf02b633ec0ad85f30f7e01bc03481231ac5056e2f9937d2755048e9be8e3702b6048c3df80691a660b5c6b8415b80d21efc6a541238f7e4df471b93a10f7e4df49c681231c6e12dc07080cf00d235ac6a58d270ada1b7c0ad936f0e7d056e0d08d2682471efc0ad84b702460384067856d04ea01b403484d30dc649fc17444d380da09d403482e682b7038406784b70f7e048c2b6938d26fa008c00c8d5b247e056c235848b09a638a61ff815689a7054c20484d3272d356e03580690456239e1f581aa89a716a439784d30c9720a4448415b81c2037403485810aea17a46b784bb1ab5048e9c6937d00d24eac6b541218656017c3c3878d26ba1d64893864b0c8e048409182a10eb6056c443872911b5209624d82a28f7f38a441293bd271a12dc71784bd0986392c3978889112221843f4885b0c0217342e882d7206a3d3c48b86e11fb61efc1c9923f072e100c47347bf81ea08ac036806b00be00e43df8fa51f6e3a246828507065e080c03a8faf25761db23dfc27d1d6a3b3c283852b0c923b0c9a8845309f220b43e1427d84b20cac01c80f5030621d403a83a90eda1dbc1c7913b0f7e09f49c982a29fb701b40358f8d1fb63fac74a8f6b0a0e14ac19c8fe32433025c44c4f4f80d63d3a81dc337239d40d607080cf00d615b47a7cec51f02060c10180392431395e16e8fe49c9738bc2618e29104a4ef49c684b726fa03840678e4b0ada0b5c7c082dd1fca38d4726c06d1f620cac0358ec501ba033c0bd81831e9e09540e681ed22aa37ca725ce2f1c524df43418a1b093a276a724d035122e40ea717c82526fa38bc71bc5a90b56236c0a485d1121538be9de88251c524e3425b937d01c2033c03790410ada38bc71b8f4903424dbc91f4e3780de01ac75e81831c6b0fac46d4e2f80de01ac75e872f111e2244413885b099a180401d81830406174490c4e29904a4e3442c937d01c203740378023208a412c71485a90b56132446d90330afe052428385ed03861722714c06f2091389e9b792d890b3130c070937b20b1209641288591c47130c72e48af8fd20e4a42cc8250cf301bc72a46758cf21bec33a4825a77a4e3425b937d01c2033c0378e271c9e15b448b8e572756388c0378e4f0dc238dc07b8e2f115e216441284cd08d6161c2e6857513e122be457806d00de38a419c806b1c0a180444c85cd0a4e27c42818e4c9c5f00e4036806f1c520ce40358e051c9e017c397889110b618040c182030ba246dc3b6876f25761dec72680a50a123622711c06f1c45389e9c684b7097a130c72c86bb81c2033c2b68917278201b47138e4b0c920ce429586cd1c5e1aec7244e2f80da389c3708e3501ee392c19c80df004a142491f8d8708020bf4717830322d245c443853c18a0e48fc20080df004a0bf435453bf806a44fa9ded38d096e0384067806f00da4eec9de8f991ffe403c25e856d122e3fdc366901b0a0e14ac19c864920121aee22986baa77b01bc07080dd098617bc80053bba032130c80153b99d46060c79953b79ff212f480153b583e602da76fd23f24e20baa711c2d71c45) (ReplayFast.packedGroup 6 0x6847a546098b3a168c1f88a06873707bc09184b701c2033c037806b27760e6c2b689170c12130c74e858d1a411826037806d00d63ffc7518f9920361654324868313a90e6e0f7806f277609f409185d500da01ac034805f0c1238fc7ff8ea31f323f3429484bd1c2a08442ca832b01ee3fdc39e88ab0c1e217417187790c7647ec1cd8de105fe21c2304c06f024601ac03484c31d3a061c2c688c9075309440d541ef824601bc035806919fe0ea46a28d091a96162c6a78d2119c6008c00c8609211607bc1288685a5de055a1d4ccff04fa048c25b8e1707524dfc0d086850b163484695468580de01ac0348d22875312dc037806b00d235046b18d110a5208442ca8d71115601a40368d3900d634440378d6301c2033c2b6805f247e245c6748d732706349c4ea80fb0d0a0ea44ed4e17824633fc2ea90870e7a33a43074cff8246175425b806919ea33ec67e8cfe9a4312dc07080cf0ada273c36685a9226e276a67ec0e1019e01ac03486790ada4dfc91f8433034919e63a9873f0866183a13ec06904fa19e467a82dd19fd19e613e86790986397416e8e3e8cf301bc71c82dd1ca9134e03784d319fa19e2269c06f00d2134c67b427d8246348470b827d19c934962fc8d249c2f1cf42ea84b701c2033c0378e171c524eec370856d242e183a714c73d0baa12dc07080cf00de01b403582cf19d2183c16e856d0dba19d471484c31f6a3b3482d85950c922752714c06f1a0a141c037806d00d6413c7bf8fad1d823d2c81f852d0672486270bc73d0baa12dc07080cf00de01ac0348e1719d2183c16e856d0dba38a46b18d239a1a348c2c685f9139d38a6036806f0cea01ac0348d2b1a2234e49c1859513a934ae034858b139e17e46954e178e7a175425b80e1019e01bc03580691a8a34242ca8d4f0dc215b430781ef11ea385c94e8995139606cc68b4d21824612dc07080cf00de01ac0348d2119ca38a46a28d091a9649c42b6908b19c538a667284b701c2033c037806b00d24eec370856d1c2a3ffc74e858d030e232484581aa9c2b3394035806909863a8c2ca908b03564ee44644ce580de33946e7cdcf098637c6260900e9b9f3ffc698c4cb1ff934a6034815b274212fc6b64d2188721cfa682d0330992412249cc4bd098640e20adc4c302b5180e03580691a4e35ac68885fb086316544e7427d86a601bc03482dd04fa21b42188d311ac110c62618d6c84fb4e84698815b8982415a091c15b1c2a180c13e84c10986048c218905705ba403a218c4c30ea601ac034802300321cfc49c84310356100c71448e380460064202840902ad20967fb82dd2071048e301827d098613040ad8e150ea6421c091900f19d2184a091c15b1c2a180c13e9087098612f4036806b1272048c7a28ff71d6a3e9495380f50306080c19591cf083e40921cbc25f2245048e0ad8e150c0609f42619087127201bc036806b02464eec7ab8fb51d9a3fa407a818304060cac8e7841f2059048e0ad8e150c0609f42619087127201b403581231cf23a8c74a8e89072e0b5c1958e83104a244c6d18307114f01ac4898da301ba3bac73581d10806238a412c06b098601b4744825901ea037402f80230032102477581571cd605ec0498201236e1db489d882510b9048e0ad8e150c0609f42618939024603744538fcd1e520b5c07a818304063dac8db87730f7608c47758efb03a214346ee48a782b63854301827d098624e4091806d01ee229c7cc8f1f1a0a0b5c1018f5f007213362668074927318146749016914f180c13e84c30a0e229c28682ff1a52348404b8df0914f180c13e84c302b6244c453848b073624e46f083071ee10e6e00c802507360a6249cc93902b5357613c83931a77251431c48a7914e34a619584c30a0e34846f08dc31be20b5c29188991b95348619580f7098601ac02f8035014e1df43b887c500ea4ee40c182d71e2a096424d815d054109f60ad8e150c061d4c037827d1a42132c6948ffc9a4301bc6948ffe84fb01bc69d827d2091208e198916884fb180c035806f1a763af470a815b1a4218147a4818301ea048c13e9031007601d4035806f1d7a18147a48203030603d4266c7730f7608da13ec06b00de34ec75e8e1502b6180c69086051e9201b47d48fff0a8611ac16b84cd1efa208c43087e905ba09f47ef4d3b9c2a056c69086050ea6038406f806f00d601a469d81ab26ca158446c88c90b46236c39b871f0d96235446f86b1200934ee3018e1502b63484302875300de34ec7a5873f1aba107c8144d5d80d601bc7608203030603d4036903b1f5934ee30184c91c2a056c69086050ea601bc69d8f431aba0b747ec4d5d80de01ac759806d1f4621d41d59023083e1cfa69dce1502b634843a985070e7e34ec0ad4d3f81ee01bc0368f5d1b9e00e4183931092730e5c0118019127134f601a91669a431d4c03790011a42183a698c06f075a0b747ee84cb1fbd34be80b905905ba3f9a301ce1502b6180c67287531a5134b644d87f69a53184c690c73f19d306840118019072e07bc0ab4ce580de01a46a28d4b097e3522301c15b1c2a34a4037806b00d218143018d451a12352c671cd1d03561efa48cc3072235180e70a815b1a521814037806d00d601a402f8e4719c6180c6b18d111a72349c6998d590406011c6b882dd1a8203ec844849b19da)) (q (ReplayFast.packedGroup 6 0x4002053c31703e201cc037806b086e1b8c05393291fbe132c7ee8fe100de14346ed80ed006e1cc43b780748e6303b4037806b1d2601b47c5803700461dec05282d7039a074c7b48ef91a324a2c9a083ab1fa5029e371831700e607c401b80f71a0a05fc08c80a70a1a34dc195920b0ede1dd489687e50e6133a62dc81b88e63033c00c813d039a1cc2053cd05023205fc037806d014e3eb4905876d22864a7c2139028814f341408c817f01ee00dc03780750eda1dbc8a1877b05ae34fc94f80a7084e379a053c06f004a029c8c182ff060633a48668f629a0b03dc01b806f00d63af4265818d1d7601d4760876f0ef614346d080a7060e0b5c7404ce980de01ac7408f7502324a7a371c31b00e50c5e03783171e5a1b8c793806f05ba3d2a44cc20f20751b8e039806f062e07c406e80230dc60734682807303e20c5c03786e3039a04dc9d8806d1e36482c3ba87e5065603dc06780190e6302dc17f83588dc701bc0358e73023204dc9d8806d241a3c6a18bc1f100de01ac18b88990dc61cc41018ebb09963af2398c1f100e6062401b806f00da01ac3988fa71d763f7408c91788e6307c4039818901ea00dc67487308dc722640f880f500e600dc037806b1a4a33a469586e31d3934ae6928ce903e2226403980f5006e1b8c6954ce98be633a2695c06f00d60b747604d2591320c5c0f8807300d601bc75d8119031203d48e44899862e01cc06e806f004607340e7889903863c3a44cc023039a037403981f1098e070c44c4d1980de008c195833726823f4a44cc1cf031203d4037806d00d6017c6d88ef11dfa399c7858f110406142c78682dd012e146c77c883fa4160cac88c46e3840622622cbc70f107e165a18bc06f00d60c5c10182051d3a3aac20f8317040601ac03782071d7e4224035806f096e0384067856d247e3b0218bc1f100e612dc07080cf0dc615b418b8d191a4a01bc91f9271031200dc6f78fe10f2246bc9054d2581c2033c25b856d0a1201bc39f923f24e21b6c8278339031203d4037805f207e3f8495d923a9a33038406784b70ada01bc036923f1f590c5e25b80e1019e1b8c2b681f100e60624037806d062e34643708d251f263e2c16b8d3e9a4b1b84366818901ea00dc03780750ede1dd43bd87e50f22376c195835e9a330c5c0f88073031203d401b806f00ea1dbc3bd87911bdd0c5e0f88073031203d401b850d0a120c5c8d846e383e201cc0c480f5006e1b8c8e687b88dc717cc0f88073031203d406e806f004608c40e686e31a0b070c6d84ceb8b1a2322371c50d063704dc2c44317819e073400c80b7039e062407a803701ba01bc036806b00be008c18b831b03863c347768ef51e163bc4733844f236e0464671876e83e301bc03480730dc607c46b14ce98bf64e323c8c1d90f21338e04a825f0eb11e4607780a483e301a4037806b1a1a060409b80dd004643c43c88ceb03e234640e281e5124507c609b90f103e223d44e581b3132907c6034806f00d634340c08119041205943cd912d0f561e446758137039a04f40dc80451aae142c6af85bb1aca07c4491c1a5119107c607080dd03e21cfc30385e88f2301a4037806b1a1a04649cc8d1904121e4449146e380e601a4037806b1a1a358c2c686e31ac9248e01e924683cf037401181e703851b8e09b86e29227122c31e88e38e02161a455c59d0b464df450348a7875621d244cc1830e63493c03a46bb8eda01d2301c88f0e5d152e1d290ae89a710e493f449b8ebe152a24bc25905410e6e358864c84fb175c4ee41ef824635142648ff48247130c25d8d4282431c3c396407382461754036806b00d209f40f78ce509a601cc1cd85291a5204846a08d6b1a2234e407f832b0b2a22ac16b91771a66449c12c82a10756354c97b84270c0504861cd8d290baa12dc03484bf0b1604849bf89cf034234921cdc06f00d217540358d611ac634346b385f70b1a273c090c60b0c1a1cc40d089db0b5e2322039cce50baa01bc03580730242132c75d81870b1a23241f881a113b618342d489ce824301bc1d68d370baa01ac8208fdf1d7a147c19582d71ab64bdc71b8f490bf622b444c407399ca1754036806b0a52056c26184c11f623b147f282d70422165407b8d231f0222ac0bd807304b239349ae860b092e1cc409041ef824609f40f7839b093618262ea8678893712dc07080cf00de01b4035856d0c12338c24d8e511fbe3af47d480f7065648fc1088ce91e92060c8e7841f204d126e25b8ce3122e182407080cf0ada037c0358025097a48fc35d8ce91a0a34ac24d817b11c6244c17e89231cf2368c7478303114d248e2ca81831246370c1818f249a5714a4036806b1d123edc78f859505ae0cbc45588991ebd126e07b84bd00d6017c6918e791d6a081c16b850d1d06368c01c849a9a4714a402f82110b2a22ac67f4d05897a3ca416b8fda99ff03dc195885d10361db4001807499c71824036806b00d2017c011801919c624e472e8fe91f6a3b34283850d01ee0cac10890531bee4d1401a82e70ef21db4052839900ea07340bd815699c7182425b80e1019e15b4366806f00da01ac02f8023003239447ef8ebd1f52341407b82110656141c286903d1bda025c2929345006a446c3bc876d014a0c1c03a81cd1efa05ec8504609896e01bc261937f0c12273c69085f91caa) (q (ReplayFast.packedGroup 6 0x33f667389a28dd30b6c17086e899f319243ab4ceb8d2e13b2673c093012a4b1a672c541069203a266fc279061528062c089398dfa1cda491c69912091e263c48001001e4aa248bc10323e9232e3818676917f1c141e748aba26201da454c17724be06b2452c3010fc11d5e95a875690db097c83d43ad8e321c3c38a8cda82b7056c6b6886d1ae1056e0ad83ac8b7f04d42df485980d2040484f483f84b20cdc150482b8aea1712412c22125d1205e314803288af1c2c22b480988b249123dfc7510dd51e6622784f88ed7196c91746e1821a139c04646bd8a724ea233cc62b0a021a92132c2650571182630b8a110d622802272c055016d126626280410a3a113424c881726a51266262804101e6168424ac47325b6151a219c04f09ca0232091c70d0c2e3a4439540a78c2e33e439540738c924d3a02fc06d00d612dc03980a70246017c24a84c3006e12f42608e891d6a3b14766850d05ba368c74a80ed0866245c767864905ae3a0c8c1917126a110ce035805f014e01cc09184950986130476284bd1d6a14343048ecb0c0a422473c8189086512560358069026e12dc68884bf0976343c6858d150a1a0b7466f8d07092a33f403580691a2204dc3029089034a340416b818b03b2340c4588307081222d224acd210b1622aa22bc76b0e8510c63e182a2853b17040e241f1840603ec40d41618122025c6e8405f853a029c0f884c10986017c694807302461d4c3098e5700da3ec40bf811924161db48a1929f084e40aa02fc07303e205fc09b806b00d210c40d288c900e607c40bf80a700d204dc0358431034a229425e84c300da017c24c81611f4a20947a292a701ea080c41f4161814e126424e807303e205fc034813700d610c40d288a50986048c036805f0a1a115c6e18f571e3e03b416e8f2924160cac3b6913b10ba05841534457826e05fc22b90f12731115e034813700d606940fa88b103b2073c6d9443380d204dc03581a501ba008c20181c3117e22c487888cb03663b8a218c29d014e07c4039817f0232181422b85070a1a10cc46485950861115e14e860500e607c40bf80a7097a130c0368fa5206e209469192a6886701cc09b8ed9053910c60538073006e130c091806d20b23ecc6fa90511a5e0244229920b0eda4d2c16b8f82853b01cc0f8817f014e048c14e84310b2a19e44644431853a07c4039817f02464df471a429d896e07c4039817f024604dc07080cf00d601a43cc856d053a233c0d28431086648fa218c0a7053a10c442c81f0853b1e6405381f1098601cc0bf829d127214346fb80ed0ba249ca14ec0e1019e12dc3cc856d0d9a01cc0f8817f014e130425e84c3023201b4370829d254e3e94724920b065614ac324876d228620ac398929f1a5a1af214ec0a703e2130c397889110b603843cc807302fe130409b80dd00da017c28690f10bd2115c24a859509323ecc6fa829d0c011e6605381f10982130c039813701c2037422b8595273e415222bc07303e205fc05384c1006e130c08c813700d601a44e788c90e5e0694448822b10b6180439885d10f3107c603981f10302029c2c78123026e115c46487bf048e23d487885cf13951efe4e785a90cf30fc44ed44578302163c09b806b00d2248a0f8c0730232029c03481f108ae349c10186790a3a12642918d6b02ca35a43cd85070ef6356402287910a1233b233cc1f100d201cc09b806b08ae06944528d270246029c6b8820300da01a469c811901c2037402f82dd1a820cac07d80cb10361eec2ca8d550bde17cc11b445780d2029c22b8d6b024601cc08c81f10a3a01b40348d3900be10dc2138d411aa60cac07f83ab041e452c45283d91151115e0f88123014e01cc25b80e1019e115c2b6875108661cfa22bc11901ba01a401185f30c0a35bc10885290b2a1cc446487a3048e202447a85df0b6e071468d81d30b7633b42848d6883e301a4039817d1a4e05ec0919209096e01cc09b812302f601a40be8d2703e2038406e843b08ae182a0f8c1f10c0a19e20f8c0e1019e07c2091c07300d2048c3df817f0302352a3dfc0a700d601a468484c31d4507c6713856c8247339403481f1014e1efc0918d4a8f7f01cc034806b03e234240368d35014e12dc07080cf00be143467385071a8e148c22987bf0ada0a7468e8d050f3633ac1048d1703ce3b7a682c82d09e933ae0f8806900e601ac68480a7023205942c78d4a853b00f4048811904061e44077877d0ef21e7400b885d053a058a3dfc7bf03e2029c039813700d601a43028d4b035235342c588c88f7f01a403581f11a12029c0398137034634743df8d4a83e307c407680a7097a130c6728de10a1a3fda0f8c073006e01d405384c100de1db440581f1276e404c283900b1107148c18bc45309e907c667281f1062e029c261806b1d46029c2618069014e01cc09b84b700d606a49b58605202e165446443178eda450c3b78073006e029c261813700da01ac034805f034622946758f331d463e64283888304060464804852308a60c5a675c06900e604dc03581a3114a1db48a1876f014e130401b806d00be3cc47508f971106080c08c8165092a126418bc3170eb11cc610886e38b2a059218bc29d10b907c605384bd09863fda053c1f100e601ac03780a71d3a05fc18b8069026e12dc6e793bb1ffe06a49b5860519d6) (ReplayFast.packedGroup 6 0x5142c153998baa37429cac0b50a254e3e38283caa4b7496c54885dd150d4e3654b85d7151d1e260338788a71706f42e45383825204ac383537f87120f2a9bdc37b06f22fa29b7c99f0bb626529b5d0db0fed356612f8d58a6bf1c3465151cb8e561fdc8e54dd19ba24eba9aec53d09e143ae2b790ea9a7734ec1c65359a60207da81fc279207d4d3e3a58e60a6971164258534785d64ccc17247478e2a1d1a9a1c55b09d53bee2ee8efaa67f0f8c96e50cfa0e60e7277dc571219d1f762ea8efa861b1f7418651078e3e441a997c5510c25441e3a59106a65303542f853118ac615440744c919532169c64851ff8b3e16b454446f18de218ca40bc7010aee41ea313c627102d37fe24091fe8e8f434c83685710bba16643a381591bfd4c0e2d38a9e91371c2c44d46038c0618ca4b8c55d12e13dd63a88f749d43468475088a0916f22dc44352f98aee160a96dc59f0b5a2a12961c47d0b0d41ce140828f006512a639182b50c4e12a433b49c3938641ca95ac3eb25b9180e42b86029b2f365c43b52ad816207f2953c1af03ed4a7e1f69052a4ff213437e90e0991717642ed8c8a96bb17645ae527388d63f02938c47d0b01496e2ec85db15091f6613c87d906151f763ee8868a49f1fa43d244a7894e11a2923c4811f813a062a78e80a477119425a522781aa17ba911c13102e90fbe1f7909aa433176c71b52138e263162906c85510ed482e09b81f6a41342649969102a3f7223c432864ea3eb0afc27751f18526190a8e6c7170e89472e3868bdca39314e42f751c38132027c06680db26b146c602f88c4a2673a8c7cc8d4b1f9a38fc7f78337075605fc07b9132a35f188c1418640a34b167c5cf51918b9a2f028c1d183149216845cf51838b5616745255179a2ee2f142eb8bb8a2ef176c2ec8baea2e345c452785a7176145c62d6859f149545a610c81f6a2cf2a542d08c8ca26f16b42cf85a914e9441688285a70b5e3152882ca790b462a1a87cc70f0e223002876c70b21f9439e115843e9f4b05247d250df8e460ad430e867f0ce51fae2b786f70fd542862ee93aea13f4cbc3fb50998d621b4283dc6770ce641d629f84aca0cb17345b650578bb6167c22b47eba1da161a3ecc7eb0fb1414e3439098a0a34524276504f893a0e6a824c5450e261ac42ed90c6a08309e4385903e9d833b041c9503f8fee386683988890dea4e524c4c2791c3204dc4c4903d88d616224c4c27926624e44378c6f1131140e602880b69f8305242c44f239f823c8c2fd8fc4a06f09e45b34eb58bb23ad281ac5d115a540ce2e88b52a063142c2c4502b8e4618a438350299972173466550238bba176464b4ffd9ffa32c42e78b189ffb17342e88b0e9fc31c0437e8fe09feb2f142e68bce9fd72ef42e68bc69fd33fa456485cf17753fa62e685d1158d3f9e60885cd18113f8e59d85cd16713f8615b867a9fbb41842c04fdb8bba32427ecc5a319213f4e435864c9f6f41c43944fb5826e43727d7c623050618fa7d6c13721e13e9e02b858692e31d444b84fa5848a07f27d1c103016d392624e85a31c921cb27c5c855110d392644788650c991c6e38d8e489eff185c38690729ef70de438d875a9ccf15847334f7586e611027b4c94507253d8e34586ec9ebf1c8c1e74f5d84f23b8e77190629e4f1d247934f4f86e61efa7a1c5610c210d961ba83649e4f1c8434a887c9e4b1c343954f1b84a2183a78ac2791e230de41c64f0f8dfa171277cc3791df13c3615a867a9e1725141c84efb8a86182a77cc27507193bd6297853b0dd53bc61b586ec9ddb0a3418e4eeb80be26f2771c37923492fae85d838f06f22faa274c69909d138562008e149db306cc57a4ecf915e1cb2763c09f20c216042c1845b1d8705140194ec1a1f21cba75dcebb18da16bc54c4ebb8b5216b453d4eb58bb6321a759c48d25a93a8638592c29d270f5c1e44e91880218da747c05f13893a0e0d792c69d03157c0744e678e9e182a72cc36b0649395e86f92489ca742ec87c87f69c9b38dc6e8cdd1114139261bc922321b919f6241867c9c8f1ac48884e45843a04b40e24e3d822215b271cd1a50e5d35ce1b38d729c6f1c4c3588742861f0bac18782e88ce31c7c3384e359c8a1b3c71e47eb8fd60e4a457c8af1111324e2ee8c929c531764696478581fe1e12713c74f0c21387645481aa9c2f4b1c86f919e9137226c3964e1586ce0c926fbc55b0c1537be33f863e9bcf38748314ddb8fde4372247c48f052e19026e8c88b0fed373e358933e9b670dbc3df494780be251a6d8c28d0c7d35ce14683248f671ecc1c94d6d8a8a1b526b5c6890ce935a601681c286d30da41924d658d624a4a6b1c70b0e222e3a6b0c0f9244d357e38b91049ab703bc92d4d59841646426abc12523e10e6e389839a9aa703e49af4d4781fe4c0a6a1c065268534fe07a9212910b08444424d378652470a3b0c0f90ec1216604c88589a5f00fc8c14ce380ca338a695c52b268d34a607980a49a4b00f495645bd8ae216f23c5c1090f15348e0c491ca85e30ccc178489581fa22522f0c2130bc11e6628d87988d7b088435e4d2184420a723c8c03d0f21346e3a8938e9a33085c8734831844620c2670c0f719c10f961ff83e49a2f0f8c97c487181da21c22dfc2210b7d0c4e1a383129a1f08848324d0b868a41d2681c0530531))))) (q (q (q (ReplayFast.packedGroup 6 0x3eac0358ebf113640041d583d9127d257e023894b12d6176c07080dd0bde191c2cf806d1f661c244ab895f0e4624fc45b859300d63b44344894692af192422b48b791360eac45b81208c8f011c323896512964df42ed896a919f03d4117918d00ed22b6235854309d509f6023827d0bb617644e547f591be176c4644647808e017c323937d12461da64da85db1391191e3b483d713160fac46d837913b6262c0af804700be2714384806f00da289432387250d1219d4357874311421fd41d8840f13511da64ed804701c20374037806b0bde191c3add0011d4a163c80b46f980da01a41b9869705d5191e51285db13b5180e0a481c28b2327248cc899287d31a5c1734047808e273a12ec6d3014f4cb43954047808e27fc053897d00de01b402f89bd0d123e141eb86f8814f029c07080dd0bde09741d583e884bb01b402389ff00de017c4de86890cea1abc0538591140e038406e8a0d0bde44442c6858f04ba4da21f4c0a704ba01bc0368f930b2a3e6a1d9c61f090618f2023c591140e1c3c1d9897d07d2255c1bc804700da01a48bf827504ba0ba21f4c0a7076625f40af88cf008e1644503806f00da01a41f482e904ea0a447ce900313fa163c323860287670f5c1d946f980da01ac37bc7030df60f3a1d9c06d00d60f242058069008e0bac0538591140e038406e8373141a17bc502864501c2037c03786cd0d62391c365858d0b1e4132023c04712fa1644503870f00be1cac4de88890d2221844fe8a1104ea16641d989568d670dec3ad45998702430a1d9c591140e1cac44488610c2e18c42358887133e0e9e3f4837b0fd61d6a023c0a702be233c1f583a70b22281c387806d00d20b8c1a98591140e01bc036806900be1cac4de8889111e1a5c34888610eca28144fe8a110da6048c36a86b3008e358469a86491a890e9e2c88a070e1e09d402f872b137a22243488861142227f212ec0a707d60f5c467815f12f9029e2c88a0700de01ac12e8ebd0b4e233c3878e9d07ba0fa44be895706f20e9c09b90f1014e15c44f243a7919e01ac0378e9d07d2255c1ee897d06f2164487d8a06814f164402f89bd140e01bc036858325e21bf438089fd014e27fc344867684bb1be41f586f907c601ac0348591140e233c2d38d1107661be41d38e7901ea4f2c02f870f115a255c83590fd1d9e221c37b825d0072434c03c85990eda1dc42948a0d2276350c0399110874f01ac0348d11119e017c45680e101ba033c213825507c60f5c21b8ead12ae25f474a83a7066e03dc3b48e09006e01e487887710bd23b2c2948d428ed30734115813703da06446d187a522aa266237cc06b01c20374751858b0bde3a921d9c06d00d63a1437c806b00de01b47438591140e1c3c07080dd07ba0fa44be895706f20ecc3f987690fd2224c1c7872d026e162c87885e91d151be6035806d0b22281c46785a71d1116469be806d00d63baca06897d0e420f7c79383db079e2814343868f0d320ddc4ff89fd137a185c4e78719093a164437c886507362832a06ceeb26fa01bc4e785950b1a057c46783f11ffd3baea0686991dd550361f6806b1d4d502e2ca8d52a8131d441b786e6a6c71c8c9b148e391c619023aec2590eba20fa6b9c4011ae5182638986089a8f0cbc6a35407816a145299fc3ff267d12a634484a892e31a5c4b851258ea6449242cc22710b134be0788d2e9a4b03bc6924d19824a3462834c72120d1452e031914a90031d4c40051578c92455c03952a9898e00ec03b4d538306354c26090a910fe004c00192a886c30db41b080e8a80b04ec85d540380960232425c4051095500631e8faf08f54ffe35786d0a7fb04448ca53fb86f64fe609d90fca7ef0d0c99d53f59c7e352c0bf8ea2a7e702a41b453f18d4e342c33d53ef9f9a3dc46f0915b1f314fb634593eb891649e29f4c099013e14529f3c09b013e17229f2c73d0dd94f8e2dd939aa7c3035c2f788e0a7bf1d4483b51478e460ad483d46218c42451a9eec7030df60f329edc2ad04e519ae33587069f0b1c8c33b4f839eee3e0c7c253d98aea15e48854ea987563aa29d2c21522154d7e81193a519610eb61d6935e83eb0524123860f03ea16fc2c14f6b880e07f40fc81431ed54c2e1c0930aa7af1b149e886eaa6ef3dcc6f283051f8d386e70d8d1d26ee33d29e9c49d19513eee36086a69ed7026c0194f619a164f4a47bcfb911ee3d827b2cfc31f9a0c0c6f04dd7a21607e222dc09f08b5372e6e58fbb1bba0c147b54dcb9b960c041838dd69b97372c1818f649f071d047c153d58a6617ba9e9d0a30ce94f4619e83430d4d4f3e19e82fca76708740b94d29808234a270fc21d025a05c222dc45b006533ee9e58e1f276633ea9e6c11902c94f2e9e58d11031239e29e5c17d02fe349a9e4c3cf0796088c0b9532981a24ca28e4d1c90b914f1e29e84aea78b3fbc80b874120354f0e7518d4b1f9a3e6443a8f32a6b71c2c9ad90e4a7831c8c9d58706a26f00dc03b5105a26e44129dec3cf277704c438353b9a7560f2a9dbc6ab0d8a0bf29dac14300654ec61c1838500654eae1c393aaa0b708940d5502da0b640b43a09058a7570e240194cff80ca33fa9d4cf9b1a9a3f3c75288751e694e962ed8c8ca7430ce407c928a8477179c2f781bd047607da13eca0d04fa27e287ac5710bba43d29ced0610066) (ReplayFast.packedGroup 6 0x22243f489cd157227e45648a0504ea281a502c87711122c644e68ab913f22b2420083730ff6011c70a831d015a0bbc50283d715b235549248ae6940b10043a88d1b0882102c709906f0aa61abc6d949f988020dcc3a883e305124cfc9008441251208641a3841c939b2c643a8870b207e4bbc564487793f22ae469e8877140a0fb439a86ff0df6430c31f8ac9162609e47b948779c162c5c3fb8b19253e0fb43478699162a2c4c57986170d6221dc1a982df0da621e443d886110d618c41cd846b092612f425c89cd1a9214d484648779c162c5c3fb8b19253e2c54358868f1626185c3a683ed13f22ae469e88770da6396c57f863307fe21a45738ac90fde467a72dcab904f20c1c1808ac907fe430c1d1844108920e0c8a290cd1ba921de43c887710c241b45088dcf04f2102c56483ff088138be34592ca9a7b34f458b8e0b940a38261f68d3f8d2a426a69ecd3f162a09d435887f716320fb43a68d3d16262844506886910c2102c3f788790da60d4c22083ff1b632b9c6b5d19f159134f613a829115921a3c1ed8d3d15b2227c6e78d55881e2b9a69fd29f140934f63f48a07a33e2b9a4fcc40106ce281c58989f904ea281457fc901008e4a7c1f6874d162a1104224840b0432283458b86950dda1b9c1a793fc941b373c8ba8a1093f3281c589836708020c743fb8b19253e0fb43a68b1508821c4c30b840b15fe27e434a8699162e2bcc6e786b1093a3f4c45049f987da4a7c4fc4a0786ce1004146831d13fe28163fb8b1893ff4a7c1f6868f13f30f6c82f82e493e30f64122843e93df0f5487949eb87aa4a224f2c0ff0a3e44724e7c40106de1d4422249cb80b6116a11dc73d029208ea4dec5bb1ddd26be32490028ec71c5c3b190e2933f085404d811122a1266610a81c2932b03fc8eb499180c247124b5c52926a5257e0868069044e47b24abc09d068a03a24a7c52308a6127a49fc4d5253509c617e82710d4922de2fc82071a7d1ec60968d208f2700dc3c9442f885e108e211873e8ed30844919475b889a12ec23946478d224b2a2c9c61f1b61115e30f86a6882b3e641d58fee84fb03dc03c42638d5e01bc0368d6a836f1c543b191a08343068407080dd0bde011c037806d00d606dc20a870b0c8e4394443906d04fa176c8d08d55208e3ecc7658e0b13ca0cdc2c989570232083c0bf816304c6490213ec415036e191c0d080e101ba17bc13e805f00de01b40358069208e3ecc7658d6f1cb6115c44d89570a56128c08c820f02fe207485481648c8f105402381a10b3e43c44cc4415836e068420a89db26fa09f6878827c882b011c2ed937d21e217344f841b78342011c8788646834304dc0db896b13ba105402f89c903421d6c512937d21ee09f23adc9dd0e1e43fc4d741a1808e01bc035859f0b42289446f937d034216342c585f91ce510560db89dd0b22011c20a859f0b42289442688de882b06dc4ee80e101ba17bc4af8414888f03b469e41b7808e1da44cc876904fa4df407080dd0bde06dc4f885cd008d1056037806b0eb506de49f8715008e04dc06e806f00da01ac01180190b3e411c7d98ecb0b2622dc0db81cd02ae07140bd8f13227a1e84893889b107e3b3a0dbc715008e167c0368fb300d63b2c03790470b2622dc49f813701ba008c00c841502ae07140bd8f130412047c89e879b0f5643fc0db4415808e167c0358ecb1aaa052420a818326cd105638a80470b3e01b47d9806b1d9601bc8238593116e04dc7aa81e31e26082408f85cd03721ec444d844721fe0cdc20a493f808e17344a74769808e038406e85ef00de01b40358023003215d42e2876926fa265438a8d55132225942cf90471f663b2c2c988b7127e267c4e78156933f01ac76590e103c626f445c49919aaa4df42ba85c5008e01ac4cf89b91216264487081e31d96236c4dec1831ea926e62e88046933f355438a859f0aea171406e8023133e43840e1499f80d63b2c09b80230032055c0f18f55030638ba4cad37d0aea011c09b894b13b6174447a8995133e0dec8764769808e15d402f90ef0ed1267e02385ad0b3e43844644991808e168487088da92bf01bc0358fff0b2a3a8a47ccea526e23532301c52b04b2455a2c8c0470b22180c323c5cd13f1180e4af85910c06011c323806f00da115c35788f90cea173402f8689137123e62e884570b9a27ac47c86b108064b644f7495f8c8e011c2cf89990b23011c32385910b3e16a446b8481136916464e5895f0c8e1c2437e859113ba264446f906b00be22244cf89c89323273c4c8837913792796036806b1f660eac76545918c8e279430187090e5a115c44486af0ff601b432387270e4a01bc33a805f139606bc4ff86890b2127fe03686470e4e1c94037867500be1a244ba49fd82ae160a4f2c6030c8e01b40358e930816226a4e7c0dd00d601a401183d9038609140a481a29397038406e85ef1e1d26a62e685d111f126662e689ca8feb0dec1fb46038baa257c02386470e121bf413e89a913ba017c3b4936f06f6180c3fa85ad133243f2301c6fd0c0526f67d690fc8c07037401190f10c0617124d4c0470bb6191c2cf895f0dfa017c09087691112267e3f489af2176266609b897d8902161a4afc647008e252c2cf80e101ba01bc03585ef12d6176c4af8ebf12fa22e40af936907ae24fa4bec06d00de)) (q (ReplayFast.packedGroup 6 0x363c25f84c31b1a33743708d92a8c3360ca2fc19d19ba51762618d8ea8b351646bc9211025a35dc105945b884e3612a2cc201260235daa2bc0731b1151561708d82a8a706746c146598c92113429584a48cab196432a545189ae1daa054c409015207f2a27c58321c24ba21bac3750dda0434176492d9642173c65d41d383a624b2a26c26505d939be7998d1d030e39ba831d0631841512e30b86509bf7061c0c6818f1bf5462e07a918aa8930fcc17a5447842e05ca0b4c2030b1e05a2a1bc095286d4c3e076930e91ff1b0447f54458026127aa21c5ed27c203a2a20c5030d51500e0869402a5432e8c85d8c2aa4271c5490941a5835a4a840d2543f856a0baaa1ec0990136426aa1dc40702a6234a9f0c0db27c150e604c809d0e7a0c8aa1bc333229550d638090eea867026404e8320a8631004459542f8ae23dea465c6ff119537f60af8dfca85b027c04e86aaa857074411852c588024b12a14cee924cd238e24588e29d4300bc2bd8c398b923a842e14ae795ce30e4572c5d115c92b9e2e785cd15cd509e58885d119655096122814925a1508e27d85e30b85508604e809f24a9507e311828725d9507614692ec86fb0df409c838ea83713f4287541982124ccaa0bc4fd0d49505670388b2871b41c450841678232059a130c25904c20e328bec71122fa3c42a09c6f50719504689c884280f701eca07d1e9129d5036126860ea7fb0d5458d53f78a3a151a9e5d1391019424628e9091129d4ece277850d09e14ebe10793cca55303e4954538f834a0b840d3538d94ae09e4552537da56a1b923adc0450eb54de692d938d153d4dc631286a6a6df3e7475383ab1fe54da61f18f74a6cf0f2c1e78223277a05ca9a9c5750b064cfe2e488250b854cb633f861d221d4b960848254a56b15049fb487d8e4221f2944c5410a724aaa931c03513213436030806300ce34328aac32d22a93c3e78791b6a3db01642c05151881e0dfc1fa4fbb8c4a3eea0e9d1ed03a64542929c5211329490e3e1877b1a5d4906093812b0b8948ce36092aaa40302741a493fca3db07648a84aad941a2ab28ebc337054d47162c091bb8dfa4e3a67cc52b19f146a60768078a343081407e878ea31b14c4259517f87ae0ad41725157a4a61b2a8a8cdb9039e36ba0e9c1d31db53b960ec81d31dc9029e05386d4a23b00e403b5111a6f2063c0c18ea29a0f341c0c781831d29341e68381851a8144360168156a1ff00d405150fd8ea641da879c11f02c943b636482fb0d4d430e0bd8172a137100c0fc506b84de0bf2826c21f253140fe41e85469fa7160c2bc81729f67141c2e14fab86060ca41ac4f858c7627e27aac26f21993c3e8dd83589ccb08147324ef98b1e16c226ac4d510113bae229852309413b3e01a80769d7f1c443878bee9d5b1d4c0d6860f034a160c1ec8225026205e253ac58f14e90fde1bf83f696632cc485d8b4a9d4308840e14e8b844a05da744d37511611f3e12d83010f9d10c619884309cf3080c73c4e878406396c73cd1a902c5396e0be8d829c5f3c2c9c84e199f260eac7f64815902a1e0a39cc72107be1ce2705ca4f1496176c52c4def95f62bcc2ec8af09b631d2c3094d6b81fa490a6aac12d276534f60bb817501a200740464ce98a6e118425a4ce3a57a128458bc00f002a448a57fc4bf24c52b6629686be8863338c2184a0ba51e0b8a0cbc197140f04940ba46f1940e1bbc3784a079c321caa502c24508064ad24fcc05b053121462cf8ea08f57054c97245df8bbe06e43d5885093d71ac45088a0d10c2102c43c8a0a90c71b444318630939b1a3c84d49c38c7a141c9db4901856a1c8c47fc6250ce523f6177924890ef09043c5c41b087d1cd6205829b079518fe43288a286ab21dc444888f110e21843f4876520da0d5494f83ed0e9a2c5431f8b130e6a382458b86b11b9e2844369840b06a611042008e5a8e6b21dc44487e90c7e2c4c94f8b1510c209d4508463f87da1a3c1ed873515b21bfc37d910d0c7e3be4564435586aa2b9a1abc75106e61a2c373435586aa2c4c58c887711121fa41ab906f11fa38bc3c58b1691fb09d41488d6a86af0d54589887711121fa42078ad9070a2b248cf82751c5e2c5c1ab878b8d622c5430dc61f1bdd0d5e1aa8b1310ee22243f4840f15b20e14564919f04ea38bc58b837b1632394c2088413110e41b4447876511fe23f49d783570da2279484f43578ff61b4484f851f06ae0c043c383fb0f56046c674438587fe0a444f5435596321c2c43b888720da223c3b2888910c223fc47e89cd162e0e1455c903f15920f8c1ff878b0da24ebc3a286d30a3e084c205835306aa0d5c21f87870ef62b9c9498ad913d627bc13a91450c662844998861b162a448c69482b51b991e2e58c870b139a2c5c55c903f15921e2c1f1887711121fec35786b1162a18943538ae705de342c1fa840b081e2b641c0872307951e2e37a837713850e164e68b1716321c2c43b88870fe241b444487fb0fd2240402382ff08020d9c4fc8e15063a0bbc17c8ae70f1641bc6e792490d5e2c54564862525560f8c425928907460ddc37f838515b201441d780330536118433d478b91fe23f4205840f0822104c56c83d7087e28143588b15056a0b9417183c900921e2a502c88720da223c3b286d1275e279436949f984ea0a246d849cd90ee) (q (ReplayFast.packedGroup 6 0x35e4a328d7d00ca07fc19b80cb0f7644c46ba82251b2217eca598236a3e700840465131a8ca35f44048d8d053e22340ff833723e540fe0c28d8e911b20246c6829f28ca35f404980c31aee087410f82211aea36146c894a300190f464048d8d053e05a4a328d7d03fe480c10a821919ba35dc6c28093066e478a14fc0f9296105a632281691b120a7c66e937302d2362440480e5095e1ccc990429f911a51946be8337053e3614a62913107a1223632281691b1203944468d2b9b0e22ae9428d92911b00eca5f46e380ee001c25041698dc605a241fc4b924c105a64048d8d02d235d410b8d79044a36442fd8d8f0c1a12fc2c58c548dc720246c6851d02d235d410e8d77012607fca328d7d00ca085c6bc80fd0446361419b916522c208946c880e501c612dc8d986cd1b1e162c2518d2b0c8a1b2c6ca41699b1e20246c6851d28ca35f42c781691af2480c10a821919ba35dc6c280f9111905a64048d8d097e147407e85ff02d240fc3d14169830a51946be81690dc652f2404cd931012515466e4809a8ca35f403281ff1b2620fc6c282190446087c11394c51af235d46bb93151b2203d404988ab295e3624a248d8305ba20246c08d87065600ec89f54498a5a14946ca94491b1552be41f8d85043e35dc04982191af203d41138d91044635d498a94c51b2651946be81ff0a5216543988cff215236043b991b7299122ae25b84e109b6361c6c4803b11561cc2a24c4610ed520fea57883f1aea085c6bc80f5044a36440ff9449046e17e46c75449907e35d410b8d7901ea08746bb8093044a3644a328d7d066e01940ff87b70f6a45b442e94c12892365241fd4af28ca35f41d583371b2620fca5a8d7901ea229c94594c6a9930b4c6bd483f8f42449ca328d7d0756364c0ff903b107e03dca63cd7b05a6360236ec6dd0ad944c6898807ca98b08641118d79030635d2a5fd4af28ca35f403281ff227e024c6bb821d043e52faa61c6250d4219caa60c0bf019251946be81ff0a5a36441128227297f1ec46c254bd87563612a5dc6a11b15512605f80c928ca35f40ff85251b161ec410e8d770d4235fc12f9448a9734cac66e54b781ee52c2371c1ff0446087c1138d75262a1b8c6c854b5842e08546ba913d1aed0f4610c8223043e35e41e88d74876f0edc6c254b3a95e52c69018cdc909f213c40e54af9b1e4cac0c782171af152b61658d7ca957165425154a985523372a53d4a51b015196a328d9287a30f446bb54a58586360aa51c58d1b1d528607c8990a93f14fc25a549d844605e2a4dc10f23ed526628d9497889e13d29b9c4df1b250b26162843e85530b246c1401185ba360a006c20f00c60eac006916523121f1400882a8801b002c0069372a17b1b3c07f832706960d1c6be8d7f28da35ec41190bd28fd4876193833f068235f46c2825f07560aa43cf921c8f0b1b3c3c253bb825e4eea8e9d1d30bdd52560b88d74a9270ca41808f0ea25316548945487a90e3372a48c65d1b2546ce28f91b2a917089c91ec6a1247951be367835ca8d710946c142bd9b060af46bd5453a8d635ea32cd3490cb24ee6a378d8aa3cb01a408580e8801f3644a3d8d9128c244e4041817b01d6127c00780071b0601dc1dd83b90ee235f46a18d84a39f0814196885c834b025419991648107020c0d2819b8336360a897c51d0a3614846c48d8b1b2a473c674416d86560cc46c091e51afd020e0cc808302da3632043c46520fd020e0ce806b0a3a146c2908d891b16365404f846119d2428c04387230cda020c9dc41a5835a0eec6be8cdd02f60e9405f85191b1e06b41de83b5077236140b68d8d0a3a132c6c4807d24761db4322948a82db05b40b7912f021a0692897c16f00d605ec1d28d8f28a633740d683bb077a0ed46be912f1b121194a47d245291b136c6c9548ba276475a897c0bf0192146426185230a56362c6ca809f01d20d246bf825f054244bc03e40878a32027c28e851f0a4236246c88d9508c212b40439268a913360c1dd8d7ca61b117c98653f7844a05ca901d4551b251b8612c832b0a3a019c07f85410a7636446c580970dc235e410385fb10ba20d4a4093f68dc3025c28e806729021b8440f9161224e45941508211041a0e946ba92031aed1b863708d92a90f52046c080ff007201e43b69139132a36542a0853b1b22362ca3d894ea90b0c046bf512982f235d24afc52912be3642370c4530a46253c25086e11b2a19241668d7c8dc352147698d75042e1b82769c58f1b1d1b86084819902e635540bb8ed3003a35dc1d28343069e0d241a686e11b0236146bf8d7d1b1a03fc12f9128a90b1504a3d8d90a90703e403c5481897e363aa3fc30106b951f61dd8d82a8f7162c6c743b7876e360aa3cc0650f1e448c419801509f10e5e04a83968d770a9c857913b00021aeaa36d47128d951de324852b22c21f142509475802a01caa39d0bd054d51c607f8339098233e24afc5230a3a362c6c6809f12bd51be2838d86a2370cac03291232236095c12f82ff219a35faa36ccdd28d70b546c14981800200344c051cf8cb6364a3d8cd752656473a125c42f1b0a082c1078d771aea1ec412586bca8d351646c149959b020cbc07f84c119f235f44ca9467857a360a4cacd810982147407f8d7b007201e43bb883d132951961658d82a8c7088ca308171003a) (ReplayFast.packedGroup 6 0x5a407480cb1aea00bc1088203041236446bc8d77256604cc1b684b48caf19946ca454b8f8a48a443642bd8f5a1f1412f83ab0541032e06582bd1b2a0d246bf83431b02364c1a78d851b0604b46bb83f3296e0b5c3e78d7a857b032c15e8d81067a0cfc6bf8d7d0cae1f0c2a586451045152e32b87c301960af46c0833f1afa0cf46bf825f28ae032c15e8d81067e35f4032854b025a35dc04980bd0cae199c3c3829f1b1a039c017948d095d195e0968d7701960af46c083411b0a0cf46bf83f3067e35f412f80bd0d7d0af632b8d7d025a35dc065834b1b0a0d146bf83f3296e1f3c15e4833a96e19249d194528d3b12dc32f8d928cd7478c4c88645007634aa32bc02f0cae14842958d8d291e362232bd4b72962152c032812d1aee024c05e91650196039c01786571b125174a3b4657896a12b432284b723c5152e06580e701a604b46bb8131025e02f40178023004e02ec106820b1b22361493492030696365466e8d7d0a963624250d45d19f1032e098812f005e12840658d890a9712d432b8d92864f362c3228ce88197152c6ca8027004605a425080e901d6032c6c283271afa04b46bb80bd0c9214ac3358d79040220ca335c0eb24064c9c2f0d48119f233722a5c027004605a425080e901d6032c6c283271afa01940968d77012604c409780bd005e1a746c5884f0cd6152c383869f083a35fc1d2825f22421f0c3e2916d105a459417a81b50bc119ae0b480cb0cd63612427c169025e04c40658d850d3a362c3228663109e362234ec69d0cd61c1a427c027004605a425080e901d6032c6c283271afa04b46bb80bd0a4620cc1008d7924064c9ca40875719b920ce04990af19c60e94a3145e18c4a1782371c3b91b0519ae1e3841c894312841938d7d025a35dc098829f033a36346ca85310a6614bc6c48d910b96362c32485bb2406337407b8d811b1e162c81f8c888943032c6c284a11b060ee4a2c44a18a320c9c6be8065025a35dc04980bd0f1a45943c7912722c220cc3358d950dc614dc2978d891b1a1924a3a851929021282371c12d1aee0c9c6be8d8b0a32024c05e80650f1e20cc37185bb1b2214f418b8d888dc7146427b466b8a3214fc2a0853b1b1236449f18d8a81970c9c6be8065025a35dc04980bd0416032c0ce866b0a3214fc2a0853b0f1e36246c88d8b10664f8a335c0cb033a04b46bb820b064e35f40498131025e02f40b4866b0c8a198c6c486e31afe48f43508d911b1614a42dd94788dc702f412f83f310461f0c35fd16d05e919ae013802302d203a4065819d025a35dc1938d7d005e152c35f866b1b151afe01780cb0d7e527c6c4819d025a35dc04980bd04160c9c6be8065004e008c0b480e90a961e3c419845302d24a5427c46bf819606740968d77012602f410583271afa01940178027004605a4074854b0f1e20cc6c886bf1b1616ec2f0c4f908a6178235fcd770cd701943508d591afd1786a4f8d888a97527c6c4851d1b1a1594365419d8046009c0b480eb053e03a429a8d8c819704b46bb83271afa008c01381691b2a032c075829f01d2363429885330a5e36246c88d8b0b7651ec9a4884f0bc1032e6ca80cb025a35dc04980bd04160c9c6be80650cce1e3c419878d10a600bc0ce8d910a9619246c48d9319d212c49b98d8b09ae36342dd87991b0d152e3a080bd15b10676333802f250e36246c183271afa1924032812d1aee024c05e820b22ca1dc48b0854b1d1605ec0ce945f0dc633722a5c3271afa19240968d77012602f4105854a8ccf14ac2938d8919d2362a065cd95064e35f4032812d005e008c01381690cd61c8c0bb86670c8a36546bb820b012602f43c680cb10a61eec35f87411b224a240bd820b0046009c0b480e90bde17cc12782371af119ae098812f0c4a1c1a333c5210a5636346c48e8124890c9ea3e8131025e00b415c83271b120db6333866f0e0d0c9e098812f005a0ae40b68d95025a35dc05e836d055233743358327041a36442998d8d132b52944ca466b81ee529a193c16d055233746ca852b00ce024c19383b686db52a4013802302d203a40758131025e00b415c816d1b2a14ac033812d1aee024c05e832706da0ede89f803905790db6013802302d203a410682011b2235e4993933b13290c9e0b4817b02ed02f6193836d1b2a00b405e83b729220ae21dbc0bd294a360419683b68ccb00bc336949e86db02f419794a682db199433540bd9afa0cac6c08169004e0c9c05e83371b0a008c07483311afe00b41b690cc817b008c6be816d1b1a0cc46bf832b1b020cdc6c283391b2a02f4193811702d215046c8841d08560e941c48d79084a1a7c2fd93bd078e3a1c6ba416d867236540b4853502d952be109945907723612a2ac777107a225a8d9c2072365512601d8d60a6e7136c92248818a4214ac2938d8d1b12362c04f8880a643148419d9164a62b14ac32484a095ff147457f526185c2364a8cac343232944c607a818f00ed40fe3578493002219d2330cd7d0cc2364a404d12710d905a6a588169101236341e8c4cb1b1d05a66c794651afa20246c681690a3e36441138d85044a35d41d5821b1af2088498a829f0bfe061473c4169901236340ff83d11af205a46c28223043e089c6ba93151b2217ec81f8d8f0b1a0594446c7a3108e16c20b4c8091b1a0a7c0b4888d07a2)))) (q (q (ReplayFast.packedGroup 6 0x362400a8d77001a14ac29485230a3a36546c88d8b1b1a170484286bd1af24c441a68343069e35f46c08d852406229c66e400d802a35dc0658d75017a045c011802702d206746c88667001a05ac6ca854b0a8203a40998d8d264e47e40868d791b0233740c181f0826700340ce8d9102d636542a584a50cce0db46c480cb1aea02f408b81331af2080c6a9881b19ba498472d4133801a05ac6ca854b033a36442528667026635f41b68d89019635d403180bd0046009c90192b5290233746c091d50376207c41091270eee1e7c0ae807c83770db46c49481004e008c0b58d95033a36449018cdd019635d405e80630cce0034252854b23aa05a42a080e9129e092c6c5416b801a06746c88023002a35dc0b58d8123f236341b68d89026635f425280bd240617820b5c36d1b1204cc6be8649033a364400684a50cce032c6ba80bd0046009c0dd82031af2480c9588cdd28e23632006c667026635f41b68d89019635d405e816b05523654324800d1b0a0d041a38d811afe42f44118d8d0f96208432c416b81ce199c0998d7d033a36441b68d89019635d408b80bb053e52dc6c68d810cae0d0c19e816b1b2a35fc3d0864910110aa633381331afa032c6ba80bd022e0d3c1a48d851afe083c1d591c082db0b6466e4133819635d41b68d891da6480c66e8133067e3604a5b80cb1aea0d2c6c2820f068a35fc04a80bd057904ce0ce8d91002a35dc09a8133019635d405e81170046009c0168169094a199c1548d9502da152c2a082b901d20e948c482031af2094c2f742a98cc20aa466e836d132a3622333c36d1b12032c7698d748cc306746c884a506da36240658d750046009c0b48d8d256214cc6bc80e90406043466e81831da60db46c480cb1aea02f408b881b0f12025c25e93b8894b008c013816901d60a7c07485331b1906760ce82dba8ca35f20cec4a51b020db46c4819d1b2a192433380cb1aea0b6c41986608ccf0db46c480cb1aea045c19e83411afe36141d586670ed10b6e1b68d89033a365432480cb1aea08442ca80bd037506762528d81019635d4108836d1b12165405e8117068606742a5918905b60eac6bc842b1b090b6e2528d81068606740658d7504220db46c48595017a045c40d81831cb60b6c66e44a5a96252dc0658d7504220db46c48595017a06ec3248d95094a152e04a8097297635fa252c0cb1aea02f4108836d1b12165415ec1172656206a0ddd2bd162e129200ac1bb002a3654a328d7d019635d4104809306da362405e81170046009c0b48343033a0af407491e5021e044c66e8d791b1a060c28e8d8322960eac212c4251b090af600a8d95019635d4104809306da362403180bd0a3214ec2a085350f1e362c6c88d8d1042114c2ca9481093d06ee0658d7528ca35f415e83ab1b0a0e946c081bb0f9d0af66c081bb28ca35f41b68d89019635d4011802702d20af46c2854b0a3214744af80e9264e337443a8d788a973604a5b854a857b06eca5b94651afa152c1b68d89019635d4011802702d2146428e80e91b1a04349938cdd114e35e20ddd4b7002a3654a328d7d019635d4104836d1b1202f408b816901ce0d3c1a48d851afe0eac1f982bd0a9606ec29485b70be2364200ad4651afa032c6ba820906da362405e86490a5600544298d81296e1a741d587ad1b09214e00a836d1b1251946be8649019635d419e8d7f1da6487200ac36d1b1251946be8649019635d400a94b70cc23604419c3ab28d6361200ac36d1b1214aca328d7d0c92032c6ba82090126018c05e878d0f1e449c410869d10a63604419807319ba005400284a502be44fa429c0cb1aea51946be8d8306da36242958209017a024c031878d224e192416793511af51a761b68d890a56032c6ba8209017a024ca328d7d0c9242ba330c36d1b12032c6ba81170046009c0b480eb053e03a46c685330a5e36444428d8a8a970db46c480cb1aea024c1048117017a3b4c8c4436d8a9619841b680cb1aea0eac34e8d851b06080c427c4271af11a7605e869d0a9619140658d7506da0eac6c287ad06da0e943e7c16908391eb61a083471b0235fca5b83968d3b1a748978d8c8d3b00bc28c869c8d7f361498b8d7e8caf032c6ba8023004e05a493581131b0a476c1d58d7c8a9700bc25a80cb1aea02f408b85190a7a14dc2988d911b1636341088097053e152c35f881a8a97032c6ba853d294636421b6c0cb1aea02f408b836d0a3214f429b85311b22362c6c68211012e0a7ca51918886db00bc25680cb096e0db48548773240633743d68d7d0a96360499594b700f9152e0b4854b067e220432b47ada40633741b690a90ee61e8489384b7017a1e7c3d68d81017e152a3d6c4b7017a198e33180788f3f09f4331c00505410db625b80cb1aea1eb46c2879f0176031c10882091b2235dc099813506da35f4331948d1b19198e2a58d81017a00bc0b484b50c8a198c1538d950f961b3c41e91d286db0d2c1b6479f819635d408b879e8f5b032c6ba8117041e1e7e0b186bfa40652e2332c981215d152e0658d7500c602f40178665067e0d0419e8d7d1b0a35fc10780950a96459414f8d8d0d3b523425646678f3e21b2332c0cb1aea02f408b802f0046009c0b480e923ca03ac0878cdd1af2060c1018163229642a404980010ee635dc03b8133026a1a721b6c0270046) (ReplayFast.packedGroup 6 0x35d41078d8502d208246bb809b00de08446c892691b2a364c05e8d8d0d9e4c5c6bf832b296e092c3ba87e528fe360c16b8d7a805702f46c6802b02da362400894651afa0cac9018cdd001a05a40bc8173074a05ec125876d22760a8415380050c8a33a49168d8b053e361a125c0bd1b1a05b46c4920319ba0044a5b80c700fa361c25b817188b212b20b5c8390a8d057605e8d8d005605b46c4801128ca35f4195920319ba52dc0ae8d870076131c4c88981012e0c9a0aec02b02da362400894651afa0cac9018cdd296e018422c815d22ca025c6c5816b0c8a260425b90a282d705b46c480971b1614dc455415d82da36240ae84ad02ba02f46c6802b02da362400894651afa52dc29f85371b2a362c3678097096219140b8911b1b0905769018cdd002251946be84b70495031e01d84c7290502f605e816d1b1214c4037920319ba0044a328d7d296e05a40b58341262e35fc06386450bd6361c01d827d105e1dc43e2807502ba448213ec33f02da362429880c70c8a12bc225827d1b1600ac27a41b5840635e2063c27d1b1605b46c4853102d201bc0b58341262e35fca328d7d04be00ac008832b001a208c3e1916d105a0bd427b85b7036a031a0b5c27d1b16025c0b68d890a6200ac037801128ca35f419594b702d205ac1cb81710d7d05ae00894651afa0caca5b827d1b16025c9018cdd005605b46c485310cd6364c322816b1b1d05c6015801128ca35f4195920319ba52dc030800d02d2448c8578005074a0eac89f81711ae90d066c2853102d2084c1028d911af218142f7433f82da52346c4427d82da36241a0946502d205b46c4806f22a600441a9827d06a236146be832b24063374a5b800d067e136c0dd81790e46530a19fc16d2146362213ec16d1b1214c4037920319ba0044a328d7d02d24c5c6bf8d9309b61ccc32285071046361c89d803b0eda09f42648d8e80570cfc0158d8c86835234399433f8682364400894651afa0caca5b920319ba0cfc0dd8d8502da362403785210a3636546c5809f24d100ae0b68d89005636542938d8b068b5234851402b8682364400894651afa0caca5b920319ba0cfc0dd8d8502da3624037802b24d10d0600894651afa0caca5b920319ba0cfc0dd8d8502da362403781690a3e14b42928d8d1b2a362c1a79152867f00340b48173001a05a4041817882bb0e94006816902f60574a4a41e78c920cfa0b6c16d1b1a079c19fc0bd1b29079e9018cdd002251946be832b296e12820b6c493002251946be832b24063374a5b816928e205b4260851d1b2a1d5c3228d93067e35fc04e834901d201ac6ba81e70682025ca5d434180c221748b2899123aa1db43e2800500fa057c15041e7841e079c6c2433fa8ca35f49018cdd00220cac28e94b709821d5c6c9864528e23654249816d04be0cfc6c2834f0682079c6ba92810136027c6bb8d8b08a6092c3e8882f05ea06d427c41e7869e05a41048211040635dc6c88d790136495c07486d703ce1cfa1a0d4651afa097c04a851d240633742608011065652dc030800d02d221748b291d50eda1f1403e82a102f6057c1a0433fa8ca35f412f80950a3a480c66e84c100220caca5b8061001a05a419f885d22ca1db43e2807d054205ec1d5834182e635d219fd20319ba130400894651afa0caca5b800d02d2083c6ba833f054244ec3b690c300f90cfe1078d75074a51a219ecd83295e08446ba40118022360215ec4c129050a7e263844f29061db440584f482e305ec0b841f18a3a12e490f416d9b1235f40b68d7b057a3654a3894b082db0cac033829f0a3200340b4946d1b2a14ec2a08d8b1b22025c229948103e21e3442e9165224e1db48b08d93093e44a41d2866302d907c60068169042235d4901947b19ba253c40f8821224e1ddc03e866302f607c215ec3530dc2521a0cec53d096a11646c3803b08c2362c6c784cb0a7a0a7c03c819d1b250aa61ee843e84970caca5b800d02d21dc43e2807d0f3e05ec99581f1874a05c20ddcd75041e1ec20cec76d1016146c94294971b0d05ae26184c91b12361c29892848197187c32040bd9b06364ca568d93002236046c180cb1af252dc36c806506560b8416b8cdd1af609646c7818f236e1db43b9913b0f760a8c0b586451b0a495ca498d911afe02f4a5d416b831e08142fe82368267081411b40cb9b1e0444a5b8535026606746bf876d231e05ac0658d7c833b480c66e8535001a05a40ce807d02f605cc995419d8992130c6c38d890cb64a120b5c00d227644841d292111aea0eaca2d4133a4063374088853502d202741a4920123ee01bc02f8d751b12363c995858f00fa47a44a794ba819705a40368957058235fc9848d7a81931164a2840118022364a063d10b1aed02f61039344802b044c8ca40039af233740c18003002a36046c18425017e031c036903b1af9000e015816900060d0c8f7402b801a00a400d802b013e362c6c985231b12196c26d9258802b00540b4806d017a35f2001cd7919ba360400a8183017e031c28c8169019635f406483a5026617cc9608e79046e363c36580030f7219b432e87711b12388c89840c999ba060c05f80c928ce364c6bd865d1e1e417ca4241338a3205a49cf40cb802a05a405ec875114e0e9420e8d84802b0d341a78d7d114e3612006c169004e008c0658d7506da)) (q (ReplayFast.packedGroup 6 0x78c33041cb843a072a6c3c389277936163878e489b071c5477d4d81a5b6459a6abc01d1aad0eb638583ac9aff100472c4d7d870e40aa6bdcc5318d6176c6304d79a89a0baa6bbc0572149351e077942a90e7055c02c88d68f9708248794259848210fa0f8c30321fd01ce03981f11bc101ce12c807322761db401f82bd1a96406492182df1f9907c612c80730f96208432481f11fee21cc285900890e7096403987c50fc6114c4398d471f9921ce32493510f9620844398d4b1aeb0b7c80c491981e2246220bc33b082d356669c8d3319da456c6a04d53884210b439f48bf8dfa22fa69dc74b0c1534ae0a881450c4d0f9e3a683e699ff0d4c2a186d487bf0f7c8294cf5a1de1bf486b4ce38916188431e87010c46161c7598ec299bb100c1b882490891329e2078e4689e71a2427944f189e648b4278436d84360db2644c40913ad2d4e34390ca96530dfc38e4b178c2a18c250ec753080628741a2447b8d2211ea56cc4790b012a1e09b92a693df1ac483749d1856a3a4a0aec53502b926562bb844b258526463a78f429303185c326495f88020d9c776434188021d441a043a78e1a0e9c09149578a8a41724a2c6af28810e9e2358f2511120e9c44348ab84f24e12442c633128a0e42440ccc303662ca243ac09100c203b49df46dd8a6a1b72431c6171c6e18fc1cd48538d561a941a486ca909f1d4c97748339b2e1b4219ec6b10679208e9be86ec902b185c44f886122e618c2404c15f0cb90e461bd83908f9f1a3c1ed47af9e2e3a140c18d3486970d2c15c443184be10c21f3c3ff07ce1eba3d8d03315691ebe1ce86ff0e6d1eb62ea882a8f3f1ac484f43f588160fd23c9c04108e6205405245e184f217823c7c27910c21fa4a0986328f13092c38092e68ed3436c87247579eb63db41d58e7e8dc7100c2a09087252d1b8610182308daf0dec69d46c58aea140c99f858683cf140c99f40538c3e092c0658e0d00a60c540f346c38906190a35fc0a1060623da232c46509591aee343887c8d3b14a42fc858b093e19aea0885b08ccf20643b7849f017e01da332c11b0f25198e292932485930b2474941c5824e0712330c127042a071232ec13b0322493c86e46598b9a2f1232bd35f19a9194e7db86388bfb00c417e83490cf117ae316824a861b0c3431945e190c21fa471886328a970f5c1e6453f8aee451a23dd4011f5e4b4c23d91f089ef1d4477844a58d8a1b0a251c3ff0b32015c4f743f585de0fd21f9cff31f8e0fcc783436b86d612862b086ec88c31c2c3878c8e889700bc0108156888b156c28b442786a225f2212c5d7194d0f4664485db19590ef66578c8b19850eee2e685cf27f90ede54285cd150d0ed61a885828743120428b4397a7ea0e5c701818d1a110e5e0c3818119e90db685885ee86a31bf438283cc869f127432943458ea6100c971434186de110219fcb530b9a2d4219ec61710c50c9e198839685eb444473742db86f24fe2161c40707410a8e1d8858d21c50a868a8919905e61ebc0dc429f881e0dfc0af85a726b509f69b8831d0d5e2742127c6fd25ce4b840de824e84db4d640d1424fa51217ba125c5030d55079e05b8107219106ee2878515020e02da0dac0b1091a14520ced35f0e85066e38186fb079505b6146861a82d3147c109885c82bb0d3c99e40bd83b24552054c4030889020e07e928280230ffc4f7400f8d9614ec355400d81ea502a002c4fd2555000e16d8d8300060cac6c082dd1b25000e007801101d6480c66e800500064c9c0418d7d0376516c6c14003800a480c05e8011022a000c6c5800d068a3622001c00f1aea480c29385250005020e0068d892406337428f85211b223654336819c801b003c6ba80112406147429585291b1a4c9c001cd9500063642002c083001e35d49018cdd000a060c4278d82800b003c6ba8005036a0044002800f1aea08246bb8083001a09249a04005810600146be80a9002203ac9018cdd00c20eda054c011001a02540498d7f1aee09b49a090cd085e02a2002c00f240633749958083001e35d400880eb24063374002877302d21eec6bc82032316174411b4005802203ac9018cdd00ea0574000800482d3109c6c1415d8022003c6ba82031af24c9c075920319ba0f4403e4005817a36040078d75002203ac06a920319ba018442e9165227e33fc3b687c5000a01f415184b7093a19142598d88817b51ac041c00f1b0a0044075920319ba51940dd8d7c80571914251400f801a05a40bc9489017a00ac6c4800d02d205e40b9817b002203ac06a920319ba020c0f38d8d022a1304127807d0eda17bc0074083817a3604195920319ba00ac6c4800d02d205e40b98083002203aca308756817b00340b48179017a1b8c6c240bd802200340b4817902e605ec1d280eb2406337405e8d7d066e4a2c6bd82d31b2502f6006816928fa05e2015c00d02d205e40b9808302f60e9400880eb01aa480c66e802b1b1a4c9c0898d79035a36041dd83b9077a0ed46be8d8524760cac10286450d7500ae6c7800d02d205e40b98083074a004407580d524063374265802b1b02043c6bc81ad05860ee41de83b51afa361491d8337040a1914332402ba406150c006816902e600441a9819b022900460b68d8902ba004429e833d1b2100469018cdd00564cac0b68d89002251946be815d0056) (q (ReplayFast.packedGroup 6 0x29c036806b1d260f8c161859905a609d4216842b08164d8c1c282e707fe0dcc03480cf13ba0bd446c88d113d62352067c019019e0b0c1b380b706e60b9c45e8069082a017c9b28de504c6353a20ac06d00d601a43d7426386724442053c2e700320f8c06782c306ce02dc037806b00d2017c05388db13b6262c747815f1d3a34246ce80351b121dbc40784811d3608ce2268472814f0b9c1f182c306e60d4c8c5841523521a1446c88c90b3e011c6fd88d1014e235413182328d0b0b9c8d4918b05860dcc1a9806d00d601a42d685a705ea011c4bc89d9085637ec4e980a713aa1a249b74415a316017c39688910ece10544ba88eb23ca26e220ac2e700320f8c06782c306ce02dc20a88b10d0a232237cc44d0c051a160358ea31bc23a6421581dd1e65105609b83e3058601ac03482f500da08ac2158415032113860358069072e10dc67d42e785ce0fa60a6918885cf06841f583a885870fa4161806d00d20fac17542c387d21384161806900da0b9c03784ef004a120c4da89f889c30fa4161806d00d20b9c175827507ae017c747894712ea46a477143e985861a148f883e908061a148438cf287d30b0c342854300de01ac03480230032138448589650df2055c46d839702760f5c16b805f1d1e33c44c589c507d2380450d8a230fda1d94368864919ee39440c38e048df30fac37c8e8e89c30b0c3428023003226b40ab81a111e613842c449ad858646244d683a903410b0e34282c307fe0f8c3a9908b08910b0e4e483e307fe1a140238cf309c247541614cf381c2033c96c856c8d0b478c34249c980da01a41f182ea936b201c0d046f981c2037c036806b00d20bac17186f90d221a2413a8a231426286c508885f20da26d44c58a250d9627246e749b580da01ac749840b136927263588ea90c1126d65068a248d0b38ac34288f31d1d264e45f858691e701a470191d3235201b4034805f2362251c4da88f312ea0f5c17189c9132609d43b448f38242221c3f8870f00be1d4c1bc82db02be1c744798cf3081602a28e9c75301be03741ff801107c6107422046859c561d4c01180190c2609441268684a35346a42d785a3119146a68e988c4935b008c00c89ac9c5738ac8b5c3e3034138ae71581a11c8f0ffc989839e9c57017c0d080dd019e01ac0348153029a095417a88c493531d4c201916a917b236c46c88df1c8e2352161c8d7135108e60a99313058508ce46d88bd2352236205dc239017608ca6fdc3a90ea6008c00c868525e133ce115824d0cba23ca1d4c06b00d20ea2678c06d19e638aa677cdfb19de33c28fdc51d093d39a601a8d609a03025c0498e68938b1a1c34489c493bb237c2d389dc99e301ac0348dfb1a02060467851f18ab606828f4c13711c5288623588d687d301b403483e8915b102451040a780de01a409188ad014d479e05d8076a3cb156c8f1c06f00d2120427551db882a3a8a8eac153080e161c382839ea3a7169c4da4e999d3201bc0368e1907563aae2c78f989d3301ac7558e990b1e3fba8e0c5d51a593aae037806d00d63aaa8dbc617093a18c44f6839a9d57386475551a98e2209728cac40b2329465e30b91faa32b01b4035936e9b1b12146c6518fa75a1c04970518987d646228c5c70f0e2225e28c4c06900d606a21f2c14d26260f928bcc6a50d560d2483543b38d1a0eca833c72120cd35de9c1857f1aed003680e90030a52400c79b90131d4e00346a750f3a2f243cc5dd4dc9860237228b6c09b0ace45b40e2517396562c3c2ee8b029cff1c3c73f516380ce14ac8b14475808a11d28b6c7070af715f42bd8032a2cf406c3678fcc88cf119c985514b8a421b3c2a6513f841e50da897c6130436182a894c61f1dda214a43ec68f10f93b762b586ea9ce31a6c1764cd7999232742ed8cd69ccb097c19882f29cbf18b417c86a691e323c41048203041e3b72478c8f10402082c73848f19cca397a202c40511e1339604e8ce4a247024c8cb511f8b1a1f2a88dc21f254544460768cf898032fcc609849d180143fe06880e50ad943ce5e785dd17613f6e7ed8ccca1db17642eb8c5ea1b718ac3168e6ea1af436c39450cb8d3640623e6c0f10f991e162908784a15742ac3e54075806e03d40c48074a187044c2b650bda20a31cc2d08a8080e7406c7b8900f1ffe01cc7cc50af9b2e479c4a750a58e0a15dc2bc9073058540fe8828a8d18ba16ac64b48258b7e20942c144e58a261394287503b85f218b49ed50358a064aaa819c4650cf540ae2bc81569f6f15e47564faba59a1c049764f6d8b9e2f027a1c5d1149d3c6e2e68a4c96272c4c2e78caa962b2c542e78cac9e1f173c6304cef830a33ba77dc5cf14613b4e7698ad29de3009c0ab4eed8d924aaa769c5cf17892ba62e88ae89d9f40d45e74ec38ba22b32756c0b302ad3a8619b83331f0d04be097949c9d0f103c8714e7f8e221c2c6024e79a6be3312737c141029600ca6a3c2011a8d0576088815c882f084c20b4e5b8a5252aa72cc4ff1d4139260788faa9c631c34a254e238406462a701c2511d5937de20193f29b2f148c9cd46dd82261b726cac7531e35364e3a9940c9b231d44859483f8a3a20fa6c7c3f120a518a631490ec9b1b187c88f4d8b81da3b3a1b7c36f240d362601a91a892d7162c4b5487787b221da1d6c727075919863a58df6843b) (ReplayFast.packedGroup 6 0x6bc4158e89081e34b42ea8dfd11121fec1fb81af10561fa41bf825f0b9e07541c78ba087cf1c4457d8bad21f6173c09b90f118d50ec61518bfd1702394c7d68a22859f31f45fa8ba5081e227469681af0f5a380a151cbe517221c441bc90fb1f5a2872150c1cd0472100c15189ad166e0f9c207825f175222747299041035e04dc1678b5684bf103c1bf87111bfa4a4c6968889110e1adc2ea87fb0fe245448cc83b1075e06bc106811f04be0a821f3cbad13121bc41f38b5a966f2ff45c090410de20f9c59b49ad880631f45fa8ba5081e22747298d2d035e04dc2ea81f7105609344d642a3985a2e4461990410de20f9c5a142a1905634b41fb85b91742410415042399d02388411c83ff0546103c57d85d1210e31d2151c3e51d320a8c2ba90f1028e3a6e2818c3885473a6c1bf87110fee34b444488870ff641b43f883f7054616e46294e9b8e221ca444d88890baa1fec1fb81af0b7220ac57885d1109e318274cca831bfa221c3f88b2918bd3a3e4448dfc9d132bdc0d98c669d0338844278bf09c4350ec0a98964847308e471048099012298a737c5d51c5715d49704e21909e289211ccbe50e2208e46164d1786ce282c70a40a98ea60934054423982a608e42c482751a2d37e63a98df89c2718941254e058d5e40d26c9c5b91abd245e1268969122e364a701ced918c537f639587f70e222ff26fdc6c70d9203a237cd02f204a3e847bb86f9204d14de36391df0a6e4aaa216c42d25550c8e2e783229aef0ffc97a4d2b8ba22e8a1d3c617074d25964b285829013169c613422d845a16844044d1788d64cc2684d0f118c5341e52d9405170133fe269858299ef174457b4cf395f228b42d68af299e349044394cef8e0a4d9a672c5d118e1338e2e88c7298df2bd4632c5d118d930a62a193fe97e32b542e88bf2944b2b8c2e88c2a94472b542e78bf0943b2b8c2e78c2894372bd42e78c629427085c0bb406f80de07ea4fecbab1492169c5cf49dd99fe4e9a4edcc6914ee169c62949d984f21b5a4eacd071e51274e5f28b431eba2e424e5cc6f0b9a31924dcc9b917550b9e20482e6939322e4309453f8e0214fa4e2c7010e0a40ca4dcc27916b126d610f916883eb07d40a482470b12143430949ad98da173463148cf806a233a46cc37111b1267e12986129317174457c4019803235da4c3c01924c9260e00c8ce492f300648b6457b803215ea4bac01921b5259600c90a4929700647374947803234aa0aec01902b9245e00c8a1c90470064411490b8032338a1b2c01906c9189e00c8626894b006425248f58032454a479c019261923b600c89ca802b006400a48eb80324f0246fc01925a5236e00c944291b300648f548d580323f721b0c01906c1234600c92b488f7006423d445b8032116a464c0191ed5231600c939c917b00649d848b980324c4245ac019275522c600c8e8091170064839487b80323b1a426c0191c25200600c933a8fab006498b47678032200235dc019257108fe00c823e8d0b006495b4669803249a22c8c01924d5155600c91f889df00648f740e9803203a2270c0190aa900ce00c803289a7006483044378d7629f2216d0a30cf5105694c85c687d3006405a92d1274e501c4cf81fa87cf09d418643a98c4a4fc21cec4030c6d0e1617786a686471744630430d86ce22b2178c055122d0b9e05a8322859f02d40fd42c38baa44920d0c5bb18a50386281904d0b8d037e00c866881bb006486740cfa17a40fa053c50325c2171c83b857d038501be9d281fc80db006404c803320c249c2035c1ed2436055a01fc03f060a096c05187d505e1011e00c814f27690096092817280474eec0b94019808e006401283e68033011c1f680470e9a1cdc37e858300d6011c1d48023003224c40ab406b808e1d348b5806b0b221cda035c0471c5645ac012874d07fe0e7437f88ec804b011c1f68025008e01a63a692ee804b01a4023874d004600640d08737004a1bf412689fc80d3011c1d483e90b222132012c0470e9a42fc00c802500d20b4c347844908020a62034c0470e9a0ffc88b4047808e029c037806900d601b48ea9343034101b60358047058601bc03482dd09dd01ae240804680bf1d4c86a4047814e100c84382c309a6011c74782c306e60b9c1a9805f11b223149c485a90daa21ec44590e511bd017e02f82c31aa6011c74785ad00d601b41e4897500da01ac8ed40a785ce029c06f80190046055c06e80df019e0b9c05382c306ce22d445c81a1236237ec4c488d081bf006401182e7014e055c06f93052361037e06783d723160b0c21b801900460b9c053815701c2037c4bc40e180d601a406f88f512960b6c09d8cee81bf169c27040cf8032008c17380a702ae0b0c1b3806b11b6242c4ed89650276033c06f82dd07ae3a3c361898b272e37f206fc2e711b603760358069072d033e16182cf242e4dd2053c2c305ce01ac1ff83e3014e00441d182d3019e236c4ed898b26ea057c21591951d61033e16183e307fe029c1d182d300da01bc97588cb01ba4a8c13a8d170022462c067842b1fe646544c1919b130d033e161836705ce0d4c9ba8e89116a234446a8617061a3b940ee8e20814f0f8c161837301c2037c036806b014e0e14749859926c6102c13a82d30d9610540679020882b0b0c1b98a23142628945068a1a819f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x460220ec227252e039c20e5167813e14428aecd4b097a3ffa321c6910c853e2e7c5872a95134ca430645af8b5e168c5444e8b8116156c745515384ea0c2a5f5cbeb21e1158e8a280b70ac6184a157c2af21953a2e96f84eb0d123a2a46fd42111c64bb40a0814b11bd452e8cf8be6a22f103c6e7511191c6122ca0f8297130d3db67b68ace9a5734ac5624b37a842507c59b92cca21f508424592cd235e2cda86dcce909d518f633f863c9adb0d4c6b650d584ea191a867d17d04ea3eaa852c2ef22a141ee0a8814511bd3d5e47192ed02a20514a1088de88b74e9c22d939493bb27744564ecd865a279272ec67f221d1ba635786e88aaf155c3764d719d9a05dc0cb8d3d042e39746b881891ead41ce86e90eb1ef5282e13a831d064a417c50550619dc6379c13a91e8a0a312c4826c4630b01164e34585929dbb1d3c76e503f81fe452a0f8c0ed03e12bfe07e8afe92cb383c4b243c1843e071a097c3c1025d1d76032875ca0671504a454785865e1e122efc20d0bbd0b6e38882da8d7f0d4c35f4665831a1992164c3d7059140be07d91ce8107081c0415027a7b2513a67cc33919f1242ea10890aa04b281c0ba85790b0d3ab623686190c6127169208eac90971bf44e24369815a0da2202c40510960554382927111793d767ae85809233024448c4c159816173460a4ed981ba16045788583028e11f476c4b1ba84e17342e78b1a9fbb0a3c02c83a29fb717347d2c5d116112b6e56d85cf18113e8655985cf1689222e4dc888b07453dde55885d116753dae03e851b24a103761f183ff0e0a15e42bb80dc9ebb121c23c89b919fd3c561b382ec97d704dc5f54c91a3fe3242789ca990ba228ba136c40307d609141364ee582ea281c2bc85828ffb06ac3fe949c9db322f406e4ecb8ea6469a763c12710e51da620083670ed13ad6387871118051ff60d68125035519d633a867309aa1ff2758c4871aef015c2c44c9389a6324c0ab803308f2261a649c58315b2252a373ceb51aed0f461e885d91925101e2ae84811bfe145c674905084cb0dcc17682eb04ca0d34373414f880e4a441d1814f11793aa62038047117a0e7a628cc350b4e29a20c8c727032122064408c509d3b1c2c3a242b381a60acc9a34e99824a4fda30ec61d26c2116483d4643890a160432185771d1f15e4740447b9226051423d4e8b99d2143a740c293050600ca6fac4430c1e16443094d6f88320f22276c8b11d0213b220fc41f246d111e17a93791bea35bc76584471e253a261ec841b02de0f22740cce90a21227644e8afa8acb352c71f81891e6513dea0484f702ba0d022a9c5650aa603a21b5c74f06d52596878896511ad380e2e88aca99d733a46754dfd88f223126fcc48125bd37be2018fa49aef3f6c6554ce3905614e46714d5f9a320f22683c23d08851b9e3a886e699e709c43544ce38aea4cfa1dcc3b9079d2fc6068922697cb2bc4019458589a623aa2b4c04b0b09155e2ab856901d10ee61c083b902e604941cf49b982aa26e25a8c45920e92d0e59b85830b0211f44a54b378aee134c4a5848d0b112c162f782210b912bc68f6858289431d3c2504ae38b5e317a55ad28103552a6e54d8c990b5a2a3a54dc59f26052a2e2e88b04944b14c4232499f89c2267c07441c9824e072250ec49302b2166a4fecd190b051eae1ea87aa93b7121c96a49d393a632542d38a9a93a716b42cf8a8a9373051c019499184a60f5c1b8843e92cb11e44a54809828a261a3d6d167201d1e961f589168ed30fac6fc4763900e31b20fac1f503222fec3b48af919c62be4618837f190a103c38b8c7b0b9e31a412f8d9115022d6462e815f1aee2eac8ae8f1486471b0497d41918ed207d43a8896503221e943b18a2506460a8c87887e7026e174497792a08ec71e940fa876912ca06443b187ad081e173c40482a304be43c43f3813721ba35dc4fe4809a38236544ed47ad943a097c40447a583ea1da44b281910ec62bd457187a515e633cc1f28ac51b222ad478a85cd0fce0a8c57847a5881e47043d24763a1ca222444387fb0f5a264420783f7054606cc701876307ca29dc14f8c52932330b45128d911aee274a3d6d0e5110e2b8c6af85d50f4a0a8c6f747a59b2a28b414f8aee832325940fa876915f622740c88c5f0b4e288c54141919372102c57d8c5f166e31ac12f90f1150604dc4c8815f0f4a1eb40c84b378b9e2bea4c8c7e91c0226445d649b998662bec4dc8a2384a23b9a4dccc5f06fe2a0c38e815f0fe61fa43fd8e0107ee2eb40d781b318d620ac1f189ad9d163a8a4c8c3ff26d125963b48bf103ea1da474787e915aa2f943a88a2304be4bbc683489d8ba231d23d6c22b1dcd1da69ef81f48ec7103c87288890ff62e843b48f5d249209d45a882ef06dd0f9e6bd85d90bba31521d8c409241d08e62ea899083eb08e46428bfb186207d457c85cf18d21744639825f15023174150c15f06fe103c1d8871c83eb08e463d8bfb190a0a845d58c3103ea31a415187e7233e09d418689b88547103c83691850546438a0dbc15f036d0ec63f987630ff60a8e2ea82a307ed07d6618837f081e1734639875303ea2a0462e82cf82be17743b142a184720a82151c1af10550a860a989c712c9097e2ba8d95104a4b9a11cc2a104720a8c16783b106fe0f9c2078dfd1a5a22242ea87fb07ee) (ReplayFast.packedGroup 6 0x4e623eecab320822b0a1c2c7f711121fec94991510d5e0e123e0c7f71112213c3a987fb0fd21f042e78b350fba43744c4813703aa46645ced0f11f411f763fb8887173a1f745df82a317351f763fb888720da223c3b287dc973b2e741518f6c966b1fdc443906d1aca262459e83a7166935965c68b85171639bc71b47c1909e2b04317904f22fa26243e08fe51aca2aca827cacd158635945674ac19562410456042399dd208e27f2cabd11ca08e62b08f4f0d5e094c11c8dd084a7090c1294fdf8d0613da4b2c5751afa25927eec62511d53f6e30b942e9fab26245bb43238d060c8a48ec69712391f7684c87dd1c6d3eee30b904e9f1b1a248bf4e7984a20fac3a9808b1cf10fa620483e88aef15dc93849798e0a25e24e1c6d9138501b6028806c9ec303f48d9406b80a201aa073c0e7225133c667890f09eb30fac12c4ae38d5e4a4a2d3cae30b4e168c5414ae395c62a3a1e9c24508910ade15b83d29e9315d497e929d028d3d16380907b0b0d3ca61eb83409d8b15d4762406f803a05440374f1f8bde4f542a086ea9e2b0f5c17142a984a20aa2764c3d9087e06647494ec5a04e051a260c5e7202e3ffc8078d4b09820f9a75cc22510553aa611e878a9d2b1d4c307843f044e17c23dfc7530f7e184c897825384a6129273cc31f0c1d39962ea8d949c8f14d42a092f69be737cc2d491a49c43140c9d688530a82039420a4df39762168c5d141a9835a06a410b81789bdb140c9d68853052237a629a84e49bbb44848b78e64885b18942164dd789fa03a2628cce9293e1aa2288c51109f603a22d6c5ad18a1370e6e1860a9627138430945ad8b5a167c5324b0d9fb62c4a2e4c5d10b9a2c32289c8b90a2513fe2bd84ff0b92170c9c581e927aa144a6e9d3d31909370e9ae84f09af30334046464d893a1932676c2ad05620f8a453cdc31bba33b46e98da3114e37a26afc03905791cd630a92d6888f179c22342ab81be0aaa304ca0d0e6a18226a0cdfb0d4d34c630a8aac9a4f15044294d15a1b6143a3fcc70b0ff245423c4c2ef035e1e22670c50326a512f66938f291eb23c7c7a48f4519c212f467c4d1181a60a44679481780b2014422246738c4a1a9c68586728e6737ec35246e58b061bf440b466f809e161a1c1c38319d912be99c918d0dc900c639984af006219ba06cc62d01b124e649c858299a7184c665c60f0a663256283885293db1274470c5a51ffd0c7e82d8e1c85570c7c019400f8d42003c1558272917b32542c140d981be036404e8f7c8ce323842bd85c48c9b185c32689ed0c6518ae34386708bfb18ac18fc5fd063d0a4606980d50d95036606f869f01b20a42337c62b11790f461e8866e955b1aac7c086a495572aac5548aad154928fe5208a43147e28345234c958e0250b42694ad98dce32ec2e68ccc951b057c65249d59462174454e44af895e48bc39980e719e526e63418fbb24661b047b048bda76e1a92445c4b509d503761f280dc87ff18ac18f43e385fa3ec21dcc2111e0903761f180dd1c8d0e566af843e852318ac7be90a70d9503761f180dd07720a441ca8069090243bc66986fd0e0215dc06d9367096a0b048fa431f8a021aaa140c1ed0a29051e8e485c481bb0c7c148828107c601a41ff80dd028e2b6444546ad9996174458f41839a9e3cdc0c18ea687a30f4465f85d7194519be1e88cd08caf4d7c32b8e790bae32a2148c3e305210a56889843e829f053c14282951d5119b62a286008747470c06f439f844237ea1c1cded1be50d2e7ea8e951f1a275444c43198a1a43fc6eb403f83a200fa0aac1551a290ace33487be851f3b149918d10851335047f284c11fbd01a671083e300d1055676484c71d7101a61f283ff00d234c40668cd280d30ffc96c83ff00d23f740aa859921820c7c23e88bc82ab01a41408155063e004442789b882ab0ffc03482811fba11f41cf406980d20a241ff828f0b3243041d182ed05d20c7c382838302aa0d8c1cf866f05710a3e03483e507fe0a3c140831905660d2c336809f01ba16021a5c2eb22ba35e41a58753192919b6175866d01321452336c011028e0ffc06e839f01be11a433686a4856701a418c82eb05020a3c14483e507fe50fc159831f01ba0e7c337c5010c4a11a4337866d20d61ab218cc281051e0ffc18c809f0a020e7a18cc3190a290a261448f1480d301a4148c599151901a603483e5052243b45464ded899613046f64df1884a37c227bc4f71a353fc67f88d3487730ad41dc50ed8d360b041dc4a8d863e334a067ca8d019d32561e5843e873f22f41cf49b988fa470c4dc4a8da20a2a320c3cf99030e3a120f7c1ef1929422e0c88a809be33ffc6f88d4a9fe33e4c2608f969f63003c3534f8186920bf27bec6a70d52027c06f4d339a663e042608f7c8cdb19b499c4e07a11646d227bce0709ed3ea67ad8dcd060a3e1a69ccd391f5213047d843ab9fe23a941d58f9a9af74ce423443cb81a6038c12a43b987fe0e0439183cb08360e0439183b887cf0f9c6bd90ed18e94576175834b08813b668098d4f098e3fe2698d333011a05541d14a8d9a6216ac2ce8a8c9a632a742d28c9699a70ffc76c4425884a352425f8d44884b130c69843bd884a0ef256ec5d115b90e7e4dc839e992b45747fb4c8b82be305a1decc9519a617741de4425991610941de516981ce)) (q (ReplayFast.packedGroup 6 0x1e2a0a1c14308b511f615a8723087e27449bf944688d351cc1ac405d8166052c246805c888b11f433c85011af50ffe1ff847d0a020c5428a43b9a7ce508c074438586ce102406f8e151bee0c7423481ed0a0a1e2c3ea843e870702bc1458085090e054402e4361805a0e1c15693c8869737f446a4319a1de40ac98242fb81ba12048779305088a3a2c7db42dd88fa140428742cba37e01f2157c89f0fd21fec3fa428985f20b9a137c551192909a638080df037e4b9a127cd270d4908a62808032829f4fa4a038501029d06f606e800c801f13f429a850e801b08e400793df100e08e400780b5156e2224430800d047a09240de846b0902470c90b8489115a0bdc13a80e90c6a36ac27e86150a6a1a920dec239001a092411e800f280e4e9c9f4852f11ea0d8417b8488801b08e400780b5284a100ca1e92d10156426c0a28e1f037a120423e857f006641e406f82f91cbe12248d682e70d5614ec36e908d0872023413486bd0caa12b400641bd8472003c9688145080602aca1e94070a0200cc17c8aec82b73cdc6a781831d4e379410188ce801f08e420192d90472003c1248245049a08f4201862f1166056c240847d091a02340de873f242e10bc21d872702ee441489982af118906f611c800f049a056c246847d090222cc1248245047a100c09b814503c615fc019873f01be4b9c217843b15ba196406f826f220a37ec9e2415b8b1222cc11c800f049a2adc4448249047a04dc0a2815103da037c15585151c1a145c47a865905f63df43578288801f003c3a99077047102ae0a892ac801f08e4a1e84030bfa2adc444800f03fa07dc0559301045218940ad84810a164aac35586af1bf641d46858221037a160c37e8677271e4414947824f19f6496c6e842899ba243cc3c78fe316ba0e145a3424f95723fd43c79064845308e4201800f03ee07f455b888910c24b64393872502b611ac2858b1722f2214c07293d882b71624007c5fd077208e4a1e862f029205140a88a0701be003c1a584810afe44140c8815b0a06093c8bc415b81be100c96c81cd0bce0c640fc80d101ca08a404684ad03d2056c1c184c105960b5c16e8d391a66456c14441f98806442c0fc90d10a161cca1a5c5fd047250f40a881450066003c31480df0292281c09b8403156e223c3b292d90772160437e85750bce196425e822903d2145c2a190ff06960ea426d8672897b100c96c943d27b207e48688685150e506a1a5c6af1ba21b441de40e3a21622c4a0d8684801f17f411c943d02a2051401980df0292281c09b840325b20ee40e687270c5e09bc2ba85e70cb212f42bf800f01c603941148fb10d9612d40f48d0b266a0d2a25ec5ad1ca645c21a5d02d278a3e0c34d82dd05c212dc4538d590df212f407791550695003e11c840325b204dc0a28151287a037c2fe803304de15d432c8705156e222443093d903f24344543850f09fa03a417d8f7d0d5e003c6e8827514220f42137c7270e4a2adc443888922f209bc2818f7d0cb21abc6e890f30f1e2ac21dcc3b9081608e4a1e840322d2444c20e841f026e251c96c8ac3156e22243f487fb0cb234b4879878f0fea2d745a34659955e2ae47278658883f07dc4da93d90b050ee658a840b0472100c8b492d90bfa107c91084b5156e0ee443d8d0b219a46741a3826703f209c42848073153627bc4e9487b8d521a9c380862d1d6621ea58ac239080605240fb89b5204d2b860448ae08773221c3f888890772294c5c58bb516522e6a1dcc7fb0fd21e3c3fa8b48841b08341dc8e62841b08241068ea4956f1fdc397872b0e222ada576c36709112b8605583710abe0452558cb5d15612b762f69193282d2b0e28193ad037a37ec42941bd8a0606f42e34a878a121aac55686a505f614d46fd86ca87a7100c1f583d28feb42ec54387f495733f545e74aaf955e2e3a1c6c38d22052ade60c859f18091cd639a8ac2956718941c2439f8c2e361211cc0dd04722acc40384011d9e1cfc1cf86f104ea50e458d85d10aea140c97392e1189208841d3836919a237ec955439f92222bb4570917d04ea0e9c1b48b25163618942ba92e725c20e7c9d643fb85de0fea559cab3047226245a08abf0e22392c2e7813721e22db2559c2391ac61cac4448ed310c215d428186c5187211ac0168d310c612ac65b88b3b16be3f6c5b24aaf93122d024bfc40b21cd213e40591dc86ab1abc7a7423981ba08e43fb88890ff6213c1aa8fe9131245f413a87c108020d9c18e90a515cd1f063e085cd0b9e2ae23e0cb650ba22ada1aac84f0f8208e43fb888f0eca22243fd87e9155e0bfc2008c151fd21bc413a897f156209f41778ae721764b1c0ea83550b9a2b5a4bfc7f7110e41b4447876510ca185c84c8dcf0d6238dc1cd85f5213e084c033897f1d992ac656e8b14955f3ddc8208fe8909f1fdc4448861109d1f763128ac08f8303741918751216608e4557898906e61f042e885cf16ca15d43ee4aaf8fee22244308fe9109f15d456187350d891f763a892e725c2088478f47c184721fdc44388890ff62ae455d8ab1155e185c7bd85cd0ade2adc97381af23322aca11cc80704721fdc444884f0fd21f0431287dd0b9e2cd41c28b3921ba262409b8b9c96732b045ca4b35966a26245608b38966b2e14560c57515851f7656083850fb92b0e9d692e10d5e) (q (ReplayFast.packedGroup 6 0xb7c0468f371bca007c00e804b219a05cc7219377255e3a9a01cc06500720f5c3a989610836106422489a9022a0acc76e810d1c4e4ca42ba815d034a43346b49032834b0f5c37b824a82bb15d43144115a51e1a6c9a38f9d05ca03541488313096640847e388cd135e21ba032c039083610641eb83a5022a0dcc46c869b0a323e741748d4f1e6e019499b80f51f8e025489083310f8a459410182011d4e355478341158ea6258422482e305d60c4c34d82b30ad6389c08a93290bd6340a01cc3d70ea6258420d84191062342c01c928f058a0b3415f815d06ea0aca0aecde51e6e3f1c0ae8fd11d4e3dcc19480630406453201cc3d70ea625846858831055a106c20c840b0be600e40d290d9056500e616382bb1e6e353c75381831ee603d401c82030999069634d82ed030609d468188cd147d03c607080750ea6108a070c0750ea643a41eb83a5258a038421f837306c6184c30784ef0aaa08944e883c905920bd434d8d0b1e6e353c783815d1fe63a9c7e380f5023e44fa070c07507ae090c0708723056a27449bf817281c301d4121899107ae0384856808d003a05cc1da40e180ea090c3a983d7258a0d1487481a506e610d434d8ff301e2236428c836311724bdc070882504163c1a0d2c75307ae4b144c881a507920b8c0b9802d003a0a620d2c3d7055a0ac40748e47034a15647a741a58d360bb414c89f91aed057628c84b30d96400c295902081e30f241748d5702e503866a78061202603e468582bb1f8e3dcc04a8333034a00e43b882bd2942400c9a58ed880eb43a41eb80cf00ea073420180e1083603c486586450e460ad41b0815d05fa4a3c0fe8151011a14fc1b882d927dd0bf61eb8f33061e3e646a582fd01ea0d9c9e788d91f861464193430f840608047518d551e050bf620183a509fe4f0a0aec3d71f3210641d2842b1f9a0cac15387c50fc60574947941927dd05767cc8fcd0656352c17180f706b20bfc99a8d031ec903c61eb83730ea241e43a8841e81c30f5c23e8f75219501d687480cf07ae0e9403a928f1bc2038420c841b25ca3ccc07780f10c8a1c8c15a83611f32057417f83671f9a0cac234415d87ae0e9417e8fc310da1f143f18e491aea3f32078c0cf25ca3ccc9478de121961d441b992dd1a363c7c80b82071f9a00c41c28fff021a019c29493e5059a0b647cc8f7106564532070c3d7019e4a3c6f0847d21961b341b98fcd087e03c484b815d00c63a8a03ad0e9019e0f5c6a5806100ea432c366875106e63f3407b815d0832106c18789611e3e00c4070855309810c3e06790b106da0954259811119e213020aecfcd074a3fbc21f832d21620db41af84b3202e1f7c3f28fff0426200c9a28529082e40249a6901b0d423f0a03ac3d7074a1c8c15a836108fa106c03a8fc3219a0c3c312836726ce008c216870522364f0c35090330cb605742e584c080eb11f420d83d7056a3e646a583a522421f1489d87e30eda201479980751c7e16b401292e902ae21cc0288446900b478412a81031f9a39246f0447d87ae0ad47cc872306c219141d28fef13a211f48eb8d5506ce4f3c3e38f03100a3f0a2b4c08d086615a2320c5e71c364de46a68f351e0a348c72046238c46233c2c044ff9aaa13fa311c623050e1902467c701091e134a2b3cd6d0acd182e29c86108be3156c305912f128e17c2159c0e90ab20acc713466d8c3e37b2310d0990bea38da0fcc75106e6106420d81f887c733b46b783e286af1a2c7d783730ea20d5c3108f628c3b3ebc30e46218c3e270a30ec6211296244a2f1c61f1cba111630f848b11be46bc14984d3130e11144a545678b524394448885b113625fc33645578e4619fc15a861d24f114562bb8fab1d1e4b32288c61f2759141614c89f91f4d13fe01281f689f71b9c49644ab8e461452252c56727b10e1e382838707122bc42c1834b02ad107e46a840308921104124841907090f3606a84fd1bd233ca070c50325c2171c37e87051aaa03841e643ff9e1628421c2c0e9094a3bd467941f98d2e155a071c11126d902ae20c841b085e02ac20192d9119e107c240814501c502ae20180ab0e460ad43128d8726ce442c3828387116a1a140fb82ab03f20ffc255838484ff0e1c13f44a793b60d841a544798a0a11e425344158bc613ec20a4147890215d427f82ad0792106420d88b1028e3d240f48ae10a211b962ba8d7d0dc9104e208841313c9251e06a84fd0aa2139206cc0d90e4923fe982881706312356201841b1a0d233e34d80cf0dca0d8431686fd0e4a179c32b905881b34b9c0df80d88c9b09e432648cb8e0233ba462cd551d7219ca27fd2fd0aea3acc0a284ff0065222e28094068dcb15dc462848d02a2162229fc53f0e460d8415a86e5111616042d693c90066116446548a78d120ad4391801d010a121c9e482e90e0a3e9a2d6c389024a16b2445c01d15e21c149e440af8e460ad4057487b96b609e45d647f5a2ea4e4a3c5c50322f1098e68f8dbb1e323cec1318f408e674d542c0427f84fe40ea392d2e1275a092c9738bf10442260a37ccdd319b519de344943e8ce715d40a3424fa5c2140c127465992b617344a946299aaa4b9a2d6c2b51ebd14ee02b82988a6b13f467945159ebe04949e444bd81aa157c44540af8d0623fa040d3cb046501be057806e80bb020402e445b8486) (ReplayFast.packedGroup 6 0xb9615d8c2f057f0fb4641837b057e1d2c9a78bf90152103c38e87f30fd2437409b8938857f31c41bd8c83057e2fe4054840f036d0afe9a78c71073a33da15dc0dd17510ade63c8c83175241045ab830d04ea4dac61740a985760afc62b93ed05ca0e741728c5b18be317415b8c590fee221c836888f0eca1ac4837840b24260974310835301523152172cc5b18be0afc62b838b056e3164172895f06ce0a346b990b313fe1d4c62e8e4d11c617541f388df13890b9657782b7057e315c2e7866d18a50afe613837b056e18bc62f921318b226dc4d982bf18ba07d4395936b208222244478275169e0f5c3fd876508020b2462d8f7507ea0dba164ce4d0d621b448378413213d0afe613837b056e31649c282791d222d3a15ec3ed0d2a13da15bd29f056d0aee06e8b9e856f317c15e8c5b05760bfc15b86af136e26cc62e870b213e41bc6e8872b065a084c447876513ca1b4215ec6c1056d0aee15d8c57057e06f415e42bf969e03745cf82bb18ae317c82083df18b90aee2ab82bb057b4a7c62e42bb97de0adc3578ebf01ba186c5cf82751e221f9c8368c5f0e8a103c61342b7856e317406e8b9f05762d3c15e898918ad0af686f8457056e31745f78c5f184e0bbc3fc42bb82da0adc62e81910e460ad421642b78c4a18ac85192aa85671c1437e82b6852f006c6bc4287852e0a1c019428b80ce025c291916484cf0cac24b422384460092124c0af037908367598fdc8417099c06e829883fb1fd471b40e7a4aa039c99a41f98c4a35020eecddb10d1069632d933882bb146c44b415b90161e620a3d1432272165429494450e61045625984b101aa47ca055c397042e3f4a042ce351c6500fe1f3803e80ff049417a407581264c82032c51500470f5c011807507ae008c01c891700ca021418c406587ae00e401182b50562245c03f87530156106c58984e1133e4ba40358dc319c601942f840ab856a0f5c48b807f089602ac16384811cd902ae4c883d7122e01fc3a992c520720ac422d84e1074101fe2c185890dfa15e42438361192500e60118039010a0f5c03f84a9056a22d4255815080ff008c01c83d700fe0b1403a407f822a01fc1eb802300721ce40c1915f05ca09d40a883950836009409b84a70e12051c1eb85e701561cac0fc901c81570f5c055411580fe0f5c01180390e72060c8af82e504ea05441ca841b004a1bdc042815725d24e0c33987090bce3ff43958115203901fe1eb80230072054404282ad05620afc269807f077e0f14383834b0112106c07483cd0802057418e407f87ae10fc68c82bf00fe0ab44b883d727ba0f8a0a8c08519fe0ab4070c1830b0500e601183d700721c8c15a86770d120d841b382e9114e0a6201cc02300720f5c03ac18321dd00fe6a68f351f36407c80080f519f100e6070803905760b1c15683670046342c03a836306e20d9c81c803f0836069201fc37106ce40e425b83d702a200fc4628f3702b607746f2403f87ae07247f98f371a9e3f1c7b98de51e0e03d401f41a5890213b20a8c37307ae42c468c908d27ba1a9a078d38d1489038601c802307ae038420d8421085620c40a880f081c300e401183d701c2100c90b815183ee12944be40e180720b1c01180e121e20f5c2f38f371a9e4074721818926f103861b183d72162526c213403980461ce41eb80e105d61a5c17182750072106c20c840b096e060c2c18137004a05440d28147074a179c0fe93a9075a1cac0fcc8af21e50696012929d049207b433980e90bce146410681a50cae0f4487983ad1efe324437390d7189906966a68f9b1f9e378c19580f70122498a0a8c02504ea102c1d292e9218a19cc1e785e702a21c240fe93a90e560456838811483071bf44654151881642c412a81c7244204447fe85e7075a1cac4448861022a3f3c808901f1e0a34b43678880822b0f4408a8a11192104561c684fa81c30ab4011811500ea0f5c07081150072008c0fc8831078a0efc156841b0832112c974815105da14ec20081a5062a3cdc6a78f070306263c6f241fd8bce195c47c8aaa834b0c8462893b282a30b040a884011c2a0c7402884d30e0e057635188b12461054668594351f61045601c83d701c220c420d8115080607dc2528582822b0f5c078d0f1038e1902070c42f007101d60a8834a80cb0b0470a403987ae10fc01c91bb13fa0f2201cc3d7004600e49ee8351056201941a0807512fa038417680f1062a3ec2078c03901ca0f5c754843f06a20bfc4be844b096a343410d81ff09023fe47f98fd11a9e400c80e8de5008203dc1968529228103861eb843f058201fe0358e1480eb008c032840107ae00e49ee835105620ab421f807505da0a2c03f80e1049205140748479214d03868588e0709e101fe1eb8039084d01d616085831c2a07b485886ba80cb0f5c01c93dd06a20ab428282ed0d2e33b201cc3d7087e085c0b981311a3225f2011c3d701c2106c01c82b500ca008c1b882df011a007401081730dee451a011c06501c20f5c01c8075056a106c0118f5f117e0f5c4d4807f0ad24d1a03fc38900fe22d40ab92f880471c8c312802280cb0f5c01c80750ea603c4070841b00ca10846fa406587ae1d4c4b0872306c20ad4a1f82e305323e1400e805702e6264a01cc0e1083601d43a990e907ae0e94078896100ca4a3c01c837105a2)))) (q (q (ReplayFast.packedGroup 6 0x47720e9d3950aaa170a0d1c1a3028a074c30f848f28420a1c144803283a711fc44541a3a84244420cdc0df049d065e2ba8e9a82ab154c6d940d981b22c8c0cb8155197a03640cd4155989e03745ed80d902aa308c65081a304be2aa20d1cb231c021f9c3f88b29081e336a06cd0fd199e173465e93df01b1055601481a320ee05520d1cccf02aa1d442e68cbd01b315d475980d882ab03740aa419b8b9e2c8a0aacbdb1646055455485cf197a097c0cbc5d1199d05561c58a1f02f6019206dc34d20be3ec2017c4b7022a4d2c258918d005e05d414740bf82f612dc05f8115269612c48c6802f02ea055205fc17b1d7a284c0cb8d3d1e9639540c48d6680fb15746ff848119d501d638691971e49007e00f910c80e70dcc1b183eb03a602fc16f82c501b624f403985410dc6455c46c83450dfa4e2c2f3407380ea02fc16f837306c60fac12284b700fa404c1f5807505be036c80184bf00ea0dcc1b183eb048a12dc03e82c500e6036e1f5819a817f02fc03a83eb06e60d8c12284b71be201f6299807d068a430a03ac24507d60dc41b1837300ea1554299807d068a424c045905b0d0901f611380db0b2101d603e8075048a0fac68e82df1e6d01f603a83eb00fa068c6a280bf927a02fa0d1c07d05be0fac801819b8a7a066c113893d11b1066e29e82450806066a03ec07d00ea0fac1b98453034608ec131c26305be0b141688f731f3a180c81042639aa219246a782c71a6908ee1b983eb00fa068c249807502f60734775881d103e1eec89380bb047617fc6a585ff058a01ce16880728477352480a82c505a23e5c9a88f6e83474b243228eeb103220b444140bf848a0fac29e905b11b101f603a81d307d649da03ac1d3048a0fac0bd81cd053201f43b987bb034602ec03a90070bfe402203ac17b07d60914154829900fa1dcc3dd81cd034602ec2f9822f040208143b6880b227601d41b380bf0bce16dc6cb40bf8be601c41f580bf074a17bc29e8fed1dfa0f0c1e385bf1eaa3e4c8908fbc834705ec1f5824505520a6403e876f0ef6073498d81a30476150446c80991b7108ee12283eb1e71068e0e6817b07d60914154829900fa1dbc3bd931b03463cb46dc853d013223620d1c24507d633e478b82c71e6d02fe92f826c80eb0aa40e9824500ea02fc07a80ed01f23d346e0809911b214f42a08f471ea6114c0d18d051031068e98a8f1d058e3d4203ac24507d601c40d182a902f607341b8807d0ede1dec03a823b04c6026c0f488d90cd20a2c29e931b1b7a33e46da82c71b89098e11d807502f601f43b7877b0eda074c12281cd06ce0d8c15f86e305ca0bb4138826285db4c6c6d442718516018410492bb066a09c498d8db685cb09141f58f2e857f08ec0bd807d0eee20f43b687a9048a0aa40e981cd0132236428c853d057e3d347708e750a8e082491542bf87d609140bd807d0eda202c18b8f2c847705ec03e87730f760fac0e6822f1c460804731817b00fa1dcc3dd81cd1c4601d43b7877b048a0fac03881a305520dc404d81e911b219a429e931b1b4e368467c8d9b058e369203ac17b00fa1dcc3dd876f0ef60fac038824503460aa40e6837106c60d1446d853d0a8201d447881e90476388c102931b1b3d08ee11d820f04c74c6c6cc423b80e2098c1638f3e80eb0fac1b182a906e20d1412288db0a8214f428c817b00fa1dcc3dd876f0ef61db440580710346074c0e6822f00ea07a4145823b1e7a0c5c79d428ba636371a11dc061067621d495d8dbe80eb05ec03e87730f76073411783eb06c60aa41b88345048a236c2a0853d0ee201840e9823b00ea0b1c79f828b1a0239dc9908e7c855301c412283eb20b50a2e03e87730f7608bc3b687a922861dc47968f2f1db60a2c89e840d263908ee11d829981ea03e4798423b80fa1dcc3b887bb045e3cac19b88991cea0a2c73941d3848a0fac201809f0a722364113819b868a08ec221407580ea03d407c8f1c80eb018403e87730ee21eec1178f191e3a3b5403a8f20801b30940068c1c82df16dc2f340db8136036c34240d79b1a508406e80650aae5084222402981ba05bc032816f01ae1d4c06e801b004e25a4a1081570052074c774819a83a71004a19419b81ae106406d809f013a499c67940298132006c04e802901360f5c06e837306ce1084215829903a6240c48488e911ca244413c904126ee27ac4878687120d05be06b84190ed205bc06d809f013a50a4679416f81ae106c12887530832272206bc75307ae264496280d704a20aa41b9836303360afc0b788d905ca33cc47a860a85cb00542a086108337037404d8029013a006c04c809f28421aac14c819b058e0fcc9bb892081af0f5c06e80650052009c04f80d702e64f7455642bf87ae3a4c9ee89d119d90aee50589ea856f320c15d8af7057e320403482b700d22ea415f8c810fee22243f482e504ea467c61742e580d22ea415f8c81185e47a472942bb85760b9463c848b0b9e235c63342e99cae42ea172c5d118e20afc6408989100e2d5a15fcc2f05ca29fc03482bf17510b96172927f15ed0b9667282e518f201a49a78ba917f20de417493071b1e1bf463f876916ae09e450888690fde24942c142e992622bdc0348ba9269e2fe41bc82e914fe38043f387f10e3a02a2174cc8321d22fe42078c2e85cb1a3c17283ef14fd) (ReplayFast.packedGroup 6 0x37340bd8001011a3e74075c4df1f3212647c940d58a42147c7cf88d11f35006600c80d51c4a062c7cc40d582f604bc69a800100960234240812502f6088c8e2817481a716040c1922281a3203c1194025831a3e6200ccf99030a3a12003c8450b6100060128dcd1f32001c69a81031e2e063c08891b900323e5c0128dcd1f32001c69a81031e2e063c2ff800101d61dcc3dd80d102663e3a068c0d5252e1d4c30940cd89ae3e72012c0071a6a3e640688101020a3e4406680d50002034c0128f1710023e240038d351f32044400c8f971b164c3c3b687770606202c41e8f870a923e7c35094991f29041606680d50002034c0128f1710023e240038d350222041498782ff060e0c0c7ad8f8700b6082c31d8f9c820f146c7ca4105800e34d47cc80d1020305ec0c3818d053100960038d35006a3e64000811100323e5c2ff91310ede1ddc3bd883d022200647cb80eb01a21e4405285471c4a146c08340079f32000408880191f2e03ac06881010212373478b85ff004a3e4400381cd03b207447128eef053a07147ca85b70a36213c3cc40078202373400c8f97004a3e440038f9302163e240888d290f0620f49298f9f1f3a137c0d24025800e0bf47c9400780323e5c28e81091e2e04046e68f99000204440688aff107220dc8b0882d0ef61e447128105000e127c2c78e85032a0092082c1011b9a042478b87911c4a03ac06880a5020a07340e885b7038a3bba082c0eb01a21e440528d970219020ea4c8f870d423e52000c0191f2e3e6c00085f71f3100067cd80011f2604146e680831e2e042416840838122019c00c8f970a3e04440758083021e00647cb851f022204b469a810b1f120ca47c382eb107220dc8b0882d0d423e54229894f0cc613e42ca8eef0b6e072c742412d80323e5c28f811101d605ac01a81110ee20c3a087cf9f025a3e240858d35021e3c5c033811100323e5c06881690312225441c87711b1605ec0b887ae831304b47c4810f1e2e042c69a80191f2e147c08880eb0d6a05ac08880d122c21dc472d8d8b1d0a05ec0b8c189053105a678b809100323e5c28f811101d6020e04191dc825b024403380191f2e147c08880eb065e1b3c81f8f61106e20d478b877b10ba05a4891810904223e3c7778d351d0a00d4096410580023e4c0338f9b022200647cb810502063e2478b81711f2a025c0d68f9f065e1b3c7b041ad820234d400c8f971f36044413581ad1f2109ae28f9448835b3e5404b81031e2e081c0828f89020234d403380191f2e04441358f8706521d840d68f6084d701547ca8105020234d400c8f9704d60a4418a922504150a4669a8d5f1eb509ae00c8f970a3e0444075876d0eee44e441e91c70a9a06b632286cd052105c60b88777107a044400c8f970a3e0b920b8c1011a6a00640b88f96800300647cb8f9b0a3e00041768f95035a37340808d3505d620e43b881718a1605c20d6cf9b00020bb47ca81ad1a6a042c7c4832f065209ac7cf43138ee23622176c0191f2e147c08882eb107220dc3b8882d0ef60bb47c48105021e042c6e68f171a6a00d4187d1311f310bb608880191f2e0cb41978f8f05da37341878f911b120bf469a430f8f3234a42db85bb039a0f0477742fd81aa116426c84ac85db040469a8f9d1f3e00647cb80c902e3031c7c8400180323e5c7cd851f02e23734080810305d634d478b80191f2e0444075812f00010bae08880191f2e0b9607585468003018441c88350ee2020c000807682e300647cb8f9b0a3e04440b88f17021239a469a42d19a6a06b601a80191f2e147c0888d6082e33e6c103809100323e5c28f811101d6423c11581110032018469a80890c1a26ea088c0191f2e035425b8f99098a12fc7c881711f2504367128107853a3e5200cc107021a373469a81ad24de00647cf810d1a6a04440898f98858b4d0477741138992130c7c88f9d01923e4a088c1ad00323e7c0868d35020e37340898f890552044214ec1cd03a23bbc093829c857f348477742a9a61e0c0c135c6a11f0d04467ca811104d63e4a088cf990eda44e400c8f9f021a34d403081071b9a02440888f1702263e240688523129e3bac817858b0c8a3e3c7cd92570db615ac78f426b80323e7c086811305d61b6432d8290835b043469a81111e2e04be0c78f9880333e6400c8f9102263e24197810d1a6a01840838dcd006a02440888f1701d61324898876d025e3e6c296820710b904be075810d020e37340888f1700323e4469a8035099244c43b7877b025e49ec777412f8ede1dec3b681131f120cbc0868d3500c2041c6e680350122044478b80eb025e40bc42e8f8f04063a14096c12d014a07349a0412f81a2034c06685271f2a170445c90b88033044c7c4832f021a34d403081071b9a00d404881111e2e03ac26a8f930a563e6426191310eda1dd4817885d0fca3e3c10082031dde3a1400c8f5b060e0d6200cc10d022200640d68d54803304b4086811101a20334454812f078e23cc22f826b00310a660128e2484db140c207826d0d5e463c35485d505de438c8d59150851f1c0c37d862d0d3e23cc17341d3816a38340df8503275a397c35487010e061bec17b92e703a623cc192428b8a221abc136428783f60bbc74141bf837e15f49734271844a4f52136c717081e1d1444f87fb22a21e248cc423b82d2)) (q (ReplayFast.packedGroup 6 0x1ecc0f0413f8b1a04fa0b0c1111f2604b422c80211f2e3e6404085f7027f49347cd412d828234d40108f971f3202040888f931f22235c09f801925521ddc41e815d025905060108f971f3202040888f93025e3a140998063215a3c5c07e85ff040626fc7ce857705be1dac7c48f9f207e1484197875e8267018c26284cb1f223e7469a82d905be03248568f5b1f123e7c78b80ff0a420cbc36785ff040624646e6850b0936025c7ca412f81023e640108f97000204bc26284cb1f223e7469a857f032a15a2097cf9900423e5c04081111f2604cc7cd85f7003229e40a490a3025d04ce94d88d7216d04be7ca8f9b259e318472289bc82233e640108f97097e0204054858b0b1e04bc7cd8e85029234641128f170bfe2bcc7628f0e81033e640108f97096e04442408f9111ae05047c984eb02a202040998dcc82a3163c09781951d09050600c84df1a6a4aa43bb883d027e05747ca8ce90cb63e7c29088968267120446b8f91022212dc7cc80211f2e00640998f9309be34d49548773108a16c409fc5ff0bee3c5c7cd853d213904ce2408f91096e3e640108f970032124c41f84eb103a21142d885ff0bee3c5c7cd819f043607b49724081907e01040404111822200846fc412f8b16163c7cd8e991d09044687b8110825b428c7ca41118032179c9bc8f9a804300847c981058aee4dcc7ce40d18cae06f456c40218aee3e6400c80211e2e03447c888d70976113434e81051f36153c2f481ff044e088411283c91dde3a1408f858f02ca1e6c3d1880f108e11c40de85b281a3008478b8f990032141c7ca845301a2043c69a84c30d3a09c47cd410f832a4202086c4c3021903462838f950a4614340b08dcd00423c5c0338f9900023a142c780d11f3a042c26184331a69042e78b8e85003205040a481ab05b20b7c7ad8f891a5e1df43bc879d205e1f2c1628f8e81a3163c22980190d3a253c8578f9b103a16dc29985ed215208843e58eee80433e64010801901a2143424085071b9a1cfc7ca810b215a064c69a8e850986163c086d40f1b15042e7cc80190002420469a84c326da085410d8a831056496c7cd40d19f3200647c888d7210a087468c8f9b1dde3a142c690ab12d500860108149003200047cc857701a23e449f4858111ae1bf43808705020a12dc2a7810b09ba136c91d8d350cea00ec0868193216e485478b8f9b237617e4898876f0ee6203c4228477047216d2086cd3500763e6400c8e85117e06ac842821d1f363bbc2c687cb0f361e8c4078847021e11da085cf990aee03447c8802111ae04142a784b70b02052400c8f93089a042c74288bf0b1e04347cd8147101a210c238810f847216ca086d0851b59042e00c81931e2e1a7485a8f9a820b49147c984bb0152163c2c58e851f36089484140d19f32008439e850d0902141c7ca80d1033e065478b810520fa48fc7ce41059d0a37347cc873d00023e4c2c78f9d05b20b7c36f8f5b064a3e2484983071f3617e45af40d19b9a00640008d3501a23e4c26184530a46362c3b691391016127c6cb858b0b6e042a068c73d0219008639e800100423c5c7cc80d12102143424085071a6a37347ca8035020a3e4c086c5311dbe15b2082c0190002130c229852322621a743b68f9b2272424c24f8749217903467c8858111ae1bf4382812b030605d474280d1021a041469a410d896e3e6401d91310eda1dbc8a1880f08e6004c43f858d0217179c7cd40d19f320064a018a251f2607bc53a402b81a21dba010c0211a323a1400c8f9921ee42147cd858d076d008600c80210a0e3e647ca802b0afe170c7cd821d1dde16ec5488a770b3a2a12015c75121290086a01873d00423b7c71e40218a5e0a04858401980323c5c0108d351f32061c0c68d191c4900860108f9702f600ac7129403020b139c7ce410182ae031e0958580805700847cb817b21020c6a012d305251d008601580250042006478b817b0002090c0358d35018e45147d18e25003a05fc0b98e84818f00040bd80191e2e00940158243240901ae9029148805700940358f9300ce008400c8f1702f6000412a81ff042a086c10c8eef1f363e3c049802b229249d417f8ecd1f1100ae0358f9300323c5c000817b004a095410b8e8504363e6c2ca82151dde024c10c8f8f03fe42c41e5851d00ce00842a18d351fe203e40bf8e25228a485c1a08f890f0a0cb47cf91650d96458401540258042006478b81ed1c4a009401080191e2e07b471280c71d0a06047cc40eb80ce000421982d91f223d6c2268045107e2064407912d0eb211d413b813e818f00840bd928f00323c5c10b81ed013205440bb406b8042006478b817b018e4a3c26c80dd00d61622063c02100323c5c0128e25228a07b40bd800101d6085c9024021818e0084075c1871a6900860108f9102f60004027928c818f05ec00c8f17042e05dc0c189fc804b009469a408388663e72026c4cb1f3100866e680f302f6000402684b70972131c7c98d351f3a0b6404682df1eb600847c483071a5e1dac3c08f9f0fca0cbca37404d9b9a11ac2a1804d0106459c69a804100323c5c06a80c71ac21dbc3bd85d11a51020e0268d351f123734189877d105e20e443892530606020c7cf404d9b9a0404010804d1eb63e7402080eb05be3e24697877d0f06204441e92531f3e1dac1198f928203) (q (ReplayFast.packedGroup 6 0x2f6a07807681373d6c1838f891f3a001c712803d00320b7c69a80ed2495004e00980d2810f0b4c7ce401380260b647ce40139f3a034c7ad80071c4a031c08d8eef0136046474280131f2e03cc01e801900020b7c2198f8903320c1c8fe8f991e2e1e042ff8d5b017a1f9406282071f1e0d747cd8669010d034e69a80071c4a3e5c079803d0032492a063cf9701e6001c712803d003246f2043c6cf1f3d004e7cb8f91002613147cc40139f2e3e4400c80071c4a34a43be879501e64c64009879281071e446e6408181f608ba020c58b1f3100d692880768057001c7128019044a086c1108e851e2e3bbc0e786e080434aa48df815c800f0084040802b1f26001c742803511ae34643068225221100d60158f930a6200d4256802b1f26020482640358ab60082003c0070102031a003c02b1f2602047c88f99000e13140828f96800f05640158f93010200d401080071dde01040418d35009603740ab85810dfa1c14043860d0a7a022c23240839e2e02047c88f99006a00842f98019000201c404181ab0ee61eec6a38dcd0132014481c840502ad01060408f91006a008400080d31f36181c10d86051f2e041c69a80d50082373429090391f3e48e44c1873300d9041e025819f01ba055a069c0071dde3e6401085f300321634446911e800f020400388d70439001e0698f9b1f3216340158f9301023e4401085f300323c5c30681071a6a020c0038772820f137405440d3810200d46878580810700ec898402b81023e447cc8035004217cc00c84bb0b0204ac0158e850b1e3be442191392286051c4a787cb1f360afc7ca402b810216040958f91089a3e6425d80191a323c5c34e8f9b27ee065469a803b01ea00ac03b40819f3200d401085f30032020c7c980811f2e14346e680d31f2a041c0858d351b1604343b9858b0b1e1eec7cd8e850c0a089478b8d4725d23bba085c10701063e4c0408f971f32138c0878e850b1e02a2083c0831f26034c7ca852301023e5c2868dcd0122019c7cc84b7098634d47ce810f210242b4742858f0215034e04085071f2d02060418f931f3212fc0698d3501f2020407c8f99097e14748a7802081a73e4c7cc84bf02a21204054408380b23e640008459010634d426c808d032a3a1409f80d31f2e04cc05440d3810634d422c907e8107020c26a8f968107034c6e6808301ab00647cc84cb1b161ddc41e87730f7603b401a80210be6151c28f85210a363e6c7cf8f951a42027c1548eef1f12351c06a8f1681a73e6400c850d1f2e041c69a80f909960b2c06941078a1a3e5c22c8059010602640008f990042136404690ad032a18346d8910f0afe3a149e381330c4e23ac0fa408388b201647cc80210be60064000802d004e045c09281271d0a3bbc10480831b9a14347cb80a5027e05943d1883d01a634d45a1808c81a714347cb8f99004217cc07c84cb0099029600c84b709b234d407c812c8107116406681251d0a049c7778209025604a408b8f99004217cc00c813f02ca1e7485487b90ee6351c78b90ad1a6a362c2658f971f3a14c432f4081810220e2020c0210be60064a2a92a8806b00640208f9101063e5c01a8dcd03da3c5c0f48eef040200842f981cd01fa08c43dc8771255234d43de883d0f6a3e64306850f098a151c2908f9f10b21a847c7926d1f0d020e0208f91006a37340f68f1703d23bbc1008021039a17cc00c80831a6a00ec07a82310f721dc403b84c91f31020e01a8dcd03d23bbc0f98051039a00840008f990106137404681951d0a047c2f985091f2a42247cd85bb0b1a14942ef40839f3201047c880351b9a07a477781f300423e4c25d85090ab63e548448f9b0b8e162c0d04041806a373428680351b9a07b478b81e91dde08040e680210be600647cb80fd04621ee43b88041010634d47f891b881073e5c0208f930a3a00d46e681ed1e2e00842f98019039a03f47cc860d097e04bc74281951d31010601a8dcd00a2000402081611a69010601a8dcd03da3c5c0f48eef040200842f98019039a3e5c07e82310f721dc402091b8809b142c0838546808301347cb4035839a010469a80831e2e00d47cb804d022100d60698eef03d6020c78b80411a6a00847cc81cd006a03b405290890efe3e6c3dd88b681a7020c78b80411a6a00d40768021039a17cc00c925d1a8d020e1268020808301047c880210002034c78b82470105034e0a08f97004201047c880d300023e640e685f3003205a47c984bf0a3a04bc7428195010504be10186e10b1e04bc3da416980b2058626c8149011905060208f9102924202069c0f301de3e5c78b824721010106010804101e603b40778f971a6a3c5c2ad90ac80833e6423581cd02c23a140208d35032a034a020c041003213240a041618082073401085f3003205a42c7858d1f263e6c0b581e302c105ae29e8041039a00842f980191dde082408f80a50ef21dfc3d487bb03721b842db87d31e2d05a602081cd263e073401085f3003242a43dd87cb0dc23bbc0f18f1682c33c5c92e86e08283362c0769158825f44e48a1849f00260592096c50b1ed63e52088c0fd003200d493e40819a6a00648ec4021826e00640108f971f3202040888f93025e3a1409981411a6a03e4096845902c229e40a6814903562e8c579822b027e16c4421884522861dcc3e58d8b223a) (ReplayFast.packedGroup 6 0xac7c9894f10421ddc89b8d35033200d40e680131b9a0794777811b1f2e025c0758f9c806b00ac00a8f9300123c5c0628f95000e389400c803d1f2e00d484b8d351fe200dc07c80bc806b00f47cb802b00123c5c00a82171f2603147ca80010be600d40cc806b1b9a03cc84884b7018d00d601e8f97018a3e547c985231a6a3fc401a403d805600547c980091e2e03147ca8019008a17cc7cc803d0092066469a84c30cd6253a024c00914263c5a01ec03d00123c5c0228f99005600547c981991a6a130c2ad80a8808b00ac0048f17002a03147ca8f9308a6001c7128019212e34d401b8f99021a130c6e686670a1a203c3ad8f908057002478b8f93000e3e642c58f9b00563e5c878908480573e4c7cc801500123c5c0158045212e34d426180c51f2a00640038e25006e03e403b876d1016220a022cf931f32162c7cd80091e2e005410b80c51f2a148c2f986051f2e12fc01a80451a6900f60c18060806b001c7128019006e03e401a402b809234d40e680091e2e00547c98f990b163e6c01e801d27ee091c0048f17002a085c02693d51b9a3e5c02a802b1f2100f67c98f990b163e6c0248d3500123c5c00a8217000e018c123803c80c73e4c7cc84c300c2005409880071c4a00dc0e680091e2e085c0628f951f26114c0338097003201346e6809903ca4f547778f97023603e401580771f221db422e875504ae00ca030c0070b0501360048f17002a085c9ea80128093002478b8015042e01160038199007b03840bb40159f263a1475580c51f2a3e4c2298523002a34143cd4015818a3e547c98e8508a6148c00a80071c4a046403380970032059c3e593af074a3bbc7c78f9d05b23d6c02184f5105e005c12d919d1f0d00567428f93018a3e540038e25003234d401b803d008a00544a740459a6a3e4c020c4c31f3100f67428eab1f2500ae0628f9500324aa43b6880b2931005640e882121521ddc8f393cc801300540208f91007a00247cb85fb0baa08ac015806100ce34d47c9860d1f3a0b7c0648f891f3e1b3c5018683269500ae00480151f2e17ec07e80c51f2a14941038097000e389400c802b03b644d2015c0411f2200f4024802b16a23e7c19780451f1100ae00a8f971f2600ac25f8f98805703147ca845322c200547cb802b23f5012600a80091f2e17ec07e820700321ee411b40458676354c7c74041802a0314235850e807b002400a8f970bf603f40628f950a4a001c71284b7007a3e44022844f092900f601e8f93002a03b46e680091f2e17ec052403d896e03147ca8453001200547cb85fb01fa14942a38839005645848fd402b8082002200ac10f1f3200540048207003217e4015823101de028a015c7b70ef6143400380831c4900560038e2503b2028a004c0c51f2a3e6c00485230a363e4c7cb80d3127e3e42004cf9b001200540858f96802b00f47cf8f990012044c69a8015096e021c7c782051f3608ac0628f95012e001c00080d31f2242040d382252536260c7c98f871d42019c3c68f9d0fca0b6416f8f5b114a3e22004c03d1f3e021c7c782051f323e6c0628f95012e001c7128001001234d401b80f52262041c3b98ea10f76260c026802b044237342ff8eef1f2e073c332850d1f21002601e8f9f010e3e3c00a800900920cb4012c1111f1100267cd80630012019c7428f93024a047c7c840159f3608ac00380fd01de03ec7cb8dcd1f12026400a8225034e0092024cf9b007a3e7c2a080871f1e08147cc80c51f2a025c0038e2500021e3442e87e50f6a01346e68099009202040e681cf016e3bbc17f822101d20d0c3f08f88810308140628f95012e21743da91651022006489a80811ad617cc7c48f970dba138c08b8f90809b08140038e2500320764117403d810e3e3c1028f991f3603147ca8097000e389400c86af0676034c7c8804d1b9a00f407781d901da026c083893f1f26019c22991632576098c3da80811f11041e030812a8137034c7c88f991f3612dc04d8d350986041a04dc04d1b9a03b40038e2503b203bc0698f91010e3e3c19d82051f3603147ca8097127e3e4c03387871f3a1dec16c809b1a4901360698f911f3601340858128809b021c7c7833b040a3e640628f95012e001c712804d1a6a018401b80f502574464898404d81a63e440438f8f06763e647cd81251f26019c02681298a1a3e5a026c0c51f2a025c07e85ff009a4682092c4d92535047e0628f95089e001c7128045003211cc406881310161e5c27c813d0b6e07340e78e451ddd045e0628f95089e001c712804508e5021e043810f800e1622043cf9b021e021c69a8f9d044e000429987d51f0e0b6416f8f5b1f12096c0038e251a6e028e2868dcc810f043c7cc8087098613547c9408781ea001c71280371f36089c000810f0a661f547c38f9922621dbc3bd850d1b9a076405181f11f52021c7c4410f9f3203147ca80071c4a00647cb80ed01fa17fc6e6810f1a6a00dc01084cb22623e443bb804d907a0132087c10f02230b7c7ce410f81da37347cd8f9701fa3e642ff810b000202643348f9f1f1240fc19786cf10761f941af410b9f3212dc26284bf1f22041e94d8f9281db001c71281d90025035658285e681a7001c81e40c5818a37340039030818f000410b8199011a00740b940c5800e03140038e2503be004a062c5070b11))))) (q (q (q (ReplayFast.packedGroup 6 0x227c45088a310c221ac3b29393073612e4368407d80fa2f340708ba3010e1f3c062408780fa2f34043868f174603160628bc9176212745e380df17962f3c8db886308d6235c8794087970e03145e48ba300fa2f345d8849d010e0fbc52740e180fa248c5e640df80fa38245e640c580fa4a7c5e6407d818a2f243868bcf00fa2f2c06f872b111e1d940699099178e150c245895b1e8a4bb41498283130e051416e8e8081bf037c5e3807d018a19b47f440df818a037c5e4407d818a2f2403e93ed178e037e091846b11ae3fa2069c0c5017e06f203ecbcf018a2f24386895b0e56221c869807d174637cc01b8bbb21ea2ec203ecbb10d2e2f24386872b110e41b45e7895b006e01f42ae8bbb0bce43cc85086e9203903169968bc7037a4cb45e38727015e0312066c0990e56221c836888f0eca2f2c17f895512b22f245e78e371b9e1ac4109841104ba279484c40c78b9e2b045dd40bf9792472c44787650e4e02fc23580c71592173c3628bba818f3dfc13a8727017e11ac06380b513ba35fc5e540c792b6031405bc751016d01be393806f04920312037c7f7110e41b4393840312b602bc31280c7177601bc5d890a10d5e19e472f8584818f2f340638bca8193140c81a8c292729031e17f809912aa25645e780c70fba2f22063c7f7111e1d9416440c5979a18bc06280c7179218945608bce818f2f1c0628a21017d03165e68bcb018a2f245e790f31c9903165dd895b0e4618945e787f7110e3fa483685fd041a1c145d890a10d5e1a9c0028d0b10961d1c9239170817f048c5e640b787ae0dcc20f40a38902156c2c085170aea40e48a28a88813302640518d8d1881028e0518099037a248c62340a38132026c34b8099013626840518c41016e11ec33e8406816f026c05185931881028e04c809b0146311c06e8b970de2026c06e8b9704f22d1c1eb84f681471a4c1ed409b8136311c39c80988137311406e8b970132028c2408c350e1e1cac444888f0fd21d941c982750c8e31044c48b4713ba026a051c137260a026204dd0f715cd02660518c470132026c06e8b97016e41845f440b781ae026a051c09b0d1e241204cc0a3188e02641ed868f01350266615809914d2169461a40998146311c04d868f1b1e0262051c0b71855026e615809b188e028c05bc5a31869028e62080dd172e026c62381bd014602dc53440bd8e1e1ca44478865104e22244308617093a361482e86351c624e8426740b7986a1c3c39488890f1e2d1c4d080a584fe2d0a051c0a301ba310404d8c47172e02945a3904118910296620809b188e06f41eb8751134225849628c490432102c20c855306aa41ba051c09b188e05ec06e8c41037a2e5c4c48b4707ae0d9c37882751a2e385415a928f1ce1026e06e8b971882026c6228e91168e09e494f83ed18864e141bb937b0e421824624409b98823c9c70481bd188d02665f483b3185630d44d08c43093a021c30e8a68810f05ec2d2815f017e400c08a934b231a3b62041c5e71d8a086c895825881033b1c878407b8d22242a03bcbc3161e380460640639916325a030c51f065a03fc11d405581ba01260308a5514b20124524805500c6293c2a2807714a61c7c3438a4b1c161c5486386af0c4a14dc3158679095901de52c8713009229240308a5500c6293c2a28e0b2701018e02a80491492018452a8a5900c629440358a5300ee1bf42c08a4b08d646da03bc7a700a901ae38f8b5280cf1ac47dd920d0da1015652b805514a2018e45d85148093018c52b805500922942031c063149e43dc78d4063a20e156c3308a530baa018c528868d0d86120c68a82d5217d018e0308a5514b238dc44f886110c64e4c249846b09d10186031806119ea019c52440639452018c7a1406780ce01860308a5680cf12dc64489b91492018c7058a4b149e460c45d8a53093a15dc25890470bce15d43928af104d23382031c8bb27da1d3c2b08a5100aa295c69d8db10d2a208a030c05527da294202aca59037a015445d85d10b9a28a401b8a4c80ab00a4527404f9c1a15d497e802125cd01360f592e6809322ec32140478e261c6465440458aee2f92020cee51b4500f61b984a0804b00944b18be1007a2f2c01b9190807b43f401240378aea06fc5608eb301bd00d640b9304805715d497940259eda15d44b1857711ae4b34578846b17a6048c11c8fdd17b10086028812703d2055a00ccb03093a2be200ad4070a02053c1cc8289008d004e20480b5050e0b9a004c70d1f16193a003c4d726950006000801301a603347c840018026000425684630012001c2c3400180123e440008d35002603147ca80190a6214f47cb8f9b098e4aa401080a90eda175c0ad4009800234d40048f9701f203147ca80131f3a03247cf852708b2001c712803700323e6426580770eee20f42a385f71f364aac9e3400989aa004a000cf9d1f32004c08784d908b2002478b8001009e02340cc8e85027e001c7128119018a3e5400a8f970a36025c00c80c905b20b7c7cf8f5b1f120cbc07f86cf103645ec108820f1f0e3e6c7c7853d10990056082801380123c5c0038015002600940cc9234804b3e4c69a8041000e389401b802b018a3e547c9801900f5004e00980091e2e005425b80c71fe1004e7cb801301f203fc0128d348027002478b80150032001c71280c51f2a) (ReplayFast.packedGroup 6 0x2bc44038cd3122e0e2c0ab8027005a42b40a0905f05720d34353414184860e2c17188d9085615443ab8df110f60202038c74d0e761a3c8748c05026611ac0208c210c2e18c4433882912462ff40388c190b3a255a038c04121d2308430b813308d61d34318885f10aa1cdc3848c0512462ff424e865105361b344338829028201048748c05093a01c407984cf0b4a29820a0d0e91842050413a827905c60d9c5a04141a1d201046108617025a22145f641338e9a2802046c43f22d24882020c74d0e6e1bf42c0874d0e761a54748846b011a0104096874d0e761cdc37d86fd20a643a43478133028217341278cb4828305049c885cd049e2d9a0a0c8690fde3da413c90dd167904ce6098cc716e20de413c8e2e811b1d3406690b30119033602c874d0e6e1bf42c089170e76094476588e7265e141c16f93531d2902363a687370dfa16042358917008204b439d905321d21a64347934b026608ac0468141019a326c60d8b1d1542051c05b40cd9aba2d8459e8abb019a2d540a3c15f084a19720a0c74d0e6e1bf42c08d3f0df6414c13741338e9a1cdc37e85811a7e1bec8298cd281e704fc3a690e904a20c7c48b87370df6414c39d88071c42251c16f8e94808303740a3905300b2010409940598e9a1cdc37e858321d23b9492f8225027d01068298141028e43a45c58e090e9a1cdc37e85830b02016448b8acd0df6053c024815702be169409388071cd603cc0eb8040829f09446658eca828f03740709053073a3b0a0a0d05301ba2ed209fc2510e9a183a099c923174d04c62ea854325ed04be2d089ad202d04b609b874d127104ae3478b88811b42b4084866f011904a6391842c822f02dc2d48116824b037407c411f816e168c64341179fb202da08ad0bb0131044e39385cd0b52167c054924721ee3602088c0dd017d043e8cf809881cf00b40138b42809b00ac02680990ba2039a026c02b009a299c2e780e7873a28aa026c74b0e7e43c42ba804d19c100ae5328a7301ce299c2ee802a81cf04445378a7301ce1ac47028a6c805729c4087888720da29cc880840b0056044453780e70d6229b431286af21a6299438588c10ae2173404c8117023e044c08a411f8e4635f43838f5d070d045e39180c50b46165c2498f0c822b00d426941139fc22874159402b94e200ac0de8a6a81cf29c40888a6f021e2224430802b14d629cc443906d14ca4284533888f0eca1b442a180e70c2a2b02073d2ff0c6100ae0738a350056230407e40e7805604445378a730cfa29b43588a71022200ac17f80e7021e221c8368a6514e642842818a6681cf039c323402b818a29c4087888720da29cc089802b14cd044e5388a650b46043c44390d314e643d49968a6c82234fb45388a6b1b2228d44c48054821f29cc3fb8a70821b173404c410b810e373a083c1010b11033651c80c5019a290c3a5806b1cc22904519810710be1f9c9c9846b1f6a1622083c8551f76291a066c695018a03343a58a390d022904257849d07da400a066c69506d5031606282b7019a4fb405b40cd820e033451b8069009209e406282b713ae100c5318a2d0dae173c23588d714ed041e0668a3700d2012454190411501033603480491506031415b8107150206f43fb8a6311124dac3fd82750199041e06282bd056d031602a80c51502041c05b8a830fee223c3b29041146e422c46388c30de209d453182c907ae345c15a8a7c820f187c083827525d9041e31780c5150245f407740c58e9a031452d887d0e9a42cc51b80c514b6298c034804906f602dc4558436818b2a0c1d2874d07da4a7c53e8107146e03142008367057602da083d29f14fa01a40248379115602dc34792cb04ea3c443f3906d222e298a082c40f239903f62428622808f1c3402340f9804a2f7a002c6c7000903d60bd8d7081e701442b140ef816e035c03040eda8421452075d19f0d6609d430a92ec80c302dc9f58bfd12ee25cc345868f0cfe0adc5fd8bf70fee3934447876501d62b543fb888f0eca1ac48378e4d0f3e42642e8806081d7175484c85430bea44945f940b7985a02dc07640cd8ea20dbc17792490816033205bc0ef016e0af405b80ef0ea231f463d870b0e564dac075888904ea1fec47e836e816f03cc0fa80ef138200a405b8c6e81e703cc5fa8c7d04da0e7450d40f39e4e03be0798069174a31f40778c7b185a3eb472940f381022fd463180f321d231ea079cc7d0e160adc0408bf50e56221c83680a921421abc3588c770e464aac85185cd0ec60ea2077c08121d22fd2040cc7d01de03cc1d2819118f6020457a927f14f631f461682a10151020607785d500d2073407a8c651056365404040f581de31f4079cc630bba02a2077cc2d00d22e940778af518fa103c743889f0fd21fec85d83f7026e06cc68440ef80d22e9463e840301de31b41268c2d081e0abc74340ef98fa30b420783a5032231ec0348ba506f231f493f8a7b036e02a2076c0dd174903ae2058c7d081e2fd4066c3d7258902fe0708bcd00de2f2c03e8593178e06f41eb80be818f03845e6806f179601f45278593140a0fac5e38239017f3f7c05f406f81c22f3403781bd178e187ca0e807c80df2f34366807d019a2f243128bcf02da2f1c063806f1591033603e86450e1a0332070ce9100f903161b3895f051a27fa043c6170d62)) (q (ReplayFast.packedGroup 6 0x12c49d8091012a26ac67387ff0fb6337c50a802722a6032a025c8070106012c01f85cd13e5020e01f8a08809700fc02540818ba223ba025c081142a03744b3804b121a100c04880951356339c3ff87db19be24ec047857511ae06fc0e9828f0e49020651380d7131a0a2c4d5407f81ba259a025c5d11411009e048809519be122c50a4025804a0bfc0de80270f562624069804b08d6173446b8bc4809706f44c4896f02462f742e686e51789009e012802713120374569402581ba1fdc4448861004a01162ba873511ad00968208fe9008a06f482082ff0f56034c20187f7110e41b444787650b9a19642fe92d9004a18845df8723041a15bc8bb8113175e37442cb86af09260ea2022d3e1006d00c606e8989017d009e4c485d10221006e1b9801b00521584a0a87510dd6094c21f8611222619a200dc17b004e006c4b880cf2031006e0bd80270d2e033c0bd93df0062006c34b803102f6011403282970ac90116018869702f6019414b8082806305ec01393df011a1a5c34581f506e6012c1918751216600c404f94150b06020400f807f0089027e0bd922303de15fc1cb404b813e10cc025409f82120a52046c32306e61d4437682652102012a041c17b0155020621786830d160dcc3a88f750682100c00f853b05c60ae41a691a30795006e032801b1de100be772802f1d7901c602490bb0099019e08a80be80c30d9c78a4059813e08a2025c5890096041a020c46b0dad00fe1f680278e9a1cec34a80dd004e1d3439d90e900b204ac01f802721d201645c780410e9a2e0c39d806100de1a645c0849d00ce04c44314061804e43a45c78041170641244918b8080b3248c013805917261d3402c80a900c2009c01f80410e76103c085868f1765016601f80610082009c3a6873b0e6e1bf402c868f01022e4440a911680b300fc020802700b2012482480f300dd0186013805900920104013874d17722eb424e803f0e6e1bec37e9053019a03842a2859d049e43cc2f39047231a415202cc027008204b482990e9124601645dc8061175901668749053025a0104013803f12460164038815f00c2020c0378917158a2e442e782a11741020e0bd85db025d01c602080270152042c2078b9280b3248c0bd8027008204b43a690530e7643a43478bb300b202da030c17b00b3057c038403f81ba018402c8027008204b482990e9171a01240af803f00e312742d2802f1d7a281c7284061804e0f9493f80cd159e17440704059804e03745db4027804e04ca01fc923056d009e3a6873b0d2a00fc01380410e9a1cec39b86fb0dfa414c34c868f269602dc64e849d11c22a8c02c80cd19ae411c12785e680b332742ce80cd199100fe2358027025a43a401f8d3f1d22357459f403f86f2010430b846b025a4e1c1c74027808204b4099846b00b2009c0ee9392804f016401f813307161d3439d80610baa1a643478081004e01c456c8c87122e173c58040718e9a414c39d869926961cdc37e85c30a0e37c42198cdd19e1009e3a68133007e018439d86990d1e016404090532696175401380410e6e1bf42ed85dd093a238454c8a931f664bda030c0610082009c71b889f0fd204b43a6873b0d1e42ec61b40618082009c71b88a110d6210402c86b102661b343a6873b0e6e1c2482986990d1e4d2c040834f093a0a6c1cd86f30b3638648029257200101664918027026611ac020805900c207f4098833c80c3414c099934b007e01048748061139a297c4f68c0280b31d3439d868f004e04cc235804120a643a402c403f807e009c099846b00821d3439d905321d21a6434780cd00b3016430b939303fa0cf442f8855073617d4600405981de300c8248c10807f1d3439d87370dfa1a6401f82df00e2016422440718082009c358874d0e6e1c2437e873b0d32039c01f82df059a01c42058745113e1fec87483d305b21bec37f9431019a1074022827305de4d048a885c515cd01c621f8059a15a160a01fc74d0e761a64099807100b21b3490b803e80e343a4038842f0ff901c63a690e902661cec34780e703520f4c02c8379004e010409687370df6414c220843f1eb24b141788d191d8a020c038827505820ffc56c83aa80e31ac436682e320be036c573840f1ef237ac7e487cd1fad009e491807102660104096905321d24d2c013808d018a038c64c89ed153d038e8749053025a1b3403881332696009c04680c50082151409f8a8f0b56403c71f908121fe281c17a80e30c6d04fe24e859d1ffd031605480c518ea057c2d08ea3140e38fa046c027011a49fc44e408d8e9a1cec013807106f20104096808d1d222ddc347813e811b02343a687370dfa16748708a8a807f1d34829934b0e6e1bf439d90e9063e1ff470e81ab087e039487f9301211a17141638df1007d0236013874d20a604cc9a586cd0e6e1bf4874808d02820c7c70e81ab21fe4c042e284c0828302340138071048a09043a690530e7643a407381a902f2050482f82c1058e3a448a28ec51b961f020a0c42f23b50236096808d215a38fa046c74d0e760b7c01390530d9a43a4046843f22d2444c2b687ac827f333413c83fe804f245c099838b0e9a1cdc37e873b004e016c16c80590b06055c403802d1f090166874813f04a20c7a013c0cd0e9a1cdc37d86fd0d9a04cc4e69053269601c487480590b06) (q (ReplayFast.packedGroup 6 0x23c0468c99153625942e68006811b023c3fb872b0e1e2ee40468b630e1a328c31289e1095209fc17d83830b09023e3fb872b0e1e2ee40468b6313c21cbc05285a6811b1fdc395870f1312035c64f40858e9e18943608a0f0ac2399c773800523464f5c4004083999a00945bb400380061d72040c00313c901fe0018d4280db000c3aa40178006005a035d37101b1014e81b8bbe80a31c64326404d9e22452a025c5d1195500be017803f1989001e0178cc5000e1ce4635402f809600bc5b6804d131232ea026c00718d6121418d804d07261fbc44984610e55013600390d518d500be0178cbb000e31ac4fd80fc805f1bc413a800718d606f41b38f8d187e0e9c65f4007809a33140178d8f197e00bc0268cc507e2014c80c8c8f096e12747ff800720a10136028806b198601b45b6804d015e32fa036c06b198603745e2898927da32ea026c00300a20e9406e8bc500a61cbc447886511121fa401789f700da2c441be8b37191e32ec24e839f009a38c419c846f08da09843e4406d80d6330c0178051074a03745e293ed197649cc026406b800600bc02883dd074a03745e280530e5e223c3b288890fd2218425b89f700d6191415a800104c20a943e1855719761e3c0268ead0de22db4235846f0eb209d41be89dd162101ae06e8bc5005e12dc4fd806b16da26242f18cba80d700bc59b80530d9a00bc02883dd0e4e12dc865405181ba2f14393802f181e01448be8cbb04ea237a017c0dd178a014c54b802f198a01ac588813b0e5e22243f490bb187d01ae0178cc501ba2f1403582751eae32ec4c4830d16d901ae0178cc501ba2f14029872f1d8238e444481370dea21842c4846b0c6a122c65d402f805e32cc64780dd152e2f144fd8065181e08b41ce8b10805f01ac9a78c8f197e127454b8053181e057c01740538102014c65d806d198a0fc434790bf00fd014e0298081952e169464740538102014c607408180da3314834807f99661674647406d8b46323a029c3a500a203745e283f120a632fc30b8053272611ac2c085890ade04dc38d4053997e217c43487ef20e501460de8cc4809b000c25b817b13ee303c0268cc5191e11842d180bd024232fc444888f10c21d9432986311d5a09dc13d80af07ba0ad437a8cc30252000487d86af054a1b443e187c70a8a1d6409c85d2809b419c83483e10e7a1d246598cc3191e15142ce900f1fee2c6c28690e1029212940fd404b81ba2f12020c8f70d7e0c147b3400d951a0032013c0dd004500861a3809d109a2ad2008c01100422a942458053152a004477d40218042004451880dd0092173c54a804f00820132010c0110c5e0374078880713a9004600890fd153a173454a801f8a0643dc0df8575036a0e8c39240118ea2004483b89d4802323742b083730f7d003e27e800f0d49000e01380030e56009c385870f13bd000e44487fb0006004400f80dd0ff6364402587fb004e06f40058082803f009c39389a719ce0492008c01127da269a008c0dd11121fec67380270e4e4fb407c40038006222401381bd0ff600444c28a191346024c04a92be8023004444487fb0042201c00f402181ba024c04a894112da4afc4a1401f91121fec673809903460202008c027037a0044497891b0c3e4bb444487e904ea007c49380210ea617344954021a5de3c4448a401f8c3e144412583492669004600f80dd0021007e44487d7012a024418582750ff6339c01381bd1f56268a008c027037a22243eb8091012a25748a98faa8007009c03f8003001700a40124003911201fc3fd80830006222401388490ff6023c04980970016339c4d889970b7a00dc4cd400b9112218403f8011110e41b444787651092024c04b880712da253405f85bd2432254406483f880070f5c44487fb00fe020c00f88610022024c0058021000601b4028808d010a024c04b8eff254a3a7a046c093012a3bcc9528e8c810b0084001850b0166023c17c898680db025c04a8e2d1c760c443508509010901460be81811e663c0c10a81032409000e0498091000636bc9528d9d03023782010c0270e4e0124673802a801722243fd807f0106007c1d280b900160304061809102f6008495280511b3a058c3d087e506ce0d646ec405186ce008404b8877038e023404f806d0d9e01447e5409f8a1a4bf2046c1c3038e15f495186cd012e02540468fbf2016403432a869f1c41023602881c680db025c80380518a164bf2010c093012e024404a8eff1de636bc350809e803f222403f801f00ae014470a401f90c20044317806d003e0f5c010808f0045008604780210d4210040498091011a049c6d78311062a21dc1b482f71bad02360478093012200cc0468daf013f3c2418885091dee1b3c780408d9cb20722010c093012202546ea8ef31ff600841b38876803f04dc20087e9011e024c0488095005a007c1ec876705f2375477980670a121af44cc8f2280db00440368093012e024404a801f07b23bfc6ef8fbf062221dc974406d8126025c04883d71dfe377c093806c8023023c04980970122128c1ea83810b3200441428275142218cc1fc86150e461c1c0468eff1bbe07a44bc408d8e464e0c2338032810718bc0498091012a247c673891509460f542cc8011041637547798ffb03d2445203fc88901ae1fec06e804b99fa2572013c03f00fe) (ReplayFast.packedGroup 6 0x116020800f037a005404f803c8083003c06e802f007a25a44a9899d004a4dac494827512f5005606b80dd00822e1400793ed0029010606b802f001e00f43fb88890fd2013413a8f56802b03745e0803d005e2e5487e8d8d1be6329c9968bbe801f003c66093df0079003e01e80151972010430f800f13ea18f430f86cd10a614040494041802a122c65c4015987a01043f48861002a2dac06e878f1785005600a82750095005601e80b5081227d400a86330c722f0c30a846b07220254022404b861a00f200ac0b5081218cc31c861508d6025400a83e8808321e4017803d0082012ca0389dd274e150c36886af0092397c17b83e900ae051402c404b987a227c43c802f007a2dac06e8bc304f2012c8cf87ed10ae012431986d10dde1d0c2fa90fd1961012e5e18b6b05de342c61e8279005e00f48cf8e170fda1f9c0d784030fb6461466f830922a249240508353181a102c0fd83d70729010661e846b00822dac4ec806a808301041778879009630f4017803d272a1a8c17c80770d620364186803d272a140405a840908d600bc4fa827500b623b431c885f230a0204606837f081e49241fe8bc3035e050c0fd40818e463f749c1813503f501de020803d005e0bdc17c887900964e5428084fd016a11ac61e889f13ea1b4c1a988ad04ea016c36b8bc3191a232438a823f03390106235804104ea30f406e86d71785010661e889f10f200bc01e82e716d6012403b81050da6142c606835307ae010203bcc3d113e21e401780490d5604143688625181a03640148e370bea32c2035c0dd1785012e235802f0a86141c368833d0d5e4aac06c40498d5e1ac4035403d807a00fc0258007005e2224443870b0fd201dc040809100922d948208cab0156122c3f580eb013502ae03b8049007e012c017808116ca024482083571955024603b803d01ba00a405f4081900e02ac17f8077007a00fc0258007111e1d9401780dd017e278c0578caf0122084c3a0809908221b4404086d28123001c443906d11121fec0178e9d1b9e1abc656937105de0242057c07713ce00f401f804b000e221c836802f1e52102c20d84191d3a1abc0aa40ab807e012c017803d1a5a102c79480770156201c65740ab807e012c0178dd10d5e393401e8077007e012c00388890ff61fa406e8807017e2c1c04c8067195a0dec0ea83fb26e101de055840100ee17cc05792d9077902be055803d007e012c003889110b600bc6968dd108161abc0578341139e36cc1ec822b0a864b6c30040af80ee1722055c0af0be600fc02580dd016e1f042f9803f009602ac01740b7965a00945de40af81ae00f2055d041161901de03b85f3007a00fc0258007110e41b44478765005e2b94729936b026e09d42e8862111f62bf447192f91616415c58486250d5e26249b887c105f23854059858480ef17cc055404b9ffa0126014803d807e01247fe804b007a028c01c403d807a012e01f8049100e3ff201ec03f007a01240258cb916d603745e18279181a00bc38b8379161e30f42078a0d0f1e1b5c8c387f308de11b40eb81d503620ebc21887d8809700f4024803f01ba3034887801100ee1f9c836932d01b200bc88b8c3c8093012c06e8049015e433c7f440af95ae174460340ab81ba3fa2024c04b01ba02ac01c8049158e433c56b40aba5e212147d58eb11cf20402024c04b005e1c2c06e8049170a2ffc5f385a327f6443c52e404980960374867802f175e2e542d1829f081e0124732889a809708e406e8bbd18122c24055804b0ba2393c655813b03b62a4c08f83eb04a23cca025cb090146012a055c401161217448438caa807b00fc057803d198208e465b403d815e00f411c80ab1f4a32aa055c0ab007a02bc11c8c091612393c09d8a23152500f605780ab007e03745878c0d197202e405b8769005e004461e813b0036103c17482ef06de0b5c01e40b9807e2dac13c8c0d06f200bc38b832301b230f430b888521d6269205bc03f1ff902be01f80af27da3302057c0ab27da433c60540ab81ba00fc5e08bc304724fb45de40a381464c12054c0dd17ad02962e68c10813b331c0128b70812f001c32584d0812b0bdc9e88320807300fc01c406181ba0192022c13707d100e601c80ed012a025c05b82b7032203740038889013a1bc413a80250ff61fa40228b5b186631d485d85d1026e004c57d4045816e0adc06e809d0de209d415b8191016e00240128007111e1d944448861238601144e582b5000a0cfc2008367004e018413e836910ee1f54764409fa84a009a04ec949175a01bc69585cd006e2e8204bc03901da00a40c8409581da02dc01c81bd0ea242cc01c80ed012a00a49ef87b0812b002c05b4093a5da122c149828310123a0201cc03915f2173c6348575259a00e457c85cf18d215d40348bab18620dec0498b59016e07d445580d90e4618943c540938126201c6394093931600e66188069175643f401c809318e6035c5fd8c850b9a09b4634409396b20dec63989c7016e07d445580d90b9a31a42ba8eb31afa06fc1554039a1fa01a44e381a3284a00e40fa4091a4920262020c8f7008237246ec408f91b208942a5408d821e02fa03fc1e721e100263588617074a001c0048e4d0f3e3dfc837888f04ce21943b287c50736426428e80ff00fd001e06e872b0e1a1fdc3878ca30e5e)))) (q (q (ReplayFast.packedGroup 6 0x5406b8367000230dc6268851081627c4574401581ba3b5c032400ba17604dc45e400180023b5c0de862f004e00040de827f1dae2d0a004c2f90bd5000e00e85030af6005428980ad077100060de80030ea203741eb8373003600a4000805501be21dc2e6800f1e3e014a000c00b000606f40038889001200ec014832301ba0f5c00d870b110e1fec3f48727005629040388a3d233e00042e6829b1a16003c4a28074801706f40018751007600a483b837310ee3c7c05387c0801306f400580dd000606f41eb801b06e6001c447886511121fec3f4888716662d3452390bb233e0c8c13a8b7b123a1c3430b800100720a6c328849d16c5000e01d800916fa1c2c49a89370e4e037407c81bd07ae001c447886511121fec3f4888700522dcc5a58b31233e010c13b80010536342c15882b519da2de430a87030df601d432886b30d5e1ae408e84550d5214d403680170a061f7c3e8800f06b60bcc2ec8e291f723f14205808e8003010c1d280011bba4b1c92481af0236102c00191bb0c324b9c3598573001d00962e1800e801300f40de803b000e221c444802900120094017870b006a00c404c403587ae1fec3f48861074a467c85d803504f604dc0268b71056a00046ee92c72492046c001404d8b9a43c4007402f80622dda004c03b037a00241d38b4c804b06f4003888f0eca1b44357803b0daa0cbc014862f009a02745bd89330ba200bc012404d837a00a41eb803b000e223c41383a50e460ad43128901000219ec34482a7092600e43e287e306b203dc26885a90b462d7a01ec1bd07ae037401d8007111e1d941d28b3300122cbc39182b5000200a4312807d007a1b4436a86af0d6e240433d82a70d12124c3e280390fc616a41ac80f7012d00f606e802900fa00c62a280308077002c0de40358c321144359402f806e00ba012c239157e2aec0048abc80470084012401f803e43f401a838b0076312c58f8011027642ec3f38cd9142e173c00782a30046307a01dcb1f007a097c00fd0290d5a43f49ef801e806b03745ea40318072008601f80dd009a008401a803b037a00c487b8b0c809b013401884810b024c1408387010921015e2e680be809b4c1409b8035004200ec026805926f643e487d404da60a053401a90f700623fa201dc03100d200d601882fb014500c6018855b00bd00c6240858900f6054c09b84811f8243dc0078021006a06f401840358902008487b80d108063f04812800f096e1cfc01a85e71d4a3adc21c842908763a5c7578e7b00760134689403b840a03ec0e6803b00f21dcc3dd802f046901361708ed08063324475a872d0062222201ac0110b9a018a018c5cd0fd2019a010c03109023f04010403181ba1204027800f00ae00c42ad800711121fa418d804c8063120402d803509024fa4864800f00ae001c44487e901ba008447f803104fe261c035c137009900c601080dd090223fc8648d8d0062015a01ac4810742363402b80b1006a02cc8648031801e173458680310f81015e06e848100ae3f049f4806480b73f049f4806080af0374240802111fe013c02d402189024fa404583dd260a25d40a58b430b0215dc02b82ad04fe46ec45f903903760e8427e921500421a9a034d0f71ff9016e39c8ffc80b3173487b800e80af1204044855f09e612f2026c5cd00cd012ea1085e28083122c2e688d7001d0096076804b037a00e42d7804d0096015c01281bd21fa0102026c057009601340de90e500b2221c869800f0b9e016c5808d83145d016e012804b009a015c0de90e5111201646f38137001e221c86987fb0e4e100c12681f7035e466461b8d83005501663a981bd20ee2b6a02bc1bd009a3f9c0de804b009a003c75d8057111217343fd8ccd0132364c8cc4057a1ca418a026c1bd004a013444487e917d501360de8039009616bc73f8728809701342ba804b00fd014e28180a70b8e087c7ac404d809600940de8039009a1d4c12886131b2a474402b813700a6393c2d18c0280af365411283eb1c21014e0de8de715b501360de8b0d009705ec01281bd039a100c12287a50292045c0fb930107d6012c0078ad90bce01347528f351dc6379c0218119027a44b43db85cd017501360de80a480970fac6f781490f4a091497e850b259e01cc20e843e8083308459082db154d00960de806917121c4401c802517a60104394888f0eca2f5c025806f0a8a48243688bd10d5e40d47f5404b8ea641dc03481bd17121c4401c80410e52221c5eb8acb0b9e003c1518b988083168c5d9403d8b9e003a012c069037a0dcc3a88bd71712009405f93df1c0500be2e6800e804b468c5718b98802b17940e08670801f00fc0074013810e38da007c02f01ba00540128bbd18760104007803d0fee394c9b58889026e09d43fd8012808301042fe8025002a00f420192d9196e32ac06e8bbd187627a4007802f0fee394c4478887026e1d948368621196a2acc60483d7008b001420182b5041a129445f91bb21a207dc20c91f6808343f401e4025801e00bc01e81bd07ae0104012875313520d1446a88d9081615441618d2c804b0104007801501ba00bc0128045016e2d945a28e5326d604dc0de8007111e1d941eb802f007a012c502924716d200e45ae856680974be401e81bd07ae03740178a3b00362da40048053056a1c8c106862519dd) (ReplayFast.packedGroup 5 0x1a6c07a800d002a0162009c01b0aee12c402983eb00961a6c8018013007a010400ac0150d360004029802717e205bc8498023208a11ac0268013067a0102013c69b00a6005c00c904b009a004c8218040802f002c00b40258b9e00ea011c00b0a1d007e9ef8002803b1734013401b807e43f40014019808a009c2eb802a802f001c01240158a8a00e2009c49d0071003e2db910a8017140c0074009856a240434481288007004c0018ce1001e173c01b801d003601540048019001500262e780150e2a007c743840f113e1fec8a882ef009220cc2a18eca80070374004801f0022000c0078019002d000e4ca8a0f009e065c28190351c2612340168eed00063e0200bc0dd0b9e005400b800b003a0dec00d840f059d0066014801e80270024042801e8013008401c801300a6007c02380ed000200242b08019008600cc018802b1e9e1abc02880dd004500ce774874f00a638ac2ea85e500661abc1b291a280671d0c44f886114424e4a00cc01f00121584010805301da0004023800f0b9e006c02a801906aa260431f87428013008401c805301da00040198ce1001e173c004801a806700dc2e78ce1001d004e00f8ce1001e173c200801325ea00da009c00f0b9e006c010803900a603b4000800980aa004a001c009000600ca021c0e50829007e67080428003000400f40598002018a024c001009100460008010801b000400640198002006202ac00122e5014e00080d8809b000437c40458002408a021c0011ff901060008ca4807b000464b403b80022c6201bc001164d00d60008b74806300045bf402f8002305a015c0011951009e0008cd4804700045f1401d80022baa00dc0011655005e0008ad0802b0004581400b80022b7a003c575001d000606e80010016008c00383d711121fa43fd8015002e006c201801d25b2009c046807d0136019c6648b6f010604dc2fe8037008a003c04e8e4d0f3e16e401540278046006c20192d90016005c2e68027001d00ae18092c6804f15d42fe81bf1d6608340cd401d8046005400d800711121fa406e8f5704ea0104046401b81ba005401183d70002009c0078575003a1d441b9801b01ae3c4c97088771e3d009e00a83ba803b002c00b8015004615d472c802111ae4b84281848d1fba344484984e4802f0054707800f26ae383c007801501ba008c00388890fd2100c03588d2802b00a4011400b804609fc00e802704ea00543b4800711121fa420092d900ba002c00b809a803b00543b4817b01ae0d9c06e8001176602a400e80c6804f00543b480d7000e22243f4836701ba00040468017233e2ecc054801d90a2102c4f88e02802f)) (q (ReplayFast.packedGroup 2 0xd47438025113e100c3fd919922a206bc177932d21a200040fc85e1047a482a003c10d000b002c002800680070f5c00582b5003e00848e187230c4a001400480611b0e001c3648e89001e03a486880028017008400f800c800f001c00580d5002d00362bb84b101ba006c8e180130022033c03080ed2196) (q (ReplayFast.packedGroup 1 0x7400380050032000c06e8057000217340178e870b9e227c01d87fb233245440d782ef0762122421e90788003000c4598007000a006400585cd005e) (ReplayFast.packedGroup 0 0x1f801b000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34040 : (runProg 6 (evenMask 217) (s34040,get4 s34040 0) p34040).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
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
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h64 h84 h93 h96 h102 h106 h107 h108 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u118 := (R u126 (R u117 (R u102 Z2806 102) 117) 126)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s34040 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3596,(R Z7751 u28 28),(R u1 Z4 1)⟩,⟨(R u7 Z707 7),Z4655,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 (R u96 Z1541 96) 126),(R Z5474 u107 107),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R Z2479 u64 64),Z7041,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u84 Z181 84),Z3833,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z892 84),Z4847,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u106 (R u102 Z1749 102) 106),Z5705,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨Z2697,Z7208,Z2697,Z2697⟩⟩,⟨⟨(R u71 Z361 71),Z4096,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1077,(R Z5023 u107 107),Z1077,Z1077⟩,⟨(R u117 (R u102 Z1903 102) 117),Z6749,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u121 Z2961 121),(R Z7357 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z550,Z4344,Z550,Z550⟩,⟨(R u121 Z1265 121),Z5315,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),Z6890,(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨Z3378,(R Z7557 u108 108),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3651,(R (R Z7768 u28 28) u52 52),(R u65 Z23 65)⟩,⟨(R u71 Z746 71),(R Z4707 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u96 Z1634 96),(R Z5498 u127 127),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u121 Z2541 121),(R Z7080 u52 52),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z247,Z3883,Z247,Z247⟩,⟨(R Z938 u20 20),Z4889,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1788,(R Z5809 u107 107),Z1788,Z1788⟩,⟨(R u117 Z2761 117),(R Z7252 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4200 u93 93),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1126 u118 118),(R Z5046 u127 127),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1987 7),Z6785,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3048 121),Z7422,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z584,(R Z4396 u93 93),Z584,Z584⟩,⟨(R Z1339 u122 122),Z5355,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2249,Z6910,Z2249,Z2249⟩,⟨Z3428,(R Z7601 u108 108),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3719,(R Z7823 u108 108),(R u1 Z42 1)⟩,⟨(R u96 Z790 96),Z4779,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u96 Z1654 96),(R Z5566 u93 93),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7134 u28 28),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z308 7),(R Z3996 u93 93),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z1000 84),Z4937,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1825,Z5835,Z1825,Z1825⟩,⟨(R u117 Z2852 117),(R Z7276 u52 52),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u106 Z470 106),Z4255,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u71 Z1163 71),(R Z5221 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2023 71),(R Z6835 u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3231,Z7460,Z3231,Z3231⟩⟩,⟨⟨Z638,Z4492,Z638,Z638⟩,⟨Z1379,Z5394,Z1379,Z1379⟩,⟨Z2336,Z6941,Z2336,Z2336⟩,⟨Z3498,(R Z7647 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3776,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u1 Z825 1),(R Z4812 u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1698 65),Z5680,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2649,Z7174,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z329 71),(R Z4048 u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1016 84),(R Z4965 u127 127),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1856,Z6716,Z1856,Z1856⟩,⟨Z2923,Z7301,Z2923,Z2923⟩⟩,⟨⟨Z512,Z4295,Z512,Z512⟩,⟨(R u96 Z1210 96),(R Z5280 u107 107),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u102 Z2070 102),Z6864,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z3328,(R Z7502 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z4620 u107 107) u127 127),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1430,(R Z5416 u127 127),Z1430,Z1430⟩,⟨Z2427,(R (R Z6997 u28 28) u108 108),Z2427,Z2427⟩,⟨Z3546,(R Z7716 u52 52),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3613,(R (R Z7755 u28 28) u108 108),(R u1 Z9 1)⟩,⟨(R u7 Z716 7),Z4667,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 Z1546 126),Z5482,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2500,(R Z7049 u108 108),Z2500,Z2500⟩⟩,⟨⟨(R u84 Z186 84),Z3859,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z901 84),(R Z4870 u107 107),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1754,(R Z5791 u107 107),Z1754,Z1754⟩,⟨(R u84 Z2702 84),(R Z7223 u108 108),(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨(R u71 Z365 71),Z4112,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5030,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u102 Z1954 102),(R Z6754 u28 28),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z3018,(R Z7361 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z557,Z4351,Z557,Z557⟩,⟨(R u121 Z1277 121),Z5321,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),Z6894,(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨Z3385,(R Z7578 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3658,(R Z7780 u52 52),(R u65 Z29 65)⟩,⟨Z754,Z4735,Z754,Z754⟩,⟨(R u96 Z1639 96),(R Z5524 u93 93),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u121 Z2548 121),Z7100,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z287,Z3915,Z287,Z287⟩,⟨Z943,Z4896,Z943,Z943⟩,⟨Z1794,(R (R Z5816 u107 107) u127 127),Z1794,Z1794⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z7256 u28 28),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z421 65),Z4224,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1132 7),(R Z5055 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1995 7),Z6790,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7440 u108 108),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z596 u108 108),(R Z4414 u93 93),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1355,Z5360,Z1355,Z1355⟩,⟨Z2259,Z6917,Z2259,Z2259⟩,⟨Z3441,(R Z7614 u108 108),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3735,(R (R Z7828 u52 52) u108 108),(R u65 Z62 65)⟩,⟨(R u96 Z798 96),Z4787,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R u96 Z1658 96),(R (R Z5571 u93 93) u127 127),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2632,Z7146,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z316 7),(R Z4014 u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1004 84),Z4945,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1833,Z5840,Z1833,Z1833⟩,⟨(R u117 Z2864 117),(R Z7285 u52 52),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u106 Z479 106),Z4268,(R u106 Z479 106),(R u106 Z479 106)⟩,⟨(R u71 Z1171 71),(R Z5230 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2053 u38 38),(R Z6843 u28 28),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u126 Z3301 126),(R Z7470 u108 108),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R Z650 u93 93),(R Z4510 u127 127),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1388,Z5398,Z1388,Z1388⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6949 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3505,Z7659,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3783,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z845 65),(R Z4819 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1706,Z5685,Z1706,Z1706⟩,⟨Z2656,Z7182,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z333 71),Z4060,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u84 Z1020 84),(R Z4973 u93 93),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1865 u108 108),Z6723,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2927 u118 118),Z7309,(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨Z518,Z4308,Z518,Z518⟩,⟨(R u84 Z1220 84),Z5289,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2075,(R Z6870 u108 108),Z2075,Z2075⟩,⟨Z3339,Z7515,Z3339,Z3339⟩⟩,⟨⟨Z683,Z4628,Z683,Z683⟩,⟨(R u84 Z1434 84),(R Z5424 u93 93),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R Z2449 u107 107),(R Z7005 u108 108),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3564,(R (R Z7728 u52 52) u108 108),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3635,(R Z7760 u28 28),(R u1 Z15 1)⟩,⟨(R u7 Z723 7),Z4675,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1568,Z5488,Z1568,Z1568⟩,⟨(R Z2504 u110 110),Z7057,(R Z2504 u110 110),(R Z2504 u110 110)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3863,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z905 84),Z4876,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u106 Z1758 106),(R Z5796 u107 107),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u84 Z2708 84),Z7235,(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4120 u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1105,(R Z5035 u127 127),Z1105,Z1105⟩,⟨(R (R u102 Z1972 102) u110 110),(R Z6760 u108 108),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u57 Z3022 57),(R Z7381 u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z569 u28 28),(R Z4366 u127 127),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5328 u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2202,Z6898,Z2202,Z2202⟩,⟨Z3412,(R Z7589 u28 28),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3668,(R Z7799 u108 108),(R u65 Z33 65)⟩,⟨Z780,Z4749,Z780,Z780⟩,⟨(R u96 Z1643 96),(R Z5530 u93 93),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7114 u108 108),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u102 Z291 102),Z3974,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u84 Z948 84),Z4922,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1815 u107 107),Z5821,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2830,(R Z7263 u52 52),Z2830,Z2830⟩⟩,⟨⟨(R u65 Z428 65),Z4235,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1141 7),Z5205,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2010 71),Z6799,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3115,(R Z7448 u28 28),Z3115,Z3115⟩⟩,⟨⟨Z605,(R (R Z4419 u93 93) u127 127),Z605,Z605⟩,⟨(R Z1364 u28 28),(R Z5383 u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2264 u42 42),Z6925,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3447,(R Z7623 u108 108),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3752,(R Z7837 u108 108),(R u65 Z66 65)⟩,⟨(R u96 Z803 96),Z4793,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u1 Z1668 1),(R (R Z5585 u93 93) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2637 u52 52),(R Z7154 u108 108),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 Z320 71),Z4026,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1008 84),Z4950,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1843 u52 52),(R Z5846 u127 127),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7290 u52 52),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u106 Z484 106),Z4283,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1177,Z5250,Z1177,Z1177⟩,⟨(R u102 Z2058 102),(R Z6847 u28 28),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u126 (R u96 Z3305 96) 126),(R Z7481 u52 52),(R u126 (R u96 Z3305 96) 126),(R u126 (R u96 Z3305 96) 126)⟩⟩,⟨⟨Z654,(R Z4596 u107 107),Z654,Z654⟩,⟨Z1392,Z5403,Z1392,Z1392⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6965,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3521,(R (R Z7695 u28 28) u52 52),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z141,Z3818,Z141,Z141⟩,⟨(R u65 Z856 65),(R Z4824 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1733 u38 38) u42 42),Z5690,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨Z2660,Z7193,Z2660,Z2660⟩⟩,⟨⟨(R u7 Z337 7),(R Z4068 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1044,Z4994,Z1044,Z1044⟩,⟨(R Z1869 u108 108),Z6733,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u57 Z2941 57),Z7325,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z540,(R Z4316 u93 93),Z540,Z540⟩,⟨(R u96 (R u84 Z1225 84) 96),Z5293,(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,⟨(R u57 Z2095 57),(R (R Z6879 u52 52) u108 108),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3353,(R (R Z7527 u28 28) u108 108),Z3353,Z3353⟩⟩,⟨⟨Z692,Z4642,Z692,Z692⟩,⟨(R u84 Z1440 84),Z5446,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z7023 u108 108),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3572,(R Z7738 u28 28),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3644,(R (R (R Z7764 u28 28) u52 52) u108 108),(R u65 Z19 65)⟩,⟨(R u71 Z739 71),(R Z4691 u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u96 Z1584 96),(R Z5493 u127 127),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u57 Z2515 57),Z7070,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3875,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z915,Z4883,Z915,Z915⟩,⟨Z1770,(R (R Z5801 u107 107) u127 127),Z1770,Z1770⟩,⟨(R u84 Z2712 84),(R Z7248 u28 28),(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨(R u1 Z389 1),Z4194,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1114,Z5040,Z1114,Z1114⟩,⟨Z1977,Z6772,Z1977,Z1977⟩,⟨(R u57 Z3032 57),Z7414,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z577,(R (R Z4388 u93 93) u107 107),Z577,Z577⟩,⟨Z1328,(R Z5334 u93 93),Z1328,Z1328⟩,⟨Z2212,Z6902,Z2212,Z2212⟩,⟨Z3422,(R (R Z7593 u28 28) u108 108),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3691,(R (R Z7813 u52 52) u108 108),(R u1 Z38 1)⟩,⟨(R Z784 u32 32),(R Z4775 u107 107),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u96 Z1650 96),(R Z5559 u93 93),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7130 u28 28),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z302 7),Z3986,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z969,Z4930,Z969,Z969⟩,⟨Z1819,Z5826,Z1819,Z1819⟩,⟨Z2843,(R Z7270 u52 52),Z2843,Z2843⟩⟩,⟨⟨Z446,Z4246,Z446,Z446⟩,⟨(R u7 Z1148 7),Z5214,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2018 71),(R Z6814 u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z7452 u28 28),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨Z621,Z4482,Z621,Z621⟩,⟨Z1373,(R (R Z5389 u107 107) u127 127),Z1373,Z1373⟩,⟨(R u46 Z2299 46),(R Z6936 u28 28),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3471,(R Z7633 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3760,(R (R Z7849 u52 52) u108 108),(R u65 Z70 65)⟩,⟨(R u1 Z814 1),(R Z4798 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1689 65),(R Z5675 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2644,(R Z7163 u108 108),Z2644,Z2644⟩⟩,⟨⟨(R u71 Z325 71),Z4038,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1012 84),Z4959,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1848,(R Z5862 u127 127),Z1848,Z1848⟩,⟨Z2910,Z7296,Z2910,Z2910⟩⟩,⟨⟨Z493,Z4287,Z493,Z493⟩,⟨(R (R Z1203 u20 20) u32 32),Z5256,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2064,(R Z6859 u108 108),Z2064,Z2064⟩,⟨Z3319,(R Z7485 u108 108),Z3319,Z3319⟩⟩,⟨⟨Z663,(R Z4610 u107 107),Z663,Z663⟩,⟨(R u96 Z1426 96),Z5409,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2404,(R Z6982 u28 28),Z2404,Z2404⟩,⟨Z3530,Z7705,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3827,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z882,Z4842,Z882,Z882⟩,⟨(R u106 Z1740 106),Z5695,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2664,(R Z7198 u108 108),Z2664,Z2664⟩⟩,⟨⟨(R u7 Z341 7),Z4090,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u117 Z1056 117),Z5000,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1897 u53 53),Z6743,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7346,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4334 u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u57 Z1239 57),Z5304,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6886,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3372,Z7538,Z3372,Z3372⟩⟩,⟨⟨(R Z702 u110 110),(R Z4646 u127 127),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5451,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2461,Z7037,Z2461,Z2461⟩,⟨Z3589,(R (R Z7746 u28 28) u52 52),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3606,(R (R Z7752 u28 28) u52 52),(R u1 Z5 1)⟩,⟨(R u7 Z710 7),Z4661,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 (R u96 Z1542 96) 126),(R Z5475 u107 107),(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨Z2488,(R Z7043 u28 28),Z2488,Z2488⟩⟩,⟨⟨Z182,Z3839,Z182,Z182⟩,⟨(R u84 Z894 84),(R Z4848 u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u102 Z1750 102),(R Z5706 u127 127),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u84 Z2699 84),(R Z7211 u108 108),(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨(R u71 Z362 71),Z4100,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1079,(R Z5027 u107 107),Z1079,Z1079⟩,⟨(R u117 (R u102 Z1905 102) 117),Z6750,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u121 Z2962 121),(R (R Z7358 u28 28) u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z551,Z4346,Z551,Z551⟩,⟨(R u121 Z1270 121),(R Z5318 u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R Z6891 u28 28),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨Z3380,(R Z7561 u108 108),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3653,Z7769,(R u65 Z25 65)⟩,⟨(R u71 Z748 71),Z4722,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u96 Z1635 96),Z5501,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u121 Z2542 121),Z7088,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z268,Z3884,Z268,Z268⟩,⟨(R Z940 u20 20),Z4891,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1790,(R (R Z5810 u107 107) u127 127),Z1790,Z1790⟩,⟨(R u117 Z2764 117),(R (R Z7253 u28 28) u108 108),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4218 u107 107),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1127 u118 118),Z5049,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1990 7),Z6786,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3059 121),(R Z7424 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z593,(R Z4399 u93 93),Z593,Z593⟩,⟨(R Z1340 u122 122),Z5356,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2250,(R Z6913 u108 108),Z2250,Z2250⟩,⟨Z3430,Z7605,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3725,Z7824,(R u1 Z43 1)⟩,⟨(R u96 Z794 96),Z4781,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u96 Z1655 96),(R Z5567 u93 93),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R (R Z2612 u118 118) u122 122),(R (R Z7135 u28 28) u52 52),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z309 7),Z4001,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1001 84),(R Z4938 u93 93),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1827,(R Z5836 u127 127),Z1827,Z1827⟩,⟨(R u117 Z2854 117),(R Z7279 u108 108),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z472,(R Z4259 u93 93),Z472,Z472⟩,⟨(R u71 Z1165 71),(R Z5223 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2030,(R Z6840 u28 28),Z2030,Z2030⟩,⟨(R (R Z3232 u61 61) u64 64),Z7461,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z646 u93 93),Z4495,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1384,Z5395,Z1384,Z1384⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6942 u108 108),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3500,(R (R Z7648 u28 28) u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3778,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u1 Z827 1),(R Z4814 u93 93),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1700 65),Z5681,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2651,(R Z7178 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z330 71),Z4054,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1017 84),(R Z4967 u93 93),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1857,Z6717,Z1857,Z1857⟩,⟨Z2924,(R Z7303 u108 108),Z2924,Z2924⟩⟩,⟨⟨Z514,Z4304,Z514,Z514⟩,⟨(R u96 (R u84 Z1213 84) 96),(R (R Z5284 u107 107) u127 127),(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,⟨(R u102 Z2071 102),(R Z6865 u108 108),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z3333,Z7505,Z3333,Z3333⟩⟩,⟨⟨Z679,Z4621,Z679,Z679⟩,⟨(R u96 (R u84 Z1431 84) 96),(R Z5417 u127 127),(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨Z2429,(R Z6998 u28 28),Z2429,Z2429⟩,⟨Z3547,(R Z7719 u108 108),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3620,(R (R Z7757 u28 28) u52 52),(R u1 Z12 1)⟩,⟨(R u7 Z719 7),Z4668,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1553,Z5485,Z1553,Z1553⟩,⟨(R (R Z2501 u108 108) u110 110),Z7050,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩⟩,⟨⟨(R u84 Z187 84),Z3860,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z902 84),(R Z4873 u107 107),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5793 u107 107),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u84 Z2705 84),Z7224,(R u84 Z2705 84),(R u84 Z2705 84)⟩⟩,⟨⟨(R u71 Z366 71),Z4114,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5031,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u102 Z1957 102),Z6756,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u57 Z3019 57),Z7370,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z559,Z4362,Z559,Z559⟩,⟨Z1288,Z5322,Z1288,Z1288⟩,⟨Z2194,Z6895,Z2194,Z2194⟩,⟨Z3386,Z7581,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3661,(R Z7787 u108 108),(R u65 Z30 65)⟩,⟨Z758,(R Z4737 u93 93),Z758,Z758⟩,⟨(R u96 Z1640 96),(R Z5525 u93 93),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7103 u108 108),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u102 Z288 102),(R Z3939 u107 107),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u84 Z944 84),Z4901,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1803,Z5817,Z1803,Z1803⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7258,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z422 65),Z4227,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1135 7),(R Z5056 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1996 7),(R Z6791 u52 52),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7444 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z597 u108 108),(R Z4415 u93 93),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1358,Z5361,Z1358,Z1358⟩,⟨Z2260,Z6918,Z2260,Z2260⟩,⟨Z3443,Z7615,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3737,(R Z7830 u52 52),(R u65 Z63 65)⟩,⟨Z799,(R Z4790 u107 107),Z799,Z799⟩,⟨Z1659,(R Z5575 u93 93),Z1659,Z1659⟩,⟨Z2633,Z7151,Z2633,Z2633⟩⟩,⟨⟨(R u7 Z317 7),Z4018,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1005 84),Z4946,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1836,Z5841,Z1836,Z1836⟩,⟨(R Z2876 u127 127),(R Z7287 u108 108),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u106 Z481 106),(R Z4278 u107 107),(R u106 Z481 106),(R u106 Z481 106)⟩,⟨(R u71 Z1172 71),(R Z5232 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2054 u38 38),(R (R Z6844 u28 28) u108 108),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u126 Z3302 126),(R Z7472 u52 52),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z651 u93 93),(R Z4590 u107 107),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1389,Z5400,Z1389,Z1389⟩,⟨(R Z2347 u125 125),(R Z6955 u108 108),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3506,(R Z7691 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3784,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z847 65),(R Z4820 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1712,(R Z5686 u127 127),Z1712,Z1712⟩,⟨Z2657,(R Z7184 u108 108),Z2657,Z2657⟩⟩,⟨⟨Z334,Z4062,Z334,Z334⟩,⟨(R u84 Z1021 84),(R Z4977 u93 93),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1866 u108 108),Z6724,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2928 u118 118),(R Z7310 u28 28),(R Z2928 u118 118),(R Z2928 u118 118)⟩⟩,⟨⟨Z519,(R Z4310 u127 127),Z519,Z519⟩,⟨(R u84 Z1221 84),Z5290,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2076,(R Z6874 u108 108),Z2076,Z2076⟩,⟨Z3341,(R Z7518 u108 108),Z3341,Z3341⟩⟩,⟨⟨Z684,Z4630,Z684,Z684⟩,⟨(R u96 (R u84 Z1437 84) 96),(R Z5425 u93 93),(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨(R (R Z2450 u107 107) u127 127),Z7008,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3566,(R Z7729 u108 108),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3637,(R (R Z7761 u28 28) u52 52),(R u1 Z16 1)⟩,⟨(R u7 Z725 7),Z4686,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1569,Z5489,Z1569,Z1569⟩,⟨(R (R Z2506 u108 108) u110 110),(R Z7058 u28 28),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3864,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z906 84),Z4877,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1765,(R Z5797 u107 107),Z1765,Z1765⟩,⟨Z2709,Z7241,Z2709,Z2709⟩⟩,⟨⟨(R u71 Z370 71),Z4190,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1107,Z5036,Z1107,Z1107⟩,⟨(R (R (R u102 Z1974 102) u110 110) u118 118),Z6761,(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R (R u102 Z1974 102) u110 110) u118 118)⟩,⟨(R u57 Z3029 57),(R Z7392 u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z573,(R Z4374 u93 93),Z573,Z573⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5331 u93 93) u107 107),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2204,(R Z6899 u52 52),Z2204,Z2204⟩,⟨Z3413,(R Z7590 u28 28),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3670,(R Z7801 u52 52),(R u65 Z34 65)⟩,⟨(R Z781 u32 32),Z4769,(R Z781 u32 32),(R Z781 u32 32)⟩,⟨(R u96 Z1644 96),(R (R Z5531 u93 93) u127 127),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7118 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u102 Z292 102),Z3976,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u84 Z950 84),(R Z4923 u93 93),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1816 u107 107),(R Z5822 u127 127),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2831,Z7265,Z2831,Z2831⟩⟩,⟨⟨(R u65 Z430 65),Z4236,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1143 7),(R Z5207 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2012 71),(R Z6802 u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z3118 u108 108) u122 122),(R (R Z7449 u28 28) u108 108),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨Z609,(R Z4477 u107 107),Z609,Z609⟩,⟨(R Z1365 u28 28),(R Z5384 u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2266 u42 42),(R Z6928 u108 108),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3454,(R Z7627 u108 108),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3754,(R (R Z7838 u52 52) u108 108),(R u65 Z67 65)⟩,⟨(R u96 Z804 96),Z4794,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u1 Z1672 1),(R Z5672 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2638 u52 52),Z7155,(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u71 Z321 71),Z4028,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1009 84),(R Z4951 u127 127),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R Z1844 u52 52),(R Z5851 u127 127),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7293,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u106 Z485 106),Z4284,(R u106 Z485 106),(R u106 Z485 106)⟩,⟨Z1182,Z5251,Z1182,Z1182⟩,⟨(R u102 Z2059 102),(R Z6852 u108 108),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u126 (R u96 Z3306 96) 126),Z7482,(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩,⟨⟨Z657,(R Z4598 u107 107),Z657,Z657⟩,⟨Z1393,Z5405,Z1393,Z1393⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),(R Z6967 u108 108),(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,⟨Z3522,Z7698,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z156,Z3823,Z156,Z156⟩,⟨Z859,(R (R Z4825 u93 93) u127 127),Z859,Z859⟩,⟨(R (R Z1734 u38 38) u42 42),Z5691,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2661,Z7195,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z338 7),Z4074,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1046 u53 53),Z4995,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z1870 u108 108),Z6735,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u57 Z2945 57),(R Z7333 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z541 u107 107),Z4321,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u96 (R u84 Z1226 84) 96),Z5295,(R u96 (R u84 Z1226 84) 96),(R u96 (R u84 Z1226 84) 96)⟩,⟨(R u57 Z2100 57),(R Z6880 u108 108),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3355,(R (R Z7529 u28 28) u52 52),Z3355,Z3355⟩⟩,⟨⟨Z695,Z4643,Z695,Z695⟩,⟨Z1461,Z5447,Z1461,Z1461⟩,⟨Z2454,(R Z7027 u108 108),Z2454,Z2454⟩,⟨Z3574,(R (R Z7739 u28 28) u52 52),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3645,(R (R Z7765 u28 28) u108 108),(R u65 Z20 65)⟩,⟨(R u71 Z740 71),Z4702,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u96 Z1585 96),Z5494,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u57 Z2516 57),(R Z7072 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3880,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z917,Z4886,Z917,Z917⟩,⟨Z1771,(R Z5802 u107 107),Z1771,Z1771⟩,⟨Z2713,(R Z7249 u28 28),Z2713,Z2713⟩⟩,⟨⟨(R u1 Z392 1),Z4195,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1119,(R Z5041 u127 127),Z1119,Z1119⟩,⟨(R u7 Z1981 7),(R Z6775 u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3033 57),Z7416,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z578,(R Z4391 u93 93),Z578,Z578⟩,⟨Z1331,(R Z5335 u93 93),Z1331,Z1331⟩,⟨Z2215,Z6904,Z2215,Z2215⟩,⟨Z3424,(R Z7594 u28 28),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3694,(R Z7814 u108 108),(R u1 Z39 1)⟩,⟨Z785,Z4776,Z785,Z785⟩,⟨(R u96 Z1651 96),(R Z5560 u93 93),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2602,(R Z7131 u28 28),Z2602,Z2602⟩⟩,⟨⟨(R u7 Z304 7),Z3988,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z997 84),Z4932,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1820,(R Z5827 u127 127),Z1820,Z1820⟩,⟨(R Z2848 u53 53),Z7273,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z452,Z4247,Z452,Z452⟩,⟨(R u7 Z1149 7),Z5215,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2019 71),Z6815,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3123 u108 108) u122 122),Z7454,(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨Z625,Z4485,Z625,Z625⟩,⟨Z1375,Z5390,Z1375,Z1375⟩,⟨Z2310,Z6937,Z2310,Z2310⟩,⟨Z3472,(R Z7639 u108 108),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3762,(R (R Z7851 u52 52) u108 108),(R u65 Z71 65)⟩,⟨(R u1 Z817 1),Z4801,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1692 65),(R Z5677 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2645,(R Z7167 u108 108),Z2645,Z2645⟩⟩,⟨⟨(R u71 Z326 71),Z4042,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1013 84),Z4960,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1850,(R Z5868 u127 127),Z1850,Z1850⟩,⟨Z2912,(R Z7297 u28 28),Z2912,Z2912⟩⟩,⟨⟨Z496,Z4288,Z496,Z496⟩,⟨(R (R Z1204 u20 20) u32 32),(R Z5257 u127 127),(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨(R u102 Z2067 102),Z6860,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z3321,(R Z7491 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u46 Z665 46),(R Z4614 u107 107),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u96 Z1427 96),Z5410,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2407,Z6985,Z2407,Z2407⟩,⟨Z3531,(R Z7708 u108 108),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3828,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z884,Z4843,Z884,Z884⟩,⟨Z1741,Z5696,Z1741,Z1741⟩,⟨Z2665,Z7199,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z342 7),Z4092,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u117 Z1062 117),(R Z5001 u127 127),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u102 Z1899 102),(R Z6744 u108 108),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u121 Z2955 121),(R Z7349 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z546,Z4340,Z546,Z546⟩,⟨(R u57 Z1242 57),(R Z5306 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2126 121),Z6887,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3373,Z7547,Z3373,Z3373⟩⟩,⟨⟨(R Z703 u110 110),(R Z4648 u127 127),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5452,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2463,Z7038,Z2463,Z2463⟩,⟨Z3591,(R Z7747 u28 28),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3610,(R Z7753 u28 28),(R u1 Z6 1)⟩,⟨(R u7 Z713 7),Z4662,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1544 126),(R (R Z5480 u107 107) u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2489,Z7046,Z2489,Z2489⟩⟩,⟨⟨(R u84 Z183 84),Z3854,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z895,(R Z4868 u107 107),Z895,Z895⟩,⟨(R u106 Z1752 106),(R Z5707 u127 127),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2700,(R Z7217 u28 28),Z2700,Z2700⟩⟩,⟨⟨(R u71 Z363 71),Z4103,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1082,(R (R Z5028 u107 107) u127 127),Z1082,Z1082⟩,⟨(R u117 Z1909 117),Z6751,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z2963 121),(R Z7359 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z553,Z4347,Z553,Z553⟩,⟨(R u121 Z1271 121),Z5319,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),Z6892,(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,⟨Z3382,(R Z7563 u108 108),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3654,(R Z7772 u108 108),(R u65 Z26 65)⟩,⟨(R u71 Z749 71),(R Z4730 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u96 Z1637 96),Z5506,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7097 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R Z269 u38 38),Z3895,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z941 u20 20),Z4892,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1791,(R Z5814 u107 107),Z1791,Z1791⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z7254 u28 28),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4220 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1128 u118 118),(R Z5050 u127 127),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1992 7),Z6788,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7430 u108 108),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R Z594 u108 108),(R Z4403 u93 93),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1341,Z5357,Z1341,Z1341⟩,⟨Z2251,(R Z6915 u52 52),Z2251,Z2251⟩,⟨Z3433,(R Z7608 u108 108),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3729,(R Z7825 u52 52),(R u1 Z44 1)⟩,⟨(R u96 Z796 96),Z4782,(R u96 Z796 96),(R u96 Z796 96)⟩,⟨(R u96 Z1656 96),(R Z5569 u93 93),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2613,(R Z7136 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z314 7),Z4002,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z1002 84),Z4940,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1829,(R Z5837 u127 127),Z1829,Z1829⟩,⟨(R u117 Z2855 117),(R Z7283 u108 108),(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u106 Z473 106),(R Z4260 u93 93),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u71 Z1167 71),(R Z5227 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2047,(R Z6841 u28 28),Z2047,Z2047⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7464 u108 108),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z647,Z4506,Z647,Z647⟩,⟨Z1385,(R Z5396 u127 127),Z1385,Z1385⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6944 u52 52),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3501,(R Z7649 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3780,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z840 65),(R (R Z4817 u93 93) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1701 65),Z5682,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2652,Z7179,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z331 71),Z4056,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1018 84),(R Z4971 u93 93),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1860,Z6719,Z1860,Z1860⟩,⟨(R Z2925 u118 118),(R Z7305 u52 52),(R Z2925 u118 118),(R Z2925 u118 118)⟩⟩,⟨⟨Z515,Z4306,Z515,Z515⟩,⟨(R u84 Z1215 84),Z5285,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u102 Z2072 102),Z6866,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z3335,(R Z7508 u108 108),Z3335,Z3335⟩⟩,⟨⟨Z680,Z4622,Z680,Z680⟩,⟨(R u96 Z1432 96),(R Z5419 u93 93),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2431,(R (R Z6999 u28 28) u52 52),Z2431,Z2431⟩,⟨Z3550,(R Z7723 u108 108),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3632,(R Z7758 u28 28),(R u1 Z13 1)⟩,⟨(R u7 Z720 7),(R Z4670 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1564,Z5486,Z1564,Z1564⟩,⟨(R (R Z2502 u108 108) u110 110),Z7054,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩⟩,⟨⟨Z189,Z3861,Z189,Z189⟩,⟨(R u84 Z903 84),(R Z4874 u107 107),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z5794 u107 107),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨Z2706,(R Z7228 u28 28),Z2706,Z2706⟩⟩,⟨⟨(R u71 Z367 71),Z4115,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5033,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u102 Z1963 102),Z6757,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u57 Z3020 57),Z7377,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z561,Z4363,Z561,Z561⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5324,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2196,Z6896,Z2196,Z2196⟩,⟨Z3388,(R Z7584 u108 108),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3663,(R (R Z7792 u52 52) u108 108),(R u65 Z31 65)⟩,⟨Z771,Z4739,Z771,Z771⟩,⟨(R u96 Z1641 96),(R Z5526 u93 93),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7108 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u102 Z289 102),Z3947,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u84 Z945 84),(R Z4903 u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1813 u107 107),Z5818,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7261 u108 108),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u65 Z424 65),Z4228,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1137 7),Z5200,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1997 7),Z6794,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7446 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z598 u108 108),(R Z4416 u93 93),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1361,(R Z5362 u127 127),Z1361,Z1361⟩,⟨Z2261,Z6920,Z2261,Z2261⟩,⟨Z3445,(R Z7616 u52 52),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3741,Z7831,(R u65 Z64 65)⟩,⟨(R u96 Z800 96),Z4791,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R u1 Z1663 1),(R (R Z5576 u93 93) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2634 u52 52),Z7152,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z318 71),Z4020,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1006 84),Z4947,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z1839 u52 52),(R Z5842 u127 127),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2878,(R (R Z7288 u52 52) u108 108),Z2878,Z2878⟩⟩,⟨⟨(R u106 Z482 106),(R Z4279 u107 107),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u71 Z1174 71),(R (R Z5234 u93 93) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2055,(R Z6845 u28 28),Z2055,Z2055⟩,⟨(R u126 (R u96 Z3303 96) 126),Z7474,(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩,⟨⟨Z652,(R Z4592 u107 107),Z652,Z652⟩,⟨Z1390,Z5401,Z1390,Z1390⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6961 u28 28),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3517,(R (R Z7693 u28 28) u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3787,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z849 65),(R Z4821 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1715,Z5687,Z1715,Z1715⟩,⟨Z2658,Z7190,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z335 7),Z4064,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1022 84),(R (R Z4978 u93 93) u127 127),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1867,(R Z6727 u108 108),Z1867,Z1867⟩,⟨(R Z2930 u118 118),Z7313,(R Z2930 u118 118),(R Z2930 u118 118)⟩⟩,⟨⟨Z522,(R Z4311 u127 127),Z522,Z522⟩,⟨(R u96 Z1222 96),(R Z5291 u127 127),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2081,(R Z6876 u52 52),Z2081,Z2081⟩,⟨Z3351,(R Z7522 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z689,Z4631,Z689,Z689⟩,⟨(R u96 (R u84 Z1438 84) 96),(R (R Z5430 u93 93) u127 127),(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨(R Z2451 u127 127),(R Z7018 u108 108),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3568,(R Z7734 u28 28),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3641,(R Z7762 u28 28),(R u1 Z17 1)⟩,⟨(R u71 Z733 71),Z4687,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1574 u32 32),Z5491,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2507,Z7061,Z2507,Z2507⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3866,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z907,Z4881,Z907,Z907⟩,⟨Z1767,(R Z5799 u107 107),Z1767,Z1767⟩,⟨(R u84 Z2710 84),(R Z7244 u108 108),(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨Z386,Z4191,Z386,Z386⟩,⟨Z1108,Z5037,Z1108,Z1108⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),(R Z6762 u52 52),(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨(R u57 Z3030 57),(R Z7407 u108 108),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z574,(R (R Z4386 u93 93) u107 107),Z574,Z574⟩,⟨Z1322,(R Z5332 u93 93),Z1322,Z1322⟩,⟨Z2207,Z6900,Z2207,Z2207⟩,⟨Z3415,(R Z7591 u28 28),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3689,(R Z7808 u108 108),(R u1 Z36 1)⟩,⟨(R Z782 u32 32),(R Z4770 u93 93),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u96 Z1646 96),(R (R Z5552 u93 93) u107 107),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R Z2584 u52 52) u58 58),Z7120,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u102 Z293 102),Z3982,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u84 Z952 84),Z4925,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1817 u107 107),Z5823,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2832,(R Z7268 u108 108),Z2832,Z2832⟩⟩,⟨⟨(R u65 Z431 65),Z4241,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1145 7),(R Z5208 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2013 71),(R Z6808 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z3119 u122 122),(R Z7450 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z615,(R Z4478 u107 107),Z615,Z615⟩,⟨Z1370,(R Z5385 u107 107),Z1370,Z1370⟩,⟨(R Z2268 u42 42),Z6933,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3469,(R (R Z7628 u52 52) u108 108),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3756,(R Z7843 u108 108),(R u65 Z68 65)⟩,⟨Z806,Z4796,Z806,Z806⟩,⟨(R u1 Z1674 1),(R Z5673 u107 107),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2640,(R Z7156 u52 52),Z2640,Z2640⟩⟩,⟨⟨(R u71 Z322 71),Z4030,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1010 84),Z4954,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1845,(R Z5852 u127 127),Z1845,Z1845⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7294,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u106 Z486 106),Z4285,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨Z1186,Z5253,Z1186,Z1186⟩,⟨Z2061,Z6853,Z2061,Z2061⟩,⟨Z3317,(R Z7483 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u46 Z659 46),(R Z4602 u107 107),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u96 Z1421 96),Z5406,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2401,(R Z6972 u28 28),Z2401,Z2401⟩,⟨Z3524,(R Z7701 u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3824,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z864,(R Z4840 u107 107),Z864,Z864⟩,⟨(R Z1736 u42 42),(R Z5692 u127 127),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2662,Z7196,Z2662,Z2662⟩⟩,⟨⟨(R u7 Z339 7),(R Z4086 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1049 u53 53),Z4996,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R (R Z1894 u38 38) u53 53),(R Z6738 u28 28),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u57 Z2946 57),Z7336,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z543 u107 107),Z4322,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u84 Z1227 84),Z5296,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6884,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3357,Z7532,Z3357,Z3357⟩⟩,⟨⟨(R Z700 u110 110),Z4644,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5448,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u46 Z2456 46),(R Z7031 u108 108),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3575,(R Z7741 u28 28),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3647,(R (R Z7766 u28 28) u52 52),(R u65 Z21 65)⟩,⟨(R u71 Z742 71),Z4703,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5496,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u121 Z2535 121),Z7075,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3881,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z928,Z4887,Z928,Z928⟩,⟨Z1773,(R Z5804 u107 107),Z1773,Z1773⟩,⟨(R u117 Z2757 117),(R Z7250 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u1 Z396 1),Z4196,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1124 u118 118),Z5042,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1984 7),(R Z6783 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3034 57),Z7418,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z580,(R Z4392 u93 93),Z580,Z580⟩,⟨(R Z1336 u122 122),(R Z5337 u93 93),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2247,(R Z6907 u28 28),Z2247,Z2247⟩,⟨Z3425,(R (R Z7595 u28 28) u52 52),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3696,(R Z7819 u108 108),(R u1 Z40 1)⟩,⟨(R u96 Z787 96),Z4777,(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R u96 Z1652 96),(R Z5564 u93 93),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R (R Z2607 u118 118) u122 122),(R Z7132 u28 28),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z305 7),Z3990,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z998 84),Z4934,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1822,Z5830,Z1822,Z1822⟩,⟨Z2850,(R Z7274 u108 108),Z2850,Z2850⟩⟩,⟨⟨(R Z462 u42 42),Z4248,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u71 Z1158 71),Z5217,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2021 71),Z6831,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3203 126),Z7455,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z629,Z4486,Z629,Z629⟩,⟨Z1377,Z5391,Z1377,Z1377⟩,⟨(R Z2321 u61 61),Z6939,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3475,(R Z7645 u28 28),Z3475,Z3475⟩⟩⟩,⟨⟨⟨Z87,Z3763,Z87,Z87⟩,⟨(R u1 Z819 1),Z4805,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u65 Z1694 65),(R Z5678 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2646,(R (R Z7168 u52 52) u108 108),Z2646,Z2646⟩⟩,⟨⟨(R u71 Z327 71),Z4044,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1014 84),Z4961,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1851,Z6713,Z1851,Z1851⟩,⟨Z2914,Z7298,Z2914,Z2914⟩⟩,⟨⟨Z499,Z4291,Z499,Z499⟩,⟨(R Z1205 u20 20),(R Z5277 u107 107),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u102 Z2068 102),(R Z6861 u52 52),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨Z3325,Z7494,Z3325,Z3325⟩⟩,⟨⟨(R u46 Z667 46),(R (R Z4618 u107 107) u127 127),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u84 Z1428 84),(R Z5411 u127 127),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2413,(R Z6988 u108 108),Z2413,Z2413⟩,⟨Z3534,Z7713,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3829,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z888 u20 20),Z4844,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u106 (R u102 Z1743 102) 106),(R Z5697 u127 127),(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨Z2695,Z7201,Z2695,Z2695⟩⟩,⟨⟨(R u7 Z343 7),Z4093,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1070 u93 93),(R Z5021 u107 107),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u117 (R u102 Z1900 102) 117),Z6745,(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨(R u121 Z2956 121),(R Z7355 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z547,Z4342,Z547,Z547⟩,⟨(R u57 Z1245 57),(R Z5311 u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2128 121),Z6888,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3375,(R Z7548 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R Z704 u110 110),Z4650,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R Z1473 u61 61),(R Z5453 u127 127),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u46 Z2467 46),Z7039,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3593,(R Z7749 u28 28),Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3611,(R Z7754 u28 28),(R u1 Z7 1)⟩,⟨(R u7 Z714 7),Z4666,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 Z1545 126),Z5481,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2490,Z7047,Z2490,Z2490⟩⟩,⟨⟨Z185,Z3858,Z185,Z185⟩,⟨Z897,(R Z4869 u107 107),Z897,Z897⟩,⟨(R u106 Z1753 106),(R Z5790 u107 107),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u84 Z2701 84),Z7220,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u71 Z364 71),Z4104,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1088,Z5029,Z1088,Z1088⟩,⟨(R u102 Z1951 102),Z6753,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z7360 u28 28) u52 52),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z555,Z4350,Z555,Z555⟩,⟨(R u121 Z1276 121),Z5320,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6893,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3384,(R Z7568 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3656,(R Z7778 u108 108),(R u65 Z28 65)⟩,⟨(R u71 Z751 71),(R Z4731 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u96 Z1638 96),(R (R Z5523 u93 93) u107 107),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u121 Z2547 121),Z7099,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R Z270 u38 38),Z3907,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z942 u20 20),(R Z4893 u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1792,(R (R Z5815 u107 107) u127 127),Z1792,Z1792⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R Z7255 u28 28) u52 52),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z418 65),Z4223,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1129,Z5054,Z1129,Z1129⟩,⟨(R u7 Z1993 7),(R Z6789 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3071,Z7437,Z3071,Z3071⟩⟩,⟨⟨(R Z595 u108 108),(R Z4411 u93 93),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1352,Z5358,Z1352,Z1352⟩,⟨Z2252,Z6916,Z2252,Z2252⟩,⟨Z3437,Z7613,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3732,(R Z7827 u108 108),(R u1 Z45 1)⟩,⟨Z797,(R Z4783 u127 127),Z797,Z797⟩,⟨(R u96 Z1657 96),(R Z5570 u93 93),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2629,Z7145,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z315 7),Z4003,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1003 84),Z4944,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1831,Z5838,Z1831,Z1831⟩,⟨(R u117 Z2863 117),Z7284,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u106 Z476 106),Z4266,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u71 Z1169 71),(R Z5228 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2052 u38 38),(R Z6842 u28 28),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7469,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z649 u93 93),Z4508,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1386,Z5397,Z1386,Z1386⟩,⟨(R (R Z2345 u110 110) u125 125),Z6945,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3503,(R (R Z7650 u28 28) u52 52),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3782,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z843 65),(R Z4818 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1703 65),Z5684,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2655,Z7181,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z332 71),Z4058,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1019 84),(R Z4972 u93 93),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1863,(R Z6721 u28 28),Z1863,Z1863⟩,⟨(R Z2926 u118 118),Z7308,(R Z2926 u118 118),(R Z2926 u118 118)⟩⟩,⟨⟨Z517,Z4307,Z517,Z517⟩,⟨(R u96 (R u84 Z1219 84) 96),Z5287,(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨Z2074,(R Z6867 u52 52),Z2074,Z2074⟩,⟨Z3337,(R Z7512 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z681,Z4624,Z681,Z681⟩,⟨(R u96 Z1433 96),(R Z5423 u93 93),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R (R Z2448 u107 107) u127 127),Z7002,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3563,(R Z7727 u108 108),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3633,(R (R Z7759 u28 28) u108 108),(R u1 Z14 1)⟩,⟨(R u7 Z722 7),(R Z4672 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1566,(R Z5487 u127 127),Z1566,Z1566⟩,⟨(R (R Z2503 u108 108) u110 110),Z7056,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩⟩,⟨⟨Z194,Z3862,Z194,Z194⟩,⟨(R u84 Z904 84),(R (R Z4875 u107 107) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u102 Z1757 102),(R (R Z5795 u107 107) u127 127),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u84 Z2707 84),(R Z7234 u108 108),(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u71 Z368 71),Z4116,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1103,Z5034,Z1103,Z1103⟩,⟨(R (R (R u102 Z1971 102) u110 110) u118 118),Z6759,(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R (R u102 Z1971 102) u110 110) u118 118)⟩,⟨(R u57 Z3021 57),Z7378,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z564,Z4364,Z564,Z564⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5326 u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2198,(R Z6897 u108 108),Z2198,Z2198⟩,⟨Z3390,(R Z7588 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3665,(R Z7793 u108 108),(R u65 Z32 65)⟩,⟨(R Z779 u32 32),Z4745,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u96 Z1642 96),(R Z5529 u93 93),(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2560,Z7110,Z2560,Z2560⟩⟩,⟨⟨Z290,Z3967,Z290,Z290⟩,⟨(R u84 Z947 84),Z4921,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1814,Z5820,Z1814,Z1814⟩,⟨Z2825,Z7262,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z427 65),Z4231,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1139 7),Z5203,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2007 71),Z6798,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7447 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z599,(R (R Z4418 u93 93) u127 127),Z599,Z599⟩,⟨(R Z1363 u28 28),(R Z5382 u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2262,(R Z6922 u28 28),Z2262,Z2262⟩,⟨Z3446,(R Z7619 u108 108),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3746,(R Z7832 u52 52),(R u65 Z65 65)⟩,⟨Z802,Z4792,Z802,Z802⟩,⟨(R u1 Z1666 1),(R Z5579 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2635 u52 52),Z7153,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z319 71),Z4022,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1007 84),Z4949,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1842 u52 52),Z5845,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2888,(R Z7289 u108 108),Z2888,Z2888⟩⟩,⟨⟨Z483,Z4282,Z483,Z483⟩,⟨(R u71 Z1175 71),(R Z5249 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u102 Z2057 102),(R (R Z6846 u28 28) u52 52),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u126 Z3304 126),(R Z7479 u108 108),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z653,(R Z4594 u107 107),Z653,Z653⟩,⟨Z1391,(R Z5402 u127 127),Z1391,Z1391⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6964,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3519,(R Z7694 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3789,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z854 65),(R Z4823 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1728,Z5688,Z1728,Z1728⟩,⟨Z2659,(R Z7192 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z336 7),(R Z4067 u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1023,(R Z4993 u107 107),Z1023,Z1023⟩,⟨(R Z1868 u108 108),Z6731,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u57 Z2939 57),(R Z7322 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z525,(R Z4312 u127 127),Z525,Z525⟩,⟨(R u96 Z1223 96),Z5292,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2083,(R Z6878 u108 108),Z2083,Z2083⟩,⟨Z3352,(R Z7526 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z690,Z4638,Z690,Z690⟩,⟨(R u96 Z1439 96),(R Z5445 u107 107),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z7020 u52 52),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3570,(R (R Z7737 u28 28) u108 108),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3642,(R (R Z7763 u28 28) u108 108),(R u1 Z18 1)⟩,⟨(R u71 Z736 71),Z4688,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1578 u32 32),Z5492,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u57 Z2509 57),Z7068,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3868,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z909,(R Z4882 u127 127),Z909,Z909⟩,⟨Z1768,(R Z5800 u107 107),Z1768,Z1768⟩,⟨(R u84 Z2711 84),Z7245,(R u84 Z2711 84),(R u84 Z2711 84)⟩⟩,⟨⟨Z387,Z4192,Z387,Z387⟩,⟨Z1110,Z5039,Z1110,Z1110⟩,⟨(R (R (R u102 Z1976 102) u110 110) u118 118),(R Z6769 u28 28),(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R (R u102 Z1976 102) u110 110) u118 118)⟩,⟨(R u57 Z3031 57),(R Z7413 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z575,(R (R Z4387 u93 93) u107 107),Z575,Z575⟩,⟨Z1326,(R Z5333 u93 93),Z1326,Z1326⟩,⟨Z2210,Z6901,Z2210,Z2210⟩,⟨Z3417,(R Z7592 u28 28),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3690,(R Z7812 u108 108),(R u1 Z37 1)⟩,⟨(R Z783 u32 32),Z4772,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u96 Z1649 96),(R (R Z5553 u93 93) u107 107),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7121,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z294,Z3984,Z294,Z294⟩,⟨Z958,Z4929,Z958,Z958⟩,⟨Z1818,Z5825,Z1818,Z1818⟩,⟨Z2834,Z7269,Z2834,Z2834⟩⟩,⟨⟨Z440,Z4244,Z440,Z440⟩,⟨(R u7 Z1146 7),Z5210,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2016 71),Z6811,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3120 u108 108) u122 122),(R (R Z7451 u28 28) u52 52),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨Z620,(R Z4479 u107 107),Z620,Z620⟩,⟨Z1372,(R Z5387 u107 107),Z1372,Z1372⟩,⟨Z2295,Z6934,Z2295,Z2295⟩,⟨Z3470,(R Z7629 u108 108),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3757,(R (R Z7844 u52 52) u108 108),(R u65 Z69 65)⟩,⟨Z811,Z4797,Z811,Z811⟩,⟨(R u1 Z1675 1),(R Z5674 u107 107),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2642,Z7157,Z2642,Z2642⟩⟩,⟨⟨(R u71 Z324 71),Z4031,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1011 84),Z4958,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1847,(R Z5861 u127 127),Z1847,Z1847⟩,⟨Z2909,Z7295,Z2909,Z2909⟩⟩,⟨⟨Z487,Z4286,Z487,Z487⟩,⟨Z1198,Z5255,Z1198,Z1198⟩,⟨Z2062,Z6856,Z2062,Z2062⟩,⟨Z3318,(R (R Z7484 u52 52) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u46 Z661 46),(R Z4603 u107 107),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u96 (R u84 Z1425 84) 96),(R Z5407 u127 127),(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨Z2402,(R Z6978 u108 108),Z2402,Z2402⟩,⟨Z3528,Z7704,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z163,Z3826,Z163,Z163⟩,⟨Z873,Z4841,Z873,Z873⟩,⟨(R (R Z1738 u38 38) u42 42),Z5693,(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨Z2663,Z7197,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z340 7),(R Z4088 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u117 Z1053 117),Z4999,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R Z1895 u38 38) u53 53),Z6741,(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,⟨(R u57 Z2947 57),(R Z7343 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z544 u107 107),Z4323,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1235,(R Z5297 u127 127),Z1235,Z1235⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6885,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3359,(R Z7535 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R Z701 u110 110),(R Z4645 u127 127),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5449,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2459,(R (R Z7032 u52 52) u108 108),Z2459,Z2459⟩,⟨Z3579,(R (R Z7744 u28 28) u108 108),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3649,(R Z7767 u28 28),(R u65 Z22 65)⟩,⟨(R u71 Z745 71),Z4704,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u96 Z1633 96),Z5497,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7078 u108 108),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3882,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z935,(R Z4888 u127 127),Z935,Z935⟩,⟨Z1787,(R (R Z5806 u107 107) u127 127),Z1787,Z1787⟩,⟨(R u117 Z2758 117),(R Z7251 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4199 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1125 u118 118),Z5045,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1986 7),Z6784,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3046 121),(R Z7419 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z583,(R Z4394 u93 93),Z583,Z583⟩,⟨(R Z1337 u122 122),(R Z5354 u107 107),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2248,Z6908,Z2248,Z2248⟩,⟨Z3427,(R Z7596 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3716,(R Z7821 u52 52),(R u1 Z41 1)⟩,⟨Z788,Z4778,Z788,Z788⟩,⟨(R u96 Z1653 96),(R (R Z5565 u93 93) u127 127),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R Z2608 u118 118) u122 122),(R (R Z7133 u28 28) u108 108),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z306 7),(R Z3994 u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z999 84),(R Z4936 u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1823,(R Z5831 u127 127),Z1823,Z1823⟩,⟨(R Z2851 u53 53),Z7275,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R Z465 u42 42),Z4254,(R Z465 u42 42),(R Z465 u42 42)⟩,⟨(R u71 Z1161 71),Z5219,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2022 71),Z6832,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126),(R Z7459 u52 52),(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126),(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨Z632,Z4487,Z632,Z632⟩,⟨Z1378,Z5392,Z1378,Z1378⟩,⟨Z2334,Z6940,Z2334,Z2334⟩,⟨Z3489,(R Z7646 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z88,Z3775,Z88,Z88⟩,⟨(R u1 Z823 1),Z4807,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1695 65),(R (R Z5679 u107 107) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2647,Z7173,Z2647,Z2647⟩⟩,⟨⟨(R u71 Z328 71),(R Z4046 u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1015 84),Z4964,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1854,Z6714,Z1854,Z1854⟩,⟨Z2921,Z7300,Z2921,Z2921⟩⟩,⟨⟨Z503,Z4294,Z503,Z503⟩,⟨(R (R Z1207 u20 20) u32 32),(R Z5278 u107 107),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R u102 Z2069 102),Z6863,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨Z3326,(R Z7497 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u46 Z670 46),(R (R Z4619 u107 107) u127 127),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u84 Z1429 84),Z5415,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2423,(R Z6995 u28 28),Z2423,Z2423⟩,⟨Z3545,(R Z7714 u108 108),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3830,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z891 84),Z4846,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u102 Z1744 102),Z5699,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u84 Z2696 84),(R Z7205 u28 28),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u7 Z344 7),Z4095,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1076,(R Z5022 u107 107),Z1076,Z1076⟩,⟨(R u102 Z1902 102),(R Z6746 u52 52),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u121 Z2957 121),(R Z7356 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z548,Z4343,Z548,Z548⟩,⟨(R u57 Z1248 57),(R Z5312 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 Z2171 106),Z6889,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3376,(R Z7550 u52 52),Z3376,Z3376⟩⟩,⟨⟨Z705,Z4654,Z705,Z705⟩,⟨(R u126 (R u96 Z1539 96) 126),(R Z5473 u107 107),(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨Z2472,Z7040,Z2472,Z2472⟩,⟨Z3594,(R (R Z7750 u28 28) u108 108),Z3594,Z3594⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34040 ok34040)
