import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s33928 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408183) (lf 90117) (lf 90117)) (node (lf 35736342732825) (lf 1035913683047809052) (lf 35736342732825) (lf 35736342732825)) (node (lf 12027736546106338197510) (lf 1103490769752735756) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61029808365607) (lf 108864000032838) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 614411) (lf 3391851) (lf 614411) (lf 614411)) (node (lf 8486322024707295297670) (lf 1144039658134208556) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449731147) (lf 1103486374122078256) (lf 7449731147) (lf 7449731147)) (lf 132507192058063)) (node (node (lf 12013723795) (lf 126452897726516) (lf 12013723795) (lf 12013723795)) (node (lf 1466419) (lf 1144046255204073524) (lf 1466419) (lf 1466419)) (node (lf 9003002017000365523092) (lf 6493920523659648335884) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8523800631)) (node (node (lf 10268893321) (lf 1035911484024455192) (lf 10268893321) (lf 10268893321)) (node (lf 35738356211759) (lf 1117024657037197376) (lf 35738356211759) (lf 35738356211759)) (node (lf 14698602703) (lf 936849887629803542) (lf 14698602703) (lf 14698602703)) (lf 3383707))) (node (node (node (lf 1335431) (lf 3227975) (lf 1335431) (lf 1335431)) (node (lf 8264866511433774596240) (lf 8855473069064303984668) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 14027366537) (lf 1103466581167652886) (lf 14027366537) (lf 14027366537)) (lf 62129454243941)) (node (node (lf 647199) (lf 3375481) (lf 647199) (lf 647199)) (node (lf 101166882259080) (lf 116553870213172) (lf 101166882259080) (lf 101166882259080)) (node (lf 12396644407632502292496) (lf 1103496271069052996) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 9372022478413690945710)) (node (node (lf 86321931657363) (lf 117656804573248) (lf 86321931657363) (lf 86321931657363)) (node (lf 30239992635415) (lf 8855401025763917086774) (lf 30239992635415) (lf 30239992635415)) (node (lf 14430134423) (lf 7674566187574735667212) (lf 14430134423) (lf 14430134423)) (lf 206716307161192)) (node (node (lf 10404368998033136959498) (lf 1053925882802470936) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 35738356162593) (lf 9150611997831264501844) (lf 35738356162593) (lf 35738356162593)) (node (lf 193520556703776) (lf 7674584212968361459744) (lf 193520556703776) (lf 193520556703776)) (lf 3260687))) (node (node (node (lf 9463472261) (lf 3375445) (lf 9463472261) (lf 9463472261)) (node (lf 11476983971) (lf 918834384642424876) (lf 11476983971) (lf 11476983971)) (node (lf 129207314800843) (lf 1103478676466827296) (lf 129207314800843) (lf 129207314800843)) (lf 131407411765419)) (node (node (lf 2214731789) (lf 9060122635) (lf 2214731789) (lf 2214731789)) (node (lf 1433647) (lf 963886874261880884) (lf 1433647) (lf 1433647)) (node (lf 15101206673) (lf 828743704423596040) (lf 15101206673) (lf 15101206673)) (lf 1153054011731837136)) (node (node (lf 47832446984211) (lf 1080981567373705302) (lf 47832446984211) (lf 47832446984211)) (node (lf 100617327796375) (lf 1026937269984591936) (lf 100617327796375) (lf 100617327796375)) (node (lf 1745049) (lf 828747003763834900) (lf 1745049) (lf 1745049)) (lf 1720444884563640382)) (node (node (lf 88521223397517) (lf 8486511163792654336024) (lf 88521223397517) (lf 88521223397517)) (node (lf 14161633475) (lf 8855473106447699329120) (lf 14161633475) (lf 14161633475)) (node (lf 7181492323) (lf 7674728328156437577760) (lf 7181492323) (lf 7181492323)) (lf 3195163))) (node (node (node (lf 1237127) (lf 3375457) (lf 1237127) (lf 1237127)) (node (lf 1368103) (lf 963882476215304236) (lf 1368103) (lf 1368103)) (node (lf 121509793849485) (lf 134701181108260) (lf 121509793849485) (lf 121509793849485)) (lf 62129856929839)) (node (node (lf 11879587985) (lf 85770967187484) (lf 11879587985) (lf 11879587985)) (node (lf 12819226795) (lf 1053962166686400564) (lf 12819226795) (lf 12819226795)) (node (lf 14430134467) (lf 6493992579054663139336) (lf 14430134467) (lf 14430134467)) (lf 2023635)) (node (node (lf 7896026205551422750854) (lf 7895909108658213191704) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12819259563) (lf 1080983764853276736) (lf 12819259563) (lf 12819259563)) (node (lf 14832853205) (lf 6125039690877872898070) (lf 14832853205) (lf 14832853205)) (lf 17249018097)) (node (node (lf 4228112411) (lf 819740897712701468) (lf 4228112411) (lf 4228112411)) (node (lf 125908377182403) (lf 1103478674856214536) (lf 125908377182403) (lf 125908377182403)) (node (lf 1603338648727339076) (lf 101166210678822) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3260711)))) (node (node (node (node (lf 155659) (lf 3309887) (lf 155659) (lf 155659)) (node (lf 53328528744465) (lf 8412670146501176623132) (lf 53328528744465) (lf 53328528744465)) (node (lf 14430036163) (lf 1103464382010146836) (lf 14430036163) (lf 14430036163)) (node (lf 131407143526567) (lf 1071971072872398928) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 81000834017446539126980612) (lf 3244399) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12416589991) (lf 1117024657037197356) (lf 12416589991) (lf 12416589991)) (node (lf 1712335) (lf 1103496269726875696) (lf 1712335) (lf 1712335)) (lf 140203773485287)) (node (node (lf 7748434236364146507923) (lf 100064618348598) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691405331) (lf 981884780365217846) (lf 3691405331) (lf 3691405331)) (node (lf 12618104419007622332438) (lf 7305577262904345001996) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 17114800375)) (node (node (lf 10268876937) (lf 819738699360550936) (lf 10268876937) (lf 10268876937)) (node (lf 11732696719620923834398) (lf 8486529206778466173004) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 17114554527) (lf 8781505945485701529622) (lf 17114554527) (lf 17114554527)) (lf 3260681))) (node (node (node (lf 1597603) (lf 3162443) (lf 1597603) (lf 1597603)) (node (lf 1008894837687255184) (lf 112155286732844) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1663051) (lf 1103478675795738646) (lf 1663051) (lf 1663051)) (lf 1621357445551800420)) (node (node (lf 1302673) (lf 3473785) (lf 1302673) (lf 1302673)) (node (lf 11745452195) (lf 125351036977204) (lf 11745452195) (lf 11745452195)) (node (lf 14027448525) (lf 1103512763877933126) (lf 14027448525) (lf 14027448525)) (lf 62129856716849)) (node (node (lf 117108525670533) (lf 126450682822667) (lf 117108525670533) (lf 117108525670533)) (node (lf 11437512780695877238806) (lf 9150611981338590085174) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16577650839) (lf 792710507210866700) (lf 16577650839) (lf 16577650839)) (lf 17249018103)) (node (node (lf 120407060603027) (lf 8412634115505134338072) (lf 120407060603027) (lf 120407060603027)) (node (lf 4765294659) (lf 9150666041026793046100) (lf 4765294659) (lf 4765294659)) (node (lf 15101305041) (lf 7231871362397781671968) (lf 15101305041) (lf 15101305041)) (lf 3227925))) (node (node (node (lf 11074117765) (lf 3490133) (lf 11074117765) (lf 11074117765)) (node (lf 15235113123) (lf 1116992771199516716) (lf 15235113123) (lf 15235113123)) (node (lf 1053962173398221003) (lf 1103492970118201376) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 1071986469458493610)) (node (node (lf 3288473609) (lf 83571943833624) (lf 3288473609) (lf 3288473609)) (node (lf 7449485359) (lf 1035944469373550644) (lf 7449485359) (lf 7449485359)) (node (lf 1728595) (lf 5903633718300100444168) (lf 1728595) (lf 1728595)) (lf 1153054011731607728)) (node (node (lf 84023517546408279848181766) (lf 1035947770123173978) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 135801968320663) (lf 1117009263874179136) (lf 135801968320663) (lf 135801968320663)) (node (lf 1117015867253227672) (lf 7305631310497920057364) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 17249067255)) (node (node (lf 121506840682637) (lf 8855464059666025971736) (lf 121506840682637) (lf 121506840682637)) (node (lf 55531042021443) (lf 9372026978707803340900) (lf 55531042021443) (lf 55531042021443)) (node (lf 15772459235) (lf 765702103586127908) (lf 15772459235) (lf 15772459235)) (lf 3178785))) (node (node (node (lf 9739988966106397196292) (lf 3514795) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10847144907794593103878) (lf 981901273039798316) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 130305886822541) (lf 1103486373450989606) (lf 130305886822541) (lf 130305886822541)) (lf 69826438324271)) (node (node (lf 1204243) (lf 9060220972) (lf 1204243) (lf 1204243)) (node (lf 16040583343) (lf 1035951066443415604) (lf 16040583343) (lf 16040583343)) (node (lf 8043744303020015894674) (lf 7674593206973476683784) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1728691)) (node (node (lf 18143619768329) (lf 9371648634557661675544) (lf 18143619768329) (lf 18143619768329)) (node (lf 12752142506) (lf 1080987063388209216) (lf 12752142506) (lf 12752142506)) (node (lf 15101304989) (lf 720658410730946582) (lf 15101304989) (lf 15101304989)) (lf 3162371)) (node (node (lf 12819112095) (lf 1008892084880834588) (lf 12819112095) (lf 12819112095)) (node (lf 15369674949) (lf 1103490769484300296) (lf 15369674949) (lf 15369674949)) (node (lf 125909316706469) (lf 882806693846089776) (lf 125909316706469) (lf 125909316706469)) (lf 3195179)))) (node (node (node (node (lf 548883) (lf 3522881) (lf 548883) (lf 548883)) (node (lf 87046201075363972919820304) (lf 8412679153700431380508) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 8486466157489704943750) (lf 1103478675661520916) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 131407143297191)) (node (node (lf 918820095555379332) (lf 3408241) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11879620745) (lf 963870381587218484) (lf 11879620745) (lf 11879620745)) (node (lf 16040714443) (lf 134703329247300) (lf 16040714443) (lf 16040714443)) (lf 140203773485231)) (node (node (lf 46731190542357) (lf 1026920779659116598) (lf 46731190542357) (lf 46731190542357)) (node (lf 12282388627) (lf 1053942375476887606) (lf 12282388627) (lf 12282388627)) (node (lf 14430134471) (lf 8781316788803793485836) (lf 14430134471) (lf 14430134471)) (lf 17114783975)) (node (node (lf 12416458905) (lf 8412535036313332006936) (lf 12416458905) (lf 12416458905)) (node (lf 17114325175) (lf 9150621000632472748108) (lf 17114325175) (lf 17114325175)) (node (lf 1008926177661403294) (lf 828750302701420570) (lf 1008926177661403294) (lf 1008926177661403294)) (lf 3195149))) (node (node (node (lf 1409359877) (lf 3391821) (lf 1409359877) (lf 1409359877)) (node (lf 3422855203) (lf 123151745187884) (lf 3422855203) (lf 3422855203)) (node (lf 99739700883462732043010058) (lf 1103496267982045206) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 61030076604459)) (node (node (lf 1433735) (lf 3219847) (lf 1433735) (lf 1433735)) (node (lf 26941055131685) (lf 136347495432244) (lf 26941055131685) (lf 26941055131685)) (node (lf 16174948559) (lf 1103512764549021776) (lf 16174948559) (lf 16174948559)) (lf 1657386792259289136)) (node (node (lf 954846693886673028) (lf 1008922873824018516) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015777091751) (lf 9150666024534118629430) (lf 105015777091751) (lf 105015777091751)) (node (lf 14430150809) (lf 6124994653782087483412) (lf 14430150809) (lf 14430150809)) (lf 2105581)) (node (node (lf 1286173) (lf 8412670144302153367576) (lf 1286173) (lf 1286173)) (node (lf 5033746499) (lf 8486529212276024311894) (lf 5033746499) (lf 5033746499)) (node (lf 17248821457) (lf 8781397864592202580000) (lf 17248821457) (lf 17248821457)) (lf 3227927))) (node (node (node (lf 13221798021) (lf 3424599) (lf 13221798021) (lf 13221798021)) (node (lf 55528894275619) (lf 119852807749676) (lf 55528894275619) (lf 55528894275619)) (node (lf 44535388921869) (lf 1103473179177041956) (lf 44535388921869) (lf 44535388921869)) (lf 15906726093)) (node (node (lf 5436219409) (lf 963853892201398296) (lf 5436219409) (lf 5436219409)) (node (lf 4228243495) (lf 1008923970718318644) (lf 4228243495) (lf 4228243495)) (node (lf 5704933395) (lf 7305586267904576503816) (lf 5704933395) (lf 5704933395)) (lf 811091)) (node (node (lf 118209782161559) (lf 1117015861950873696) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076626847213796245654) (lf 1026938369496236096) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 190221619118106) (lf 6493992585651732906004) (lf 190221619118106) (lf 190221619118106)) (lf 17249067199)) (node (node (lf 990879889489084556) (lf 9371981900930087698456) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11953940561512599404548) (lf 9372063014101892137072) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15504007363) (lf 1071957877390688292) (lf 15504007363) (lf 15504007363)) (lf 3326241))) (node (node (node (lf 1188963496839159814) (lf 3457381) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 11745419427) (lf 1144030862041055276) (lf 11745419427) (lf 11745419427)) (node (lf 8707854109071898132620) (lf 1103496269055787046) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 110620845065368920025317422)) (node (node (lf 1812127763) (lf 100064618266676) (lf 1812127763) (lf 1812127763)) (node (lf 62126769446957) (lf 1117018059967332404) (lf 62126769446957) (lf 62126769446957)) (node (lf 186922681647124) (lf 101164197412872) (lf 186922681647124) (lf 186922681647124)) (lf 2007253)) (node (node (lf 1261025489527668744) (lf 1026904284635430936) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 104465551409306) (lf 1117018059967332416) (lf 104465551409306) (lf 104465551409306)) (node (lf 15101288663) (lf 828752501456273430) (lf 15101288663) (lf 15101288663)) (lf 3260675)) (node (node (lf 1302683) (lf 1116978477548339228) (lf 1302683) (lf 1302683)) (node (lf 117111747289221) (lf 1103512759717183496) (lf 117111747289221) (lf 117111747289221)) (node (lf 1099004218327990436) (lf 882809992917844030) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3211569)))) (node (node (node (node (lf 1204357) (lf 3227973) (lf 1204357) (lf 1204357)) (node (lf 88521223381137) (lf 8855446047466539712540) (lf 88521223381137) (lf 88521223381137)) (node (lf 1712327) (lf 1103490770289606676) (lf 1712327) (lf 1712327)) (lf 1071983720075411622)) (node (node (lf 253969) (lf 3391859) (lf 253969) (lf 253969)) (node (lf 101166882275492) (lf 1080963973643681844) (lf 101166882275492) (lf 101166882275492)) (node (lf 1712209) (lf 16443179112) (lf 1712209) (lf 1712209)) (lf 9372026984762366017710)) (node (node (lf 46732801187861) (lf 1116992772206690358) (lf 46732801187861) (lf 46732801187861)) (node (lf 1387137825643986964) (lf 9150503894947532996662) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1761431) (lf 675616916899020812) (lf 1761431) (lf 1761431)) (lf 16577781943)) (node (node (lf 10404098780955983101962) (lf 963853888912883736) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 140200551833759) (lf 8412697198885266473044) (lf 140200551833759) (lf 140200551833759)) (node (lf 1144034166482518174) (lf 101165405372442) (lf 1144034166482518174) (lf 1144034166482518174)) (lf 3326221))) (node (node (node (lf 2483134469) (lf 3244369) (lf 2483134469) (lf 2483134469)) (node (lf 11208532131) (lf 131948911951916) (lf 11208532131) (lf 11208532131)) (node (lf 129206509478091) (lf 1103478676064174106) (lf 129206509478091) (lf 129206509478091)) (lf 1630361895557480490)) (node (node (lf 1695919) (lf 3408255) (lf 1695919) (lf 1695919)) (node (lf 24741897609229) (lf 1026932871938015284) (lf 24741897609229) (lf 24741897609229)) (node (lf 132506252353741) (lf 6272523563778688778248) (lf 132506252353741) (lf 132506252353741)) (lf 141303419363505)) (node (node (lf 47830433718291) (lf 981902375571374166) (lf 47830433718291) (lf 47830433718291)) (node (lf 135802102669479) (lf 1144026463994478656) (lf 135802102669479) (lf 135802102669479)) (node (lf 1761433) (lf 7305586274501646270484) (lf 1761433) (lf 1761433)) (lf 1941725)) (node (node (lf 18143888187405) (lf 8412679151501408124952) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235326147) (lf 8486529214475047567450) (lf 15235326147) (lf 15235326147)) (node (lf 17248821409) (lf 936849888300892192) (lf 17248821409) (lf 17248821409)) (lf 3408153))) (node (node (node (lf 188423) (lf 3440987) (lf 188423) (lf 188423)) (node (lf 10773348923200854310916) (lf 128649974513708) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1495239061920104460) (lf 1103486373316771876) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 1080994218402152652)) (node (node (lf 14026940557) (lf 1080947482513244184) (lf 14026940557) (lf 14026940557)) (node (lf 11879702695) (lf 1080981565829988404) (lf 11879702695) (lf 11879702695)) (node (lf 14698586323) (lf 7010483398720960593928) (lf 14698586323) (lf 14698586323)) (lf 2007267)) (node (node (lf 6715326495144419672198) (lf 702645108243398680) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16711622839) (lf 1144031961552699456) (lf 16711622839) (lf 16711622839)) (node (lf 14698569883) (lf 101165002719252) (lf 14698569883) (lf 14698569883)) (lf 1153061708850118846)) (node (node (lf 2214846491) (lf 85766202294300) (lf 2214846491) (lf 2214846491)) (node (lf 14295802051) (lf 1103466580228128776) (lf 14295802051) (lf 14295802051)) (node (lf 8634112179769926238370) (lf 882806693175001126) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3309861))) (node (node (node (lf 1253513) (lf 3178857) (lf 1253513) (lf 1253513)) (node (lf 15503581351) (lf 1053962166686400556) (lf 15503581351) (lf 15503581351)) (node (lf 5436465227) (lf 134702523826218) (lf 5436465227) (lf 5436465227)) (lf 140203907735787)) (node (node (lf 10403094675) (lf 116557292929076) (lf 10403094675) (lf 10403094675)) (node (lf 11216124835161333678096) (lf 1144040757645852724) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14295916693) (lf 5903624713299868942348) (lf 14295916693) (lf 14295916693)) (lf 8121147479)) (node (node (lf 88520954929289) (lf 918817891967991832) (lf 88520954929289) (lf 88520954929289)) (node (lf 434221) (lf 1117019159478976576) (lf 434221) (lf 434221)) (node (lf 17114603735) (lf 6494019608349008805910) (lf 17114603735) (lf 17114603735)) (lf 3449251)) (node (node (lf 1318945) (lf 954848888547180572) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 1103472078054785036) (lf 1630279) (lf 1630279)) (node (lf 61029942616135) (lf 936856486981271620) (lf 61029942616135) (lf 61029942616135)) (lf 3195187))))) (node (node (node (node (node (lf 155653) (lf 3424567) (lf 155653) (lf 155653)) (node (lf 53328528777241) (lf 1080949679992602652) (lf 53328528777241) (lf 53328528777241)) (node (lf 12027736550504384708614) (lf 1103496267310956556) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 61029808136231) (lf 1071965575314260038) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1155085) (lf 3441003) (lf 1155085) (lf 1155085)) (node (lf 11879637157) (lf 1080990361923141676) (lf 11879637157) (lf 11879637157)) (node (lf 7449731143) (lf 1103489672657010736) (lf 7449731143) (lf 7449731143)) (lf 132507192058031)) (node (node (lf 14161207443) (lf 126450682724363) (lf 14161207443) (lf 14161207443)) (node (lf 3691421747) (lf 918834384642506806) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 828743704692031500) (lf 1761367) (lf 1761367)) (lf 7986798679)) (node (node (lf 12416393367) (lf 1053925882802372632) (lf 12416393367) (lf 12416393367)) (node (lf 69823350956087) (lf 1144046255204073536) (lf 69823350956087) (lf 69823350956087)) (node (lf 17114554583) (lf 101165136936982) (lf 17114554583) (lf 17114554583)) (lf 3178761))) (node (node (node (lf 1597575) (lf 3260743) (lf 1597575) (lf 1597575)) (node (lf 1008894837821505688) (lf 9371981903129110954012) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1613961) (lf 1103469879702585366) (lf 1613961) (lf 1613961)) (lf 66527500755045)) (node (node (lf 647215) (lf 3408249) (lf 647215) (lf 647215)) (node (lf 1400875) (lf 117653516058676) (lf 1400875) (lf 1400875)) (node (lf 12396716465226540220432) (lf 134703328591940) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 1974385)) (node (node (lf 117108525670547) (lf 119855827861568) (lf 117108525670547) (lf 117108525670547)) (node (lf 34638307581975) (lf 8412697182392592056374) (lf 34638307581975) (lf 34638307581975)) (node (lf 118211661586583) (lf 738667311682322444) (lf 118211661586583) (lf 118211661586583)) (lf 206716307161192)) (node (node (lf 10671595675) (lf 1080947480969347096) (lf 10671595675) (lf 10671595675)) (node (lf 4362477601) (lf 9371972926716181774420) (lf 4362477601) (lf 4362477601)) (node (lf 193520556703776) (lf 738678306798600224) (lf 193520556703776) (lf 193520556703776)) (lf 3293455))) (node (node (node (lf 10000343173) (lf 3391829) (lf 10000343173) (lf 10000343173)) (node (lf 12013854883) (lf 954863182198259756) (lf 12013854883) (lf 12013854883)) (node (lf 129207314768067) (lf 134702523744288) (lf 129207314768067) (lf 129207314768067)) (lf 129207851638955)) (node (node (lf 3288473613) (lf 100064618266635) (lf 3288473613) (lf 3288473613)) (node (lf 3288719403) (lf 981901273039798324) (lf 3288719403) (lf 3288719403)) (node (lf 16174948497) (lf 7010429355525432049672) (lf 16174948497) (lf 16174948497)) (lf 1153054011731837104)) (node (node (lf 47832447049751) (lf 1117010364392734806) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015642742935) (lf 1035944469373550656) (lf 105015642742935) (lf 105015642742935)) (node (lf 2040033) (lf 6125039689778361270292) (lf 2040033) (lf 2040033)) (lf 210015244697662)) (node (node (lf 86322065875085) (lf 8855446045267516456984) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235375299) (lf 8855473108646722584676) (lf 15235375299) (lf 15235375299)) (node (lf 6913024067) (lf 7674737335355692335136) (lf 6913024067) (lf 6913024067)) (lf 3244315))) (node (node (node (lf 1368199) (lf 3408225) (lf 1368199) (lf 1368199)) (node (lf 56628003266595) (lf 981896874993221676) (lf 56628003266595) (lf 56628003266595)) (node (lf 130305886871693) (lf 1103512761596231716) (lf 130305886871693) (lf 130305886871693)) (lf 69826572574823)) (node (node (lf 14027071633) (lf 3490021383) (lf 14027071633) (lf 14027071633)) (node (lf 16040452267) (lf 1080983764853276724) (lf 16040452267) (lf 16040452267)) (node (lf 14430134419) (lf 828752500516749320) (lf 14430134419) (lf 14430134419)) (lf 2023603)) (node (node (lf 1253401) (lf 8412417942723020161048) (lf 1253401) (lf 1253401)) (node (lf 12819259547) (lf 1144034160575987776) (lf 12819259547) (lf 12819259547)) (node (lf 14832853197) (lf 828750302432985110) (lf 14832853197) (lf 14832853197)) (lf 17249018081)) (node (node (lf 4228112407) (lf 85766202359836) (lf 4228112407) (lf 4228112407)) (node (lf 14295867589) (lf 134702523547656) (lf 14295867589) (lf 14295867589)) (node (lf 1603338648727339044) (lf 1071957877524906022) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3309863)))) (node (node (node (node (lf 286731) (lf 3350935) (lf 286731) (lf 286731)) (node (lf 53330676293657) (lf 8486457122796149047324) (lf 53330676293657) (lf 53330676293657)) (node (lf 15503777987) (lf 1103469879568367636) (lf 15503777987) (lf 15503777987)) (node (lf 127008828350631) (lf 130854232637544) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 112710479126669) (lf 3285391) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879637129) (lf 100059853537332) (lf 11879637129) (lf 11879637129)) (node (lf 16040730831) (lf 134701986414640) (lf 16040730831) (lf 16040730831)) (lf 131407411994831)) (node (node (lf 1220629) (lf 954863185621057590) (lf 1220629) (lf 1220629)) (node (lf 11289650596080848748562) (lf 1008906378532094006) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 1540295949585793046) (lf 7453151215494289850380) (lf 1540295949585793046) (lf 1540295949585793046)) (lf 16712130791)) (node (node (lf 12416393365) (lf 7527091320773662916632) (lf 12416393365) (lf 12416393365)) (node (lf 96114251527134608588390430) (lf 8855464088253328293964) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 17114521807) (lf 8781541974282720559126) (lf 17114521807) (lf 17114521807)) (lf 3293449))) (node (node (node (lf 873787397950718084) (lf 3195211) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1335331) (lf 116553870114860) (lf 1335331) (lf 1335331)) (node (lf 58829979623499) (lf 134702523662358) (lf 58829979623499) (lf 58829979623499)) (lf 1621361843598311524)) (node (node (lf 1433745) (lf 3506553) (lf 1433745) (lf 1433745)) (node (lf 15772016811) (lf 126450682822708) (lf 15772016811) (lf 15772016811)) (node (lf 123709085573325) (lf 1103496271471706186) (lf 123709085573325) (lf 123709085573325)) (lf 62129454063665)) (node (node (lf 702645114753925252) (lf 136348502523968) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 105015777091763) (lf 9371972910223507357750) (lf 105015777091763) (lf 105015777091763)) (node (lf 15101255893) (lf 101164465848332) (lf 15101255893) (lf 15101255893)) (lf 17249018041)) (node (node (lf 14698127515) (lf 8486421091800106762264) (lf 14698127515) (lf 14698127515)) (node (lf 5033730115) (lf 8412697199984778100822) (lf 5033730115) (lf 5033730115)) (node (lf 1843409) (lf 7305658338692754096160) (lf 1843409) (lf 1843409)) (lf 3277077))) (node (node (node (lf 13221601413) (lf 3539285) (lf 13221601413) (lf 13221601413)) (node (lf 8338730055520019054755) (lf 112155286831148) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1053962173398212802) (lf 1103496268653133856) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 1062978719843958954)) (node (node (lf 5435957257) (lf 819738704125280280) (lf 5435957257) (lf 5435957257)) (node (lf 3154468903) (lf 1080980466318344244) (lf 3154468903) (lf 3154468903)) (node (lf 5839167571) (lf 6124994647185017716744) (lf 5839167571) (lf 5839167571)) (lf 1153054011597390000)) (node (node (lf 84023517546408279781031942) (lf 1035951068658057312) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 7010591510958326464662) (lf 1144030862041055296) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1794139) (lf 7674566191972782178324) (lf 1794139) (lf 1794139)) (lf 141304358953151)) (node (node (lf 121506572181645) (lf 9150611964845915668504) (lf 121506572181645) (lf 121506572181645)) (node (lf 55531042086981) (lf 9372063007504822370404) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369789635) (lf 828759099465662500) (lf 15369789635) (lf 15369789635)) (lf 3211553))) (node (node (node (lf 9739988966106397196292) (lf 3375461) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10847144912192639614982) (lf 1053958868151468076) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8707854109071898132676) (lf 1103489671985922086) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 69826438291535)) (node (node (lf 1543675923) (lf 4295327755) (lf 1543675923) (lf 1543675923)) (node (lf 8781505959783715651750) (lf 1080987063388209204) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1744981) (lf 6494019600652427411464) (lf 1744981) (lf 1744981)) (lf 1108019663920054450)) (node (node (lf 18143619751945) (lf 83566373732376) (lf 18143619751945) (lf 18143619751945)) (node (lf 12752142490) (lf 1144037459110920256) (lf 12752142490) (lf 12752142490)) (node (lf 14832804045) (lf 8781370837496880168982) (lf 14832804045) (lf 14832804045)) (lf 3187075)) (node (node (lf 1319071) (lf 1026906483658752028) (lf 1319071) (lf 1319071)) (node (lf 14295801989) (lf 1103492968507588616) (lf 14295801989) (lf 14295801989)) (node (lf 130307497435301) (lf 891813893100847152) (lf 130307497435301) (lf 130307497435301)) (lf 3244331)))) (node (node (node (node (lf 548899) (lf 3547567) (lf 548899) (lf 548899)) (node (lf 87046201075363972919787536) (lf 8855401011470265925660) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 14027382981) (lf 134702523645972) (lf 14027382981) (lf 14027382981)) (lf 135805189808295)) (node (node (lf 112159850864772) (lf 3457393) (lf 112159850864772) (lf 112159850864772)) (node (lf 12416491657) (lf 1026920777309929524) (lf 12416491657) (lf 12416491657)) (node (lf 1695943) (lf 134703463465030) (lf 1695943) (lf 1695943)) (lf 140203773452495)) (node (node (lf 29138736029701) (lf 1035927978913873974) (lf 29138736029701) (lf 29138736029701)) (node (lf 1466531) (lf 1080963973643763766) (lf 1466531) (lf 1466531)) (node (lf 14430134423) (lf 6051207673089068548108) (lf 14430134423) (lf 14430134423)) (lf 17114783959)) (node (node (lf 12416393353) (lf 8855256894083166552088) (lf 12416393353) (lf 12416393353)) (node (lf 17114325167) (lf 9150666036628746534988) (lf 17114325167) (lf 17114325167)) (node (lf 1144037465285902494) (lf 7674566195271317061658) (lf 1144037465285902494) (lf 1144037465285902494)) (lf 3244301))) (node (node (node (lf 2483101701) (lf 3457357) (lf 2483101701) (lf 2483101701)) (node (lf 2886000675) (lf 125351036878892) (lf 2886000675) (lf 2886000675)) (node (lf 99740291179273090748661770) (lf 134700241584150) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1630363545429098570)) (node (node (lf 1695879) (lf 3416479) (lf 1695879) (lf 1695879)) (node (lf 3288703019) (lf 139646432968756) (lf 3288703019) (lf 3288703019)) (node (lf 15101206733) (lf 134706147213416) (lf 15101206733) (lf 15101206733)) (lf 132507192107217)) (node (node (lf 954848892909928580) (lf 1035944471588290644) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015777091735) (lf 981896874993221696) (lf 105015777091735) (lf 105015777091735)) (node (lf 1843415) (lf 6493929535256949604372) (lf 1843415) (lf 1843415)) (lf 2105565)) (node (node (lf 18143888236565) (lf 8486457120597125791768) (lf 18143888236565) (lf 18143888236565)) (node (lf 13356277955) (lf 8855464093750886432854) (lf 13356277955) (lf 13356277955)) (node (lf 15101206689) (lf 828759099197227040) (lf 15101206689) (lf 15101206689)) (lf 3277079))) (node (node (node (lf 7231862348606289805445) (lf 3490135) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 55528894341157) (lf 123151745286188) (lf 55528894341157) (lf 55528894341157)) (node (lf 42336231399437) (lf 1103475378200330276) (lf 42336231399437) (lf 42336231399437)) (lf 16175177957)) (node (node (lf 9731940489) (lf 981868290710913048) (lf 9731940489) (lf 9731940489)) (node (lf 7449468967) (lf 1026938369496236084) (lf 7449468967) (lf 7449468967)) (node (lf 6107619411) (lf 675614717875765256) (lf 6107619411) (lf 6107619411)) (lf 679987)) (node (node (lf 100615985488019) (lf 1117019160485757030) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651826838) (lf 1035945568885194816) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1558295504352788506) (lf 828753600833699860) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 17114783983)) (node (node (lf 990878240020267148) (lf 9150638986443679940632) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11953940565910645915652) (lf 1103458883646619656) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15504007331) (lf 828755801064947750) (lf 15504007331) (lf 15504007331)) (lf 3178789))) (node (node (node (lf 1122437) (lf 3506533) (lf 1122437) (lf 1122437)) (node (lf 12282290339) (lf 981902372551442476) (lf 12282290339) (lf 12282290339)) (node (lf 8707854107422429315212) (lf 134701315325990) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 110621361578709332567638062)) (node (node (lf 3422740499) (lf 4295393287) (lf 3422740499) (lf 3422740499)) (node (lf 11215908654132681342992) (lf 1144039658134208564) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1531270608053633044) (lf 7674701293364533772296) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 2023543)) (node (node (lf 88520954929301) (lf 1116976278525018136) (lf 88520954929301) (lf 88520954929301)) (node (lf 532533) (lf 1144039658134208576) (lf 532533) (lf 532533)) (node (lf 15101288655) (lf 7305649325995941199894) (lf 15101288655) (lf 15101288655)) (lf 3318163)) (node (node (lf 12819095703) (lf 1144000075715215388) (lf 12819095703) (lf 12819095703)) (node (lf 125907840311429) (lf 1103463281961631756) (lf 125907840311429) (lf 125907840311429)) (node (lf 9003074083391570215076) (lf 891817192172601406) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3244337)))) (node (node (node (node (lf 1335429) (lf 3342661) (lf 1335429) (lf 1335429)) (node (lf 123705863938201) (lf 9371954881531346681884) (lf 123705863938201) (lf 123705863938201)) (node (lf 14027382921) (lf 1103496267847827476) (lf 14027382921) (lf 14027382921)) (lf 1108012517094375590)) (node (node (lf 385041) (lf 3424627) (lf 385041) (lf 385041)) (node (lf 96768164659336) (lf 1116992771199516724) (lf 96768164659336) (lf 96768164659336)) (node (lf 62128917192783) (lf 134706147819630) (lf 62128917192783) (lf 62128917192783)) (lf 8855513644349823500462)) (node (node (lf 46732801122309) (lf 1144014369970962486) (lf 46732801122309) (lf 46732801122309)) (node (lf 1499191) (lf 8412670160794827784246) (lf 1499191) (lf 1499191)) (node (lf 16577650887) (lf 828747003226963980) (lf 16577650887) (lf 16577650887)) (lf 16577650871)) (node (node (lf 85232590831888008332066826) (lf 1008889885857677336) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1144019320927797406) (lf 9150566961834990714964) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1843297) (lf 6125057710773940551712) (lf 1843297) (lf 1843297)) (lf 3162383))) (node (node (node (lf 4630618117) (lf 3260753) (lf 4630618117) (lf 4630618117)) (node (lf 11476967587) (lf 136347495333932) (lf 11476967587) (lf 11476967587)) (node (lf 120410282221763) (lf 134700510019610) (lf 120410282221763) (lf 120410282221763)) (lf 131407546245323)) (node (node (lf 927837191354318982) (lf 3441023) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3288703013) (lf 1080976068271767604) (lf 3288703013) (lf 3288703013)) (node (lf 123709085556881) (lf 6493884492663606050824) (lf 123709085556881) (lf 123709085556881)) (lf 132507191877809)) (node (node (lf 30238650343447) (lf 1008923973335646294) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802102669463) (lf 963886874261880896) (lf 135802102669463) (lf 135802102669463)) (node (lf 16711868569) (lf 7453160227091591118868) (lf 16711868569) (lf 16711868569)) (lf 140753864851676)) (node (node (lf 2214830101) (lf 8486466127796380549144) (lf 2214830101) (lf 2214830101)) (node (lf 13624729795) (lf 8855464095949909688410) (lf 13624729795) (lf 13624729795)) (node (lf 1859683) (lf 101165808025632) (lf 1859683) (lf 1859683)) (lf 3490073))) (node (node (node (lf 319495) (lf 3473755) (lf 319495) (lf 319495)) (node (lf 15369281699) (lf 131948912050220) (lf 15369281699) (lf 15369281699)) (node (lf 114912724082885) (lf 1103489671851704356) (lf 114912724082885) (lf 114912724082885)) (lf 1957999)) (node (node (lf 10805715081) (lf 1116976279532273688) (lf 10805715081) (lf 10805715081)) (node (lf 12819243183) (lf 1117010363385823284) (lf 12819243183) (lf 12819243183)) (node (lf 14295916739) (lf 7305631303900850290696) (lf 14295916739) (lf 14295916739)) (lf 2007251)) (node (node (lf 7895918115861830975622) (lf 6715317487938654404632) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 136901614297241) (lf 1026940568519524416) (lf 136901614297241) (lf 136901614297241)) (node (lf 14698504347) (lf 7674701299961603538964) (lf 14698504347) (lf 14698504347)) (lf 17249067257)) (node (node (lf 2214846487) (lf 954848888547016732) (lf 2214846487) (lf 2214846487)) (node (lf 15369543875) (lf 1103469878763061256) (lf 15369543875) (lf 15369543875)) (node (lf 1876069) (lf 891813892429758502) (lf 1876069) (lf 1876069)) (lf 3162407))) (node (node (node (lf 106507) (lf 3211625) (lf 106507) (lf 106507)) (node (lf 15503646887) (lf 1080983764853276716) (lf 15503646887) (lf 15503646887)) (node (lf 5436465223) (lf 1103490771766001706) (lf 5436465223) (lf 5436465223)) (lf 132507192090831)) (node (node (lf 12013707411) (lf 117656804573236) (lf 12013707411) (lf 12013707411)) (node (lf 16174686383) (lf 1080992560946430004) (lf 16174686383) (lf 16174686383)) (node (lf 117112149942421) (lf 6051198665889813790732) (lf 117112149942421) (lf 117112149942421)) (lf 8121147447)) (node (node (lf 101715631349911) (lf 954846689523826712) (lf 101715631349911) (lf 101715631349911)) (node (lf 434205) (lf 1144040757645852736) (lf 434205) (lf 434205)) (node (lf 15101255839) (lf 7305703369191469744150) (lf 15101255839) (lf 15101255839)) (lf 3482023)) (node (node (lf 35736342749209) (lf 963856087936139292) (lf 35736342749209) (lf 35736342749209)) (node (lf 56630687883331) (lf 1103475376589717516) (lf 56630687883331) (lf 56630687883331)) (node (lf 61029942616103) (lf 107764488405060) (lf 61029942616103) (lf 61029942616103)) (lf 3309875))))) (node (node (node (node (node (lf 286725) (lf 3522871) (lf 286725) (lf 286725)) (node (lf 53330676293661) (lf 1116978477548437532) (lf 53330676293661) (lf 53330676293661)) (node (lf 12027736550504854511622) (lf 134699570495500) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 108203214782563847118798886) (lf 111063023288394) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 80999653353768227677749252) (lf 3457387) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12416508069) (lf 1117019159478976556) (lf 12416508069) (lf 12416508069)) (node (lf 14027448523) (lf 1103490772168654896) (lf 14027448523) (lf 14027448523)) (lf 140203907735759)) (node (node (lf 12013756563) (lf 136348502523956) (lf 12013756563) (lf 12013756563)) (node (lf 3557187619) (lf 954863182198341686) (lf 3557187619) (lf 3557187619)) (node (lf 1540295949585891398) (lf 7010429357724455305228) (lf 1540295949585891398) (lf 1540295949585891398)) (lf 7986798647)) (node (node (lf 101715631349909) (lf 1080947480969248792) (lf 101715631349909) (lf 101715631349909)) (node (lf 69823216672799) (lf 1144050653250650176) (lf 69823216672799) (lf 69823216672799)) (node (lf 14698602655) (lf 7674701301061115166742) (lf 14698602655) (lf 14698602655)) (lf 3211529))) (node (node (node (lf 1335443) (lf 3293511) (lf 1335443) (lf 1335443)) (node (lf 1008894837821505680) (lf 100059182432300) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1712265) (lf 1103472078725873686) (lf 1712265) (lf 1712265)) (lf 66528037642343)) (node (node (lf 81605370723245044590002182) (lf 3424633) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 10994466657705893576714) (lf 119852807749684) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 12396716473473078771728) (lf 1103496271203270726) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 62129856913489)) (node (node (lf 86321931657349) (lf 123154362794048) (lf 86321931657349) (lf 86321931657349)) (node (lf 65424633159703) (lf 8486529194683838267446) (lf 65424633159703) (lf 65424633159703)) (node (lf 16577650887) (lf 828753600296828940) (lf 16577650887) (lf 16577650887)) (lf 25233924214)) (node (node (lf 120407194837147) (lf 1116976278525181976) (lf 120407194837147) (lf 120407194837147)) (node (lf 1441187619047604256) (lf 8855473099850629562452) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 193520556703776) (lf 6494001599448057430048) (lf 193520556703776) (lf 193520556703776)) (lf 3326223))) (node (node (node (lf 11074084997) (lf 3424597) (lf 11074084997) (lf 11074084997)) (node (lf 15235080355) (lf 981884780365135916) (lf 15235080355) (lf 15235080355)) (node (lf 981897982156300482) (lf 1103489671583268896) (lf 981897982156300482) (lf 981897982156300482)) (lf 1071986469458690250)) (node (node (lf 5435957261) (lf 116557292929035) (lf 5435957261) (lf 5435957261)) (node (lf 3288719399) (lf 1008922871206674484) (lf 3288719399) (lf 3288719399)) (node (lf 132506252353681) (lf 7305577260705321746440) (lf 132506252353681) (lf 132506252353681)) (lf 1085498367919390896)) (node (node (lf 84022336846697872777953286) (lf 1144031962157006934) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 135802505322663) (lf 1053958868151468096) (lf 135802505322663) (lf 135802505322663)) (node (lf 1843353) (lf 828750302298767380) (lf 1843353) (lf 1843353)) (lf 210015244632126)) (node (node (lf 88521223348365) (lf 9371954879332323426328) (lf 88521223348365) (lf 88521223348365)) (node (lf 8338874188302428700867) (lf 9371981942711529554020) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6913024035) (lf 7674755349754201849888) (lf 6913024035) (lf 6913024035)) (lf 3277083))) (node (node (node (lf 1630343) (lf 3440993) (lf 1630343) (lf 1630343)) (node (lf 56628540203047) (lf 1144026463994478636) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912724033677) (lf 1103478676869480486) (lf 114912724033677) (lf 114912724033677)) (lf 62129856897071)) (node (node (lf 14027202705) (lf 9060122668) (lf 14027202705) (lf 14027202705)) (node (lf 12819226791) (lf 1117012562409111604) (lf 12819226791) (lf 12819226791)) (node (lf 14698569923) (lf 828753600028393480) (lf 14698569923) (lf 14698569923)) (lf 1859795)) (node (node (lf 18143619768341) (lf 8486204919017992585240) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819194011) (lf 1026943867054456896) (lf 12819194011) (lf 12819194011)) (node (lf 14832853149) (lf 7010483406417541988374) (lf 14832853149) (lf 14832853149)) (lf 17248952545)) (node (node (lf 10805829787) (lf 954848888547082268) (lf 10805829787) (lf 10805829787)) (node (lf 15369609413) (lf 1103486371437723656) (lf 15369609413) (lf 15369609413)) (node (lf 1603336999258325028) (lf 792726999885283370) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3326247)))) (node (node (node (node (lf 548875) (lf 3440961) (lf 548875) (lf 548875)) (node (lf 87045020344130017658339344) (lf 8855392004271011168284) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 15503843527) (lf 1103472078591655956) (lf 15503843527) (lf 15503843527)) (lf 135805726941383)) (node (node (lf 112710479093893) (lf 3309935) (lf 112710479093893) (lf 112710479093893)) (node (lf 12416508041) (lf 918834384642424884) (lf 12416508041) (lf 12416508041)) (node (lf 13893198023) (lf 1103512762401538096) (lf 13893198023) (lf 13893198023)) (lf 131407411994799)) (node (node (lf 29138736029715) (lf 963870384875814966) (lf 29138736029715) (lf 29138736029715)) (node (lf 1499315) (lf 1026920777310011446) (lf 1499315) (lf 1499315)) (node (lf 12618104419007622332438) (lf 7674512144379207122956) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 16712130775)) (node (node (lf 101715631349897) (lf 7822239225953552613400) (lf 101715631349897) (lf 101715631349897)) (node (lf 12819292335) (lf 9150611993433217990732) (lf 12819292335) (lf 12819292335)) (node (lf 17114521759) (lf 936831192845123606) (lf 17114521759) (lf 17114521759)) (lf 3326217))) (node (node (node (lf 1089541) (lf 3244363) (lf 1089541) (lf 1089541)) (node (lf 2617548835) (lf 117653515960364) (lf 2617548835) (lf 2617548835)) (node (lf 58829979639883) (lf 1103489670912180246) (lf 58829979639883) (lf 58829979639883)) (lf 1621361844068098150)) (node (node (lf 1695889) (lf 3539321) (lf 1695889) (lf 1695889)) (node (lf 15771984035) (lf 128649974513716) (lf 15771984035) (lf 15771984035)) (node (lf 132505178595533) (lf 134703731245130) (lf 132505178595533) (lf 132505178595533)) (lf 1657386792662138960)) (node (node (lf 7822122132367603810436) (lf 139647037456448) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 101717107957927) (lf 8855473083357955145782) (lf 101717107957927) (lf 101717107957927)) (node (lf 1761493) (lf 5682272796012252938260) (lf 1761493) (lf 1761493)) (lf 1153058410315284664)) (node (node (lf 14698111123) (lf 9150503878454858579992) (lf 14698111123) (lf 14698111123)) (node (lf 5570601027) (lf 8855419057754612645974) (lf 5570601027) (lf 5570601027)) (node (lf 2105569) (lf 7453232291282698944544) (lf 2105569) (lf 2105569)) (lf 3162391))) (node (node (node (lf 11074183301) (lf 3359063) (lf 11074183301) (lf 11074183301)) (node (lf 1351717) (lf 116553870213164) (lf 1351717) (lf 1351717)) (node (lf 1679437) (lf 134700912672800) (lf 1679437) (lf 1679437)) (lf 16175177963)) (node (node (lf 3288604689) (lf 83571943931928) (lf 3288604689) (lf 3288604689)) (node (lf 4228243499) (lf 1117009263874179124) (lf 4228243499) (lf 4228243499)) (node (lf 6107603027) (lf 828744803935240200) (lf 6107603027) (lf 6107603027)) (lf 974947)) (node (node (lf 100615582834835) (lf 1053965467167572064) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653869361651925158) (lf 981902372551442496) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 190221619183690) (lf 720657311219318804) (lf 190221619183690) (lf 190221619183690)) (lf 17249067247)) (node (node (lf 720662262378037388) (lf 9371972893730832941080) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 55531042021381) (lf 9372026979807314968678) (lf 55531042021381) (lf 55531042021381)) (node (lf 15369789603) (lf 792723701350400036) (lf 15369789603) (lf 15369789603)) (lf 3244321))) (node (node (node (lf 1188959098322862084) (lf 3391845) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 10847144912193109417990) (lf 1080980466318344236) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8117504253868195217548) (lf 1103490771497566246) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 69826438291503)) (node (node (lf 1812111379) (lf 119855827861548) (lf 1812111379) (lf 1812111379)) (node (lf 1450033) (lf 1035953265466703924) (lf 1450033) (lf 1450033)) (node (lf 46734814781461) (lf 882806691161735176) (lf 46734814781461) (lf 46734814781461)) (lf 2040053)) (node (node (lf 1261025489527685140) (lf 83567179038744) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 12752076954) (lf 1035953265466703936) (lf 12752076954) (lf 12752076954)) (node (lf 14832803997) (lf 6272631657866327261206) (lf 14832803997) (lf 14832803997)) (lf 3195139)) (node (node (lf 10671579287) (lf 1035913683047710748) (lf 10671579287) (lf 10671579287)) (node (lf 15369543813) (lf 1103496267042521096) (lf 15369543813) (lf 15369543813)) (node (lf 1099008066820260036) (lf 936849889374634032) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3309867)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178821) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88521357631641) (lf 8412724189696705167388) (lf 88521357631641) (lf 88521357631641)) (node (lf 1630405) (lf 1103486372243030036) (lf 1630405) (lf 1630405)) (lf 1108016365720846534)) (node (node (lf 112160656195725) (lf 3482023) (lf 112160656195725) (lf 112160656195725)) (node (lf 12416589961) (lf 1035927976698888244) (lf 12416589961) (lf 12416589961)) (node (lf 16040714439) (lf 134703731900490) (lf 16040714439) (lf 16040714439)) (lf 140203773452463)) (node (node (lf 46730922074117) (lf 1080963975187660854) (lf 46730922074117) (lf 46730922074117)) (node (lf 1466515) (lf 1116992771199598646) (lf 1466515) (lf 1466515)) (node (lf 1761479) (lf 6272568601973985820684) (lf 1761479) (lf 1761479)) (lf 17114783927)) (node (node (lf 6789122479188201341064) (lf 918817891968090136) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 17114325151) (lf 8412679184486756958292) (lf 17114325151) (lf 17114325151)) (node (lf 1144037465285836958) (lf 828753601236353050) (lf 1144037465285836958) (lf 1144037465285836958)) (lf 3260685))) (node (node (node (lf 4630585349) (lf 3178833) (lf 4630585349) (lf 4630585349)) (node (lf 3422871587) (lf 126450682724396) (lf 3422871587) (lf 3422871587)) (node (lf 99740291233317385788735498) (lf 1103512760656707606) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1630363545429098538)) (node (node (lf 1433759) (lf 3359103) (lf 1433759) (lf 1433759)) (node (lf 26941055131661) (lf 954875276826345524) (lf 26941055131661) (lf 26941055131661)) (node (lf 16174948557) (lf 5460866824533992112136) (lf 16174948557) (lf 16174948557)) (lf 132507192107185)) (node (node (lf 954848893111279748) (lf 1117009264881107028) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 135802505339063) (lf 1026932871938015296) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101255833) (lf 828744804740546580) (lf 15101255833) (lf 15101255833)) (lf 2007277)) (node (node (lf 18143888236557) (lf 8855392002071987912728) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624713411) (lf 8855473100950141190230) (lf 13624713411) (lf 13624713411)) (node (lf 17248821409) (lf 882806692772347936) (lf 17248821409) (lf 17248821409)) (lf 3293463))) (node (node (node (lf 1105927) (lf 3359067) (lf 1105927) (lf 1105927)) (node (lf 55528357404677) (lf 125351036977196) (lf 55528357404677) (lf 55528357404677)) (node (lf 44535388872717) (lf 1103478676735262756) (lf 44535388872717) (lf 44535388872717)) (lf 16175177933)) (node (node (lf 10805715085) (lf 1026904286984699928) (lf 10805715085) (lf 10805715085)) (node (lf 7449600047) (lf 1035945568885194804) (lf 7449600047) (lf 7449600047)) (node (lf 5839151123) (lf 6125039683181291503624) (lf 5839151123) (lf 5839151123)) (lf 1666396739890462770)) (node (node (lf 118209782145171) (lf 1144040758250029158) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653868811560468630) (lf 1053959967663112256) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832853195) (lf 6494019607249497178132) (lf 14832853195) (lf 14832853195)) (lf 17114783935)) (node (node (lf 990879889489035404) (lf 9150666008041444212760) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 11953940565911115702276) (lf 1103463281693196296) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 15772442819) (lf 828759099599880230) (lf 15772442819) (lf 15772442819)) (lf 3195173))) (node (node (node (lf 10268844169) (lf 3359079) (lf 10268844169) (lf 10268844169)) (node (lf 15503515811) (lf 1026938369496236076) (lf 15503515811) (lf 15503515811)) (node (lf 8707854109071898083468) (lf 1103512761730449446) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 110621361578709332299202606)) (node (node (lf 3422773267) (lf 9060220980) (lf 3422773267) (lf 3422773267)) (node (lf 11216124826914795126800) (lf 1080990361923141684) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1531270608053633044) (lf 5534689831825006821388) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 8523817079)) (node (node (lf 84122774184073) (lf 819738698689445912) (lf 84122774184073) (lf 84122774184073)) (node (lf 532525) (lf 1053968763756265536) (lf 532525) (lf 532525)) (node (lf 17114603739) (lf 738672809240461334) (lf 17114603739) (lf 17114603739)) (lf 3326211)) (node (node (lf 1302679) (lf 819740898383806492) (lf 1302679) (lf 1302679)) (node (lf 125908377182341) (lf 1103464381473275916) (lf 125908377182341) (lf 125908377182341)) (node (lf 1099008066820014244) (lf 936853188446388286) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3309873)))) (node (node (node (node (lf 1597573) (lf 3162439) (lf 1597573) (lf 1597573)) (node (lf 123705863938193) (lf 8486529180390187106332) (lf 123705863938193) (lf 123705863938193)) (node (lf 1630345) (lf 134700107366420) (lf 1630345) (lf 1630345)) (lf 1108016365720617126)) (node (node (lf 647185) (lf 3506547) (lf 647185) (lf 647185)) (node (lf 101166211170440) (lf 1144014369366392884) (lf 101166211170440) (lf 101166211170440)) (node (lf 62128917192781) (lf 134702925938750) (lf 62128917192781) (lf 62128917192781)) (lf 9372026984762365821102)) (node (node (lf 83417800140907063963435012) (lf 112155286831111) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 34638307680295) (lf 8855392018564662329398) (lf 34638307680295) (lf 34638307680295)) (node (lf 14430036119) (lf 6125039685380314759180) (lf 14430036119) (lf 14430036119)) (lf 9372063017957162926262)) (node (node (lf 10404368998033204142090) (lf 1026904284635594776) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 4362592305) (lf 8486529211176512684116) (lf 4362592305) (lf 4362592305)) (node (lf 23623114832) (lf 828752502127362080) (lf 23623114832) (lf 23623114832)) (lf 3211535))) (node (node (node (lf 4630683653) (lf 3293521) (lf 4630683653) (lf 4630683653)) (node (lf 12013838499) (lf 139646432870444) (lf 12013838499) (lf 12013838499)) (node (lf 129206375243971) (lf 1103472079396962336) (lf 129206375243971) (lf 129206375243971)) (lf 131407411962059)) (node (node (lf 1187857) (lf 3473791) (lf 1187857) (lf 1187857)) (node (lf 26941055082509) (lf 1117004865827602484) (lf 26941055082509) (lf 26941055082509)) (node (lf 132505178579089) (lf 5534689829625983565832) (lf 132505178579089) (lf 132505178579089)) (lf 132507057660081)) (node (node (lf 47830836387863) (lf 1026938371845161046) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015642841255) (lf 981901273039798336) (lf 105015642841255) (lf 105015642841255)) (node (lf 1843413) (lf 7674521155976508391444) (lf 1843413) (lf 1843413)) (lf 2089087)) (node (node (lf 2214830093) (lf 9150566928849641881624) (lf 2214830093) (lf 2214830093)) (node (lf 14161600707) (lf 8486529217773582450784) (lf 14161600707) (lf 14161600707)) (node (lf 6913040483) (lf 1071957877122252832) (lf 6913040483) (lf 6913040483)) (lf 3522841))) (node (node (node (lf 581639) (lf 3490139) (lf 581639) (lf 581639)) (node (lf 15369281669) (lf 136347495432236) (lf 15369281669) (lf 15369281669)) (node (lf 114912724082829) (lf 1103490771363348516) (lf 114912724082829) (lf 114912724082829)) (lf 62129856929895)) (node (node (lf 11879456905) (lf 1143997877296545816) (lf 11879456905) (lf 11879456905)) (node (lf 16040468655) (lf 1144031961552699444) (lf 16040468655) (lf 16040468655)) (node (lf 14295916691) (lf 720650714149552136) (lf 14295916691) (lf 14295916691)) (lf 2007219)) (node (node (lf 7896026202252887867526) (lf 702645109048705048) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16711622809) (lf 1035947767908483136) (lf 16711622809) (lf 16711622809)) (node (lf 990912328639266970) (lf 7674755343157132083220) (lf 990912328639266970) (lf 990912328639266970)) (lf 17249067249)) (node (node (lf 4228128799) (lf 1035913683047645212) (lf 4228128799) (lf 4228128799)) (node (lf 117111747289283) (lf 1103472077786349576) (lf 117111747289283) (lf 117111747289283)) (node (lf 55531981545509) (lf 909828290939273254) (lf 55531981545509) (lf 55531981545509)) (lf 3211559))) (node (node (node (lf 221195) (lf 3309929) (lf 221195) (lf 221195)) (node (lf 127005875298467) (lf 1144034160575987756) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449747535) (lf 134701583761450) (lf 7449747535) (lf 7449747535)) (lf 132507192090799)) (node (node (lf 14161191059) (lf 119855827861556) (lf 14161191059) (lf 14161191059)) (node (lf 16174686353) (lf 1117021358502264884) (lf 16174686353) (lf 16174686353)) (node (lf 14832803989) (lf 6124985642184786214924) (lf 14832803989) (lf 14832803989)) (lf 8523800679)) (node (node (lf 10805780631) (lf 963853888912785432) (lf 10805780631) (lf 10805780631)) (node (lf 368669) (lf 1080992560946430016) (lf 368669) (lf 368669)) (node (lf 17114603727) (lf 882806692101259286) (lf 17114603727) (lf 17114603727)) (lf 3514795)) (node (node (lf 53328528793625) (lf 981870486714056732) (lf 53328528793625) (lf 53328528793625)) (node (lf 56630687948871) (lf 1103478675124649996) (lf 56630687948871) (lf 56630687948871)) (node (lf 57731273252903) (lf 1071964475802632260) (lf 57731273252903) (lf 57731273252903)) (lf 3391797))))) (node (node (node (node (node (lf 548869) (lf 3244351) (lf 548869) (lf 548869)) (node (lf 35736342700049) (lf 1144000075715313692) (lf 35736342700049) (lf 35736342700049)) (node (lf 98531217821735768159698950) (lf 1103512759985618956) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407143526599) (lf 114361558171728) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 81000833945388945089052676) (lf 3162479) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11208532105) (lf 1144040757645852716) (lf 11208532105) (lf 11208532105)) (node (lf 14027448519) (lf 1103492971191943216) (lf 14027448519) (lf 14027448519)) (lf 140203907735727)) (node (node (lf 14161240211) (lf 139647037456436) (lf 14161240211) (lf 14161240211)) (node (lf 3691405347) (lf 963870381587300406) (lf 3691405347) (lf 3691405347)) (node (lf 1540295949585891350) (lf 7231790286609372577804) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 7986667575)) (node (node (lf 10805780629) (lf 1143997876691959832) (lf 10805780629) (lf 10805780629)) (node (lf 11732417495893667069982) (lf 9150548943038434689100) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 17114554575) (lf 855766399552307222) (lf 17114554575) (lf 17114554575)) (lf 3227913))) (node (node (node (lf 1597587) (lf 3342663) (lf 1597587) (lf 1597587)) (node (lf 1008894837821472912) (lf 4295393324) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 114362498449544) (lf 1103473178237517846) (lf 114362498449544) (lf 114362498449544)) (lf 66528037642341)) (node (node (lf 1187975) (lf 3449251) (lf 1187975) (lf 1187975)) (node (lf 90068884478223274941366282) (lf 123151745286196) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12396716473473078755344) (lf 134703462809670) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 62129856913457)) (node (node (lf 117108525703317) (lf 126452897726528) (lf 117108525703317) (lf 117108525703317)) (node (lf 11437512784544503578646) (lf 8855464076158700388406) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14430036119) (lf 765688909446594572) (lf 14430036119) (lf 14430036119)) (lf 25233924200)) (node (node (lf 10537361555) (lf 1143997876692058136) (lf 10537361555) (lf 10537361555)) (node (lf 1597507) (lf 9150621005030519259220) (lf 1597507) (lf 1597507)) (node (lf 1843421) (lf 828753601639006240) (lf 1843421) (lf 1843421)) (lf 3195157))) (node (node (node (lf 10000375941) (lf 3473749) (lf 10000375941) (lf 10000375941)) (node (lf 12013887651) (lf 1035927976698888236) (lf 12013887651) (lf 12013887651)) (node (lf 1053955576194228418) (lf 1103490771094913056) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 1071986469458690218)) (node (node (lf 2214731785) (lf 117656804573195) (lf 2214731785) (lf 2214731785)) (node (lf 4228259887) (lf 1026937269984591924) (lf 4228259887) (lf 4228259887)) (node (lf 8855446076609906966672) (lf 666607518621007880) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 9445818464107209818288)) (node (node (lf 84023517438318590189256710) (lf 1008926172358901850) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 135802505322647) (lf 1080980466318344256) (lf 135802505322647) (lf 135802505322647)) (node (lf 2039961) (lf 7010483405318030360596) (lf 2039961) (lf 2039961)) (lf 141304358953199)) (node (node (lf 121506840682645) (lf 8486529178191163850776) (lf 121506840682645) (lf 121506840682645)) (node (lf 1613893) (lf 9150666049822886068324) (lf 1613893) (lf 1613893)) (node (lf 15504023779) (lf 828753601907441700) (lf 15504023779) (lf 15504023779)) (lf 3293467))) (node (node (node (lf 1122313) (lf 3490145) (lf 1122313) (lf 1122313)) (node (lf 10846928735012479320070) (lf 963886874261880876) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 130306155323533) (lf 134702523793446) (lf 130306155323533) (lf 130306155323533)) (lf 69826438324327)) (node (node (lf 7674638256168252833928) (lf 3490021387) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16040452263) (lf 1026943867054456884) (lf 16040452263) (lf 16040452263)) (node (lf 14698569875) (lf 7305658325498614562824) (lf 14698569875) (lf 14698569875)) (lf 1859763)) (node (node (lf 13745439023113) (lf 8855139800492854706200) (lf 13745439023113) (lf 13745439023113)) (node (lf 12013887643) (lf 1035951066443415616) (lf 12013887643) (lf 12013887643)) (node (lf 15101305037) (lf 7305631311597431685142) (lf 15101305037) (lf 15101305037)) (lf 1157564758855909600)) (node (node (lf 10805829783) (lf 963856087936040988) (lf 10805829783) (lf 10805829783)) (node (lf 13758931077) (lf 1103489669972656136) (lf 13758931077) (lf 13758931077)) (node (lf 1603338648727093284) (lf 101166479114282) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3162411)))) (node (node (node (node (lf 286739) (lf 3506497) (lf 286739) (lf 286739)) (node (lf 87046200935750735069642768) (lf 9371900838335818137628) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15503909063) (lf 1103473178103300116) (lf 15503909063) (lf 15503909063)) (lf 135805726941351)) (node (node (lf 85771571798148) (lf 3342703) (lf 85771571798148) (lf 85771571798148)) (node (lf 12416589989) (lf 954863182198259764) (lf 12416589989) (lf 12416589989)) (node (lf 1695947) (lf 134702926594110) (lf 1695947) (lf 1695947)) (lf 140203773485263)) (node (node (lf 29139004497941) (lf 1008906381149601846) (lf 29139004497941) (lf 29139004497941)) (node (lf 12282388643) (lf 1035927976698970166) (lf 12282388643) (lf 12282388643)) (node (lf 1761491) (lf 666609717644263436) (lf 1761491) (lf 1761491)) (lf 16712130743)) (node (node (lf 10805780617) (lf 8264961083723387158552) (lf 10805780617) (lf 10805780617)) (node (lf 12819292319) (lf 8855473095452583051340) (lf 12819292319) (lf 12819292319)) (node (lf 1144037465285902542) (lf 1071939182069088278) (lf 1144037465285902542) (lf 1144037465285902542)) (lf 3178765))) (node (node (node (lf 872488965) (lf 3342667) (lf 872488965) (lf 872488965)) (node (lf 2885984291) (lf 119852807651372) (lf 2885984291) (lf 2885984291)) (node (lf 58829979607107) (lf 1103490770423824406) (lf 58829979607107) (lf 58829979607107)) (lf 1925227)) (node (node (lf 1302663) (lf 3187075) (lf 1302663) (lf 1302663)) (node (lf 128654538793122) (lf 131948912050228) (lf 128654538793122) (lf 128654538793122)) (node (lf 15101206735) (lf 134704133898320) (lf 15101206735) (lf 15101206735)) (lf 1657386792662138928)) (node (node (lf 954848893111279762) (lf 963886877550231636) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 101717107957911) (lf 9371981917422762115126) (lf 101717107957911) (lf 101717107957911)) (node (lf 16711868629) (lf 5903633724897170210836) (lf 16711868629) (lf 16711868629)) (lf 2105589)) (node (node (lf 981871590655615122) (lf 8265096191712208519192) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 6644342851) (lf 9150566962934502342742) (lf 6644342851) (lf 6644342851)) (node (lf 1843361) (lf 7674593220167616217120) (lf 1843361) (lf 1843361)) (lf 3211543))) (node (node (node (lf 13221666949) (lf 3408215) (lf 13221666949) (lf 13221666949)) (node (lf 55528357404707) (lf 117653516058668) (lf 55528357404707) (lf 55528357404707)) (node (lf 44535388921925) (lf 1103512761327796256) (lf 44535388921925) (lf 44535388921925)) (lf 15906726117)) (node (node (lf 5436088337) (lf 954846692946640920) (lf 5436088337) (lf 5436088337)) (node (lf 7449468971) (lf 1144030862041055284) (lf 7449468971) (lf 7449468971)) (node (lf 5704933443) (lf 7010438362724686807048) (lf 5704933443) (lf 5704933443)) (lf 974931)) (node (node (lf 100615985504407) (lf 1080987064931844192) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076653869361651925142) (lf 1008923970718318656) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 190221619183642) (lf 6272631656766815633428) (lf 190221619183642) (lf 190221619183642)) (lf 141304358887615)) (node (node (lf 990879889489084564) (lf 8855473066865280729112) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 11953868503918561476612) (lf 9372063008604333998182) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15772475619) (lf 936849888569327652) (lf 15772475619) (lf 15772475619)) (lf 3277089))) (node (node (node (lf 1188963496369373188) (lf 3424613) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 88859811120685952352403462) (lf 1117009263874179116) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8707800064226900869260) (lf 1103492970520854566) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 110621361578709332567834670)) (node (node (lf 3422724115) (lf 128651921014828) (lf 3422724115) (lf 3422724115)) (node (lf 62126769446959) (lf 1080989262411497524) (lf 62126769446959) (lf 62126769446959)) (node (lf 186922681647172) (lf 936849886690279432) (lf 186922681647172) (lf 186922681647172)) (lf 2007269)) (node (node (lf 1261025489527685128) (lf 954846689523761176) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 11946770586) (lf 1080989262411497536) (lf 11946770586) (lf 11946770586)) (node (lf 14832738461) (lf 6493992586751244533782) (lf 14832738461) (lf 14832738461)) (lf 3252619)) (node (node (lf 12819095707) (lf 1080949679992504348) (lf 12819095707) (lf 12819095707)) (node (lf 125908377247941) (lf 134699302060040) (lf 125908377247941) (lf 125908377247941)) (node (lf 1099008066820260004) (lf 101166881767472) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3178801)))) (node (node (node (node (lf 1106053) (lf 3195205) (lf 1106053) (lf 1106053)) (node (lf 123705863954589) (lf 8486511165991677591580) (lf 123705863954589) (lf 123705863954589)) (node (lf 13356277897) (lf 1103489670777962516) (lf 13356277897) (lf 13356277897)) (lf 1108016365720846502)) (node (node (lf 112160656171140) (lf 3359091) (lf 112160656171140) (lf 112160656171140)) (node (lf 828759099600830600) (lf 1053942375476805684) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1958095) (lf 134704134553680) (lf 1958095) (lf 1958095)) (lf 9372026984762366017742)) (node (node (lf 46732801155093) (lf 1080963973643681803) (lf 46732801155093) (lf 46732801155093)) (node (lf 3557072917) (lf 1144014369366474806) (lf 3557072917) (lf 3557072917)) (node (lf 2023639) (lf 6493929530858903093260) (lf 2023639) (lf 2023639)) (lf 16577781975)) (node (node (lf 1269787) (lf 954846689523925016) (lf 1269787) (lf 1269787)) (node (lf 140200551833775) (lf 9150548947436481200212) (lf 140200551833775) (lf 140200551833775)) (node (lf 1144037465017401502) (lf 936849887898239002) (lf 1144037465017401502) (lf 1144037465017401502)) (lf 3293453))) (node (node (node (lf 1409392645) (lf 3211601) (lf 1409392645) (lf 1409392645)) (node (lf 6644097059) (lf 128649974415404) (lf 6644097059) (lf 6644097059)) (node (lf 120410416455883) (lf 1103469879971020826) (lf 120410416455883) (lf 120410416455883)) (lf 1630363545428901930)) (node (node (lf 1695903) (lf 3383707) (lf 1695903) (lf 1695903)) (node (lf 3020251173) (lf 963882476215304244) (lf 3020251173) (lf 3020251173)) (node (lf 14027432081) (lf 6051162634893771505672) (lf 14027432081) (lf 14027432081)) (lf 141303419363537)) (node (node (lf 1237015) (lf 1144030862645379156) (lf 1237015) (lf 1237015)) (node (lf 101717107859607) (lf 1117004865827602496) (lf 101717107859607) (lf 101717107859607)) (node (lf 2040023) (lf 7231799298206673846292) (lf 2040023) (lf 2040023)) (lf 2007261)) (node (node (lf 15944730714125) (lf 9371900836136794882072) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161584323) (lf 9371981935014948159574) (lf 14161584323) (lf 14161584323)) (node (lf 15101206689) (lf 891813892027105312) (lf 15101206689) (lf 15101206689)) (lf 3326231))) (node (node (node (lf 73735) (lf 3391835) (lf 73735) (lf 73735)) (node (lf 10773132750418740527108) (lf 126450682822700) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1495239061920104516) (lf 134702523777060) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 15906676941)) (node (node (lf 11879456909) (lf 1035911486239457304) (lf 11879456909) (lf 11879456909)) (node (lf 11879702699) (lf 1053959967663112244) (lf 11879702699) (lf 11879702699)) (node (lf 14430150867) (lf 828750301493461000) (lf 14430150867) (lf 14430150867)) (lf 2023669)) (node (node (lf 118209782210711) (lf 702645107706527768) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416639129) (lf 1080981565829988416) (lf 12416639129) (lf 12416639129)) (node (lf 14698569931) (lf 936849887495585812) (lf 14698569931) (lf 14698569931)) (lf 17114718399)) (node (node (lf 1302559) (lf 85765396987932) (lf 1302559) (lf 1302559)) (node (lf 13758931139) (lf 1103464381204840456) (lf 13758931139) (lf 13758931139)) (node (lf 15772442787) (lf 855785095410728998) (lf 15772442787) (lf 15772442787)) (lf 3227941))) (node (node (node (lf 1187977) (lf 3457383) (lf 1187977) (lf 1187977)) (node (lf 12282355879) (lf 1026940568519524396) (lf 12282355879) (lf 12282355879)) (node (lf 1695823) (lf 1103478677137915946) (lf 1695823) (lf 1695823)) (lf 132507192090855)) (node (node (lf 10134659219) (lf 4295393291) (lf 10134659219) (lf 10134659219)) (node (lf 91882494649641645491191824) (lf 1117019159478976564) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 186922681532436) (lf 5682263784414951669772) (lf 186922681532436) (lf 186922681532436)) (lf 8121147495)) (node (node (lf 10268893333) (lf 83567179104280) (lf 10268893333) (lf 10268893333)) (node (lf 532509) (lf 1080990361923141696) (lf 532509) (lf 532509)) (node (lf 15101288607) (lf 828753600967917590) (lf 15101288607) (lf 15101288607)) (lf 3350935)) (node (node (lf 1564831) (lf 7822239228152575868956) (lf 1564831) (lf 1564831)) (node (lf 8412670172895966150788) (lf 1103469879031496716) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892455) (lf 104465953521726) (lf 1892455) (lf 1892455)) (lf 3326257)))) (node (node (node (node (lf 1204359) (lf 3211591) (lf 1204359) (lf 1204359)) (node (lf 725166411895472272) (lf 8855464061865049227292) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 1712325) (lf 1103512760522489876) (lf 1712325) (lf 1712325)) (lf 9076870067985174806694)) (node (node (lf 385055) (lf 3252619) (lf 385055) (lf 385055)) (node (lf 101166882275464) (lf 112155286831156) (lf 101166882275464) (lf 101166882275464)) (node (lf 62128917192721) (lf 1103490773510832196) (lf 62128917192721) (lf 62128917192721)) (lf 9372026984762097385646)) (node (node (lf 83418980732527781374738436) (lf 116557292929088) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 34638307680279) (lf 8486466144289054965814) (lf 34638307680279) (lf 34638307680279)) (node (lf 14430134471) (lf 828750301761896460) (lf 14430134471) (lf 14430134471)) (lf 2039929)) (node (node (lf 10404368996933625331722) (lf 1035911484024553496) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 4362592289) (lf 8855464092651374805076) (lf 4362592289) (lf 4362592289)) (node (lf 23623114784) (lf 7305649331493499338784) (lf 23623114784) (lf 23623114784)) (lf 3244303))) (node (node (node (lf 4630814725) (lf 3342673) (lf 4630814725) (lf 4630814725)) (node (lf 15235063971) (lf 100059853537324) (lf 15235063971) (lf 15235063971)) (node (lf 129207314784459) (lf 1103473178908606496) (lf 129207314784459) (lf 129207314784459)) (lf 131407411962027)) (node (node (lf 1140957193) (lf 3506559) (lf 1140957193) (lf 1140957193)) (node (lf 3288702989) (lf 1144026463994478644) (lf 3288702989) (lf 3288702989)) (node (lf 16175079633) (lf 6124985639985762959368) (lf 16175079633) (lf 16175079633)) (lf 141303419117745)) (node (node (lf 47832447000599) (lf 1035945571099918422) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015642841239) (lf 1008922871206674496) (lf 105015642841239) (lf 105015642841239)) (node (lf 2040021) (lf 675621314945531924) (lf 2040021) (lf 2040021)) (lf 210015244697710)) (node (node (lf 88521223397525) (lf 8412724187497681911832) (lf 88521223397525) (lf 88521223397525)) (node (lf 15235342531) (lf 8855464099248444571744) (lf 15235342531) (lf 15235342531)) (node (lf 7181475939) (lf 7674701306558673305632) (lf 7181475939) (lf 7181475939)) (lf 3162395))) (node (node (node (lf 1122439) (lf 3318163) (lf 1122439) (lf 1122439)) (node (lf 125355399856260) (lf 139646432968748) (lf 125355399856260) (lf 125355399856260)) (node (lf 112713566560397) (lf 1103496268921569316) (lf 112713566560397) (lf 112713566560397)) (lf 69826572574827)) (node (node (lf 14026940553) (lf 85770967089180) (lf 14026940553) (lf 14026940553)) (node (lf 11745452199) (lf 1026940568519524404) (lf 11745452199) (lf 11745452199)) (node (lf 14698602707) (lf 6272631650169745866760) (lf 14698602707) (lf 14698602707)) (lf 2023651)) (node (node (lf 7896026205551489900678) (lf 7822122132363240767512) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 136351858475160) (lf 1053962166686400576) (lf 136351858475160) (lf 136351858475160)) (node (lf 15101305051) (lf 7305604289999667413014) (lf 15101305051) (lf 15101305051)) (lf 17249067233)) (node (node (lf 2080595991) (lf 1080949679992438812) (lf 2080595991) (lf 2080595991)) (node (lf 125907840311491) (lf 1103473177297993736) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731139018789) (lf 936849888703545382) (lf 57731139018789) (lf 57731139018789)) (lf 3227943))) (node (node (node (lf 352267) (lf 3342697) (lf 352267) (lf 352267)) (node (lf 127005875364007) (lf 1117018059967332396) (lf 127005875364007) (lf 127005875364007)) (node (lf 5302214727) (lf 134702523875376) (lf 5302214727) (lf 5302214727)) (lf 140203907735783)) (node (node (lf 10403111059) (lf 123154362794036) (lf 10403111059) (lf 10403111059)) (node (lf 131953275027600) (lf 1117024657037197364) (lf 131953275027600) (lf 131953275027600)) (node (lf 14295802005) (lf 6272559594774731063308) (lf 14295802005) (lf 14295802005)) (lf 8523800663)) (node (node (lf 101715094462601) (lf 1026904284635496472) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564735) (lf 1144042956669141056) (lf 1564735) (lf 1564735)) (node (lf 17114603679) (lf 891813891356016662) (lf 17114603679) (lf 17114603679)) (lf 3547567)) (node (node (lf 53330676293663) (lf 1026906483658850332) (lf 53330676293663) (lf 53330676293663)) (node (lf 12027664488512300269574) (lf 134702523580428) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 61029808365639) (lf 936857586492899398) (lf 61029808365639) (lf 61029808365639)) (lf 3359031))))))
set_option maxRecDepth 524288 in
private def p33928 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe40424f8981d605940a24f87804e0fda7c2c1e701753e0e01483f6831b06347724eb18d561292052c0a50d523ac27c0c5df178509a602d82689eff16dc11047a18f4202927bec0e51ef7121c05d4f7981ca3dde24480ba9daf3b5c0444f75892a02ea7b9c2fb01753dc629982269edf037405d47ab91161eaa7b6c6a909453dae1d0820c9ed301fc77c4f67903a1e0a7b2c1b1043d3d8e1ab834c9ec3036404a4f5f815a023a7a0c3b11e813b6e76d80a49d6b0b2c75a4f5d903e20ae458882a9eb70b5c05d479b80ae02943cd88af0f0601b40028eb69dbb012c0484821814a3b740a3479f814a1e6c3cf88af113e1e0c410806b000e0ffa79cc0a50f361e7c457889f0f06208479c83fe9eb3018c16c80ba9eaf166c2524f55891216627a9c3230fc53d461918ef89e9f0e7417c4f4d896e02ea7a5c02f01113d26064847f0edd3d1e02b8400906b02943cd88af106a128a7a2c057000e01aa3d2c7a501493cee02b8f3a9e87015c0b481469e8318c421a4f3f8f0e20e23b7c0570edd3cf63cd80a49d633ac417c4f3b814a1e6c457878300d93ade75b82689e73001c03648999166226436a4f2f80ae3cba79bc7870fe53abe75780709e6b031c799c05700e13cc60c581ce9e5f00cc0344f2d82d2031c16287e29e57015c7684f2980ae00d40354ec587420be23f1c0571dc6217c3f18267001e00147624ee380ae1e2c3da8ee29db73b6c1364f278362083a792c7b10f853b2600a80a51d921db23f6c85f0fd93c8e03081f50a32056a40cc89f1031209e40588269daf3b5c052479d8f3a0292765c0a51d96066271ac0a5094238d43cd4f2185ba1b0278fcefd04193c7602b80bf010a01ac78dc7870f250a9603f82a49e3320fc40587989e2f1fb442f87969de7035c779480d914a203278ac4cd1d491df63be88489e2739742cf4f118dea1c8a787c8b910af22cc42b48a5914e22923d1c7a301493c364298869117d210e45988429e1712e43634f098dfe1d0a783c6231c553b5606a8ed49e0b119404948b5916e22d474d4f03891602ea780c4970b291f6e06987da8fcf22bc3f34eff8466180c13747df913e1f7a77ec7cd0f0f227c3c34efb82d2083277cc059014a3b740a54ef78fd21fc417a479191621e42759ceb305e93bd62f18ebf8daa3afc4354ef38092023a76dcedb0fbd3ba602d8ee89de307640da80a5010e3b5e3cd88af0f1d288e02580928fb7010404747778cbe288a3b9c827014a1ddc3d2476b8fb61f8c3b587730f06209476b4eef8f3e02923b7c0a50f361e7c3b5876f0f06208476bced700d93bb644f88209dd71f8c42f88249dd308cc1344ee781c616dc1134ee58b5e089a771c06900060512770c08505e61e443f8c8b10fe13b7e24280ba9db33b6405247b1913e1ec276ec7b11db7227c3cf4ed98f42392c0a247f58ee61fd276bc00708013b560e288928f5b22bc3d64ed380b200cc06381691da301a4757c0a51d5e1e0a3e2c88b0f893b0676087da9d9f077c0a24ecd915e1f6a3e0c8b10f812076457881c9d971f04764c8b10f393b1e3e4820e8f671ecc44587e09d8b05140348ec38f5a3b0645787828f4f22c43d34ebf916e225a75ec7730fc53aee45c88819166220275cc0cf04193ade3f180a50ee61e8a75ac23304cd3ace0528eb18fde3abe457879a9127011c047477b8ef6224a756ce1d0e413aae24c846a9c431bd47104ea989661b02402c75d0cfe1d623bfc77f10093a9e12182450dd53a962788ea390921c943bec77d11551e063c088b49d43080c2cf4e9f82a20d4274ec08b08e93a6e37a87428ffb22cc3fe47818f0222843924e998172165a74bc6ed0ec21cb274ace850b3d3a4e37a87249d2308fc0154e8f8416167a746c59f09962194745c84509e13a2638087428fff22dc3ff4e878b3a3a1642188b310c53a0e0fc8e81824e073a73fc4d30a9d39f609f83269137226c36a4845914e211273dc7090eb139e608381050dd51eee3be87ba9cef210442ac8b710a9200e42a88b711411de63bc8803064d39d636a8859114e226a739c841109b22dc4264e7186d60db418982ae9cdf1bac736c025004e1762735c56f011608740e84e6984920b8c1574e678e0e04fc2834e6585be0aba731c56b0cae0fbc2354e618e42397e2ce8e5d914a229c4324e5b8eb61cb272cc4cb09dd08f611e823b06dd395e1b5836f0476395617082ae971f124c5c74e538a4e147c0844b938ace088a5c8c0fb025516c61dd85b0971f145471d4b8d891a0eec2254b8b97162e34310862717212e365c98623171d2e2e5c68b8b0c4a2e22728c2f51c9f1f6c45787ee9c9b208c725c88b0f653926059802a847f08f411f86ea9c8f1b043658e4585ba390e24b80ba9c8303f42744e3f8ace11c271ec4891c7707ac2c84e379c6e128a114c56708e9088e11480a9044538e607082fe9c6f207471ac8af106938ce16e869e8b63123422245a98b6216a439d4e3183d6087a2c9c3b51c61163e2c980b70b1d38c622d8e2f890a1112716c56f0e7518de21586369c571c8c2f18e29914621b6459886c9c4f159c39d4e258856154a711c6111c1d130607e8107039d12be25784c1017538863918e1f8e8238764508e1b916e22d270cc6f90e49385e08381ae9c2b1bec3924e1389b613740154e1185e21ac2707c24105be0a02706c4d30a99) (ReplayFast.packedGroup 6 0xda284ac85d117e216c43f865f0c661b3439f509381ae024a848c8751082423e70d873ea11b16f42f14875899613c2435c60510ea21aa842c4cb21093bd62de8ef4a1173c24844c59f210f219c45f50859e1213c409ac845117504be09a8019025d420e1f285eca1030b841cd507f8c9a1cea83ec4970d3d41ee06c84c691071784437c86f110541e63b0873aa0ef194c365507581b2024a839c84310da178436884eea0e3132c42184eea0df1364280506d8356074a835c71b069d41a63b2873aa0cf1724322506586fe0daa831c8630b3941862d28e5d0e49417e45587249d173a2c42c505d91461c9282dc86310ca210c45284f10d9e1c9282cc20b0b49415e0948500a0ab17342e5802aa0a712642ce505189e213bc08583c703aa11d40fc84990b49413e36b873aa09b1a1c05d4929843a085c05d490392060dcc494504b84760aba824c8a51105411e73f904590b2410e4528724a083122426280baa07f16fc31c4553899a154a81ec05b104a3bb475e8eef001609a281dc0d5017540e62b1855ca06f112422583b5045140d61d89033880240c67b3806ca03b124c0f2851f203a156410e8590a05f07ac0718f76870f0b1c1d08386a05b00d4815c0c900d940a62e78644a04f0b1c1d087a310120e1a812c56903a9408e01a840120433d9c035501f85ba1aec245869aa03b156470b501b815a02ac7e185cf0d39406635285f90ce1405e1d081dd00d140560f1832302893bde158822f1ded404e0f38226a02307a4113500f8d760bfa7c9c5d71f25403601380fb01fa1044805c6070c1a1baa804c56d0e75401e2088426877b0efc1de86ea9d9701fc1668eca8acf159c23550058bfa01bc801cec104d14006001806e9fff08b47978ffd9d82099a775ceeb04d53fee24984109ff306d41064ff780c207cc05d4ff5805e11540358ff39e36021a7f8c1e71fdf05ec10f4fed8ca2192a7f5c7d304ad3fa62e485ec9f0b01847c246bf8d7e1af439d4fe7817e00bc0354fe583c206627f1c78700dd3f861cd830d06dd3f7e16d81f71ef13f760fb8e429fb71a7c34e85cf0c953f661d483fe9faf19ec05d4fd584d2004c2004fcb892e3f2a7e9c347067e1baa7e8c2c50bf61a9c3384e4385d2390a775ceeb08093f3e2e7861a9f9b19343254efd9dfa083a7e5c7571f853f2622a80869f8f1e0c0364fc5800e0ffa728c2c50bf61a9c72882689d8f21a47634fc385d21a7a7e0c02504bd3efe32585c90bae097a7dec3b308213eee28185f708213ee63ab85989f6f08fc12f4fb580da3b0475a4fb3806601b27d8cebd0f163cca7d7c6ed06bd3eb641384009f5717f47788ee89f5317f47d3c3a908013e9607b81589f4716f47154fa185d23dd27cfc4b50d953bde1618ef7054d3e763ef88389f13194439d4f7d8eae0ba41cd4f4b8a0a214c36a4ecf8f5a3b3a782c0d91e093d263c38f329e8f06c43ed4f4384ae0dec04243b987720edc3754f4180d63b0c7674f3d85d21d3c1cd4e278ebe389a796c0c9058600cc158822f054e3b843f54f1d90ce167276dc0c300720af476d4eff82d23b3a1a9cebd0f1601b21a5c34b0dc60d4a778ceeb08013b863c3806c80e3015c0384edb80f63b8276bc07b1dad3ade02d8eb69da7016c76d4ec581823bc25c9c0d11ed922de0408f488ed701743b548b383b63b4a458c0cb094122be1638ec4914f02047a0489f80ba3bfa44ec07b1e39226e2b78b92912f076c7c4489580ca3df2447c1db1e8522360ed8f2c911711ec7a3488780f63d2a036c05700d901be02b806e80d7015c035419980fa0662133c05b04cd022603d8088854f01fc153419b80fa066a0d0c07d0341100e02e840288030174200408580f60212219c08108650ffe02e83fe880f0174203440580ba10120cec07d033909ae02d826a84df016c137426d80b609b20a5c0590295051e02c8146829301640a4414580b20512218c0810861021e03d808688af127422b4435810210d20cfc07d033d2216453889a90a3229c428486f914e21ba418c8b310611f5e44f87d68f53227c3d44869915e3cf23b4c8af0ed120a64578886902722bc4144811902620423dec8130f79219e434886690bb21a442e485390d2214a424c869109121fe44a888490ef225443b4833912a20ca438c89510e11fe645b87f890eb22dc43a480b9016223a42fc80b10fd20fe405883e9037202c40d430b90be0c2a43ec85f1119205e42f887c8fb3217c3ec47cf91161f3a3bac8b10ee91db6458876c8ff722c440b47d591621f5236ac89d0da91fe644b86d486171fec18547758ff20c2a00ac77500291dc63b880148edb1db400a47698ed20052034c0c700ae01a275ac05b1d693b3e07880591d9d3e560ec8f949cb71bb472d4b8f8b5e2e3a7cdc04d172117be37785ee9c47018c711428180c60a020acc06102b1057e030815e82c301840b0415d80c205720adc06102b517b637785ec8beb1bbc2fa45f18dde17c22f9c6ef0be5140637885008e5b1bb43964e0f80c6383a7ccc75f0e753e5e3e6820c9e3f01840f3817b02b101a678f80689f2b01f407681b303313e4e2ea802a8fe30b1c06683a105e51fa63f887e89c7b16cc71e4071819201c27c8c5af0445104603284109f1f16542cb84df0ab9202642f8808905f202c4174f8d896a11aa3dfc8af0f7d3e2e03d80c3057a)) (q (ReplayFast.packedGroup 6 0x29c46b431d815e029c8c28163044e168c24c80b300ca018402f832519921c342cb91731cb614fc2139167078e132c8c4806100be334c0328cd100c6332c2fe80af0166165c18d870722ee141c30d861d10a616ec3ab86d5063a333a192c0af014e46140b182270b461264032806300be34bc18d813f22e614fc2138cdd19aa336c1e3870d0bfa0c8c1929177211e3362697c0af014e46140b1822701660194031805f003e005c8c68cdd19aa336c38685970bfa396c1ac88f1122614fc30e890b0262045c697518d815e029c8c288d782c6089c00f801711ae14fc8c5c13106b2351a8c4c35911ad46168c28d3ba2ca34ea8c3c1f9032946161ae88cca307194c2f65181806a01ac8bfc3d122fb1fec3c24d4780c2017c6a3517b8f0620741ff5177922624cc49f84cb027e39ca132cf2f0f06099443450238752408a8b7cf3705e9423e7be861c8e1b02cc057870d0e12165a6a3cd351a8e3304030805f1e3b05946664d4780c234d402f8cd69a6b351c0b4816b1a69351e6a281671ac534f613787b30295168e2d18d3b816602bc29b85969a5b423c4304cbd8e86249e78e88be8b47151c2d188cc923f15940d581ce8b47168c696916506b21c242a3806500c6235c493820b11fe32f429f8d3b123e45dc3ab861c997b018c030805f003e005c6658165027e32fc49d852f0261249e2d18d2d0a8e018c02f801f002e23d465e89270a7e04c48b3916f1a77019402f801f002e04c48b38117198733142fe8cc6997b459438488f506b2168c46b8d2d0a8e0194031805f003e005c30e853f0262459c08b8cbf0eae247e030805f003e005c0989167022e32f41918cc291af243c10589088b4734b40578547014e1c248b2822706b2235c29b853f0b46247a46bc05f00ca336c66e806319aa17f40308cc91196235c191861d0eae3362696c547119a459438483590a7e34b448f85470a6e168a48fc8f906e6247a2d1c01f002e04c405780a7044e019403185a3022e35246a68d430bfa45dc697861c8b4723ec47f88f10996168c69bd15f1ccd34be03180611a5e350c3ab8d47064624241b988f09a5b007c2a380170a7e04c405780a70e12089c059806500c2031c29b917b22ee45c4466816902d634f469c841f098e164469b844d006a1dfc0368d3b0f0a156c22e879119ea34b4043517b919a0194031806102d205ac6988d390bfa34fa466c8cd22f30dcc4644d3d82d205ac69e5177924e45d61b98900a2e724ec1058920a2e30194031867f0c3945be08b8cbea2db159439d516b80c601841c89169861a0d528b3c8cf1262082c48f4e738a0e39cc27751658e12396a8b1c06500c645862e3861aa2bf2134430515d899645648adce731ccd456608b8874a2af1e244118f459e8a0ffa8aac6410c8618521c3c1dd070d454e1628eb6a2a31dac134514f861a0daa8a6c1ed0a3a06040ad514b845a45261698268a28f12848a2cee11071450e40c882ca2831a2c2e78614a27f02b405587570d4144f622f913b876a111278bc7150eb11fb616480c31ddd0a9615a82a50332000c0078f16854b1f1c3e287ed0f2a0a9400280849e2f0b0c78b513983be03c40a5513781aa0704047417382e6056a89ac55b0b611b26165826e8d8b1b1439886c88a47040c2918160a267078c0a55131809a17ca897c4910c7a0f0c223512da06e38fa895c15b06a944a6894912b12c6045c504512b821e04644d8512992fe27ac0888ac6a24f228c43685e0a24b1bdc390512389ae1c6c37551218b7e178288fc1e92161425684a86d10d9e18cc75d873ea12b42542a645e58da213b42f2511d8e7207440e7911b808e024a88cc5c70bd9220e2df88830c65445e32e85c10c6544561ed83ed00553e1e00c8f86a007400c0365113908244464268506900b1c44402510f821613c2886c70b0e59442e1e591098daa441e42484eea20b194c39d510388563832880c6770d8535066a28d41036a340a715c6fb1c5543fe2df85e2a1fb13342784d2d9a5a33d40da8d2e9cfb1c1c73e50fb8e0e04fc08890f98a0e39cc27850358e7207422d0c8bf10ce1682438c8710bc11dfe23f9034864f1bec19347798ef222ea193c3270e4a1dfc45650f7909222ac70a50f5805e01ac78d8886a1e719e436350f19d860512877c24704921baa876c72f062643ae375824906dd43a642b88630b3d439e2cb80a9098d3d7623f83b1080e3d7421a50e58b5e165a871c0e5098d438602d822d0ed1437e24083b10c06101a86ec22d04ad1d0637e8740a1b7038485350d981c2435e0f580ba95032a041ba8b72a1ab2e041ba8a88916b22d445050d3899a153a5a4c375169143462df85e49ee307a47b84a6b968a0dd453550cf8d5e1dec45450cd9146210c27850cba0420ffa787cf0f0a9d432607180d51a19431e23d90310809431615882a4a18700bc2288086a183180c2024f17856a3c5a85fc04d02613c5e0428f17054942f63088280a1771f143ca8086a173077c0788198a16f3cfc25150b58b361282859cf1b010942c617080baa15f194432350ad8f1201aa855c0eb01e233da233c467012542a63b68784a14f07a405d50a5806201aa410c0591041428e028802aa1431c6437547e985860bcc3f482a4854f0b0c11782b1054d427e24185f90801427635482f8a13707b407f8160a13318d484bc37f0546) (ReplayFast.packedGroup 6 0x112c2428474a41f483c4ff5281816e0e6a72ec59f1cba1c8293fc1af015a009c225527d8ad60fc482b527b8a8204aa831c85720c549e60139277803a04c293ac373168d49ce1b98b70a4e30dcc5c0526f86060c62932c02324c91d8e3768762a4db0dcc5a0526b822e3c52934c2150175499e10c8130a4cb02cc22550518ade228c455884310ce4142931c5c10dee45c230fc7110c3d445e1e183b50bd9412637b9049222d498637a9045247928164f68377155527c650289f0a42f189492692171175497e1f29118a4bb0f1c88c525b8da613c273bce0d1cee21d2401c8031c2928161bd83731409496631386ae93e327c41bb8ab0a4af228c3935255878e13d290dd2432435494e1bf819706d549462e39248a49f0c041b5524d8dfa198c39f524b871e0d3a924c70b0c292dd65be866316e9491e1bd924586e6280a921c37b06e6281a920c119022e25a291fc65f0cce2bd291ec4cd0a9948ee01583152473138c3754553899a154c73b84eea46f41cc45152358232045c4ae523381a220d283cc6ed20f13a962658ea49d473a8c27b5231816a089a45ac8b50e4948be32f86271d5948b611d85f2a45702c401552298cbe3882752c6f91d49489e0288474a44b0f9c23a52238dea48863c08f08a43f27bc90ec377155d387670e8e14a43727cc1bb8ab2a43312d41f28426a42f229478852158cc61d02909c1e5017521be2fe8eac8bc721bc2f1521191461c82907c2031339483617186c4a417108c0ca520986ee27aa903c8e106f60dcc4fc48e193ca0ddc55048df91c2237a4acc20b12b148165ef832317ad23861bd837311c1480e171869c844b079411248df91be0ddc47a51478196451a152c2c705493b2e0f08eca90d7188443551278c46449a8abc0cb22ad1fb603d87eca13b034484e50918dfe4242873c48921cd431e06590c6a033120c80c500d892a4032900c47d1725142637c8508a3ff03848095191807246428cfc05b233d425632f9094a2471bc4891446781b2119a86ec03321b9430624190c09f9303147e450db85b6436a87dc4cb21f543960f590e49f3f19547cf4ff5818a3fd2457c0cd115d229e23f88a6913f0b3c44f443188f210c28dec1f1237947f60f891a6a3f716e43b5519d806e46720b9c1e702e5453607f914ca11b188484650bd85ce42f2744c3831d113df60fb8f7c9fe303847f8489780b2225a443c0bf110d419e32790669cd318fc7344e7b8eb639ea8fad1f123ea024a8fcc04904bd47de224844709b20ed428051f58036007415780b9088d47ce3019150a3e302ac05682af0052111a8f7c49705c602ea8f3c49d0b3923ae47591e68efb1df470c51ed8df23a8c8ac48eb86f20dcc47551eb861a0d328f4d0451c19479e473837511ed479636686388f3f1e7c000800d219541268248724a3c7235c13551e18dce186a8efc5c90c9e17ba8eec1690c39476e0649150a3b31ba41a851d782d600c480b51d58752100a3f8c2b10fe1474e24882e30c821a6a8a8c8d722a147462268092a39f125c0fb87570b291b2611986c8a39b013409950d187964342284c4cb0a11472e38186f90dfe2f3a8e4c0d705fd471e38c85c70c292276017889c9c87017c0698e42a38b08b41688266a3871bac1dc91c18ba600aa756c6f51d5a1cfa218c3ab089e10c2732c2411cc946fe01f85df07a146f6247855b0b2946ee32885d5087a191234cc23905011a5e34b80b90d3121ae2de908d0cc621aa792cf2503413b2603e80f103be3b22893c6f70b7a449c39151498c0645223b1c7630e7546e62b781d48faf1e4c3eb8258a36f15ac28051b5838202428d9c6570dde389a8d8c4cd09dd46be3c0873ea35b16ac8d5c54b0b2146a633b8618a34f156c0d7480f90ce203a8d1c22d058a468c3c987df04ce469618d835ea3470af404251a186ea0bd27a9c2c501923d4a82fc1e30c39214e37c850510a6417a8cac1db018e46528cec1b92339467e03f82330ed946760608086a3371c6c1aa51998bda1b942805197864622328cac1691dfb3bf403551938f0601aa8c8c2bd0111463e1168266a31b24848c5c37311f546261198eb69dd30b2c7744f5383c63d4a8c2c8b51e2145de0d5914ea2d71c548b551739dfa3cba11bc237046a1fe28b8c72122cf1fe4450508f90463bb47258eef0012051a819c5c70bdd3b1603e8ec49d2b20ac3ee461d85a23d4a30cc61d0dbe18623b5c0af014e1daa72dc6bf053d35ae3d681449acb1d7439d4d2f82ce352266cc6f50e7d333e21f8644999308b48a9493b8e2245c23b5c191044d0c96059802306491c361d884308b47219c2cf44f3815e029c0b182271a8d0c9632a864d088d0c7629b853f064a4614386813f063a059c0b480af014e058c11385a30932019402f801f002e109c1e3876b09e6462c48544f389963a54279476b82c6007c00b918b121d1c3618e9185064a059c0b485a30932019402f893b0a7e109c49783c70b3e3a1427b4325863a02bc053918502c6089c2d1849900ca017c192870d02d614fc2139167078e45cc38384cb222613ca386c0cb016602bc032806300c235a46b38d610b2e11ec2fe876b11ae1c3413448d78026001481943258b460c7406580af014e46140b18227016601940318061064a35a46b38d610b2e11ec2fe876b04da1c3616982d11ad61d5c6b24325815e))) (q (q (ReplayFast.packedGroup 6 0x2aee2b690990a5a163a401ca9910062b6455d8ae322062bea9c6c05f00ca029c059938ca6e317342e585c726e23924208805f271d4e4651c8375155d4e3e053938d898e109a9c3c25b270d4e2e9bc836b271307a40e7538784ba384a9c2c56d0cae4e142f685f50dce172c72b81c325054e1632b856d233114be1f4852ea7074d4c1b55381a6a600ac9bfc1a726794df69ad81a726b64db40d1815aa6f702b42c8535386260c54015474587221b3638a935306d114be2b686cd26ca14bc26c81ab0b0614042ae8123025243b429f935b1aca0dcc3a28a5d26ef1c94999c6fb0df22c1a3a2c8ab10ce0de42ce8a4b093a296a1b6ce7106da02ac8fa822703a114be36693650ada359499987450a5e4dea3a2c56d0d9a3594999933726ca14b41b9874514b94cce9bb86570ada4cca9bbc6cd26ca15b46b284d726ee4dee1b98379254629445258a5b2676293a9bcc1cf03a603541134745a6f21bec3a2537996122c0c5838b1316224cee24e93788e8b0de4951933b0e8a29429bcc42b14c54dde37293418cae17b2941d28308e54cde377830d07221c549ad836903464ddc15785cd21de4cdc9a05377a6da02e428c8590a45709742f850ed83564da421d87490ea243b49158e70a6db0c341c88715268a0d529b3c0b90b214d0626e86e90dc20e449ad836903e239941aa91eb0306056a99fc3691cd21baa999c501266611cc0e192d4a667195c9a085ec9acb1bbc3298d648d9b15b4366909989b206ac2ae848f26d614b42cb5053876a111a731c65f19b129ee37783130b9a1baa53cc42b21291b3636692f694c7418c70646cd87d21b32477c5c10cce42643a046cda60223bc9b2936d14c60dcc1bc92a30d9a296c84a87458856292a366c65714f2218c43088811c36296c32f873f0e8a1b341bf86350bda0a8c9994a79a0a6398a531c56d26e62972477d36d26ca4cfc477936706f229e453d8a630cbe12744938cd8a6cf0dcc1bc92a3149610ac9b353758e3209ec2e3861691df4db499f856d0cae11cc37a88ef06f21c944508e1b2612336432f925f150523be046865706f223bc9b885eca67f4cfc99692a326020dcc1bc8a4b14ae10ac75d533f8ca615b423985ed0bea1b94373933f1cad4dce3299078a6e315b437285cd0b964a1428052d58bda4b542fa536fa19e3c429b6c48f237a16549b5c0b503ee39c292fc65724bd4da637786571c594d9e84a837314b54d961bc837314a54d36387830d06d20dac73281a3034e4d329b1c84b01754d86085935f83f2073a9aec19726b70c341c8836aa6b30c341c88368a0cb41947845357878617b29aac85110b14d062b583ef0a02195c93286e70b9a0f0c99e844b01f202dc2429341035d4d4e7328f62a6a3195483c429785f60a5a9a7c37316d94d361aa91eb06b6056a9a5c3831e114d261458618a68f082c99853459cca0da21f8c56b07e14d0e1ba8aa6a6234c4499e43f1811a0fc423a53418ad649f401583b508ea4cfe0e18500a67b0dbc72a836aa6771c94451837910ae29447068a4ea6730de452b5337861a448a99ac7db08e94cce3738368a6633c4c392532f8b9a096c2f7532d8ca64462995c35725494ca60268500a64f216445d855124a7494c74d53258ca6445a95ac65325694c8e376830d0e1e1baa916d22d055d4c862698a66a63f0e6c1b4531d95424ace1ba8a2a9d774acc75d9308a6370dcc96051218606442a883d121220e21ca5d7c4cb175d27661b9837b13b13a762b78e9ca6332d4473b8b5aa62f0dcc52552e586f24b9298ac37314bd4c4e555837514694c463718614a61f045c278522d8b9a48b2986c73f25734ae42ce52eb890a4baa52ec37314b94b8e9718a3aa6174bec91e926110ba2bdc45f9308946328c45534b7986e62de2984c6670dfa1cfa983c30320bb226482e5305879641ca952c27b25494c0e26685bf0dea48f442c885b10ba221443f88bf060240fc84b8e9a94bb0de452e530186e64bfe1bc8a50a5fb0dd451d4a3186ea28c297dcaa506ea28ba97cd2f325ef0dcc97ac37914bd4bce51e92f186ea2aca977c37316c94bb642a923ca5d712e422452e98222261a973c6d70db21852972c37314a94b8e1ba8ab0a5c30a8c81f52df902e209296ec375153d4b6e14786ca9e0f16f437b8f06a5b30c0c38287f8a5af0bf43654f219e421b2a96ac6e71cad4b4e18692d18e320d42967c5c7259b1c6494c52cb816a087a964ca5d258f0de455849eb86e627aa951c37325454b1617e80baa5870de452a52c1946e0dd4556526786ea28ca425c08b03a2499c0e947bd8ec24aea0b8c84b0f7a05c295fc2e306d13dce17e8f72a57b12d436052bb8e1e0d6439649d986f2276295cc4990cb61b0204bc049012d4ade94e92b706f20dcc4ec52b793ae0dd44f152b58ec21b02959c5c10cce18ca958c72d05121b0a957c4bf0d814ab636d873aa5570dcc954c37914994a9e24880baa54b1c648f552a386f22962950c21b02614a7e1ba8a36a53b0ddc1bd837d144d4a6e0248090a51f2ac45548a9f251e2aaa892c62322494a6613d861aa52f007404852958786176259bc373166d4a4e88a85ec8bcb17942775291890a111a947c3cb224d4a361e58e58a5171c5c30a5289877612342234bab899a132c5d5527f815249fa943c7130dd526fe1028201137d4a16091802aa507) (ReplayFast.packedGroup 6 0x17ce2f985a125f5253643188b912991d462d08a308be71d442f985a125e517ce2d0852f263a4e1497685f3078e22e49848a7926264cb49c85095891e1122841c48508913cc632f936e8be71334421885709de13c486983c70216065c2f94f21969a0dd45394a7b826244c2422c859108a46c24a6c6ff2619168621b852f0b421c244a68565035645945978ebb063a29ea75dc1ab0aca4a1a4a6c4370b421d6c9b4852f128d252e02581d2928f0de41b992ab25462944525842b0a6e151c527896d022e39da2a8c42b0aa12346329875b256a1b2c79086852589168621b852f0b4215940d5894726d60c74476818521021ba437183150aba123c96a84470e6247d400e83b50e5a06447989130830b06ac21b85650a5e23b44a3830d0e1e4c8c99e908309ce006c39891f511a244c40c2872c8b4314bc1bc837325ee4aac9518a510b42292c215923d212a3aec42c8a5b14ae211499683c7236116864748657129a252c2d0530b850a186a840c36f21020daa971c01b004a234295cc3ed0be14a1e37484e7267a006c4684a7b8356251c29786ef0dd629ec18a936b222a4de4798d0bf0be12cbe0c88f30929f0c341c8936d26b239ec9a68e690a43148494348ed8cae253a419c2d706d116862f685ef07be23b221bcb2f25c614bc22c81ab086e20cc59789470aca4ae42d08583263a4e4457e849d0b3a2b8c43184cb108613c4277810b078e44c40e980490be1168695c8459035610dc4198b2f0aca1bbc3b3873b23ea07e497992c115fa4e4424e85a11cc547d69b581d1223a02ac0568e711fc247d47c752b994622cbe5978a5ca0870e6c7384833835615944194d65891e111a597c4590356159421b852f165e160c6b2936525560dcc1bc8a4b14b6293c24e86f90e4a410c4518865108616949b08874965f11640d58565086e20cc9b28b2f06fe4bdc74d837306f222fc5258a5b2093219c8f34b2f8aca06ac9b5836b0dd239c42ae80b906da14e42cb4833928e194c8c1908307da0f6c3748313062a3924223855c88b32cbc97d8b2f25c610dc597930b146214bc960931d099a2bf421592b9271a216442d8857108a20cc43184f123624e4408583c7093a412422c85a52626020c0fc91190e7207529c6c42b24794e1e1ba8a8aa573194c3ae923d10b2216c42b884510fe218c8d883c7230616ec95c8632a6bf065c9af530b886e2cbc29792c1263a4c2c9c2c6e725da0f1c8c19384a5db46c457e884108564bb2985c52f086e2cbc98e930b270b4e4453cd2f314f22bf2985c6532106065c8698859108a46c49798afd078e10ac996930aa703045c87e53718ca64b5684192d506260c5488a522d8e2e48b2597cb2f14b949860a8936c9c4b0d5c74f4b2fa60210dc930837906e62cbc71291e526e2216482186fb147d4dc61b98379254610ac7068a3f149e1bec935853912d947961b98379149538961b98379099a4d6c9ac819705464a8c525842b1c4a216442d904310fe479299bc5c70be14b76207928aa5071c6491652658ca617d2930c52f255548b6207861a9cbf397c39245f3928e395c99e85f300361ce4898c1cf03a6035404950ed899a3892850c49d0cbe1ab2841c9471cae17ba831c6ef0b8e4282597d2f706f20dcc9518a4b14a210ac9304adb84ba17d24a5c5cd0b964e0221bc4371296160c3a8c65707ca2cbc9b4894b129a2b6c2f686e70ea20da256bca5d25c52546955931c9297195c4a5894f928e420a4a5c657035625344a59082929b15bc32b801d011a0fcc941494b834e068c0d585cd0b9639242ca49478dce173499e48d182624e2a21bd3690ade195c46881ab086e1d441b586e90dce0c542ae90ed011a0fcc89881d2886f23440d5936b0ade195c2cb83e5091210dc2354931891e165a468c3e511a124869a98368921f008412582a9017523b612d938091a3195c29788d1165e163c4a588d391ca0dd447a48d18ade195c297858f1aca497c597928312960234045801f015e49948b5890f08d61264476813126f2089c1af81971a8e234454b88d291db195c2b7926508d61264030805f00422cbc94189310322062c0e7819711da0dcc49048ed952e0de44764931928e0704498494ba6d215bc32b928315ae0234371874b15b60da24a3c195038624c62f686e72679243e4a8894f1262251c4a6890f12961334181862524c52cbe2e585ec95af15bc32b928315ae023453d938095cb1bd437d86f7165d2b6e91680b105524e0256bc6e50dd213a42f98abb834e395a297c3e90a7e14ba4c1ca630b3a10ac432885113052a5e8318e7e8a5f15b455d852f09b206ac2c385890a0215749ad8123024e04a48768447251200a401185cb267a1b8c1af836d07261d5c05d85f10c2a1a6403b829f1fbe109a297c52d0a5d200e39088a3115222ac96088310ef6219c57e849d08561ac42d2845907460afc513452fa70a2aec2b68d650a5e2b945188adb0ada2aec6b293370a5e440c96e880293072b5c4c18a972677134c73352dd8ada140409481231aca1bbc96e8625271a4dc498985f10e2208fc015840b0c2a0f143498448a5bb1c8445192c110ae2b8c97d8e0d08562bf696e8a2895cb15b455d8d65270a4e1a56dcafd15ca2bfc55e933b15b54e1e372938d270e17c2881c6fb0df22a4284cc37514492bee05a83951ce12b8e51683751545)) (q (ReplayFast.packedGroup 6 0x93e47689512592093c9c7842f254616fc1bc8a4f147e1be42658303113212b64519376885f23d4556910315462a948f4842908562a7c2b78655093e065c217449f952e2394422442f8eba4dc436e93690caa15bc1b7836b267a0e5400d884b21621a1425686c0849f093c12ac3910e2a4df41ab91ea849f093c1bc8a4f14b2296c37c86271e420c5c9b9424f944e23cc5568aaf22062a8c5528627099647a49b98721085a10bc15b8255049e0aec45188a91142215c440877b109a153c96d86b10a0e198424f8ec891db06ac9ad8951259215440c288ed26fe4e541bc8a4f14b228fc52586f9099616fc890539591ea4a3c402867f072a0e4c2c380bb27270bf426186c491db06ac9ad88ed06f2293c52c8a3f14b61be426585bf0606189c8b848ed83564d6c5568aaf22062a8c2df862709961c8447688a315fa22641808248a5931544964538f8eba0e4438a935b0eb2068c9c2c6850b214dfe3ae93710dba0922487c373263909260d585650b0e4da472b836f06d64cf4732839500360924425890ea6e71c84714ce2921fd4dc632a8e2ca68b213445050ed8e0e43b2790c7251146210c43a84f1099a3c82876c13f21d91b5638383030da94b0e26990eda1da153a877c56d03561364877855d24fa4b0a8f5c30d268a47aa3a1c6ff09a63c3c3a145518aa228c29b4c02526fd4d0e1bc9342a6cb02348dc4a31a6ca28c29aac1d326a3061c0e852a98aca06ac21d92a926a54d3611385a0a11342243a15097862a4cf27e0c04d1f812a0e2b7935090bb422c9b0908490b70de4541463986f24b0457185bf08561bfc2698e0d10b2216c42e888510fe22fc1808639212e3c22927c197249d4c66367854ea5cb4b9451945e38b7e1abc15982bb0bc64b6a986c3791565154629b8550a6130dcc9c852ff86e628b24a7c94f155d4bce1bc8aa4a5db1bfc32f8d2d9a5a167a93bc37315e515462a892770b1d4b8e37f870115214b860e79379016a07a473852db8b7e18d291fd23f0cba2be2875d0eb267949de2a8853725aa1ba426c854724ed4b562b281ab0aba4dac49852778aca06ac93b52c388764d4a954c125011a074a724ca3d210a28b26c7c37316dd2bee1b9894f86f2296a2a8c5470aa21bb44a785370a7e4aac1b98379149e25b48ae8a3e8aa34b042a38afb034606ac29b936715f606ac3ad86ed129e14dc18e81850aa238b40d381a3032e19547a692a922ca14dc29f931d02ba392497d84cd25862a2c5558aa315522abc4bb86210cba04fc24b8d8ea5872b8c73f885910a20dd45128e6712d53926349840d249218642e885d3051a39241f38426a553068c0d5859095f7151c57d50ef8ade161c99e836f06d6006c010802505c243bc1ca80bb09b2212a57dc75b0dda1544716856f0a6e14fc93b831525522bec2b785a126f2089c7738131038a02b400e83e7089611b2954c56f24ee0c542d081f90dd240e423181d302164c747468ae2a4ef4b8c99e52678036009409850eda6aa141a868c48f0b2129de5ad837514ed29d61ba8a749e9b12a47a64f7580ca3dd2422c84521a5411e0c28eab9d563aee1b992669d574b0c5544b33a5464b02531ca6316652d561b98a2e96674bfc5524ae1a5462ab24a3c1ab271521ce21583cb2362154c423819710fe4b841b745518a8e21cc2a8853f16aa4aac56148738aa21bb44a78537030a13ac5aa8873128e2b82439c87314c70dcc97d487394c62d6c4398b3296ab06ac2b28ebb0ea2157499e85870b120c54223927726f121ce528825310e5298e2758a9f15522a2c5518aa5079616fc265870703561594884875106024cf22a8c6ed129e06142a8853f0a96298c4a392b294c7152c4a38aa093434aa455045518a9614dc27585511342251c96049a1a08e10ac4d08a630796499a531d1b110822b8c42a8e0c934313ac2a589468aa3154458889a116aa4574556455189d6152c2a889471515154682384cd09d6152c38486ed0aa210ac0cb8eab14c60f2c2df83012212251c3838ae2a08f2344275854b128e2a7a755d319133a045c55448d186e62bf2430ca4b06f22a7a2a8c42b21da15442a9885910c20f2c42888d11c3f26744b8c37512e1234626688d10b3d298e99e836f004a298a53dc6cb0522109a1dec3bd0821298e01484e921dd154642a855090e70f2c8688873109213bc2658f2091db0f2c88348d184162d447338b0c8ea3006c0128a7a88b3116439645a1839e074429dc047026114be38184cb2211116632991830bde107c96d4185830a1684297931c830b06143a84437815a165a0c2c459035623b421b84590b42234421b81ab0aca14bc9b5818521021ba418a855d091e111c2cb801d226214ec09848d18aca4dcc0d5935b0b0623441ba8a25145228e4516849d0996167443288511cce151c4b548d1953e2abc5458aa3093a132c2ce886510a2399c2a389768be7387c39244598be623449b4875b08b1260e37c904691cb0f1c75548d18b4228c42d092c1086e17cc53185a125f61bbc4a78afd25aa239429b93710a8e28b40d189830932234296ac65308560dd447a92ed25aa12640d188d094c7168421b8a3125824bec9c88afd0856127497683750a6e298c51652ed8a6e298c55152b5892e1642943cd370b3948f63888758a3eb038c11380b7098d29e62708409078917ce2f985a12581) (q (ReplayFast.packedGroup 6 0xc0471585bf25f21bd49178375155e2a842669303110a44242158859078e137c57e42b788761dc2093c36d01ea0c3452e8127056e14c488185bf060238ac57184d320b914c65228a2e856f0adc1b6c12714ba16fc07a830d26020de445a42b7830a049c52e85bf01ea0c3418081b1263a4be49179391060e38ac31c8afd0ade440c71584cd110a442442c8ec8824f03d43b886e903564b542c385650aba2964093830d056e162452e86e30dba0c041bc8373149e23a451f896d21de04fc1b6837f064d0ade07a830d0dd24b5452e910301ea1dc437481ab0b0e15942ae8a59024e10a42c48a5d06261b9c37186dd11a643bc1b692890eae4c449898623224a4dcc45188ab1102219c81f859f056e289c105896a887714c42b6830d062a0c4c37481ab0aba160c2c292e1208604a405880ab0056089c21d8a738126074252cc56d0a02074c22f91f691ef1c5c37585d18ba24702479c65507c63e32401d36906d20dac73281a3225503d607a8a308e8b06ac1b544df8ade296226bc6ff027e3a24216cf0d0a0d03d621692a301e910b607a84df14ba1d144018373245e152c216853106f2293426683090e861c6c1ab91251d3e09ec52b442d86e61bd49b4837911d225b452d926b149a1c94378856d09ae228c45088ab114a220470d8867264e23bc2ce84290856295c24c842d1495200e1b98379149e134c3a18e188e8b200c29680f509be297447985bf06f222d43a292f891e703d426f8a5d0b7e0de445a937d25f122d645a84d3085e0dcc51f48b586e6293a3e3c65f1e411e0626687439146228442b8e1b24a6153a334c2a311024b6a07ac0f5258110b638b865524fa470c23540f581ea14b426f8a5d10061bd421683751456198624f837f06d6065c54b449f8dea22d2216d22f0dea2a8447988f7155e4c0c439842d153e15bc1858863117216742cf8e9b0e7e0774067866910690c2e55084cd1086215c76484ee81eb137c52e849f04aa0c6c2df92f90dea2b8c53984d303621d0c7848197117222ec99e889910a208ac07a850706161f1c85c449f89be2974881849f148a19841ba8aa30f023c24539c37f06d6065c4c14a458ada28b451284d31c2a260c45088ab032e21344338e670b3e3a0c4b54661a5e24e1c378910306ea2a8c26991e908562bf43308aaf0c4e1c844508541109a399c4bb449f89be152c52e81b110064c749818873245e2bf49c8856f0caa0c1c214910306ea2a8c24f8781032e419242eca69148a29cc366c4cb085d137e89086cd0e36137c37884d721d606ac98084d70e361bc487581ab25f5137e366912114c64da40d584df0aca0dac99e855d0b0a16041c6801b004200a49b184468d9b1b3442e930114ba06ac1b5837f06f21bd41b99221149d1b36890880321fe392453e83910d9a4df2724c37910bb493c93092fb0e7a06ac2b2836b06fe21745168a2b21164d84724485d83560dac1bf856506ea2b8c42e8aa0a2434a7c890873d251e4c0294fd1210e7a4bec947c1ab26d64202890d28f253e4484980529fa51e200c87f9300a51f498497d91218356160c89052619006493e87f92faa2cf082c09f8d62a1ff06ac87f51218b0a420287fc36b0de2136496a875521d5414638c827b0ba2102c30d5045949a290c70ece1d1d113b261e38a589c4b103430d4a598caa12d423584290a9928de1cd88d185d20b9430c4803830a4be23b8c56503560614374830d062a4b542ae85810b0a410c05880ab269a4aa4223801d2262024c9a842498e3638920c2c249030a4b940c2824906ea1dc23d5c37315251dc61bc8aa88493092451845519e321282124c2490b0606c44a88a5d0aa21dc43d5837314a20c24266926126b625b40cb926b11a21bdc4518a570e4e20143138a5a8f5728bc51b84cd0f5628949ad819711a2228c8928727146a189c4028a388f5716fc37d8ec91c291dc61c8830706e60c2652c8a51147e16fc266842e860f28bc51b88e711c6289c51284cd0b7e1bec70a88a31156210c44c8867236213c4183830907920f343b887ab1d1e04722a8c95114ba092440183750aa13c8631385e28aa30de42c192f3099a15449ad819711a2228c89287271556189c4028aae8aa32ab447a858325e613343898551030a2a2c37d904527221d744028f210caa1d6455586850d0e163489280bb01164142822c5bf0c4e1c84764c8a31132493c468480386ea0de44a882490b0629741c88e2b099a0e4c1ca8551030a200c9c88ec91e432ab49478a9f0cfe103c43986e725153b263ae839115161bec47a83950caa3b243909051096a022c7234ec98c4638a4989480395161bec55688f51c56133431388030bc6441c9b98f4d0cb619741e382b705764c4c20784270c320a2c7328de49c570dd49794a5d8aa238ac52e8a3a9c5715441ba92c69c531d7433f86c31fbe1b0254bd04521a5224612985bf1c55178e2f1889110da220487f82b725b523b61ba89a091cb38a439348d190ae153a425c0d10d520b2475946618eba4dc2217c6fb260d09261248a30849f459c70a4249849e0dcc4a8824f085e095494f910304920dd45178a25145a38548f48f21114622ac215810b10ae219c4688e7f0b3e15bc9af424986e64b040d5935b220616fc1ba8a25145a385426588a311421fe4421830109de09241e58afc885f093c2a88a5d25f9) (ReplayFast.packedGroup 6 0x1c6471586e706a943be1e38499084d43b61f49118a06f112432a92eb206d21ae37e886aa19b11ec8ab509d85924272832c16520c92e6e3268b9a89771d7425d43098aca0c22479c56b11e5390e0fb8e42a197030c8c8417381ee05ca847c0bf2345099602d82649db3016476c502783ba409a834c0c722e511be02c908e88db11bc39c846c9de3180c7789148a0cb076c535505d82d2455c725888f0022000c865504d900603d2823c7110d2a1d62822c67f100a3f7c36150438bda4cbc88a503f81c63c0a7f5c68520993f2616e90d89f1b08142cf4f2186220c3c38c91630b8e414488a922b10e53c7605a80b70d393c3e1a7828506a93c360a683508d070bec34186c49e0b1b84371810887e7194c1f98ada9d930bec33e86c488e3022c2384e9f81a6024a744c5cb07c217b2152c0c305493a0e37386df069d39ae3e087849ccf183c3754e2b8e32186a487d3530ada384c487802a9a6b07540e880f9217d335e0278130998307a40e64bb78056069c9c14baf89c20f123cfc30d0f3d0f368e583cc901b20341d24bad9a6a335c78e8cc0973719dc3234b978e2e48e25afc6530bdd224644886c496bb07dc1b54b458912165a584c2d705ba191a572c1ed02b52b8602885ec955b00ec7e44aa583da03fc0ac4a97876a00aa535c0eb028d29a61e0844494bf0d441a681f302b5095637486e704a91dc6054877094b3055c1a84a3d92621572517c2e90d410db61b68baf1735248e371916326a5243e09181a70212073c0be938a91db1c6443986ea91cf0b6430b48e586a2238e08186ea91a71c6c91c4873861e21ca45ac04b1e09224605580ad0d4121ce188802a8be71bd42f948618dea46ba26fc4df26f1217638d84e306221baa401c56920d11f1e8e785950b1e07d48cd479f8e363a7a3a8c05d0f3d06962b281a50ab919a607d80fd0dd5198608b8e8c8c6702b405b82268bc70c441a645b583d6165a298c21924d1137e0f581ce89571ccc0e743cd8dee2eda1e4c37506f22aba185c6230c4e2bd2184c1ab0ab90c1e05580a907350ade139835084ab0f149a9424f8b7e18ca010c021046314f407a412795ca1c82077c4cd09962eb2010cb3312a216fc010830d0dba0c0415b80f501de1d949b8812704620dcc2df823115fa0f2c1ba8a2f144a133437d9108846308c41bc830884632a945458a9f099a1bec885412781ea15a436e87650e764dc42ba8a9681df2544010830d06020adc077812706e616fc1ba8a2f144a133437d824e824f008436e80f50ad2049c07a8575155903be4a88021061a1b7418082b701ea15a40778575155a049e32c85b50e7503be1e692f3099a0de42df8aaf1516189c37d917080432ccc09382b712a203bc118802116aa4be437a866084630dd4077c127056e254401080f501de289c52f8a510dea49ac2a2896c81df0adc077812712a20084979887310c203d42b492f90dea1c941bc830b114500860d580210ea1049e07782b704aa2ccc1e48531024e03d42df8231095621cc1ba83070af222d2183c0f50eca0c1a255c5bf01ea0dd4517857910b908c61e4812704620f361848a2684630f24298812701ea08c443980f50eca0de4183cafd11a60c1a118caa5161208c4448425594d6049c15b80f50b7e23b45348a2b0af209521e4c0f526da1c541c8857923d6060c4014307a6e2195436b84bb09bd08c6491862316ba19fc40284bf0afa1b141c992c481df253c5af80ef056e08c498d837506e6189c5cb8a3c846319a44d084cd15c2189c1188a2714be1bd47889373062e4332118c7c7261903be4a78b5f056e0c1c487931b01ea0dcc1ba85bf0c4e238c4738a2f099a441c1e683c90a6628b437c872126e6228c421889909e208c40778e2a84ab10ec217825514850c1e15b8b5f11ca2b8431380f5060e289c184853304a90c1e07a875f0ad2178c1bc865b154a0c1c47a85790e222a8c3ac857d09560e4c4948545151629644bb48e58c4e2a845a28a4d04a623925afc2b70356049c1b5837f16be253e984894e9c930dcc5804b5f9c922d7c98d4e4995c22d7e313922925f119a65b18b5f16c2197c3138e211e220dfc451866906d138ae3b48fea969b13342658b4c972f197c914839d26dd16d607a875f061a1ba42b481ab0aba15dc2b985b5088e0744821801d0156024a556c30d062a1ba407a8569035615742bb904301624aa42d785a0952f0c3418a86e901ea15a40d5855d0aee15cc82184470156007488e92a1226129f6544825315fd086e10d8f708ea329f484080f50ad206ac99e801b22620dbc73280290ea215cc223817703161574370835094fb15dc07a42b7856e2b5a52ec6ff085a1cfa52cc4cb0e0e04fc8768507032e213c0e78843221d008607a81ab14b2008499e4a5983560dac1b78e6b0ae615dc8584a4585464b6a42cc6ff09a63c3c39f4771815a166231cc0f503564cf473580210ae602ea298c39503460daa26fc4b90afa02ec045912c89770e4c343875889574df49b68391030647aa21dc4cd26410c1e556830715550db626684d3172d0c1e310865d0bc50ade2a180f4830b12ec25580ba824f15d407ad047146203d495192c101eb049c29680f5024e0adc52e830d030a0c1c1b6931506e60c24822436d86f20c1e07a8127056e297418681b106da0c1c515436d81ea049c15b818514ba))))) (q (q (q (ReplayFast.packedGroup 6 0x1c810421b954a33dc0eb81d903c2057c67c8d0501c23fc410d91fea7ab1a943538d0d1a020b6c44a511d8c060ea424184069a83195488e4d1b85fa1b2c06f82a08a37346c6a045118a361444375451f8a3e1494753495d92ee0dec4ae4efb8d320a826b7c0c71df5345e6b782b90562345a6b7cd13056a35ba4dbd241136d4f4e23a80530ade04ba4edc87320d525be4b793d313b6045c4eb53d3821e0444515496f92de255c08c896aa7a315bc2354d5da7a235742298d0ca7a311542278d0aa79f00d48a2c0cb228a48a29e6c16902914f2e1d4909ea79332cc653860318e54f1e28e816718554f1602883f6a1eb02fc87a53c3808e04ca9cfc04b0dde1bc41da939ea453113c91453c1a78217ec2fe8ca8a78331d42fc8c6c9e333c6425153bf8e16476e33b91daa77b2084237801107fd4ba61b781ef06d1282e4b28a0b022e27b2920d24125d227ca9ddc6e70c7e0dba745c4cd1d1615329dcc1eb044d4ede3268b090cfa1b0a73dc64d20f10c7632687610cf239ec36085ab06394ed613d829ea76715a47cc52cf881e4b3a7edc75d096a19543604d51839a4ada670c2b9056a354265dc6e30dce185265ccfdb0c9132de65c8ce1196e0ac465d4ce1856a0ae467051e18dc647829b1ccfb0bbe341a675c5970abe157266fc1b5041d32e665c8cdf057a33aa566c7110b9e4d8a55ec02b035a4e0a4c6c4911f8525d655e8acc92b725d44c6811912b54ec608889e6a5331b6436b840f25314ebe39787350d954eb61858aed0c4a2bba55ec3cb15794eae2ad8e3aa753032c0648c88a74f3d6430b426b845a09aa4d2c37313494e9606882f29f470c5c7d14ebf9d7e17829d1c22d058a09a27b3cf6700dd4bbe9778ae6a743207440a539f88be0fda9cec7370dde1bc41da913b07ee156c4a54b4f83c629aa568cad106e62d3a9cdc0cb1e514e6611d91caa72f02dc39787350912391a9cac6ef0dda1bc45d04ba78c4a27225d0cba1175218845d3538fa69e2bb258ac37316294e1e34386c2a6fb1bbc378937d26ff18943138b9ca6fb1bbc3788ba5973e188c5d252d78e5e1cd426192d6a6e70bec13b829ea6e3130c365536f81ae0752052c0d101494db638c83549cf7193433c875b0d8239ec361536b8d12191a804c6f120114da62f18f2287830f042ab844aa42341cc908528b8b9e103c344928aa6c71a2430a536181b60882822c75d0cfe194c82286c09f93125c7e4535f8ca61b025aec1f116b94d4638886890c2d11a6377918d08d2288a9a6c53d07ed4c9e1b7831502613b6e1d082c71db53cde79b8f2e943b189c50e4e7b9fbe39ea730c6f91cc14c56265842d8dfe10b4784514386ea021274fc3ab0866450c1e84d9180823a7a5cdc5cf1735346e98a8d911a354c8632b85f4a0eb11740239074a63b15b428045678972159a98dc67720514c66171903ea62f1cdc0e753158372346a988c2d104d94c3616293078bfa493a8f9c48323e545fe01a83ab08a645fc981c0bf00d93f3e24b869a90ab386c42a93190e7d3bc634e8fcf0d3d347e241822d07523bc268dcd1f0366346a980c23309063bc26c8c1b71b211f5e01c82bd0fae432a97ec2e90d394bce0178084a5e303c40a352e58b92193c97252eb81e2066a972cb091ef14b86247855b22754b6e2a5848f22754b560ed816900d13cde79b82f2a5930ec423f8400a58f040c0b05053890a414a962c1f502bd029616480a48fd308bc15887e8a583059468152a990361e6250bca1712ca082c500501381b6404a950d379253f079c0e74ae581fe2b92947c043026149a606d8226a4c312341dd8410a4a717ec8a587e510be18a2927d03d08022dae00680131d6d286e50d820b040a258250dc999040627ea4e2c9c516d6269c1018a06938b493c50d82011389493e105820512d124ae327892aa07310fc81c523981ee0572917c1f302bd48ae42191589f471bdc7d1516f819245bc036477d8efa39627c1c0511f06097a914c47909454886028825ea40719a40984a29a62e28a28fbc3830be50f0e372855d078635920b8c17109ed47ae2478444a3d31c648edc5cf0c2d22f643b88bca397014454b507b88ba41ea87fd0ff1d25470e30185fb1c01179e16291da89eb21b442185e7062e13d28e0c2ab01e946360e4873a9cd700c407681b3018e066c735806aa2cf113c8df4ee181be017c0fb8f769ac711fc1d883fe9a8f03fc8fe4ccd8c82480a495c5c90c8d242633c86c291e319e4323438987124632466c31721190e2618e88cd0a9223c48cd873d027e0c6c47f80af014e018c030805f044e0d7c6a391671ac633346bb84ff0606082c0fe82091afa24ac01a832705a20e24770880691e3466c478916b121123c68cd837322d623c28d7c71f06bd468e40c83d0a33702cc05785968ef31bfc3bc8f08a32324141b9892aa2e70dcc48247558dc61d52465c90d0a72232a26ac0eb09aa141a8b8c539231924b64968373120d251e2b289468eab1d543a2516780c223d48b388f0a2af10a4322512d8c82111a7d6c37f093d00567d68014a25702cc058863b0d35448626585048b8b17143fc486f8c0621ba887c3e92305442e126908ca213059c0b28cdca20f1b9c36f83509f8f00cc8708fc6924b032c067816e91ff24941b988fea15342a403651038eba3c5a87fd071114538ae032806300c2) (ReplayFast.packedGroup 6 0x33fc7e88cfb1dd2393c9f747b380fe08cc8a9451f85820b6416d8cfd1a0a08cc191826f0f6644e21a1c6a924650cf60ed81dd19ea0d0c68242f580fe1844684805d1a1e02f405680a901560bd465a80df01b63dbc6868cf91a0211ec35582c30562501c75942f5845e09343088d091a1e17dc05e80ad006601b43bf87830f0a1e2c68587e7067a1f543fa8d0105860ac4153825905ea18bc9b186ab076a343422d8446867b0394686833d08f611f468486111a210cf60708cf901ca343405e80a90f5a207401985f700fe2fcc19e8d09218e222c28180110a3e027c16682cf1a0a3444304860f11c633d40b4814506363df2471c34302c222ce08088e28a3f015c459886919ea07640ee8cf71a0a0d0c84d433d81ca343401993f70bee09343c1878b1d9a205c19e8cfd0c22344468786a50c5210549b1433d845e0b2c134424581ba32d401980e119f2039468680bd0156076c0b48fff19fa091423c847b0a3e342c684828124c20c6c281806b1d864f32122c0bd01ba32d40728d0d01c233e47ff8cfd02d2076c019807f015a02ac5f98f571a120914140831b00d622cc3c182cd0f5a34140a4833d068a140c1de4f5781c233e406e8cb502d2076c03f805701ca343405e80ad0152417479785030f061e343c38869107e503c1678d051a223f2c3ab86a31eae165a122c0bd01ba32d40728d0d01c233e47ff8cfd0486091401480ad17e61444208451f97e611e423d8d0b1a12147c9304fff80fe05a40ed82cb1ffe22cc30e831b08fa4084682542182c605a4a0fc15919e9431616190c4a83b0b945f98025020a507437588d30e2e0a02a0ec02505ca18249f08280a83720749f08e231c1e34242fb8404a8331064686483d895e20f423e8d0c907b0b242cd84af1a1a1aa4252883d0ce1505e0fb87570c8233ae6758598a82b340c1428cfaa8272e4c67d4f6f80be3dbaa08c1dd058e21a2a07c07f059a3bba0bdc17b1a05406604e80a108f611e423e8d091a1634449308fc920323402a06c1831a053b06760826ca817122c3ab85ab0b2d428e1dc90a2a813018c5f98f2f00d633ec0168239006a00ac1dc8d06a7e7340c19b8cf49f57017c06d842303d6341c20e84251a1234341d4847b1a1e4fcc24b80bb05820b8c1738cff1f5633f2a03c1d703b6076467a8cf70302146407f815aa80b0604791540383ea056aa00c5fd1a1d4ffe06d90c9196a4ff601993f6a7f700cc3bf53f9801e099a9fbc0cb00d94fd61638d04a7d34fa420053f38846341c1d48d110fde1a94680829127d54fc668082951a053ac60688eb0a7df0ac417a53ed866e340a9f5c5f926c6427c9f4d2df0c514f9e1de8d08a7cb123c1e053e3829e0d3a9f0c3311a05462603f91889fa34f6c7e853df8c06120c77687df08024f760099148a7b703448d0c2d323e5414e6838ee188b6414a72ac47b1dc2343242fc55b171919be04c85fb1dd21f94405866f0c5e18c468591a1171919ce11582331caa33fa337c37f0d4e17ec162866f0e7a07dc339823319fe0b8442f826d06360e6a339c6a70bf60b1472882690fbe1fcc339485f8fca217c24f862ca7b31a9c2fd91ff27af01fc03e930199fe0d9467b51ff858a016c75b87a3045608cc43e8cff0ce20d943178361267946860eb80a1078612648ff90c919f207648d051ff891a019435385fb058a42c467f82331dd239443f28ecd0562202c3c18cfb0ce218bc944845b1a0e40b47e8ccb517270a4c68143c38d4e17ec05081d7058a34343f78d0900ca12341dd8fd123fe34141e190b119fe3ba43f2883f10162e4c338844d0c5e111a8ffc1e12343156c67b4fd18776123435385b10896113431784a31fa220f643e883c878734343f78d090776019417685fb0142075c162826117e6156c67b81d903be33e467a85270aae155493091a102b6057c00c831b11da09b42e787e5078620fc2268b92a343036c0bd829e8a4734342fb82c52006019c1768bf30f3611ec23e8d091a22019480c8cf901ce3f74682919719ea07d429150038002002c801501983d6124c03290190176036c65a861119fa17dc0f58bf3234234142918cf5082a0c8c68393111d8240b2291c40b081e181c2fb80650a460c6c9888ecd0f063ccc0368163005a056c08188eca343103c249909d8eae439280ccd0f0c2233f416285f705c61a543468cff00fe08cc7748eb70fca20fc0f58493081e165c2cd85b31a1a1aac23c84a71a1611349444ff19e6632d2291c1610a4604048054f458e7a165a3fbcd0f0fdf1fbc84e87ef05921aa406891a08fdf0b2423d87f30fde1fdc7768829107e427c80c8b93074e0ec4317844d1aca342a3f5cd01059203448f98cfd0fd620961428d028fd7340416486a901a233ec019806d0f161fd417a867386ea0be210dc757277628ba0cfc47b090634346888fdd0eae44bc25e901a82ff075c0bf8cf91e3e05ec01380e9020203fc10d815f19ee340428181e11a0a394c7b88d091efa02b486483071a221aa439e85790b06088c0d8938b0ade11146858d63103e209477687c110fa20e40cf8673085648020bfc1d903ba33dc6828aa52136058c0bf85030a4e32d468487eb1dda1e1c7a247eb86ca33fc3f58ff119fa0a141448cfb1a0208bc8624ff1a136149c1b28cff1a122a940bf8cb50a06058c7f890219efa34427f8d3012182)) (q (ReplayFast.packedGroup 6 0x40c080809b004e2fcc29484110bee1c4437585cf1a1e4f5433a88890fbe19cc134452981fe040472944bd81fe040425e8d091ca610a47d4817f01fe040c67544bd868e34441658cfd0c064f721a3c0ff020604045f984bd068e4eec37543478a523ea4a1b8d05068e0e6a25ec529003e3ea40bf80bb017a50dc68282cb19fa040c080809b004e2fcc517869d0bee402c3518d0927ba342c223844d097a3df4686831b08f6128c7ce826ca7bb007c7d4817f017602f41658cfd01fe33dc04d847f249e076467c8fab22a232d2294d4370eae34120bfc52908ee50dc682809b27ba340c199817ea7bb11dc1658cfd00b603fc67b807d01361e8c7778ebd1dda125c688944b091a342430193dd08ee1002a25c0ff19ee01f404d8477059633f402d84971a223bbc7768d0b0926342430183b10801512600f8fa9017a50ac05d848b1a19511608080ff090612046848d0b1ca64982a1bc0ff06fe04041b553ed804e007c7d4847708fa111c7a68d0c85974fb4165543380663cea7dcc48322ce1a8665a876f0bf2343a165c103020200945f982810596342431fc60b0c261baa165cbf30206040401282810c1234441fc82cb227232d4294848f0912342c6868e670fd514a6a15840589123432165cbf30206040401282810c12344400f8fa901760b2c65a916701be3432165c01f1f5202ec05e8bf30206040401282810c12344424185f701fe33dc03e809b0ede007c7d480bb03b233e486490d90fd5026e0128bf305820b2c3508d111f720a0404d8cf50202040c304409b8582007c7d485290d42344401282cb1f720a0434580bb0d1217dc31f8d090146027c074809b269a01dc65a93fb027e05a42028d0319f2209c142878d27fe33ea9fdcfa9028e140c2cb85af0b56454c073534d9f5205140a585030b2e16bca198cf881370b047d485290d42344401282cb1f720a0434586890bee18fc68480a30136009c00c87b71c96209c3c48401080a001c1d883a90a0601b46858d070b32165c65a863b0aae156c81c934d050e40ca9facd0d2192037c67c8cb502d23cca7dcc2cb22a6340416394369ccf342414082830bee4d2467d93fb196918fe29482cb17e618fc68588d30d423442469c027004a42f4308863d0622234a350c6a1059518fe1658e67286e0c4429482cb004e2fcc16a82cd1a2233fc308863f11a7234c1674f7b803e037c7bd4e67885214a416582c1004e006400f80251f522fcc14090bd0b9e40a43098d1120ce194468782d505923414680935327aa2254141828b0dd6343467d8cb51c2600cc8a283f71a0d14a616585291a221a86164942e8a53125c294469b85fa1a6a294c2c1003e3ea405d82cb004e00640128bf326a614a430482810d361a8417e839127ea3402304c6091ccd14a6013801f00324d4c7d484e7020e138c7dc836a85970b040128cfd059633fc1578cfd059633fc1688d0506ca009c00f801926a651141698d11004a3ea45f9863f282e138c91d85290211505e3ab941709ce1662a23c4151a11511667e82d32887125c688542988fa120c68688951a11501e39e8cf903b60c6c05e8d011f52019c0b480e71a060cc4682940707420e2c4038787050a50a2a1fc1e300b250ac3c1800910d20b44163942f19f950f60199439850633eaa18c7e51d9a209c3c18401000e01ba8eec17d1dcd3ace03f82b11d6511be23783fe9fff3af43644fa9a3ba32d47d48ffea3bb50c468691dd2857032c06794389f5350f4a188d0d08f650ac67e805b03ae07ac67c80cf03ee07c46828cf721560b44191807d1dde3b647768169196a108c6878fa91a0d50c6a188425196950c6687943f018e50c2a1fd43f285633f40eb84191a1217f492782d103ee3412a20c5cf0c82185aa1fc09d23bb50ac67e81d703ea07dc0f58cf51a0a477467c542ba85650c60f58cf8a85750c4a158169287b07d467a543b819a0324a1cccf91f5632d2a15cd03051a50ac68742f985920be2a1bd3e11a0950ae0fa81f703d633d4a158cf8a86b1064684543382d250c689c8cb4a85f454c680542ba2a650ac6888cb5018e34140eb80b51a023cdc18d8ee3285b20241c34f37996a34141d082c7018e209467d80331e6e0ac467f82411c46383c1578d090bee19043bf8d0aa85732d40638d0522a6340435388af0fe620943c394299e5e33ea8a9c2891a050be635382f89a7b00d420a8d068cdf019405d90b105ca0b6c67f8cfd1a0201fc1198d3d019219bc8a9542781963cea17ac611059f12542084245859e34441618d0105ea0912a11c0a301360b0403183b1284617dc70782810d3233fc0128cfb058600cc680806d0f0620741ff8503284a33d41228fdca84b07cc0b0542381361dfc0199414a80f0b1c16a8d011a2203942458f58a3c717f48f153eb82c605140ed819119f14d8e0708f84a5bf018c1a086eb0772040c70984e8a4a711e41d58432a467341c1d493eaa2cf0a2c3fb8d00a2730a346814fff883a34227e8c0d10d5648a27d0ccfb26c6494a7abd2df0c59393e1d591669a7b17f42fd8d091f423442137c2df19fe01fc16c8d0105ce344402c82c1017202d4068847d0d521e943ce880b0f8219c433a86310e7a342c2cc854b0ab633dc85581a0801f078c02c83231a7a3bbc77c87df001e09ba69ec009001634f2471c6a901a20b0417282e119fa) (q (ReplayFast.packedGroup 6 0x7c0128fa908ee120c23d8d111a1a0b9c81f8f79050202ec18880df021232d427384e3280e1dc21e1c7570ee10f060cb817f05f20f043398d0d032e0f0c172861302fe33d40ef80e9003e3ea4245903f017633e49fa80df0f0632d43d681690eae4fea339c27b032e0f0c172861302fe33d40ef807d05f2342404d8fb92041184e17c817f28920f02303c17f19ea01f40ef80e901363b640b180590f3a1f047f281b1204e3e4467c43c3832e0be4684817f19ea007c7d483c105ce51241e1847708f602ec68690c927ea039406f8cf90f06340465a87ad1dfe05a418d8f36878705fc17c819707820b9ca2485f702fe33d40ef807d05f2342404d8d03051a1dbc65a43c19e0a32ec30a86e502110be60bf8cf500b2026c5f983c30ce617dc1e0860719fa18446888d0f0f3633dc03e81df19921e8c3fa887d0c2634148a98d010d4e0be41c186748c2705fc67a805907822fcc339860719fa1e6c67b81df013601f466487a310fa343c3088d110c26182c2fb80270032007c0128fa927aa4d4c91d863f09ce19d4249873d0b313326339860719fa09e400f8fa9017a50ac05d84871a191e6e08281070c7d181e3038cb50ce617dc1e1817f19ea0c8c3cd8d050132077c09d8cf706ca33fc7d88ee88f3705fc67a83c30646341404d86730bee0f043038cb50f663ea43cd8d01112a3434a159189199233fa3cdc607196a0f0433985f7013650ec801879a99930d9467b807d0f351ece16d82e11a0233fca1d91888c0f0f0c0bf8cf51eb23d347d48673078205fc67a8fab19f2076c3d98f7b1a1a50ac2fb8bf31a060a541498d0119f6343c66493d900fa344467b860d0c0e39e23d9c5f705b609e41708d0119fa33fca1d87b29eb334141918f4da27233f21e0c47707860c6c0bf8cf50832343423c847d1a1634441e08cfd1e8b0c8c729cf7d1a0933ae0bf8cf5003e3ea47ef80e51a0a3d641918cfc8ce7009c2498672922f00d4a1591450946342c226913490171e24799469b86ca33fa1e1c4930d36392c3c4841d196a202c67e83c31a021054469d02d1a0d19bea1d8f32878305fc0128bf308fa344485e88d30622217c1e0810887873ea45f983c305b23d6444a94290cde3432405c41d196a1a6c72587890f6a3af404d883d1016340404e83c29017026c405806c907b40ac405c00504cd1a6e0bf8cf5004e3ea45f98ceb1a0a20f404c80a103b6077c67c8cf71f5604140838cb50d3633f428a84111016402c86482cb85963442405c3c31a02026c0138fa917e610442fb900b04da34443f286a9107e202c25286750b363d1234dc2e50d3520f66758d0502fe33d404d80e9004e007c0a581450a0610742088cb50bee05a420a841919f2340c6838d0d1a1e436c01a942b2032340441e86ab19fa3cec30883310d8a245a675c17f19ea026c0748027003e078c89981450a0610442fb841d196a05a420a841919f2341c6868d0f203200d4a1583c3107a340467e86ab0c223cec362827b122d20f68018ed2878705fc67a8059013603a4013883d05b20b6c16b8cfd1a0a33fc0f1807f07863bbca159418907b05fc67a809b01d2007c7d480bb1ede02f40708cb519f205a40ed81451db2392c00090ac8d37007c7d480bb02fe33d40138bf303b6077c67c8cf7203a041431f86738a2a1042338d15319f919be23c8d111a161844469869a897b038467c81690fc50f0e3d887df02963eec36442338f861f7c11983478646099a0bfc17f068e344417182e901fe0f0a1a3c17f068e340407f82db05ae0f0e0808370868f0d1c68483c319fa05fc05c802704f214742084347878633f425e8cb500ae03fc67b817f05ca341416f8cff28760d1c055807d013603a47d484830f463b2c3fa81b10cde0e8467c8fef1a0519bea1d82f91a1d12f60bf83c319fa0b9416f8cff1a0a3eac67c83a128761fa41438cfa883750ec3018cc928250f0e00c8025078611f424194451a1a34242fb84130836341c65a8d0f0d4e40b47d0878b102e18a42ed825e8787016ca1d834701fe33dc03e809b0f461fd41e18d05097a32d47d58cf9115e1a9c68744bd868e016c07f8cf700fa026c777817f0172009c25e93df1a1112f629384110bee1e6a1e1d43b27b2343a1a3c17f017202ac07f8cf70136007c04c80a103b2078467c8d051fba3eac1728d11196a33f41a391f31a110d1e7d482cb8cde343a0bfc01f1f520b2c67e817f017602f41a38d11097a342c3388cf901c64d8c68086730786343a339c01f1f5205fc05d867119f243241a38d1126c63404354847d017a50dc68282cb19fa03fc67b807d19d647fa338c6731a1212f468583471a22007c7d4817f017602f41658ceb0ce211f4a14944527da343468085cf0c5e149c41e93511e9a130c8734ceb8ce6342425e8d0b0bee1474930467181fe33dc0ec82cb19fa0d1c6888671111317ec6874671859633f402d80ff19ee01f404d801f1f5205fc05d80bd0f4621f43d087c50ce6342425e8d0b068e3444a1b8d0501d2009c0d0854b089618bc33893d51a1d19ce1a38d11003e3ea40bf80bb017a0b2c67e80ff19ee026c30184830ce512f61a38d11003e3ea40bf80bb017a0b2c67e80ff19ee026c24084bd1a12180c339c67319f207649274673817a14a67d591f3196912f625e873d068e34442408fa902fe50dc68282cb19fa) (ReplayFast.packedGroup 6 0x33fc0f183231ed108960a1821319fa067c67b817f19ea026c074855b1a16020411282331a220ba468281e31ea108ce112819f19ee156c685854b0286084c67e82f91a1205fc67a809b0c06003c7ae8d050c620b8467f42258172050c0bf8cf501d20264a15943b1a1a340467582dd05ae052c6888cff0f5e20ac28f4143842633f417c8d091f52140c0a1942b287610146868d01017216ac67582dd05ae16446888cff0c061b2474a851e82870be4684817f19ea140c1098cfd033e33dc074801f0466076c0f1814319f234147d585af0c2632d43038d111a16180c1d88225205e34349ed888b1a02208c86c8e4b0c664fac68142258b5e02ac05c8e3b03520892119c21319fa08cc68282f91a1250041098cfd033e33dc04d91890d3508ce17c8d0902fe33d4281821319fa0c8c1c58d110466500404d82131da633f21c5c38b042633f417c8d090136180c76982f91a12084c67e86030cb6067c67b8027003e3ea403f8081120633fc685848f0ab6112c05d87710c86187a1c5c21319fa067c67b82f91a12009c7d480b9071601fc0408cff1a160b8c2ad844b1a22166432186030c3e240a1c5c21319fa05fc67a805901363bbc3ef838b1a220b8c75a8cfe87170be4684809b0c0609b2109c41b05be33fc1738d1100fe026c16c8d01287605fc67a805905ca34140f187a5105e147c43487c90f46202477787b1017203a47d484e319f20e841098821111e4b041468cb48427078c28185910b32166c39e8213027e0e2a28fc19f19ee0be4684854b0ab6229c68544e388360b7c67f807f01360b64680943b02fe33d402c82e51a0a078c3d2882f05ce344405c819f19ee0be468484e30a0616bc3038e3b1a16152c45344e388360b64680943b02fe33d41728d0503c60b7c67f807f0156026c0748fa91042058c772441b833e33dc083810502fe33d404d80e9003e00947d48bf3080a138c20d8d110c1208cc24b828101760c6c77c81e31a0a1d5ca0e81ad0ee1106e20d851f196a0be468491530fd5138e20d8405033e33dc17c8d0902fe33d404d850309c604f43398d110a3e32d40b48cf90b5e181c68580811f7119ce0bf8cf509c604f409f841b093210140cf8cf7020e041402c809b01d2007c0128fa917e618241198497050221a43d080bb0f06392c9a687570e2a3c3c1a78cfb05120a349ff80e689c7106c202819f19ee041c082817f19ea026c074802517e6138c65a8fab19f2076c28f8d110c1208cc140831b1db1147e17c91671a11138e17c8d0902fe33d4281841b080a067c67b809b01d2009428f84e303b6078c67c8d050b5e181c68586131a220be4684841b080a009468793e10fde399c6804613892e4272303c48f2755147e0cf8cf7004e3ea404080011a1601ac247855b088a1e342c8844d107e42d2271c0591db21e94795831b104e001c14085f71115106e202819f19ee05fc67a80590136007c7d48d0d205e122467c80bb03b6037c65a81690836140c2d585910ab6342c04088690f064fd220dc2f91a12026c3a84405803e3ea42024233833e33dc0138232880f180c10d43c1a802086a119c07f010233fc68584910c8206b4225421ba07a2dac203419f8a3e3414309801f04360f040bf81971e0a0be4684823308fe342c0cf861a8467106c688851f1a0a1d5c3098d010466007c7d4943b0c0e02ec0bf8cf503be01f40cb8059013603a401380190f3a1f049a981a10212152c27187708a3f184c68083c119fa05fc67a83230a3d184e20d8d11078233f40bf8cf503be01f417c8d09013603a400f8fa905ba512430380bb1ede03840728cb519f234340b4847b1db20c6c7a246078836510a10dc41b1a22125c0bf8cf517e63ea40cb8f050836344468082330c0e0f0467e83231a0a007c05d80270032009489f821b26a648eca0b836e8c0f340411983c119fa0be4684817f19ea007c7d4851f1a0a181c23b847b1caa02ec8648cb5111a33e2303cd010a3e3414a1d841b1a2205fc67a81df00fa026c074801f1f523be428184971fba3f2c3ab913f281619342cb85ad0d95147e119943b078233f430382f91a1205fc67a801f1f5211dc23d80bb1a1a037c8648cb5232e33e2119d43b083634441e08cfd02fe33d40ef82f91a12026c07480271f5202e417482e31a0a33fc19182330c0e068423f847b0a96342c686844b0d2216ac780441b878233f40bf8cf503be0be4684809b0c06120c20d851f1a0250ec30983230f66341228fc41b01720be468483c119fa180c0bf8cf503be03a47d482d705b633fc682851f0646140c44f86130fba50ac3e08d0d235a068220dc01f1f52106c202c0bd2856101405d441b85f2342424183c119fa180c0bf8cf503be01f402c809b0f461e9475e88270c2619cc680841b229232d40098005080e04fc768467382fe33d41e08cfd1a060be4684848303be026c03e80590f463af4301828f229633ea309c2f91a12120c0bf8cf503be026c03e83c119fa180c76943c1803e3ea41e0942b2876343468082d91ef10f060cb83c10c2605fc67a81df00fa0be4684809b0ce63444681828d0d4119ce03e817f19ea077c04d8059032e0f0430987a11c961e8c4048f0501d200947d482e705020c6c1888ef90212140c2738497269a164439e87570b5e34141a78cf907160a241d08d008c270be4684817f19ea)))) (q (q (ReplayFast.packedGroup 6 0xb141c38cb52876015c7d4851f1dde0204685848d01760b8c68885270bee400a293c26f19fa22244814523843602741378cfd058a0e1c65a943b00ae01fc777851f870e32d42018d0d0f0e106c683817b288d106e01a93f6880705eca1a421b82f6342428a9419070e32d4050817b1a1202741378cfd08f2342c10d926082f7003c7d4841b014205ec201850309c750340ad441b84de33f4a00809d058a0e1c65a943b22a104ee18d800f1f52058c09d941e880f058c0078fa90a0604f420d440382f60184203847f0806342a203c09d04de33f4162943b0781100e2718d0d1f523b7c04e826f19fa0b141c38cb5287647cc6888d0f05c617f467f8ee90fca3b3441387830806001c815417b89c6343404e826f19fa0b141c38cb5287633d4681817b0bee101c6889151116e342c04d85b30a3e148c682876b1fb9148e19193110fc23b3472587832266000c815451f89c634342d985031c7a181c2aa819103a638c2203c387196a02741378cfd058a50ec8f9417b99ea02741378cfd058a0e1c65a943b00ae05ec68886030906101c4818eb71da621a4002813f232505ee67a84e31a1a02741378cfd058a0e1c65a82ed1f52343c2fe85e7116e342c04d851f19fe3ba47668783205a05ea28fd31923a6190401186b71f3e3592271c09d04de33f41628387196a50ec23d940122a1108602b88691dde3cec79c87830fbe0014799813f04cd106e0ad8cf484ff1fac684426f88420b9c688809d083634341728d05070e32d40078fa90fee342419e85f7081e09fc0b08cf503c609ba20dc42105be33fc1738d11013a50ec1c38cb51a1e1a9c4128cfb1dee106c31786310fe6342c3c38ee111a510862108d0d00c63ea47bb4487889a10ca210c063013a3ea468780bb092634243f7944288370b0c9f7409d9a0202746874225893235748a283ab27ee19743c188130865067ea108cf882ff08b401993f704b21f643c5409d8ce202747d485fb0bfa344468482dd1ee902761c38cb5013a0184031806519ea067c67e8d0902fe106c48983231a0a340c1478cfb006601b43c182252041106e04e8387196a018c67e819f0636106c67d828f1a0505fe1c38cb5013a01940318cfd00c2067c8f0817f06361c641a8828f19f6106e135835380660d4a0bfc09d02fe01940318f7d0c3105fe1c38cb500c633f40328d0900c2067c67a800f1f52341471582d103c6454430e847b02c650840bf8d0c813b19c420d8d11070e32d47d482d308423d6c05d8cff013a3ba47668783090e34242419150890f0e1c65a8d3d00d910861698387196a11dc210915109263422210c387033e32d220dcfa91c890e2e1648eee870f4fc45c9841b1a22017c1c38d0d01be3ea41c58487017633ec7a68d0f0d4e0b04a1d8fab19f217ec11682691ca21f7c15887f319fe22bc1708d048837017c1c38d0d01be3ea41c58487017650ec7d58cf905c60ba467f8d0507422e4c3f48cfa87170e1c68680df1f5633e402f8fa91a120e2c20d8d11091602ec17382e305d233f467f8d051dd21f7c3f987f12825106e68483871a1a343c3538b93084248ca1c5c0df1a1e017c7d485fd0bf233f468882e71e050e1e7a6838b070e33d2202c2c508f617f475888391dda1f7c7ea438b858a50ec6878fab19f2076c20e8d0908f64c1a1c3c00f28090d2623d8fa6867b105428a8d0724c200d46858d0f22a63404355914485f334049f08d0505f20cf418d943b001e0c341c3880710121e1c7719409069233d217cc16927e508ce05e806c844b3b3440e91490026427a10dc4992876148a109c17d02b5067e0638cf9033e0644681419fa85634347d480c702ff3b9c67c409da8763404a158d0d05ba0b6416b8d1119fa33fc2fd8ee90fca209c04e8d09213e0ea40bdc41f1a0d027665a80c719f202740bd800f1f52149c0ad409d818e33e4a158d0d1f5233d404e81631dcd0276a1d8d0105b233f416d8d0506460b7468885fb05ae33fc7748ecd0f061f8472580992002051204dccf9196a05a404e80a10146026c0318cfd02fe34147be831b0fc505fe04e80a100c6052e30e8cfc81373ea404d814385ba3de204dccf9196a340404d84771f5202ec0a58cfd0286067ca0385ab063633e465a809b014211dc7d485970b2a05fc281854b215633dc79293cc833f32d404d81691e6d05fe23b91bd1a1611fc684861109861a7a0a1ccf9196a052c67e84771f52026c05d875702fe050c8de8d0b08fe342430884c31f85050e7d490ab028633da0bfcfa9095d052e44691970636394a0a1c757014211dc2cb91cf0a06152c792888e81370b9c1748cfd232e3412007cbf3004e0be4684819f19ee0414083800f08ee120c23f847b1a22342c686855b0896111431e86eb0ea612cc8de400f801e10140a1821319fa0be4684817f19ea026c0a58cf903b60f020a5c2f91a12084c67e801f029634447e48d011f5632d4a0085e68297003c17c8d09042633f43018405028605fc67a809b0436076c2948cf8801f050c1098cfd05f234240bf8cf5013608940a582331a22180c0078d0505b60b846808cff11c63ba468687e5104e437c88e8d0b0b26341a0a5c0b90286084c67e82f91a1205fc67a80e9013250aca1d8d0d1a0233ac16e82d70296344467f87b50c063ffa119c143042633f40bf8cf5013603a417482e31a0a) (ReplayFast.packedGroup 6 0x26c67f82452871026e04d8d05001633f40bd8cf5070e32d40048cf902d2027405e836519ee50f47a0409b813a0394686800b19fa05ec67a8387196a002467c81690002028c04f80bd287a01ac3c1943f1ad5002e681800105a234141698d111efa0004687817b19ea0e1c65a800919f205a404e80bd001633ec79787831d9a1eb41688d050146027c0568bf306360cd4195814904d6478c28185f727cd002e00082c5051e3402004c001013a038468082c71a0a0b0c67f82c91a220b1467e80a300121e0ca0d85030c25002604e80e11a0200041628cfd27fe5052001c001058e34141618cff059234441628cfd27c2388a000c09d014e00040018d09001204ec864400980020e1c004809d01ce000ca1a400980160004050817b19ea027405e80ab070e32d47d480e501c250a46868cf91a2200240b48cfd1efa1874682400b800202840bd8cf5013a02f41c38cb50636002c67e84bd00020c6c0058cfd013612640018d09013a029c1c380e70277145480c409b82f633d404e8387196a343486480e519f22234680400b813a0e1c65a80091a1a432407282f919f100260018d09070e32d423e8d110c220cf2001c17b19ea02741c3847b09063434864809b1a210006000800919fa000c005809d02f633d41c38cb502d233e40708d011a060cc41428cfb2192058c05e80570b5e3df41118d110d523acc67f83610fd6251c5c78d0880170e1c65a817b19ea340c198809d02d233e407090c903be33dc1b18f7d001609fc688400b813a43240bd8cf503be33dc1c38cb517e60cf480e863e8007000c0cf87830fce05ec67a81df19ee00040048cfd27ae002c680836519fe5054007c22f2189000e000800919fa4f5c0058d0102f633d404e80bd070e32d402b8ed1005a000c01a80331db2341c67d831b044900261c38cb5001233ec116809d017a000400787831d9a099c09d87e7029634048628cff04d205ec67a93d706ca09940ef8cf68277002467d822d001e1e0c76682670002027405e8387196a015c09d93d710d1003e0048cfb070e32d40198232801305ec67a809d014e0e1c65a800f001205a467c90c9047e1e0c20d8d0704361f943ef882704da01fc0408cff2732342a136c387196a02740bd8cf502d233e4864841b1a0e02f402b8eef080e10546848fc527ed086e04e817b19ea0e1c65a800902d233e4864823f0f06106c683826d04ce04ec09f821b288d09b61c38cb5000a4fda11fc001070e32d40bd8cf50012027405e80571d9a4f5c434813b03be3ad4980400982963404000817b19ea02741c38cb527ae00240ef81db19ee33e4864819f0f061e34766883f047e34249ed8d111efa0c6c75a869a847f02740bd8cf503b633e486481df19ee02b40538387196a003c5f9901d047e341c48b86ab1a1d08fe02883b3005608ac11f82690a4a17dc7de419f813a02f41c38ff08013002404e414b80024f5c005c17b19ea02740708cf903b6002605e8387196a015c757400182f633d404e80bd070e32d468281e3000234040708cf902d2052ca178001813a02f41c38cb500ae05ec67a8d0503c6000477787df10d21e0c0048cfd064620f2004c00902f633d468281e3070e32d402b809d017a000443487830016341c0cf802d006633ec112c239013a02ac0538387196a003c14085f700562a5c1d98d0b116e34220cfc17b19ea34140f18387196a015c04e80bd000221a43c182ca80170e1c65a8035013a02f41c38cb5001e3ea420d806b2192067a000c09d1a0a002c67c90c9070e32d400080bd1a1e1aac036878b0fea3d3a005c387196a01f467b80811a1600040bd8cf5001e05a480b81b123f900260bd8cf51a0a078c04e80bd014e0e1c65a800f0636002c67e822500fe02040048cff1a1609041368d07239633ec19c90c919f205a413743398102342c04e807d19ee0024000831b02f633d41c3849922a6039c16587830f5a44cc281832d8b5e181a165c387196a08ce119809c84df05147618f2e84db08940048001063605ec67a81e3013a02f41c38cb504da34040708cf902d243c4035426d844a0204685807f19fe002418d817b19ea078c04e8387196a09b48648cf902d20514a1687b484db0bb418d817b19ea027405e80ad070e2fcc24c80e704da1eb40a281631a060cb419c826f0f1a20fc68786ab1d62128c2cd844d044647c44a3864314d21baa137c387083632d2136c387196a1e0c20d4225863605ec67a81e3013a02f41c38cb500ae21a43c1826d044a106c683426d813a02f41c38cb500ae343486480e519f2409c680422582f633d40f18387196a027405e80a7001e2fcc681832d06720894a198cfa844b08e4851400b82f633d468281e3013a02f41c38cb50c3a0c6c0bd8cf51a0a078c04e80bd070e32d40b48cf92192038468082251a0e105468484210002002c7fe902a844b00d420d8f3b0f06002c766826682f714640bd421b813a02f41e0417b801e3ea4271409d82f63424249817b1a120e1c65a851f013a33d40f18d0504363ea40328fdd0595027629184031a1a086c0bd8d0900ca02741378cfd058a0e1c65a800f1f5205840ad831b02c6149c3c18ecd1d6a099c1368cff000a17dc9308fbd0176342c68382e3044a3442293c387196a19bc04e452382f61454684451f8a4633fc10d817b1a12019404e826f19fa)) (q (ReplayFast.packedGroup 6 0x1be437d890c9ae310a4706456b8cae0fbc2b591989adf0f949a04d6d820e44c22e6c5cd047217ba6b5c391080d357639a872f0d81029623e80a4868336ec3558db282a30d040a88d1725bd11be22a803b07520d249d083d0801b4ef4006846e9a7b03440678db294d3155c2478a688ceb11f416486a90ce934a63d787fb07a1349e7098500967b134c59e4d119a221642691c75f208d345e3758d1589ce13940154d118b321d7c3ac4d0f88fa1aa42524749898a1b1a28bc5ad015a02a428b87490b2d343670786469a1701b4506803100013386248912c97a3382c8e18de0979f0be44b3811913090d0e23e8342979733840004a89979e2f443108bca950b4d4c8404a7f950a2a243108a7e9a133f243ac4d079c9a227a161c031018e05ac035407f80fe0b0c7774d059fb200d47b349098eba2422681c6e30dce185a680c49d0d6133fe3449028941f0ea430749b7a48226dc507810f159d04ce013801d026533f6063905e99f7360c6b885df1af91d0670d874099f335348848d6899ef1b9c188929299eb0a341aa42cd85a20b346e949c39386268c102896699d7383c14082e71255337e0809424999f134c28240c183b203023f0c0e30fc1333633e80f48ce307643384cc983ee502a1a3c2d1068d33060ed93cc8e7f1bfc39f4cb583b635ba010c5db0041245e48b8804854b0784152470d88fe1c325f9c44f24a52e4e23d8fd8880f1d74203409b81ca026a5b5c1e723b9084e0f382128acf19542b34adb8b9e4d4254bd37d27292836017930282f305e48094a0b890a41ea4fcc49119990c96192912a91e3193447843cd8e3e0f32471c65511c5251e3278fe89263193498d48e5862223923e3c4970f8d212e23e884a922f24ec714491381921dfa1e6c6f50799238e3b092bc91a73bec14f48bd81aa3b7245bc0d5236909a62ad8268914f013474840c18182337a44fc1df25e11f7e3d887df27f24052447c2b525e522360f790b091170b8c320904a91131b848ec487d8252048c2e8446b87ca11aa41ec3cb242120be2ce854d093210a49e848258dee1c92410d2370e4d202632b83ef1d12460c37285cd263a49f494248078ca64dc23fbc6ef22091fce7898e188fdf1c0465e47eb8e1640cc14291608fd3132c37c87252662228c45088ab1086213443388751cb2141c26a859d007a076c0b2811d019e1ea47cb47e3a19e1c8a3f0c48b02f51f660888ea48f6b383c1b447b38aca06ac89847a3897e15223cec5c90f370f948c147738c9619143b8c2e30d3d187e30f8d171a291dbe07082268ed7198c90a88bd0c090ca609f83288d9306ac99e46b59b4e35dc0b48ce48d430b94140469b8b7a0cf233ec6511c5914d623d84a28a5700ec1e792a9010d148e02e85228a1f067c30b427d8a322b920c2c1f70eae19f40e884970356069c0ea8599239e061400b852b026219f43ab81f703a206ac24b8599030a3df438d8061061a018c1ab8350830b0ba40fb87570cfa07440d591cf092e16640ea8365034e06147e58a2f0eca410483f864d20121b6429a8131217e335c947864b24f24f4c22241859fba3df43ab849703ee19f40e881ab0b321c6c0ea81a7061a061439a850f04fa1baa287c5d12036010c35986b501cd09f63ab867d03ee07440d584970a1e16620c2c2e903ee1d5c33e81d10356473c7be84970b3207541b281a7061a1a6c2e791230c961a840c28475009e2a5c13e824b0d920d5c85f475188f641723a5c1db041d1b263cf81308d43111429a92788d370ba40fb87570cfa07440d591cf1fba125c2cc81d5034e4bf440190410de214d494782fd01cd19f62b28569239d19ce35c86b50e7519c60b58e6a8cdf1464962463f8dce0c441879115230518f6087811713f118c61f293208c3f020c68b8d6d057a35e230ec0ab2595184e5058613022204644c046139366043c564456388ea158c225846c87a7177c037917d07a5183e9fb847b22f518260e88047039d181e026804903a5179e8188d628b4703e40d74091808e02422c9c76520fd155633c87130eba1d62294d0e90a9d149e32682fe8a4b19446674523a796120c3b9451f807603040da90bb0335138e37f873f14ba424445f81650b4512f60fb88048843127435644078cf21d62201c64d26362e6c2d8915487831d7417d93868717410c9979055222a2b6a0a7c14f061a492a1c3c67d1fad0cf61e585e08673171c95c4335881e0cae13d861885f30be4088811713dd0be6506810f15950b2e03182e7254d09fe24790d68147028c6948d230562349a136c4b3045109ae0f2936084d307c486842658dc21ba41a74245861a08ba11fc4d30e8508ce1bf85f2845f0c245ae8930844b07dc2cb421b866a1d2c1cd419f8dce1b7c1a6417b85d2429a0a5c163025e2eb20a4c0cd071504ee0dc8eda8147028c6f282b91b99028e15e82b51b91027e39981d4813b07bc660409b85ba403a005c04b152d002634b869f0922192a001c65120510006000800b19fa000c68282c7285d000e0058cfd22a6026c18d800b19fa05ec67a8387196a002467c81690002028c04e80bd1a02039c16482c30006344467f8d091c1e508c2fb860f1a16408c8aa9052813705ec67a8387196a002467c81690002027405e809b1a020b0c1638cff1a0a3ccc1b287831d9e33da04dc00b19fa00040bd8cf5013a) (q (ReplayFast.packedGroup 6 0x89c03088df036202cc03281671c5202143e987d5103a1efc3c28a0d000e352c6e18dc11a42358c0e18dc51b2644f40ef813d81e20ff2003c52d0a0607fc032801f27ee001c019813d1a9242fc6cf413d88f60ffa042c06102ce14b428188e911fe082c05781ff014e089c011801f010a04f40098005045a183c6a590bf1b4104f601188ff015e07fc053822711d2082c031852d00c2059c042801f027a095c85f8d4b08f607ec2fe8d4c84af368423d81fb0bfa368a0fdc52d0a061c5c3568eeb09aa24ca09ec023119e23a2042c1ff11d2019400f8d49217e233c6cf406380be01941e38426804701840ff88e9015e029c032806300be008c47f8227041636ac66a81671a8602146d7813d1b5200d41d4860f0a060e2209ec1ff003e02c627f8cd6810b02bc0ff80a7044e018c0328dab11fe1c5c24c841f1b5202143c1881d01621bdc83040b18fe64752042c0af03fe029c1138063083e36a402f8cd5187e237c0588a0d205a34746d281cb0d7e0bfa011c5ab00be018c030802302d207fc00f853d02ca021465f402380c207ec46f85690a7a166c38b86ad03fe23a4031801f04ae11a40b385af1b5e350c61f80cb217e16b439d8d9b0066451c9fb844d0f061e3440e883f094a008c6d68d63027a1f8a011c0b30162029c0318023064a111c6d885270d5236923f1c08125923cec37b862505de19943f1446980c6017c2d78cd484af0194031825687fb152c0cd41fb80ca018c02f85ab03f611ec673816904af16bc6d541fb80c6017c67481690b5e36ba042c017026101860318061010a07fc05780a703f63b946b041fb80c6018402f8085199623a40ff801f002e082c0b588ff1a6214f40984085810a23a4356917482df045c480408580ca018402f808519a217f4669408591d2021410588ff0a7a14cc0fd82070e2e05ac0b7846911fe14f4299871704ae0ff443789450aea24e212bc1ff00ca018400f801704ad11a637b87251142213478a892f07fa142a12bc1311a7105be47f853d11d2237c0d881ff003e005c0b7825708d204c4000446980da1e143c8914284af07fc030801f006600bc00090bf1a2505be47f853d0e2e23a437b87251146210c0b7803506e613dc47c416f91fe14f446f856902de17f429987170dee1c94450884d00da1e143ea82571e76231446382638996141a12bc8ff0a7a13cc47481ff00c2007c162826306e60dd412b8d75217e0a3c699416f91be07fc05880a700ca018400f8c2f1a7242fc0e18d731abe00cc03e8f3b058a0b4c6bd8d8b0ce60bfa042c1ff015e029c0328061010a3b946b3408589e61c5c47486f70e4a22ac3dd816d02de00c446f81b103fe02bc053806500c2017c01180170bfa230c46582271dce47ec2cd8d8d084e032c23d93f7228e1e14226879107ee11a41ba80851a31232e0308d68918707fc711471783fe388c0ff84f30d5a232c46c88db0e2e230c49a48d99b9a13ca465cdcd12a51c5e2798dcd0e2e07fc032806300be007c00b88db119605a40988cc3197d232e49a88e90e2e07fc46d820b11fe14cc4a184cb0e06444c299887512851c5e38b88cb11fd2356098891e8e2f02bc0ff80a70b36089c031801f002e1c5c0988d428e2f07fc05780a70b36089c032801f002e1c5c0988d48919f0dd486e4717815e07fc053859b044e007c00b85fd02623532356c7170ffe1ab4465c5432321230e08b89048fff07fc1c447178d5a23a429b91728d5b1ffc03280630c32196c356893b10c224b2356c06300ca18640ff88e90e2e1c4430d85bb22c61ab446a893d0a66160c47f91cf041638ac99886fb12211c5e03180650c32196c05980b11de21c6438b890d23ee2512356c06300ca186432d88e903fe1ab446c89410a66160c47f91cf041638ac99886fb12291ab63138727114622a4436877b0d591ffe3ff916b11851ab6032805f0c4e178487786ac9193082c3f947ff8ffe0dfc71588c383fe46bc27947ff80c6019430c865b1c32228442687ff1146210c37c871f03fe17cc46e88c3123604fc73e86d30a0d230e0ff88dd00c6019430c8503016602c402f87191c46241c77887a3126e045c21384cb24a907fe279835711ea13cc474835d03fe45ca438c3e5128d07fe8b885450996019402f8e191146210c27783c7084e23fc0ff87070932397a407c8470c4221c23d7c80f0749026604c806a8b8b1d7c91e44d5a1ee13da0ffc5451186058c474805511fe232428185470a8224644858e190df2132c46588a3114222ac421884d10ce396401e8d790a0a141c7c6859d09aa07fc1d481450f5e1edc3d3876d104e047418285c50691232e46484f310ea21244558e1906ba2462464c163119513ce27988fb1192233c29e84f3119223ec467852d071223ee46488f591d2150469d48718b7a21c2464c8f5232238a427988c911f6151447f48fb9c5213cc46488fb0b3614e48b5919a91f7391471484f311f614e44644e458b3613ac47a806100be140c70c84cb1146210c278810b1c8a07e40ca85489c8b140c6bccd79266113ce030805f003e005c0b18e4509d604c45d685af09e539164748d3b02c6388a714c37311d1388e296853d071134ee1b988f891eb150c69d48e991d20de447a4de587d2251a6e6c53706ba150c1c44dc9855a0dba4a5c04f1295277e4ef837b147136ce1b386ea9af3) (ReplayFast.packedGroup 6 0x1c640a780f501761934497430b83ee02ea0b8c1710f3e0926313862314262dda0b8c1710f3e189c90f8627248d05c63cf862727221e7c313827b02e2103c8f08249066a196c47b85cf0dca14b493a879f0c4e0c2c36786f5128a2a141b9930f16fa211c9ac887f14892a163138abc8617189c39288a311022af41b9926b16fa2d841278429061105c63cf817106161e7c313817114eb188c42d41718f3e189c0b88b570c4e27aa0b8ca7504f61e7c31381710e3224fc42a8fad160105c60b88a850f3d2af61b989a2950b14f43138373134647b45a34a758a8a05c63cf86230c4e05c45bb879f14270dcc1854a0f86f628824b3c49705ba02ea49ed261084d05c60b8879f0c4e0dec90e487d8ada1ba443983eb20ad05c649e879f0c4e05c443e8a191426259c4648a0290fb09ec38c8a750656196c507432b84f61c6419586170dca21f420a931c94eb1e7c3138e931156219c53a8aaf15d63a3c4c24a758f3e189c74988a310860dcc4d18b5722b22d1a507c5f306fe215249ec17112791a4e13d8693053924f63cf862704f61c6449f894482e31e7c3138171248a27ba0b8c17106ae09ec38c80f5254a173c1bf893d0c2d05c63cf862702e225124f5c37315b125167248b828f3f2514299879e93b71be470d884d19b217e4667450f8e320b6c16e850e92ab0c447864953a4da2b1a4a2c79f128a3aec29e8b4092930dcc4ce4945928a3aec55491ed16a12156186885506d525163cf89450a8a26724a2c9710a8a1e7e3cf8b650f3e0dcc573493f861a4d6c1c8885595ca0d523cfc79f15de1e7c6c7480d824600aa3cfc625271e24e449f89390f3e0d5c42a927704f60c3474988a11c3620341bf836b26da2b9419a865b19b12036406820b1291215642a893f868e03d242ac27b061a2dcc49d893f11420dfc8bb836b26da2d6c0cb8ae5128a21523cfc625271e1e7c952839106fe24fc4a4820b24ee20362f98e930d4e20324a4c9cd244617cc4dc89458cb60cd249fcb73127e250a3cfd2a506fe0e4413d879f12862a049118a7492872dcc9118b50927324e44a0c9eb13fd24fe19a893d8cb617ca49dce9316e524e61bb893786f62aa2349c69320a209ec38c807300ee21cc1a68351072e3fda349c40d0d260caa49ac8e514bd23de13d928289c3138447b4779827e1de2499c68b0d1a02ea497c68b228212348144555861a07c41b541158cf219342aa84070dc61b7c08a836a80ab1bc42b68054925b19e43604929827e360a490cfcf0eb1246e0f3815e923302b405b821e922b2b949504911954a4a820a8c1ef2711025606b8094800f001c0a8490f800e349a486c00723dd242e00392129213001c68b4907800e3452453c007114d24160038d089203001c54248ff800e33da43ec00710f91f8600387e0911b001c4464809800e202247ec0071ee518fe003863e84ff001c13f45d1800e174247bc00711ed0e1e003838691f7001c76f400b800e002a47cc0072145050e003814282f7001c0bd48f5800e276a476c00711d923a60038abc91bf001c82a48dd800e48ea46dc007272d2366003904491ab001c97248cf800e4c62465c0071241231e0038fea918b001c7e4438b800e0e2a461c007176d14c6003853084ab001c12a48c1800e243a439c00710e522ce0039352915b001c9c148a5800e4452437c007223d20960038f5a9023001c86c47ff800e42c23f1c00721b51f76003903a8fa7001c4944775800e40ba38bc0071fb91afe0038fde8d5b001c72340bb800e02ea257c007095d00ae003802a8cfb001c70945c38eba1c541c89177270a1d62293c44f1cbd13ce326891689ab15a42c9802088d706ac9ad446995ca0d3a1fec67d00410cce199922e874b189c11b433d8da20cf21c4c65126d50d1e13d8ada864b035c0e8426f800e193433c875d0d8202cc3228fdf0dbe101a12bc0071fbe3c5a11bd30524ad07fe58491c883f7125c7c7417187224caa0b7c6eb0273001c7c9411584d21912059c64d121102be064826e814f38645c240858eca4aba032c0f702b5018e459815a80c300d4507405f87520f3a02ad07f01e9008e32b846a803f05a40b28bd4802f1584837400791d207fc8bc871711be1ab403080070a6614f403188a3108601540fc8165004624bc87e893903fe007c00b88d48047018402a816902ca001c29e80230e2e1ab40ff806500be007c00b813f010a24cc4858131198a45ac4378936810b1c5c35680070a66018c451884300c201540b2887480ab23a4003853d1a7623a438b80230d5a001c29980631142228c4568811010a018409f8ea5022a045c26581390df2015448088c1014e0e94162823704ce1f743b687750b862262053c71700461ab4003853300c6228404280611d4a045c4608901022a132c09c86f9109a01541bf80a711fa08dc1a387dd0eda0fec66740a783fe13cc38b871f06be45dc46f408591d2001c299918a80c71c9470c86f7127d001e011806111d21c5c35681ff015e029c47f82270416001c24c87ff0a5a018c08585a510ca416c45288251265018e03185a510c6219442188a50e4e3a4c2fe89551266160c4a493811201018e032805f1a5e336a003c7ff00c623a447f820b015e07fc053822700461ab4032805f0a5a001c66d8cdd0bfa24cc0b78170800f140c03188e911fe082c05781ff014e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x237c2904845814e05c420483ed07b623d4439871506aa0a341448273078e160c42e914f032e0dcc1bd9207108a27f2204c0a702e2162c4488391081121fe15083310535102628c8a010e2a201c12e8f0f0dce21cc9a08409175e160c84a48078be217d4373873110fd162e0b880a70eba16342c5856b01760bf44034891a59e029a43fc71506aa09dc49044c591fa131483b456b872e1a1c8814171814e05c44bd887f07d2251c2968891142108ce2b686570ad64c84091823292f705c44ee887f12f6058c4f78a3515962b3c3128ac9014e477c12e89470c9e1724377871904f64dd450991610cb60ecc2f9894310e60dfc19d936c92f721fc05389ef140e189451a8ac912f60d5c5094a35814e27bc4a383c710fe277497c90ff15c5284e4a3864f0b921bbc38c827b22c223941d9894293df21fc4f78a11940e28263129312940f05c443f939093df27740b88891014d21fe4f7862513ba029c1bc8373140e295c43f8946940f18940b880a711220dcc99c4891a6ea1c6413d9161092a4bf47908f63112127be0b88afa93db1b9c18888a50be1277e2139261077a4f447af846c93bb14cc0538a0102e24b3c4ee89ef0c4a27b24eec0a7140205c496789df0c4a27724f6ca3506fa03d44f649dd86f20dec07a89dc93df28e407a837d13dd277e1bc80f513bd280638d86ef0c9e477c4a385c3265e279e18688f893b7216c57a49c184ba096c0154943a0664cbc12e802a86331c9445188430ffa496c18c4941a17e335c2f848918b8e1c6437791610c2e1034448493b81fa335a49bc6e70dbe24dc46f433b8676054c031493781ee0d52464c0ab0172131a448c7191e3a4bf4031936c8d071a0c2f84171814e194c0b886ef10064ada119ce890dde17b437286df046505c60538653265e0e2c00c817107d219f495b81232639217614d82a10662230a0cac07906ae0a820b8c71f02e2152405386530716009c95b932f00321c6c0ca45c38dde172442e41958dde03d42e488dc82e34adc38f80a70ca60e2c00c817100f20d5c0a6812126e6065410a82190d02024c07a81a7070e170c9aa487f8e3209ec20a916090130abc16b920c8ac7229446f85ec893f19ec89d43f3859e1b0217ac417050e45820b8c3e50ca612d492f8631128e0fcc3cd85cb0ac6127c9e8880907160bd4372863f0dde15248de81708ac7194c236856308ea12442e1c73326bd0bd63cd85cb0dbe12d4318807906ae48644aa853905060bd4362449f811e3bcc448442d942e080410289c082e31c6c87540a7814e14f40b840a79d56029c216862310f910b60b880a70a6615143118b431426267a0b8c49f02e210b43ae805510fe3aec43f849f02e210b45a085c3085a029c5b686f70a722674554926b0b062d6a2e1c3910aaa170a43fc623014e21fc43ec3732625214e99c8aaa893f127c4a08377126e127e31180a713ce21f2216c49f25de127c540842d093e214c49d852d06e62b4c464897e9277214c2168a45093e28042968b51128624ec1bf88a122ee276c5ad4a01933a27fc101852d0fe62d42429c541085b127c977871f140e152424f8a81093e281c5228ad5085a2e544298e19244622841bf89db1509214e5008a08885b0c341ab8a450dee127c429837315a601e4216837f06d645dc0cb898315bd214e522849f06ee214c5084ad5861a0d5c37b8b4116a201e4554837b13fe10b41bf836b22ee065c4c18b5a885b132c21690852112042c09b918690a7132c4298860940f127c9778a070a72291437b849f06e64d1c4bf4a85a2ee2e62503c539148a1bdc24f8b7316822aa44ce926b06f61c945ad89ff1142281c8bb4a45893e029c9c7498186e62602509cb5323da2aaa503ce1b06fe3a6a24fc49f0c46029c5bd837315f1127e053887f093e188c1b98ae8893f21fc37a849f073e4cc2502c37315a9280610287f293cf0dcc502487f8c46029c5558623267121f631180a71402188c053837b1555214e2fc8852908f107c2804437815210da3e3c64d0cee1b023cfc399072e1a02367c6f10cfa23b2341c287084d1a0625884c3017518d683888b88b0b0e341c780ba8af71afc360450b8b2e11a60f8855c866b36040b48cee86570c34234836a854714748f0424f8eca19547544233914e1402053c171014e0cd432d867f10c24be20a7c57b0b0a1f1a053c171029e029c1518233256e053c1958ab284674adc0b8871904f6476c0a780a725f2093c11942a3a56e0dcc0b8814f014e151429e82a306573eb411942a38f3e2d2a127c37f093e008493b423384f608cc2a284bf0d061f4c430865b1a0602149c9936d15ca3502119c681081a18620a7c27b0cfe20141cc83970c32124c9c980ba814f029c0a7823304f6142c5514233829e029c559414f8d9e029c97c814f049e08cc1bb89e684672b0419588470cb608ca127c24f25f1053e0a78170814f0dcc36780a70c6a2cec1bd82a313f518d612780a685470cac32d8860849f09ec28540a7a0a20dcc38f86cf02e21c6413d91db16962dfc5ac8b730b7e029c451837b1102281c195887d0cb618d412782a3085223cc59c842b16c606ac1b7450b9d2622844268e1b0dea488c39f837f0cb6340c2858618908f09ec38c88548a170fe49b681370a151e7e4d391ed16b11b3e38f84eb02e215240a7c35700f24dcc9da82fd256e) (ReplayFast.packedGroup 6 0x24966ed85f91bc500260048646844302ac05a822091eb00c401780008eef19743bb48eda2be4cea2b9c1ab0ad20c242b989070fa6182246fc2e70eb113d62af8f98867b0cf427a42d7969a0b5a125c24b0a8a0eca43ec37506e625aa43bc95712b91f661b98ac4840308044c847bba252351231ed2350c7a265a3d1c1290246237a30ec5bf0c0b21f454542f9979e0be44da424b91da092c59945c18c3a1f721b8c3731521092e12583710b7f0dcc84c450985b20a02262c37312f9092e1258371085f0dcc57143218d021b2a125c37111ea1c7c1af89e9099610bc2628321256e15241258373004225fa190ce15115221dc0538509258a360c4c086fb0b82197493183210c0914264e789850606498a262c71f06be04fc05392c51b0510be4f4871f06be0dc447a80a719321e8c7038509085e16fc95b84c512e110be265842f06ea25aa284ce1511561eec450884d014e1f6409f85091b06249402e847b02ba426c917899d01d236646fb8ecb1bcd27a647a895086e34ccc05387211146210c47a8371160a262458391591515279e1bc8a4e93bf057c84d9239253d0dc638f835f014e27741b889be93bb25dc1bc896c86e304fc6c1815d213648bc080899d06e1255e1bb837512ad26fe5278379154526760ae815f004a02d415749919406082c50c485390a626fc9078b648a1f0b642874555871e15523a4c7650e9124ee0688d0e911f02fc4474751818e1d4227dc4fb127525ee2b2906c91b702b446d4963867e337a4acc05721512556017908e87a700cc1e9434385920d0a4a9c0350bcd24de06694109247123c9ce48f58a7a0eca43ec379147d214e4ff896304162852341c68313c625dc1018aa68d070ddc4ac89e8895f4ba498f4449809e0fda204c7d3039d0f7e0468052878b0e541c980ba85af2cf459d42638e721bac3348d6c814f0f7c4a792b70812189495b80a707be001c38f835f076614f4125825590fa214a125d25f0672092c18a892302620f6c20587b308920952125d25f0b8e092c99b8e5704c6068c0d5840b08920f14370861b04f212bc341424b8b8e0f6c131824b267a069c452424b84ea0a6414e824b05ae01dc17f426395762702053c3df129e0ecc4768545000e189c053863f0df20ecc70f8e191142213409f853d04c6254a476c533076523969a793ac9123019c14e44498b8e420c22486830922186242ec65f0e7d21165e486231799201e81281d101f204c23fbcbb30c462ed23d5c7ab0c4a287219cc25d06711eae5108623143d1e7e0038b270c462cb2367c3cb0ef903be07784ee8d3b197c5e24693939a26441c1899c8d0b2af44c2467d93d62d5a31fcad306e62d422d3c48b0d390f662a0812b00560f6448745638df61bdc592450188d21ba45ae433b896a0cea119c6f704651316329904c8813151407a43f5835a425a1f7c57711f90f7e95b83b30ad21d943fb92b70783008475543b381ea4ada19dc3d7059f102c2134257881a1642119c6f90df62c7a0b8c3ef0465054e1e08280829b036494d40a78f562c32003c0a70dde05c438a8007029a172432789471d120fd443986eb265e19f20a6c685014e05c4003814d04b60974167867d0a7a102412b83e90e2a0cec37388df1e1e03dc0a98501002e1ccc9b389208677029c0b88007029a096c12e867d0e2a1bbc18686ea859f171c82886ce829b029c00383e902e210240a682570be217d437287390a021a1499b880704ef03dca01425787d21c5432988d90eba15ac12b863f24ca3a241678a7b0f3e1a040fa8f0e829b1504003c1710e2a029c37780070b92193c8ef8947265e053418886eb020622420a6c6ef13cd001e34281710e2a102400383df0ebe029c0a6833b124209dc34985a704ba1314055825b0b5616bc2b182930766024c6a8469395ca45a21d9c6ef0cae0ecc1f289de8ac71c549b485628b4f05c41c880a702e20f7c0a6875f06761c5449082770eb20b7414d8073015618c42d785a7084617c449b809310891a161c8817087671b9c1d945638e2a0d2c1a7827711fe1cc449043b3876621ca262c6ef217e24dc33443df88121c7c0038548873302b417f414d8ebe15fc2b5857d098a02ea003c171000e0c4438a8357029a0e441a74007814e05c419d8357000e097412d839900f20e2c39883910e2a24843ac827705ba0a7a1ccc7150ca61d7431f8563029a25541a782830f3e41da003c0a702e21c542048399000e0cec03c819506ae0a7413b82730b960f7c0a683911d050f7e45282ff015a0394803400780f20d5c14e827313da09dc0ca86ef0be21bac1f680070772241c7208e3924150ece1ef93408733194c12b86850ad61d741ab871516be346c37380bb07324f8a19dc171014e1c5413d85c708121bbc1d9825b0d2621742f588ff071624d419d889187223c3a42ec40902e2029c1d9825b04ba171c38a86ef0bda4d0439c8f2120a2418c48489c11c82041c89892b68d270ecc0b880a70e2a09ec2e386ef06ae105e472905113810ece0b880a726ea1a5438a827b22c223642e386ef20664cdc39c86570766105c349833911da0a6c1ab909305fe038449d884583aa4ada2c5c049009a0752290c53103a9095e3ae86c104ae1b0a204c58b112210245049390881314b40b88391014e05c420483ed07b621cc38a85211e1e2112290c6ef02aa)) (q (ReplayFast.packedGroup 6 0x194495b856f089a176c09c8ec91b7632647038549019e140c51a82ab024641fa155c423083a37ec700847b1c6e2e4a091c6a30ca211340918cf111a61ae4705847d094620e43c38a0d083634ac22f8dfa84934adc12580030492086410a8651160a04e4764838723760d0a124c00304964adc12486230ca204e412a85cf0cee24c4362843911fa068c2b781cf02422d6a091c123053a142470785d71f990926001824b160a14e476492b70ca204e403c81630ade11341248b2f05562e6c19d836511950aae95b824b0ca204e415583d703460d0e1cd88ca855724f49e842498d4633c470380cb1e661e3441f84a308fa11ec23c8e0b1c02381433b9260842f15bc0469226827315bc04692248247097c11d8fbe8007048c29e824b0272173c09192b70492085c10e8933000642bc21c82ab0fa5092609181390496173c25992b7142a1c7c348835f0ca215bc22685db04920f1413693d1011a07fc1c488b3119610740f98a3703ae068c97489f9055a2d3467d805907be381c6f78d991c1601f41a143c58ca215bc1f38423100e0e262e781ff07120a82124c6510b8a15f45668a79078904e612481230e3e1a441af824b256e15bc09c85b919323e2209cc71f024614cc42d871d0e9e092c95b8a150d2219442b787670e5e24bc04688cb1166284437584c1027124be136902507ce480a3b3d2b704961c7c1af86510ade1d9c39d485b8246092c34892b70e3e0d7c32887672765022e3288e3f0c8a3fb4045890c8ecf176c42d8c988e9f048c12584b3256e285432885bb0dce175c1248727114621b42f083c704da4f44046864300561d1e0d3836e8d231514091413982722d6c7e188ca89bb2a2432244db887a00aa091c12307bf189c4a743898b9e07fc8fc8275053d09e678d8a0c824724bc378871f04f20d7c12592b70ade1c9c451886d1f121d9c328856f07c62d9409185cf19fe0e245738a19159a10f40d1841d1182181c1504123929e095488583e3024604a41ef41238ca2402409186e509ba136c5ad874f1195048e32883e316ca402437891b7024604e450c8b5b0d221d3c3a3933f06260a0414c492f84964adc56281fb925e07ea562c2790e4e22ac43388a310ae092c32892b7146218744a886fb20e60f1c5c2837916fe0dcc18c811712d909e61258ac50b9e194438f82790ece4adc2b78e2d1932062c5978191034646e40458ae683f70c2437281fa958b09e497c894f242e095213cc54104964adc13c892f8ca215bc56292ad061109e695b824b04f22e54783825484f319442b785cf0e221a2456d892f04f214c45ac8afb16b52e5695b87271156219c451885704961944518895120e62dfc1e38b85a5f613344174ac583562b125bfc7271146210c1b98379062e43f45284a798832105474e45e58796179427b45d5887a0f5c2ea8a7896ef0f1c4104b65896e3a725b1c5df24dd2bee0d38afa96b746ec85782ad00552b9e4998ae696b304949b24b4da3f234d2184c43f06112b9e32890af0c8a470457341fb8ade10fc29281ab0a0207ea5a3c0f70b412d0e82488aa9197232c4614b4186d60c542d04b058cf23f6a465c2ad1195153666c8b050a992cb63268b2c96771d7459d4b3d8df220f259dc64d21e52ce638a8d6a91ef173c47b4af98c9a2be4596c67901092c7e326910090b7188c313885b27592a160038a84930f261c1bd8968961b09ec03c829c8fbf0c8c3ef43898b9e0e222c6c6231f4510262b48408829f16340a74aa78dfe32f247fc30f11fd1f7e16887de8a3f076428f424588d609122e2c6890b890cf643683cb067923be55388ef12571c642e3933704f6105430d48ef91de477c1d948ef91de477c4188aa70ebe24aa575c5690152085c0d18a2303a123be8ef8aa715d60c3497c87271142386c4518881166623bc12a4b079146210c583483190624ada583c4ef12a12c1632d915692571c5418683911e2e4afc490449f8b92193c325849f12551e8e37287a32639178e2f1940306950fb61f683db11852bee09081ce91830ab44604af58c9e1bbc9d944f58ad206ac50984f5129615dc48048318ca61bbc401442191521dec45188310841115e0f880ba8843115c21084290cb6419a575d1df014d2ba6054937a95cf10e405d4ad58c0e44c2565c0492125095e38892dd0eb218540fb8256958b40e4372874d0a492af63118e5c91bf251c053408f8036023a350c2810d42237a55dce2f0d8119263ae907e87d70fac00b44458c8e19242ea8444954f477c1254aa39796353a544c4970ee52a1659386251649295e3288e26948b069c9c54a39850a2b6a51ac6770b9e4b72510c0b5055e4ba20f9caa5210207cc1b543df80e60f7a50fcaa5039d287624b859892e309d414d461f8c3e059c65b496b92e225ac6634a1996120bfa50ac3d70ca210f425993d0942706ac2b284e508861572508c0b925011d063a08840941318cc8724a07884614224ffc0ab015a1a7a4fec2dd05fd27be5d28ba88a130a84284829c908b211454442298ca208a24eac62113a90e6605c839893db02d405482fe93d310b44cf4845908a18943138bc48d3b197434e49bb88460a7a4cec077053d26164e889bb210a26ca4c0c6af173d25f624590e292e333e40b581691a7d13865cb84e1005525ae8848cd292bb11e42288432924b24942fd85fd1c05) (q (ReplayFast.packedGroup 6 0x223c25b476581120ad425bc3651ba5120624184811bb6377425b913482ab104c6ed848301ca375416480df19ca015c06c8d25005e01ec0718da7017a02a40aa87650fda1e1c79582c302c61ad40328d528ecb038c6d381dd03b2076c6eb8d951aee16ac84d8391086d05560718da702aa076c39fc5191aed05562098ddb090603946ea82c901be339402b80d91a4a00bc03d80e31b4e02f405487ed0f0e3cac16181630d6a1cfc6a9815501611d068ce8d528e7f369c67286b502d63e946a94205935e08144af471f983a1cea362c6ed0eb63332090c121138507360e689e88d331ffc4868d108cc30644111449f8f3a127c4a3461f96f22bda2e5c0c71d8d16e634b82e71c1e00222d4c9270e7d16264c7898b093a264a2aac55b23d51446244830a82131b94373810884e30624058424384e2090c25743f187e22bc2282c6f10a9113de2aa8680885b187c2dc8aa288071c7c003835e800b120c30194312292004c0028f6708010fce721818487df1a9425143ed8a96163a15bc02b10e60ada1f3c04916bd02be07580ae879b029c71043678852196c8338b328643082c33042f5814e3cc210dc32105ea086c8de434591ea01aa190c653068a17bc19083458ca6445c2e48d648643194c88b918300a222b2180c96112d20f9c4af42f585ea194c3b290770d821244897918307de44ea17ac65305ea4a44770935685eb107c4a3421b8ca61d7410d8679091e251c36086c32276162446a421ba64a359210bc2172306172c2e49291084d085e94485c92305085602e808108fe3bba100c62107a107560ea81d101f24a3a0e6c163142e10b41018b6682432644101812083470bd488c412184022da204ec22f0b1d012611d80490caa12d410b83090f361724404404982420c240228051003a08ec0248765097e20243e3864d0a660862024c12106120134024897b008a014407a91c1013a1bc42968055263a15042b6809f0dc21ba4303863308060ef40f28681084d02760908309009a01244bd80f52382007427b864d008a014410a87610a6e1414498821909321a040d1809d039a0dac0fc8301061a09547558a3125f218742de87670b4a1bf41c1886305ae226210cc3f3084d08560908309009a01244bd801d01ea13dc8e0804500a22b5c10a872f0e66027c30381e506ce1a0421382190ede0fb210cc97b0b6224c40fc8539079a09547558abd1461085607a91c102420c2402680490436470407a821506420d1210ac21904290d1607a812106120134024897b003a141449891c1008a1a641a2829f05fa08543198810842b14c410a84b1896218d227bc75d0a0a09ba190c12109ee0c3407a864d23820c2402280510c660c841b581e512161a043b792d707d90c860908309009201342d4809d0fc61ccc19043ed8a92109c1f686c489ef03d48e0812106120134024821a87db39a4288434583220d7a10dc64d013e07340d1868106420bf431a41218dde194c40180f5128e107c07a894704760fb407a8653055608ec4a388a5078e1e8c1bf82e106ca048432d86770cf6086c39986cb15961f8c0e6810b04aa254427b92f88437251c45280510b921bbc83f8ad50ce619a410d80a903d229ca10dcf3d070e086c1a2899c82431b04362873315962b540e8812103d21dba2d4c36515a914163268641157513de3a084f68a0321f44ee43098476097a08ac64d04de02cc15580e5090a045418488f10dbe1afc20343098b12209208ac26f0c9a0aac24280b301ca19e42228825072a0452045c5650ca210fc18485010db61b942d4808a87f7132c37e873f07ce297445c88bb117e210c428886710ea14142cf803d112e0fec69444e38996138a233c2531535053602480d9029a119c263875d22d9153645188a110ae386c2a64a21818601fa458c479089e22c250cc0d1106a11346c84a15806a01ac9cd80c71b5d27fe31989ff24621a7a3b5c1d50ed6074a4feca21035e4cf24bfc1e31e7524f667185df19d924d6245869e92670c44737490f8846243a497c7330b4110f6370843c925b009400c825e91a716f404b47a387d21e8c2f6485b9d0e43f23b5c1e50edd025e37e876a812b1f6c04a80970541201e34086348fa703d490d47678dfa42223a7c59d210e493235ccaa9041625fa348c25f24424ca231ac64d070e1b02307d0e91cfd14a626685288bab2d5c8428b828b8b21d47428ea08b7300045e582bd1aa90f1613d83c5217e4a3c14e44c18762183a259c56d0252252c98e443988724f421f5c12907d510f637286e912690f7657281f507b9091626c8244878b0c4407b83c487e32bfc3108af687cf18d439f43df93fe27f21eec56109b228f21ebc651087e13721e2c27b25a10e6e026825e87131e0497d4343926642ba19dc2ff1c724dba091c025061e09cc52f4003800612d4091424f8ca20fc41a188ca8493194421e83d727a1048e001824b0ca2048c3b282490c46093c15587c70cb62184543837915f1092638f92b70496000c091824906be194464c88028247000c1258651256e048c1f883431d920aac19d43438ca20f7421e93d0867722cc46084ae85571d74496412382461c7c12480030496194495b8b0502723b242a485d50c66092c95b88b3119612bc183886e82471c7c09182490a92092c0018623146a0952091c71f04920d7c00186a30496) (ReplayFast.packedGroup 6 0x3b5a005c00b033b108c672416183ba076c6eb815592c635da03fc1b902a9002e0288da702c235dc0ed806704f2015c07080df1bbe02f420a8ddb08f6067406b8dd51e6a1e1c03f8dd3048e0a9c040807d1bba3654082800a854f038403380511b4e10546ed819d01ae375402b81611aee076c06f8ddf08f602f413c8f350f0e01fc6e982a706c2375a153c06700a2369c20a8ddb033a035c6ea80df1bbe11ec13c8057126e1e0c15f416180ce09e402b80511b4e018407080df1bbe02f40548963020205846eb830f054e354c018841500d6376c3c1847b033a035c0058dd51bba020449b42a781c201840808177280509e6028806101c21b9c37180a918ce058c03186b480a3018407086e70dc602b40548c6701b6339413c8dd900a2058c0318d7702ce43942d78d5309fe04ce8b2854880a309e46ec80ad015620446ea80a90fba349406d8ce501c21b8c37480df1bbe319c7f387830fce04cc22684511bba0ed42aa8d651b2a18bc028889d036e354c07d804f0056229c1238dc7054e374a028c0e1057a371c02888b282673f9c3c28791005e038437186e9017a319c87a90cb010e0fbc6e381b11b2a01447db81b711660f840998d5284f302b405588111baa02a43ee8d2501b6339407086e30dd2037c6ef80bd18ce11542368d9504f23fd487a81b7057a354c6e380fb009a229c7db83a70bb6460213cc0a9015602b43ee8d2501b633944088dd500c2038437386e30dd2319c0b180631aee059c2d78d5315d203ec13c82bd1b8e229c7cd8a1301e909e606f8ddf08aa09e2236c0a9015602b43ee8d2501be377c22a88111baa036c672806107de221c3c788130b5e2ba413481478a96051a1f7c0e10dce1b8c3748c67056a0fba0a3c4311bb90186030814704e314546ed414784e237640698d250076037c6ef84550a062e4c40f882b0f22051a030c50304e2376406f8ddf19ca14540308dda84e3037c6ef827108f610546ed43ef9b66374a15fcf3519c909c628180e101be377c15f85150a32376c6bb8271084633948668e4b113e0d8c6ca427181c20fbc06d82711b4d0fbe0b180e119ca059c6a980fb01610afe6eb80ad01560fbc6d388111baa0b1c15f8d2501b63394017807b017a14644bf8d7687df375c28180e1017a07741f78ce501ba375416385150a32376c6bb800d04e305946a980fb04e10fbe06f81bd1bbd0afe06f8ddf01a603546728da7037b14542368dda82ab05546a9414781a6349406d8da7233a354c05e80a9010e051c0d881b50a96168c6ca40e181be377c05e80e11bb6017423d83ef1a4a06f406e80db1baa369c15f8dd908aa00ec33a8dd71bc21aac29a8839106e3bb4415879117260d240a38503124a152c1e1467581b6369c06e8dd500f6037c6ef80bd058e07743cd8834857f108c0dec3ef1a4a03846ed8ce5033a06f405680ab1b4e20446ea82bf1419155e2818b92857f1e143c882bf110d06f61f78d2501be377c22a8dd9015a02ac0708ddb033a369c40889ba833b3494672802f01be377c23d80bd03f21e7423681410f261f0c3e6882d107206f46ec819d094203042268451094b3654240d2e11bb9067606f8ddf0b362ba42a5814708a237742ad8d95036a07640ce4147817a02a48ce80870e1a051a0dec1bd1fe90fbe06980d519ca369c0a08f3501be377c0708ddb01a6339406a8da708da035c6ea847b017a02b43c1878b0f1a20a43fa883f07de12942cd8de1115e375c112873d0eae378c492867488db140c28c87511aed0fbe06b8dd501be1e6c6ef41419b4e120467240e181c2039e3b38d2481c3319c0568de1082a376428a80df1bbe02f422a80e71baa038406e8da719ca155c1148de3028249841de8ddd0ea648a43518e32845311f41f741419bb2037c6ef84550106378405e80a918ce402c30682291bba11b423c84a10b3610dc57491650d121d5c2a58559014e0d346ca8b87258e2c6428f81411aed155e6d38839106e1e1c3c887650e8108a62ab8a6927ca08a457440e7882a376406f8ddf08aa020c63380ad1bc2145417686ab083a339407387a30b5e38ec9e7847d1bba378c930855720151e8e06f8ddf017a378450686ab216d09e613c88868f3b019c0fc80df1bbe02a477687871fce058c35a816b1aa603dc0328503172602c46ec479b8d5637823b3c0d701a60a7a3b2c06701523f9c0b186b50a3a019225bc0591aed051e6a981551bb9037e06c80df1a4a339425b81471fcd05560d881b51b2a03e48d3414782aa378c0718da707fe10640a343ff83ba076c6eb8d770a3233220a3cddb0f121f3c3c187ad096e05546f180df19ca015c0718da701b234940728dd5017a0ffc23f8ddd0b561d9428185191aee227c0a38d9501d246f48fe875703623dac6eb47658b5633241348dd71b2a0e847fc43ff8f0620743c3807b126e28846eb8dd307fe140c66443ff87fe3f646b183a71bb2377422d8ce0896f037c67280e31b4e02a40b186b502d6354c28c806482ab037c67280d91a4a00bc0718da7017a0554035848182c61ad40b5851904ee354a0aac4191bb6120c0728dd50592037c672805701b2349403d80e31b4e02f43c1815510d207646ca41558f0a1e443c181551bb203946ea82c901be339402b80d91a4a00bc03d80e31b4e02f4240893710d2375c0ed8d770eca114c6ee8d470362)))) (q (q (ReplayFast.packedGroup 6 0x23cc24886550bee29ec3ae81610b1d07261d4881f1dda1fec41c91bf1b8e0a446ea80d10d5614d20e3c0bd174e272a0b8c65702e24cd205ec62313a9017e0228c67019600d49cd87850f1a1fec41f805f079e0f546ed83a7075637746f092610452177c6f18dc7201a1834453406180c201142a0852d098a2662030c0291bbe01142a0853f00c226b437c872511461ff4022853f0a8226b427f8dd902163784053800712f2251c4c58b631351018627f8dd90016115488d8d24805313fc6ec80291bba0eac03084eb008a109427c84fd0a8214b429f8ce51bc20f4c6e380bd0392251c0e341c99bba011463380a7135a274c229842b1a4a26f42c3814c838f37846ee826f15b62e2c14f84531596349205ec0bd0b1d00a627f8dd900c213ac022800b18ce1214263842509fa150429684190a7e339410b8de11bb60ea41e98dc7005238bc94891a90c92058602684f918ce0f74112834b0e3a3eda014c42519ca011427584ff1bb2018400584851bc210646ed83a907a6371c263821709fa13e40148690817b11a45a24061889a01846d384eb084a13fc6728dd9018e00d4022841900d6376c3c287fb00bd018622684eb008a0f8c6ec8425083233946f08ddb006a017c40a881b103a1e349e580711bc623146ea404580c2369c0b1800b1c6206c40308da7008a377c2db81611a4a02f4672802f017e319c0e481c7083e376472d8419141a378414f8ddb0f061e141d4881d0f22427c0438de3089a25f20e4c0611b4e02f46728d5302ce35dc0228b6b1bbd05860228ddf00c2369c0b081c51aa602f4672816716d635da0b0c0451bbe01846d3816300163dfc05e8ce500c2369c0f38d7702ce058205ec0bd008b07240308da702c6002c101821f039201143ed80611b4e079c6bb81c902c633940b38d530a7a04ba101c1c900c2369c0b18222839301846d385af02c601140308da7038a07040e484de82c33b546a941558fc60a7a022c0611b4e07ac022414788463762022c04500c2369c0b185af0edd022607b80b080ff031478c8086808b01144dd8dd8808b34940228ce508aa106c3c28791155a0df444340459a4a115401d807f008a371c6f085df0112375486587d70f26004c8d14089848e01846d383f908de2314492407f9bc201fc69282911b8e11540448819237e0ea4123408988aa00ec0628793155a0df4044414188fa23146f1407f9bc2349422a83c7018a01846d381630016375414c86ab00fe36540f28141094620dc3c88f651559050624c80611b4e058c23e847b08f2378c6ed8ddd0776155442f889b0c7611d203fc6ab08aa03140308da702c6002c03f8fd12402129c2518ddd1bc6166c23b817b1bae09fc11082e303620a946e9407f88aa00ec0628839106e20643c88aad011206c40db82b51aa6374c097830909d6176c1ea406182c60184672807f1aee05946a9841d0846010c2128ddb1bb2377c1d480cf1bc203846ca80f1028e34940da8455155a037c28f81410f323a2c6ea883f1fa1051e03f8d7702c605946a9806119ca010c2118dd9084a377c20e8ddb0752033c0708d9501e211ec0ed813d02823d1c073414180fe35dc0b181651aa601846728043084637642128ddf083a376c1d480cf01c236540788de108f6076c1488dc7237e205440c87bf107212841018198827b002c8e840e79bc2375435584a3106e1f040cc40e181f204ac09881b1038613ac69280df88aa14aa03fc16304fa01fa05ec4251bbd01fe0308ce502c6365403f8d53036603b42118dd9084a10746ef8de11bb6033c1d48ddb00ba11ec00581f50cde001c05e8717121a375c7658dd2817b376c6f18925213e1a947ab40a98f823e5203fc06119ca058c03ac0f7251e14b4a01406183f2019c0a0405188aa1544556400b81c2037c6ef80bd00c201446d381610016376403a8ce504f2285401a87830f0a1e243df87910f9e02a46ca807f155a01a41078d250b36035c5748dd50a960e840cd8dd701e2055203fc07f1a4a01446d380a91b2a06cc6a9804701c203ec073927b278502a60058dd901be014403a827919ca28543c1881301ce03846ef80a9020a06bc8fe814680ff002c6ec80df00a201d413c8ce5142a1e0c40980e71b4e03846ef80a9036a01fc6ca8ddd020a06bc069c54b086101d607380511b4e03840698d2500ea06e46a9804303122e4203ac00b1bb2037c6ef80d31a4a115406e8dd501c201840288da702c22ab43c787990f7e20fc9008de300ea258c1b183c31aee04f46ca407581be377c0698d250016376455687950f9e03746ea80e701c201840288da702c21b9c37180bd0152319c6eb83a100ea27ec10680630bc635dc09f89f481cf002c6ec80511b4e037c6ef81b101ce365410880dd01a637546929035007611545568e9d0f3220fc9008de307e6375c1d082c7123a3b1423d8247883a376a108c0e71b2a06c40058dd901c201840288da702c2037c6ef80bd19ca09e450a80351fea1e0c3c480691a4a1efc3e780d7041e37542cd83a115d2375c2a58963033603c46bb40e78362002c6ec80df1bbe084467282791fea039a108c1b100163764070806100a2369c0b086e70dc6037c6ef80bd0152319c06e80d31baa349401d8455155a0fbc3ca87970f321f3c3fa883f2402378c1f98dd707420b1c108820d05ee058c24d8063096e) (ReplayFast.packedGroup 6 0x1054211841f1bb633946ef80cb01fa20e439f8045219a392c23d80291aa6002c3a8889f169e369c6ca8dd704fe155438b82db089a378c7b68dd4826700a46a98d95036e339407680451fce1e0c3c287bf0f2206640148d53036e002c0f08dd7091e21bc3f1813282e31e143d38379023903ee3b0910c807703ec0b98ddb0052354c0ba87830f1220743e7803b036206e47b08d2480771214022800b083e37642d584c71bc24f2c6f186bb07fe05c46ea88fb02c200ea0bac0290586354a0b9c42519ca031c0148d5300623654022806b0f0e00a46a987c31f2905c602282dd05d237546eb8161819a3daa0a3c0291aa601140fa81eb03e235dc6d38d9503661d2a096c50f053d02769cd8f3f116101be249926110be156c56d8598809f020423c844f1c6900ee0f78dd6805300a429e803b0a8a04ba01dc0290b3601140d8804f1a4a011c0e281c31b4e36540ec806f1bb202746ef80cf041e1f343c3939b19ca107401d8ddb1aee11ec0cd409d80de37640278d25038a369c0e18d9503b200a40d8859b008a10946728035018e3bf2037c04f1a4a22d40278d25038a369c0e18d9503b206c4014859b008a377c067820f0f9a1e1c21182be809f00a40d8859b009e37640378ce5025a369c0a3809d1bbd051e027841f1bb104ce6e9888f1ba904b603781b1005206fc6ca812d1aee14cc0b9412d8182339402287831fcd03063df90b880df051c027c04f018a02fc07d8dde809f06c4014859b00de35dc0278425083a377c6ed847b00a1013e0d8859b008a33947fa8ddf0b6e369c027874a80df03dc0bb8f22809f1f34026c7871fcd00ee29e80688053011402780c11bb2013401481b100de113422e8d250076049604880fb884a3392048cfe7017e3fca037cde1009e0134242800b098e01bc6928029036203046ec80450832376c1d4842519ca3f9c44e8783103a427c6f186bb1baa0af415a8dc70092374a037c04f20ea0132014c04d009e002c014845d012100a6014806f19ca01e4097406f9a4a019c027804d090a0304014800b00de009400c80f91b2a224409780fb098e085c12f40fb808a3f9c3c28791017e03046ec803b089a021c0da81871b4d01be01491cd112101360608dd90052377403780f700d233940bb8de1024a04b4023804d01f63492092c0c11bb200a4037806919ca00d46ee8045036204946928fe7017e114c7f9412580de03dc0bb80290a7501be6bb806f1bb903ee6e385df22fd01be0608dd9009e0114212841919ca376c23f8d05009e10646ed847f084a339402c8081018237640148503091201bc0d880e11b4e061c09985b481c3122402c80450016031c0ed8f290f061efc43482c1017607c485c8d9480df013c24484191bb611fc0608dd9084a339401a8de107560204005806f0f06207440992c90bee24946648dd701c2369c49b8dd5203e1aec3178487098d03860c38e3080df3394022806e8183107c027409d819e01140178fe70f0a1e243c887cf010e430c060844d094901a607b804302ea04c2027cddf008a027429c8187031205dc6d38ce51aee013c6ed84151bb237849cd87831026034c0348d9481a7124c13481f11bba034c2c84069808a4e6c3c287fb0f061eb401a8ddb03b6015c067800b18ce01f4078889f1dfe1c1c034886908fa11e46f18ddd0e2e40341dd8dd7063e03843b6822b005601340928dc7037a46fa070c3ad075e3d2a034c04527361e0c3d68eff006a002c16080691bae124c185406980160e0496a81b1036a224c692404f813a061c6d381771aee076c0c48ce500ae377c0678539008a11ec070804f01f6365403e80fd1dde05c46ea81611a4a00bc0da889d06ea01a20b8c00b02920b1c6f187171bad058604e8189030e369c0bb8d7703b6377c067853901c2013c07d8d9501fa1f0c14e8ef3036242e207ecce5008a3d2207dcde119ca011413481f11bba3d240058839042a0b0405d84971bc608a4164844d08a237548498d2481c302740c483f9084d02766ef8029008a05c46d380cf040237640b08ce5083a010c6ed83a9025e4a3c07080fb01fa03dc6ca8d770396140c2a491650139072e6838b928337033c022874b00a21f44692883f027a12820b0c161033506f6005844d08aa02446924161808a08046ec939b0f1a20fc3c187bf0f5a019c6d380cf0052042c00581b11fea34940e181cb1b2a01f40ec81bd04ee15246bb8061113e4bac0b089b5245239da100cda7033608040448d76840310546ed842319ca033c01480450ea2140c2a491651016163c2a581db03621f1497581ab1b29066e014812e82e3377c00581711bb2108c7188ddf19ca032c02281b1038a06fc6928d95005e3f9c3c187850f7e1e4404390c3089a3774058808901d235dc0ef92db033505c6014817119ca10746ed8de1075211ec09781b1038a349401d8455155a01fc0e48793069220641004171844601140d881c51fea34920b0c0cf008a002c6728057006a4e6c03487830f121f3c107849b10d20b0417782ff1ba901866a0907880bf26a44d68623135500a60148ddf09d6011463384ff09f213f46ec85410a5a14fc030844d00be339420e8ddb1bc205c40e48349124a071c0b086730531058627580291bbe13e427f8dd90a5a0184226805f19ca107427e8de11bb615040e48349124a011429f8171038e)) (q (ReplayFast.packedGroup 6 0x32c03587830f1a2074409883f25921c34219807b094501066ed80371b4e00346ee80451c7a01042a584650e1a3494026882c80df00a46a98ce5006200ec6bb800d1bba376c23f80371b4e01146ec806f0a0616bc03e8ddf1c7a152c3868fe3105901f601b8da703d600346ee847f008a4e6c06587830f1a408c409883f17e610c4914807b8cba152c95a8de2808300dc6d385af03d6376c0068ddd0016122471e8b45098e152c6f0870d105a231c7768925259100ee0148d531aee00346ee8ddb08fe00dc6d380450016319c226803b1bbe01046ec84531a4a109467281eb091216cc3ba84c700de140c71d8b45029a0a5a037c03d1fb2017e41188271c961e3404c8a6a808335dc01d841f1bbd00ee226800d1bba00dc6d38451089e34946ec804b117a22dc0d88d950076032c0ce403b8052354c022842319ca00c403580c10f0500de01b8ddb001a37740148d530082017c01d85030a32358c0548d7680bf00a46a980411bb200f40068ddd006e376c1d8847f008a166c2d585430a8a377c067844f094220e477688191bc20d241e885f70bb602f42b3805e808300346ee80371bb60ec423f805d0052354c022800b083e108c6ef8ce51bc2033c018806b01fa1e0c3e1881d0802249438b8dd703ba503c6e9890d03e2024a01dc00d1bba00dc6ed847f00ba02040148d53008a002c6ec803b091210946728de1018e408c79489250f060ffc43482c1017607c40fa8d951aee06cc070403b806e37640068ddd1bbe113c0678ddb1bc2109c01d8d9503e2010429a8839106e3bb44158349086224942a592b48083002c35586a51baa259c6f1403b801a37746ef844f019e00a46a9803d076211fc02e8081008a002c07681b300823f44114803b1baa378c6e382dd0e2e393c2ef8dd7102a3a7c76587690c5e374c11582ae808306cc0ec80ed007a20e441d87a90f9e04741b98eb8807700346ee8fd10522375201bc00d1bba00a46a98045082a14546ec84191bbe1074672809d2736166c3c187bf1026034c049401d8a16163a006c0291aa601046d3800d1a4a06e401b8419001a34940208da70052354c0dc803701be376401e804500761134092400d801a376c0208da7003a11746ef80cf0052354c28a806f083a49846ca8ce50ce2152c5c6807b0b362b6c2c7406f8a2a07c4037400d8082369c00e845d1bbe033c0148d5300ba11ec0068d9500fa076404787a10f8a3e52047c0a1091e002c16080bb03ee375c16a82cd1bc6190404782ae814300a4020800d003a11840e7400d891e007422e8ddf08f601046d380cf08c61184022800b18ce07c405d82c10e7616b413485030a3235dc0ed800c803b123c0508ddf0082369c06f8dd90052354c00e85030a2a14646ed8d7708f63f64054ce4d20c900760208da70052354c00e8ddb0b6244d42a5841d1b2a19c4672401d803a3644672401d8142377c06f8dd90082369c0148d53008a4e6c3c187bf003a166c13480939f2a365200ec0450142377c06f8dd927361e243e7847b00ba01046d380cf0052354c005814701760b040548d950aaa007404940a980fa07640d985ca814301046d38419007501060148d5301be376401e800b18ce02846928041090a11742db8419098e376c2128de1015202d407f8de301ce4f2a07fc45d090a1adc3598387231a4a5c22340e799ca01147b340a9801609fa020c00b04fe002c0228ddf01fe01040548ddb091a49840738d7701be3764672939b0f0e02d46ef8ce50196015c00581551bae078c14f8141104a503c6e940e782fa079c0af812d1f0902a602280df1bb20104672939b0f1a20fc3c1881d0f0e032c02b80ff01423494005834901ce35dc109817d0152079c0af80191b2a01f408f81e11bae123c13f839721c9047e23d800b1dde0b0405d84911bc6199416485351baa113484940e788f603fc02280df1bb20104672939b0f0e032c02b800b0b5e09a413f8d95058201f40ef8eee8083028469280df1bb2002c020841d1bb637841d4847b0266072408f8401124a12440bd8dd7118a375406891370fb636540d881e101cd04ce0508d25008204f207fc0df1bb201140998783273603fc67241338a06037c6ec881d172609c207fc5030142349406f8dd9008210746ed8de1172604f40e440a181be37640148d5301fe140c050818f0266376c2128ddf006e031422a8b9308f606c40db8eed1b2a20e485a826a82671074050c0ff0106339405f851519ca140c06f8dd90052354c0228ddb068a1e0c40e87ad1fb20284535873e81ff00a46a9832d1b2a06dc01b84250265037e0148d5302ea34940b9841f006e06e40db8da7065a3652054c0ff042501fe459836e80f7124c1dd844b0b6200a46a9800b1ff601ec0a381f103d61f2c6ca80a91b4d01ee2e780bb0b2216641a187ff1a4500de03f8ce500f600a46a980df01da36546ef8037008a024422684510901037e03f8ce51bbe03140148d53006e020c022834502e2227203fc42300f7377c6ec8aad0f261ea477680451fea33940148d53006e037c276811f023a091c556879310323bb43c7845500f6017403f83a917260d241e887690e06094431083051de9047e0148d5301d603b46bb8d950302453457285571bb5037e55687930f52031401b80df0022047a03fc47b08aa01fa0bac45f0016288a0b9c3b50a06) (q (ReplayFast.packedGroup 6 0x21748508ab685ef001c10f82f51462228c42182f70612253c99688610cb610548e343099156219c4508e1b11521dec4518843061e2adc18490a116650c3e784859f23ce0e7c55a87e9037621d2184cab724ba108217ac83105ea0c241bf85c70e32087c4518843000e0a5c19891610c2e103432d92fd1c42193c17b430985ea4be41849177256d0c26418894f043e228470d88a310ae4bec571830599b221741b38e0c85ef2b74567925d1cb10bd68d9821f068e2ccc2ba88a310ae254497d938d15f90bbe4758a18859b23ac291414991d60522161c8eb284d029647580a4858323ac4ac42bf91d63cea15cc8eb1f8d0abe475884a855723ac87042a791d61e92152c8eb0f410a5e2e386ef0e3224ac13d841684f328441124271a21a1cc481941158c9a19e4042811484df09bc15c82bd18ed09be62982b518a909ae6008c7b056a3212128c5a1025d079e0f388ce849f3f0485f4247841600da117c08d256e166c793422b85b2383c25742298912115a113c37f065501fe3298831035603d450985c901520f9c03f422186a20b941a7421f800e1c9a10cc55f0ec505ce29b85b481bf044402f408d81be023410c80030116292c3678a4c811b037c0b993770116294c450884d256e15b410c80df0496022c0468a3f14a2260c3f9933b032e07e4740896c843305cc06f808b149d037e0b980df06e2086451885410fe60dcc105805e81bf087c70c88a1109a4adc12582190116023406f933b16a9087e0b9808b25fd08660b98003011608645148627043e0f2c1b9877d15c5087e001824b0116299c70c88a11c36087c538811514d9087e521934b14cd08661b98003043105ce045821f044214b40b98373046e28aa0b9c21f044214b4125822702e628d43139308844f449c1e5895082e708840b9808b150e387452342218a5a087c0b9824b04422d2c11b86230c4e2dec51a8b828443022c52686f5043e092c1e59127074a3a4c4518ea310da210c2f28317129e28d4555421f8006022c52581730116000c5328e1d1481085e1b98b0282e705cc0458003145105ce125928b04aa188c11b852d12a102361f58a130356230403f408ba56e022c296808d011603d42c784d9142606ac11784b31165022e045837d06f228c41ba8ae30fd22542045c21706ea001c046837906fa278c5598aa102e60ecc10c808b061a0e2210bc2170792189c00183790433254411b8afc842f092c51a800306f209543119125114621b457e869b12a102361bc808d014e001c3138003022a253a046d2b726861c9c455886706ea0ecc0468afd046e2a84378856d0c92479c4a7408d8e4e22ac433800307224d649ad82ad034e167424c824f011a2ddc4a8408d8ade19449e88475011a136a108cc1b18221aa460f420f8cc6138a106c6551e1508166da8dbb0bbe3672101cdeb1be60e846db42018e66181a0f7cc130e7501ee4ad807b13ee045c4f041cba49a198c3a788b9093a21b446683fa82271f8c4824015802a0114939861f021b188486a4015802a071c0228117021a072a087c79f0c4e2a12086c52d021a043c3fb86251761043e0868045021e18949a7410f821a14f43f98bbe821b01143138a74802f043431380170f3d04360868a85027e2ec2086c6230c4a2a1400bc13f0fed00560e38045022e072c089810d021e042c0b280ff0f5607e400381ef0a5a08cc0e38201002e00543118625150a1fdc5dd8725268a4cea00ac00703de15b40e3890308062eb46be8073083a10944878d7f1b0208ac02e83a908f60052100c1f90846100c5d641ef8ada287a0e5c9ef26fe2e820e3c1c7139e271c313861e8393231c05d875905b61b1a0dec1eb1dcd06de0f59268836b08144cb41a39ee20cca096c12d038224620cec43f0039066e42486d482e319dc0b8412d83ca04b2048c02f012105860ee8160831f18bc17a4189834640ca062c0c5218504061ab8b0c817b040405e418783be4baa045c08b03f505f632682aa82ef16f41e58ebe82eb1de436984d682e7001c788404d8a6e013431841718e161d849df864d256105761ed911882ab1ccc19d404d8ec20f9492f84b50099053691f86ae827b0d5c64c4051818a0142099c007008a04cc09e861e828f02fc8598d0a828325cc51d811714dd04f608b81c68267001c5d0412d83821702092c63d13c5047e1258ad6821323b42cf40ff8a7e2b5a047c08f149103f66b8864481cf269402f40e190fa267a06fc5410a01034e1bc837312d9030632683b2817b0cbc0ae40ab932a0dcc4bc40a995c217ba050ca1d1eaa1b1a04ec02507e902664928bd0811305dc04440938e761b741b4408f88ce2ca2040c94701e901f65988621165101ee088810f151d01be6c881d480d713342a64047808e03e40e1812a8083171c02085ec80bf21f44bb404da0ee0a44329918314f60efc10c4045a75a0fc2020c4150fd500de3ec8b3e805307c4084802a801b02ac16e93a6801700a4672800b006e369c0068ddd008a106420a8ddf1bb24e6c3c188130862152c5c74029883a002e01b8da70052079c0be85af006e369c0058226805300dc6d3800b005207ac0c78ee48077125c3ab8a2e805335dc6ed800d1bba00a46a9804519ca00c401d805f1ac500ee0378ce50076140c01b8da70b5e07ac0148d53006200346ee8ddb076211fc02280411bbe) (ReplayFast.packedGroup 6 0xa747d786d70dba0d54115820d0e2e2fc2115c7171951083600d86dd0dae14e437680490c3e039c049824d053a3ebc1aa82fd041a1c5c61a420d80361b7436b85390dda012430f80e70126093414e8faf06aa0bec397873502d208343608c4f03d22252106c01b0dba1b5c29c86ed0092187c0738093049a0a747d7835505fa12542c240938dae1b7410d80931f5e0a3c5ee8c510bfa17ec62e8c63092a23f40ab8c2506aa05a40f48c3c81271cdc377872f0de21cd414e8be3001624b42fe90bf19264f1c0f7404980361bb429c86d90e6a083410d8093000e029c35d835f0c8e0a7402492b681271bc417e86ed0e6e1bbc39787351aba086c00380a706be0e1c14e892d217e4adc02481510125086e630828f1931083629c801b049a0a747d7800718e60c6c281820d0d7632cc169918f0fca209c20c90c1194d08365f786f1007a3574657865b01963ecc3c18ecd238a388497c41598dda2b5a00dc53905120a2c16c87370dba1cbc37686f10e6a2f8c10682810036009409881ef256e0564615816701ce00f411541598e6e05645528911016e1022106c28905161bb45f1828318ae00cc64c82fd0a0609cc003861f041a055c28e8c930bf2326c04d82cb192e130464a420d8dda326400380e70e6e1b7439786f10e6a41ac615816702d207bc621812f03d206fc77386352679043608885c48187030c15e82f281df0974477403da56e03bc125810d007a02344388eaa822b0c4c6e4410d81de092c086864f022a05de013838a822b00dc077824b02ee045411e810d0dde172412e864f1166237437584c914d233fc1198947078e2c1c392417781de00f404688ef1d55047e04685630e490456077824b034e0434327838a821b03bc01e80fd811a3aaa077c46b14c64d6c0cb821f1146215c2a784cd12a100f629980ef049600f495b8af512a203f44a7862706662cf400191e5022903f695b80ef04962bd475540ef8af24d6c2ba821f1146215c0cb80ef032e087c45188570aea0dd416b854f14c503be531843b0a9d00f695b803701de15f42b48575049615e433c84070c9a00f4222857f06ca1a6410e83250e9103be41892b716720f0201ec6510ebe19e425c820d0afe0bf40e44037804600f436b810d0436008c0778037007a2544388871301fa04567558afd167a2b8a07ecb2d275903be01e80230dae295c08a8eab004603bc36b84d5256d03be08a80fd12a2008c2ba87150e221c4c379811f1d561c94451884302ee189c2ef80ee82ef094c41e882114c229042ee86cc823f0c64755858d04a9045601e80230dae043632793b3256d03f63848023007a03f432786d7276627c207ec03d01fa193433c8085004500de01b803c81fb1c2438a8b1512a2008c2ba87090e260db4388861f007a1bcc36b8a5706062cdc939810d02ed00f63848715023d00de01186d714ad008e01e89a106e6086c01e86f30e4a22ac43388a310ae1c544d08037011a092c388871315822b1c56482ad129e189407e8ab5065a2b0c7068e611f1a10a424c89e50ade008a07ec8a90ef612747088a2a807b1c5410d808d0e221bcc01e80fd0d461c94454877b067604549d68a3115522ae468082f114650cee3798711043603f4392803d0e2a0454518824b06860cec57e43438c4a095219dc421078e251a08ac03d04361bcc07e872506e60de45258b4314a503f601e871504360234125871301fa0cec08a84cb06860ab433e43438e26132c31f433b8e2a092c4a782ad15be2aa43aa9208822b086c38a808d007a03f41b987150e2612b438a824b108613c408c833b022a2dba19dc71504960ab45b08755140503f638a824b068a133438a824b0e261bcc39288a31086215c27792ef067603f4326894e81fb1c4c36f8373129e2b4c33c80fc86772cd45a885271c1900f638a821b011a1bcc19d84cd007a1c9445188ab1086215c43384ef078e4bbc266824b0ca20d0a01ec21b0e2a00f41258345855a253a19dc71504960cb4531403d8e2a086c1258651065a023438986f314621c9445188ab1086215c433803d175613bc1e3833b068720bc49c433b8e2a086c0468a76807b1bcc10d87251146210c38a824b065a00f41e391b114c500f651887150436092c196844d0c5e023438986f311be1c84451884310ae0ccc43a8e59007a298c7308e0d09363a7a199cae3065f0dcc4f343179dea210418b84f0865b1b7c3a98524863b203c72c421b8e122b5a0d2c0f513e100068fc839b000101361f3849e805320c418e87611062194c0148537086e2d14356402983ee07d40f88653265e1d84418853f0a6e01342a3838b0b1e086c00c8027120e069409780291e0a116218ec31d07650c3e4a383b286131d74361857b0eb1049e10f812685ef28145a942f58e0e04fc88842a583ba0b1c0b087cf05490ab62e49183083e05f2080c1010e8a4ada080c71907220e3c1c68101256e06ac7f082ad04f647a4a20868b0ae60892080d2b7071a0e3c0d586c90c72395c04e801b0f6604040984263852e0d5c38c826304f64dd432d82f5000e24fc42a837f1c424bd217ac37304c70bd46f28263144e0ddc11889d684c70bd41ba85c721da497c47786ef0e320df44f18f210672414413189c085eb497c17b834705ea0eca17bc2f51462087c4508e1b11521dec00382f70c9e194c599894f0fa6))))) (q (q (q (ReplayFast.packedGroup 6 0x1cdc37786d90dae1b7437686f1262e2f640e8810b24f201240ec80d717ae15242cd809b01ba2fb408f861b0c2e389420a82dd0e2e2f9c05d835517ca177c2bb832305a22c6c591804f1d15047e3768ffb17d217f4201861e81bb2f7c37786d90dae1bb420c84bf024e2fa204dcbdf0dde1b6436b8207019e2fb420c841f17d2186c5f385fd0bbe2db2032c1b1012603940068295003600e4147828900121bbc36c86d70dda1bc40328c3d187e026c0248c230a92037461b811f0196312c20c84bf188e049e30d85fd002e187a08fc0f103be049c7d940dd80121bb4378854924f21cd407c81c301622fdc1368c450bbe45fc2aa8c4881371cdc60581cf02ce2b94611406581260394006801b00121cdc0b4816b00ca073c5728c0880cb024c072800d003605a406381b1051e002437686f1009230942a48fb30f061e143df879100ca03e40e180b117ea30b455685ab186101960d887370de2168461080e903b20662024c7370de22b945a3403980121cdc39786f10e6a31345f7803902d630cc38f8ae500c9006e14a800900be006c10d8c4d17de0dec05f859b006646548348c3303b22b9461d401b8dda039c0038fae801b0394376809300121bbc3788c99188600340eb804917c6031c00d80e71e6a00f400387890f9e08bc34989b92446273200dcbe318861cdc39786f10e6a006c0b581ed03de019607b825080931bb464c80090dde1b6436b86f105160a440058c57083a324c2fe861b0c3e0bdc024803d138e26cc4e885df21fd012639b86ef0dda187c17b8007256e277c2118c2b192204fc2ef8b24801b1bb40498c9901ca0024006813d00ca0374145800b0136187c08f80488137002404980e51932003409e80650dde1b643978735000e029c0af8b0918563dbc04d8016827b024c377872f0dda039c0e380a705f60bf4403400d81ca1bb40498c43193200240068be300ca031c0738f33000e1e240af92b70f9e30ac0d8887d1969003600686d90dae0a2c7128f6e80cb310c39b872f0e6a2f8c00d816b00ca07ba093c7830f7e066208fc5fd0bf6324c24a8c9a8093012405d40e5812600242d780bf8dda1412056c1630e6e1cbc39a8bef189a301464c889d031606e438f409382b2024c12580a70279024e04980ad01721cbc17f809b816e02b425840938a8a023c378800902b200f42cb408f8dba2d72035c827054d006e00d8c2a807305a414a8bee80130024035803902b228d4125403993da00242fb85030db2023c00682ff01ba035c207922d05120a0c64b8be317fe315c6498039218d003636c86d701720032047c9ed0db21b5c072814311ce0bfa035d2990011012636e82db1065006e5f18169188500263768ad70036002404780490a66253c046821f11521dec05f8c7305da496435882d3029a0232024c01b0092002404786f1007a0bb437786d90e6a2f145ce8bc3024e22a43bd8533177a01ac6808bb907ae2e22047c6ef0036001c04d88e480131b64378803d0036012439a8b0900121bbc376808f012618940878007108a383c08f8645278212340a78c75001619b4335828f052a31445ef803302ae0b0c20c8c7082af075c1c280bb060e31a20a7c01b0bf6053c0ab411f8dde006c378803d0dda21140038ba50db21cd4584869f0b0214cc5dd806b023d055e37793ad193632c4147829518c62fc41bc817e829f1b64378803d00361cd45848009000e383c49a84192781024e04786d90de200f400d80490e6a2c24004809313f232cc05f8c730c06329c20c8caf0de200f44fc8cb305a61bbc37b8c990e4622840a781570436180437786f1045a07fc3318aef173e4b6414a84cf09a22fbc06582b883ff1bbc3788af317460a5496c8bef099e134406580330581055e5958663164d053e657814d8636326410d8295231e2fbc76680330f064fda05fc2891931024e37786f1007a006c04786f70db21cd40248b090c5e140c1768773195a191423b865b126a12546578ca7076202fc390881f114622a441588430ef610d45f991b11301023e36c86f1007a006c0248735161218bc2818623012632cc49a869f092a12446578477194e32b41d880bf103e20ac2198451011e301205fcd63194d024e378803d00360124049894f0cc62b3c1bc8a708127188c37b883d0c461bc401e80931146049a049c86d0c4632640478c05129e423401c8623052a2fbc05f806d0f0a1e4494e8086811f1b6439a81fe8093006c378803d014e1a5c65982ed00922ccc378803d0dde023c34e8bc2811f1bc401e80a70496087c454877b0042023c0a6894e811f283c1bd877680931bc401e8b330cce19744a2401b8456012400d86ef052a024c0478eab013714cc046408f8036012414a809305221bb430f86ef0dda315c0058c990bfa17ec6498c9b011e147461583231efa323a049c6d70dba2962024c01b0dae1b7437685390092187c0738093049a0a747d7809b17de08ac05b815718660d540b487e31899026e29c801b0dda012430f80e70126093414e8faf05f608345ef80330136053c47e8895092a35720a7c6d70dba02dc0ab8355184e1f8c0b48c3e8137140c36e8c6d2782026c63880cb0bce31bc248814f11f9083629c801b0dda012430f80e70126093414e8faf041a055c115c8db11f9083637680490c3e17ec2fe801b0a720bf40738093049a) (ReplayFast.packedGroup 6 0x3e051807d0012019400f800f1c1e21fc19b80ad001200149d480571916318464e8c3300660b1c0f182af1966474c6568479057d003e004801f00fa02b40328c61000a4ea47d987830fce003a056c6ef0dda014453f400f8012322c630800f18f9028e03e80090541013e37786ed009e2dc203ec01f00120a1463f82851932014435586ed21a90196032828517c5019600f8bef00a21bb4377800917c200145f686ab00ca2f1a00fc07d003e001405680a30c2232bc65980b118c20a1464c40b180661aa416482bb22dd028e0048005015a4ea413a807d003e17dc3778caf194e4b9c213847b0cb60f1c91088d718c200cc81587830f0a20743ea92c9195a4e7c0618c7d01463cb44418258815b007c5f7407d803e0024645401f803e002403e828518fd007e00f800900fa2f840028c890bee31549fe878b04f60a8440b80ac803f002403e8be1000a322406585f70d4a32343088c85084e11ec058828511ae31549fe80330f0a1dfc3c887d5190e4e7c5fe80c3003e3d0a061c6411cc902c60048c7f00fb17dc002807d129e1a9c3558cb10c220014652842700124ea404980331f661dfc3c28cab0f224e7c601929d1f1502b63168629013702342a284028127317c1428c9680fb00145f680718d56253a032ca7d17b9014636c86f10e6a00f400380a70b723432024c5df1879007e004826f17fa2fe41588bfa800b1064028801f000a002436c87350b560124150807105be191c03240718dae1b6430a80090dde1bb439a80710662144470780d90c8e029c30f8a7f04de09ac2fc8c0680e31b5c36c86dd0e5e1cd43ac80650c8a46f41b540658dda029c0d240498b56014437686f100920b9c032854900e201f40048489000a0a840c58093256d01f624487370db6169c873819d0b1d01c600280090dba06543da4051800a0142032c5390dda002400f800505423ebc0038ad680931c5c3f080d9030a4ada00fc0050012012420c841f003e328c5f78c8b194e40ac3c1881d00ca140c8ea8fd90bee120c7e58cb280cb2fbc0028009191631840648419194e012437686f10b5633242a48cb3234231cc17287750a22036405682bd1809016e0048c83190a315468f8c6480a3002414d4049891200140048049003e328c5f78c8b18c2327406482c700a2038c2d984c7089a01b43c187850f0e20744098791219630145058cad0832329c10a895325921c340f181e10e064b0a028c00919162fbc0028c610192012400f8c4d00da1e2c3fa829b0012322c64e83a1058e1b743f880c318fa301416f80d904520daa00fc01f17ce00fc5ee404f84a62ac2024c413000a00245f78c8b18c2327465380c9006601243ba85b3119201b422684650f0a30143c890ca80932fbc019800919160b1c39b86ef0e5e1bc439a8c4d03ba012423f8cad273e0ed422d8c05089204ec38f404997de002464580c9057d001620f8004805b4f049e440058dde1b6436b800500e201240168065021d00b60028049009e00b41ab807100a21bb4378803d0dde1b6436b84190a8a186c0468045108a0de41c18a548093013c016835700e201440248163000a1bbc36c86d70dda10640c181910c36011454b861f023201f402d920480fb1bbc376807c81271cdc34a85210a62036411481ce80e30a140164051805a0a14027802d0306013c002805102c600246328c6b17be31a40388783103a024c20c8c6d27963f2c63a40518092013c00286d90dae0144032800918520b145eb803102c61bb420c8c2f0bfa401430f8039046a0c9a049c6d90dae0192028c6d90dae0144032c4190c350146024804f000a00b437786ed0de2011454b8419032214e4028861f05ee00f4911884480a3046408d80090bfa32145f48c4707464b52024c02d050a013c024805080b7002402d8c29188233f4632405b819201c43c487cf02c2308c82f8c3e80a3058c004818b03062f546088c0f182a3d4c6044049809e00b4024818b17a901260168049050a013c0048fcb0832062c60c8c11181e307c06491a0809300b420c8048809f00b436c86d708324c2c016800508320144376828500b6001c30f8035009d016e7d7802c80a31bbc37680490029013e60c85fd181d00d637786f1049d001620c802d00121cdc397873517de322c6518ca7006a0ea4027871f000a30cc0c1828500a21e1481540518012322c0648ca70e6e1b6436b86f10c3631cc8d08cb300a231f47da919f063603a478f8aa50b424ada028c48b0dda1bc43b881e7007a31340b580e6809f1bbc378818b049d00166538049000a0a14639400582ce002464580c9214a1e0c3d680eb000a40546598fcb1939012636c86d7261500b6016841f192100e61628ec1205500b6016800918fe2f8c64d8c99205a1e0c40e93cb0832324a016c009053e1bbc11c91f905ce08e420c80090dde00e412f888b073600b463f8be317fe31e415a929d028d00e601c82810bee002463f8be31926325401a891280730f1c39b873508e61bbc376827b19322ffc64a84531715007e01a803318b5006e1b992d4801b0de44b74009a56e024c072800d052a006c01c828900121bb43788735036201945ed804915ca2f5c00f80f9038615240588bd304da166c06e8be7084e2fb4028913508f22faa024c00d052a0a240328bdf00b603945ed828f17ba024c00d80390012)) (q (ReplayFast.packedGroup 6 0x172432780a9265e241c00d89f9095d00b62e4864f128e02a41ed88b2803b06b45ae890080371ccc2d6801c802f172432780a9265e241c8b28219128e14dc1ed88e9264609e200ac4cb03364562009cf09026a4a32007c5c9009900262548438800b004c004872f0e6a1b0c0078005002a0a4c00b40158026001420e92e703021cdc377872f0dda1bc439a8c99002a01a40f74017800a107421180130036005c659401b8026001420e92e7084610940c080090dde1bb43788015051a01a40168211181a3e0460b4017800a329c6518c61051a347c639400f8026001400486ef0e5e1bb439a801b0d864b9c2128423001e00bc2cd85330b5e00d40e38039002e1a9c01880331889005e00486ef0dda30a464280170bf2187a018c039000a00c46158c2f18620a342028c2680631bb437781c7002a005c018861f0bf2327a01ac013001232cc6198c8b195e329c626805903b60b2449d80d108f620fc153402f80360014212800f08461bb437885490a0606dc00992e700121cd439786c3000a1cdc37786ed0de200bc00a8039006a328460b8c83185a311464f86a908f604bc164805903b60bbc0ea4039802600140048c8d196230d464d8c4f1952034423d81db051a4c3463a4035800a002401a8c7f051a0a4c02d40358dda1bbc0e3801505921a9c01980cd006230bc2fc82cd03fa2f02019c0051896311c621847b075217e4149804927d100c602c86a70592001439b86f1019a076c1668ca5183211f417781d5025d00be0098009196630cc6458caf194e328c62682c908fa01640688b9303b601aa00fc1f7111a240200dc41d0009004e0ac8013000a006c06d81eb0319006e378803d0cb61cdc00f810b005e3ab400789b7039e09f400d402f8026001400380791f5d007e00980050de2064c00f812f251e03dc00d401f8e5e1cd439b84030e3d006e00980050dae1b741f98cf51f5d004e002800918fe326421293af00e2325a007c079000b003c00280090e5e1cd49d792d70912006c361400f8dba0dac00280090dae1cbc39a81f1001e123c2ad801f273e004c13480a1097e2cec0e4909516ca49fa00fc013001e156c24781f1000a0024397873504d2028425f8b3b206d004e007855b08521bb437885330a7246f401e8a63002629bc0a08e8a80271bc4299800f0852065c2ad8005237a298c3768539007a039c00486ef0e5e2d242a98e8b022e2bc47cf8974801f003c00280090e5e1cd436586c309860b8c114400f8dba007c36c86d7001e186c39a864b002600ec1b4400f800a003c261848900121cbc39a86c305ce023c05d401f8832003a00dc2e90615004e00480050e5e1cd4361400f800a00249d74005800a1514022835702b21bbc07e4005808a253c004800500664ea400d800f0026007c018806d0f161fd401786ab189a31cc0b582c500be0de41d193a4805f1bbc37686f1189632bc0b586a7256e039c0d8803d000e026c8eb85f31399007e4a7800500361bbc378801f005e093c60d402f8e6e1bbc39786f10e6a1aac127871e803f0024007829a80270114019801b001e001437686f1002631c400f8c1b025e00d40d881c518be2554601401f803e001400986ef0dda0054657401f800a003c0098c71008a00cc00d85f7003e00d40178c1a802701144a780330036003c00487370db21b5c39786f10e6a1aac00985f7245a185c30d840d017e0a6c639802f0e3e04bc10e817b008d00be3768031234a00e2009c01b129e1aa435580450012001401993a9001e1cdc39786f10e6a31cc65980130f0628340368c05006200bc38f401390263b3416286d70e5e07ac7e584971f5e0c6c75a826718fa004c171877123a624843ee8cad0c5e257460240478dae1b7437686f1217e03dc787835e808b0024007829e806700145f6801b129e1aac5f7402f838a04ba00dc005001232245f093a9005e006c63f818b0dda039c0048c7f0806322a00dc005001232245f093a9005e006c95b800917fa00cc3c2879103623fd404880c5190611344918c8680370024608800519122f849d48045256e00140048c8917c24ea4017800918fe06c401880330f0a1e9c0c18c2901d604740c8801b1881011601792b70012304401987890f9e1e0c3d680451852011c44f9065187207046204047801206c437886ed0a0615242cd874b0b5e3102022c27d0362002463f8c110f7e30e498b80ed01aa068c7f28c80805f00cc3c2879100121cdc0b1802f182205ac0b38c41185209f402280d51c6216bc95040458e6e074c95b402f82c6002437786f124f204bc0d8804517fa00bc556808719061134224404582c61bc409780090a76071407b8c4102d230a2019c0090dde1bc47d9806d1e6631540188163049e304200fc00f000a00245f68c711912317c9d483532745003e00f800500121bbc376800f191232bc0228051012600cc1298bc705e22dc2019c005003e003c0568cae801f0024032801f0e6e1b74397873500fa028c00780331c1e0c6c43f8357066e0dac0278c8b18c2327461982bd03c63014023812d0e3e25ac057404f80121bbc37686f100a204cc0e3804f185230440b4812f037e3102027c6ef0dda1bc43558bc7170229f462c8c0d074204bc0df8c3c8067002437786ed00660114028804f18aa1aac938404f80a20dd402740338012322c63082b118f9) (q (ReplayFast.packedGroup 6 0x355c572853f257603dc497812e807b28246dc400180b6058c07380751b0202bc6ab80ed0a8601dc211853f083a4594703812f1bf24a3c9338dff036203a407c8d9701de020c030803f01ea0a1c00585fd007a176c00040f580b6365c0d88e0722ca150c6e782990bbe00f42fb85f91c120b9c83e403d807a21ec3e083ed030d00fe1d48e0705220a2c6e7800b0bbe00fc2fe82ab10f200f2041c05b01da150c0738075015e355c0b1853f025e03bc04181d481df016c8b283ed011503b629b805a80eb016c29b805b02c601d46ab813701ce36e45728d9703b2000c2a18423083a45947038a311bf237fc1058209134226fc08b8ab3262a16a416a82cc81cf016c2a18163036d019e02d806702c605ac19a8d570a6e48e2072ce7b00b503761ac805a81af0be406b40db8dfa1bfc17b40bf817e0fb4045809106d61ba405040a7814e0242036c5bd00d90366048836a81af088c090812f1a89034612e89c111662912065c05b0e1e032a066cad9155e2c040548a9881970dcc4d08117044e1752064cb9f17662dbc1908aee818b016c385910d0e620622061c9a1048e06d205fc27f016b02d474c40b389961bfc3fc409d813a194405086e509b9028e0fb80a2814f041c053409b89a64a1a047c091001e12cc2b68091011e04544069130811f023c04d80a0816325941bb899e815f36040b28db8815b096c4b840a9870605d2053c54b09d1028e2a5859481431574531409d887e298a04dc44314c5024e0d68a62812306ac531408f89ca298a046c4e714c5022e2b28a628087090402140098ca20022043c543036d01fe2a193b880ab150c362404384e6090a011c02302fa01fa011c0230ad613da011c023010e1d74707808d00861a840478313011601f407a808700aa0dbc2ac809080871c2402d40238046010c35e86bb06121b8c5ae404380460e5405a80b3008501561ca80b5008707c4738402380fa1d7434080b90d0e12ec1c986e10dbe1c4c01193b70b2201542b0884705f60bac049809d0552010c1ec409389761b7c03e8023221e1584370868707260bac1548691053502460d78e17020a39b4017408f806a1a82046c0871c1e1d7447886df0bae1a82045c0870ca64cbc0a94087810e01f43ae8b1f0765021e279808711b219fc40286bf097a01f43ae808b04ae1b9c2e988fd09264d2421380f513fa000c7c3408b897a161c47e40878caa245a03fc3b300fb150c02d4069862a1d1a031c1a914c5000e00180fe80b7000c56b403d8c56000e00192b6801f13645314007861a00ba001c0031d56001c6f28230800f00f418d824b007a1bec007872500fa0c6c003808706e60de44ec8a311496018c5a1894e807b00f400383b2807b01f430e8069007a003c5008947078e43fc197403da556003a003c07d00fe00f495b805b10e2001a02dc07d256e01fc077806900b6232c1bf918480ff01a403e8831001e029c78888a11c36253c73192a280d300f497b800fa56e00f400792f880b7193c0bb400f80fa00f4007807f00b6022c046887100d10236531894f011a029c5998f110cbe063c45183cd11020e7454f8a27056618da046c64f128e0e2c500808c800f193c003408b80b6298c03f807d007a003c4a780690c9e021c0458007800e237c1c5808d834e0c54575908081173c4445188a115c6215c70d830480d3253c0348b32810f21c403e405b80fe01f4007894f0ae2485c0348b3300b6098c12a405b80fa193c02d894680d318bc32f806880ff01f4007894f1d26228470d8e63166621c457e8a3116863a4a007c003001e20c4755400f801e01f60018eaa801f003c1d94079819a0a92038c651027209244654063801e092a022c1172555000e031803d256e4be437a807d0ad201e439180451146000c95b807d0ad201e4031895100e24c1457e4071a56e01f42b4807900c6254419e8070808b4adc010821f061a01f495b856900c600f497c8045129e485c12a807f14c608fc47b833280ff0c342b8810080fb018c01e92f9256e2544046808b0766001c10f830d046e1e0453181fb1451018e29e852d011a4adc1998063048a298a031c08d00c64d744c1406380c64be203cc0a70c4e01144a740638a7a4adc04680f5000e087c1869185114608fc1bf874310da0ccc1b584c90da21c6c0d385e100c60f1c094931c801f01fc0074071a3ca2bf2036c4d31cfe1c0c73a406b923e298a034c0a71d590016002843c80cb00144994063800a05ba02dc00509e9015e0028fb680a30014031404f800a0ff2026c0051b6501260028fd2808f00146664045800a164a01dc00511f100e60028668806f00141de4035800a3a9a019c005077100c6002873a805f0014375402d8e0e0ca200ec64f0b9a33aa00dc70f0e59005e531801b003a005c220868f20cd005e327838b000a005c4a383e9003a00f430f80370b92193c0548025121223fc67585831f7a1d3404c401d928e0f6c2e4864f0152477c00e8647047623a44a383db23be193c2e4801d0c8e191422080a91166001411d890905c22d7428b80ba803b1724327802d071600bc418867b003900be4c684dc805b251c1ed85c90c9e02a499788e8803b3df42e182248037298c2e4864f0152251c1ed829707161054566801b1976007200dc0050b92193c4a380a9052e4cbc20a8acd0cee1a2c346802d09c2) (ReplayFast.packedGroup 6 0x10c00d83ed002d018e0218ad1137e03dc4df887d137e082c1b980db05ee00a456c86631a59010e31f8003002a018405c8043141202d45408015063628c4031924d0cc622e46de88430d7202344d881cb10e902368ac80fa80c703244e4404385ee2bb45de8b6d138e0c840018b9c802b03b403a92c5002900fe37f84cb1ce5007642987ba802b01f41d9807d002a010c0318733007e1b7c39c85ed005202dc281825d011a020400e89bb07be17b420a809904a9018e00a806300fa0c3a031d2b700fa005402180750bd20f6c4e085eb01a200e4031904e811b000c03a805d017a171c062925f0e621ccc2f6815d078e1054046865b1286020401c805b2262088c04a814b0a360c02021c01501ce020406c8731007e1b7c2f88423053a010c28440d9802a039c9978a070be902de08080ed085d005603a80ed0029020e0e68d44802b01f400180150e7a037c05b80d9137e268409f8a3122ba043498a89e306fe0fb404140d9802a02dc054842e816f01f406c8a3100fa02dc00a800301c20dc439e8373152a2a3c10780cc81c326fc5898b0f1616083c4d040d98c0a02e43718003002a01f41b98a31151e2a44105810d211627841bf836b01b2065c30740df80fa000c05b801500be037c1b9898881bf017c06d830301be387c43e899f0b7a013c4df899b1342132c29788990796253432a899481bf017c070868512921cf43108663016a382a00ac01500fa03b403a80030102041c518805f15ba2a7406f8ace820f0dcc00ac015020303b44df4015802a020403a89a6802b00540408b16802b02dc0408b7b15662dcc2de801501fb000c4d040b781024be407f800301da003c05b842f01520dd452180a90642289205bc0ff000603b400780bf0102268405b89bf1626457406640b78006268407689bf09c6196c265865f01fa126420c9287016e173c58840fd80021a9407e861c81ff01d428040ab81fe1274055849d0202085c082c373020726fc8ae89a082032adc55f8a8d01522a7a07fc0ff019a017a07fc0ff16262c842c48321163903fe1b989bf134245744d140fd81da24a44df40df899634dc747407b936e01ec1c1863d024a037c4d040fb8416268207bc37315b903d66f88de9074236d2078c373153102d605a907c81df0c1c808405b820e0414017401b8036016a075c17100b500a6014805a81cf09c402d4087810e016a05fc0fb00b50106020805a80ab015402d407f80fe016a05ed10d00b502e674b805a816f492402d40afa576016a051ca8300b50286471805a81274c8c02d408da4a2016a040d16500b501e63ad805a80c71ca402d40618e1e016a02ec70b00b5013e3b0805a807f1cb402d403d8e56016a00fc05b0e160a241479161082a4cda008c05b00020d64076805b001e004400592e3003e2a2c4df85a90996167432d886510a2448428383f9063e22142dd85ff24922aaa00fc00f0022002c1c18a9109961674431884310ea13bc02d83c700220e0c005800f0b36000402e807b01022a4c39583cb009e2a32008c05b007a00fc00f800f0002356c6c280110b36058c0b3816519e606dc6df403d80b61cf4000803d02c607cc29b80bc807f016c007803f256e0184000835906fe1fbc547406180b600041ae805b00be0dfc5538061041614dc4df4061832e1694431885721a6024202ec05b06ba000201fd2b7003e003c2cd873d007e0174030808b09bd01862cd873d0145017602d800106b2284201fc05b001e166c39e800106b62844051808b165d007e02d80010022016c02e810b001e166c39e800102c649e40978359007e0c1c508808b01224044304801f264d017602d800106b200f40b1812f001e042c01f808b24ce49e42cd873d11860244304805b02c618cc0b9403f90b62a3c00587ee807b016c000801186ba017a007c07d1461002e4d08383151d000602d85370a86459403a8a0900b636e400780110a8614dc8b2807507da000402f82250b2e37d40eb81f103ea365c6c080f103421f0c3df87df0f92002c1458ded06f60582007c05b0a8614dc8b2807507da02dc03092bb0e66003c6c0815b02062b9401e400f80b60044030841d1bfe01742118df907521ef418d800f1aae11dc05c916503b603ac44b803f0f6e1ec46f688270292100470485f720f9018602d801100e6150c29b916500ea0fb47038a1100c601846cb80910926125c6ff8e090bf207342e8924880c3016c8b28075000228446fa800f1aae14dc05b815f1b0203ac02c81dd08ee00442a183ed034206cc3e180790fbe37b4145800a801f016c00880730a8614dc8b2807507da01845088063025604c40458091001e00f2031c027012622b2030c05b0a7e4aec947812f0e66018c046803d891e0282008c05b00ea45942a18537007a016c03091650a8614dc05a80af0f7a0c6c03a853f19de381c00080c71e661e0c40e87ad017e0f1493c827720fa3fec6c08e091bfe076c0a28011213d02fe02d92bb0e660c6c03a85430a6e355c48a88971b01018602d80750a7e000402f812f00c2355a057c05b0a8614dc8b2807507da14fc000805f04f237d40418223025e36e46ab89c500f60e0c31e4083886e022c04880bf168101d62a3805a80cf016c385861911a23bc2030c9570c79000602d81630a6e150c8b28a0900b614dc0008cef02c636e40b5833500ce)))) (q (q (ReplayFast.packedGroup 6 0x3b443e8015800e082c217859f10ca214499d85be802726fc54580050135004610587af20b10026004800d800e1872004c00d0012199c331865b16662abc027864d01da028404289bf0d8228c424c807500be026c94384cb256e023c4d0400d86ea198c333800907062ccc95b894f009e00a432680a320123aac57e8a2b002603b4516400986e6003430180090b7a0c0c37e80150646004444c884f0a1a040200ac373001a17ec00480151172005c4d081010b7a0c0c37e84cb01660c5a00bc52d1e1226fa00ac373001216f418186fd002900361b9800c802b2264008c0031342132c080400d80120de42de83030dfa03f407689bf09962264400802d00ea25b2004c3790cc60dcc52a802914b5000600081911f2201f400081910c6603b4004808b03d646aa004c001001200f402340098002000c0c88633002e00f402e8009003224b47c3800d010e06f408984270536182c00a400d8002009c00c80250322037407788c2801300242e783b2801300040c8803d002e07e40188009001a0f1c20a894b0182000400180ed01ba19645668a3101561694431884312a246c4048400d80020024039819101da000c0fc83b301d647d4006807f14720354029810b146225447468332801b000400180ed01ba28c4055861d25f2140408280108013000401e80310322000c0989131018200040c881e51dce49a43b781c1032e000c09880dd01da246c00b805d03f2196400d841507ee0edc7c18acd0c2a013432d80910a0210b400680091461006e00080170cb2064406e8427081600ac13a8adb01de232a00bc0010322017401485c700fa000c6b783390cc201048fa8739002a2504898801703ca49a200bc0010672007c05688a5059e00aa00ac03900b644c2006ca6710b229c2004c1970a520242002c005153d001e06e800181020002002c49d155d000603e8075000e005413d92d3002a001c13d800500020a749da80bf001a0024024833f0b9e395c572851d0732019a006c0bf13d9002600a806106960d340cf82a300a1001600a80050a262222000c0070002005403a80ed0006107400d8733078a09ec9668915220d000600380bf002a01d414b80ed00061094211822301ae04bc0008009002e1a0c4e2800d1ab21a9401d401786820a441024009825e088c00e400781da01d401b8043005e005c02b8cfb040a076c02c8017005e00dc02b8205002a010c67d803500c20c6c003829d009609840b48f330f061eb40a280e901e6089c00b802f006e015c1028015008633ec18d803502d23ccc3c187ad1dfe225c66080af0e66000c03080b900661684048806d1309001e00a804300c200241458006801301dc00b802f006e015c1028015015e1ccc03080b900060a64130806306fe16140198021001201ba019c12f01ae00cc4e2862111a5018e00a8057002e00bc03284250002107401b8205006a018405c8063016a01a2031c2c9014a080c07a83a1059a37da02bc043002a018402b8287000f00148838006806b00dc017801700c600d402b84251a7a000202bc035049a0054057873300c2048c01b80430172000c00b85db053e098402b858b04bd015e09780d7029600cc4358986806b00540578733006e005c2ed8283000a00d400a80610b16015a031c205019e031c0008425009724f46784037802a00dc3b781e50c661f8c8a74037844600543198043005e018401b841100960c441a7901100ee038c2134037805e000c93c803700c501a67058dfd0bbe3742032cdef1bd2177c6e54063802a02bc399822326f201840f4832a806f0054319806103ca3b9c9348427061a00da025c015015e018415b841100e6109c1508ee703ca0802021c02f00862b9401a8015000602bc3998b470955010e3198b6b02f2084c013900680770dcc4df9091134100d600a80610172000c00b812f01ae00cc3108d590006005403080b901ae005c09780330c42088c4db8dbb1462005418d80c30d06072c50d402f802a018405c8003002e0f1c211801b0e6600bc04489150446035c01986211b7633c46ac81bb240e05ac18e89608067088c3098082805f005400d87330846018405c8003002e00bc27d83b7000a0994130837f0066054405393788067088c06b814b00be02c42de8621012e490a017c015005e0c3400a8061044100be00a801b0e62108c20f8003002e176c0308063007600cc1da8043027221cc1a8802f006a4a543218069056d010e00a801b0e660fdc9e2804b0ed60a8201dc4230006088c0a588768067018c01d801500361ccc21180610172005c2ed9379006618cc04f804b00ae055415040338006005400d87330e62107c03080b9002e176c05d84711f0e010c1868093065600d401985d906ca32e2031c01500361ccc03080b90006005c2ed927919ae03e4224806507da027201dc01500c200ec188924a8077005403084230246018c150830d0075018e00a8061017227b2021c01500c20c3452f40179462018c02180290006005c06b89db012a1a140148015000602340658b00812b005400d87310e6623fc03085c9128e477c01783db09f60342046c08d13422df433384e2811b0054030820b044e422a00bc0031462018c021802925f2005c046809504164bb459940959342138c32f8b74811b000c00a831b00be0dcc4cf89a10cc6072c8484017802a) (ReplayFast.packedGroup 4 0x36241ba813f1459009e0768003003a005c0b1801300fa28c400f8027136e238405493b0804f042c00f820b004a2b743809088804b082c084806a803f000c4d08ab3003e26fa00ec01300fa001c00e401fa62a0594845401d94622a74545820b211603b4548400b8006002c56740118d4e1a94008401b800e2a2c09f89be802f03b4001801b000e005c971801d13422a2c4df84cb027e43e200ec0070c3a005c57180a90037004c97c4017802e003200cd22b109e141a00bc00306e626848ae8100802703b407f8013001a0dcc00181028027001c0098015a1322a2a009c003002603fc0768015137e268443a84cb22b50056076807d15c6000c518820b027e05b43dc884310ea4aca009c003002e03fc085801300ea0054470811113c60dd44b740178006011407f4015811601f4035809103d64de2009c0750a02004c076807d002e0054518401780fa26fc518800309a6268403e800700f2005c545930f1086218c02a8ea113e9005e00189a122ba43ec02389e28027000c03a800701da004c3428017137e2684557915d1625005e03e8a310416005c08489ea802f001c078401380ea03b400b8501137e01f40038019002628c200cc00309a6268403e8007261e2104421884d10c600648f382f516150066003933b1605005e03e8a3100ea)) (q (ReplayFast.packedGroup 3 0x401180ed00fa28c4105800b15e62b3c54e8add021a04244f9808b01ca0082005cae3001201d402f800701524262004c00f00060014554807500be268400483cb153e0004050802301da196c55984e3137d0026000807500be008c55980ed000626844df801b007d0016014800180ea14040018001008a005a000c0ed0002005c009807d000e000c1bf810b02c601ec00580cd002a001456e8383137d001651884cb00122acc27192870cbe1264002807116650026518816314120092000c07d02c6009c00e831b01da246c0008017002628c407789ff019a007c01580111b0e04fc56e800905ed00ae18d81631236) (q (ReplayFast.packedGroup 1 0x1f400180eb0765000e12a8005000601d4069400381da00340028003000e0cba001c00312a1001e38284cb027e0062002c0050006002403a800700be) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33928 : (runProg 6 (evenMask 217) (s33928,get4 s33928 0) p33928).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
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
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h64 h69 h84 h86 h90 h93 h96 h100 h108 h111 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u47 := (R u111 Z2401 111)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s33928 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3574,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z770,(R Z4986 u96 96),Z770,Z770⟩,⟨(R Z1788 u36 36),Z6074,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2626,(R (R Z7752 u28 28) u116 116),Z2626,Z2626⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3803,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z969,(R Z5302 u86 86),Z969,Z969⟩,⟨(R u7 Z1993 7),Z6498,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2857⟩,⟨⟨(R u65 Z427 65),(R Z4294 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1235,(R Z5416 u90 90),Z1235,Z1235⟩,⟨Z2187,Z6890,Z2187,Z2187⟩,(R u57 Z3031 57)⟩,⟨⟨(R u108 Z581 108),(R Z4794 u90 90),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1558,(R Z5650 u96 96),Z1558,Z1558⟩,⟨(R u111 Z2438 111),(R Z7252 u28 28),(R u111 Z2438 111),(R u111 Z2438 111)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3645,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z806,Z5048,Z806,Z806⟩,⟨(R u100 Z1857 100),Z6170,(R u100 Z1857 100),(R u100 Z1857 100)⟩,Z2667⟩,⟨⟨(R u7 Z315 7),Z3858,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5342 u90 90) u96 96),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R Z2052 u36 36),Z6610,(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z2877⟩,⟨⟨Z467,(R Z4434 u96 96),Z467,Z467⟩,⟨Z1355,Z5478,Z1355,Z1355⟩,⟨(R u111 Z2228 111),Z6941,(R u111 Z2228 111),(R u111 Z2228 111)⟩,(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,⟨⟨(R Z625 u29 29),(R Z4834 u96 96),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1614,Z5777,Z1614,Z1614⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z7406,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3707,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z849 65),(R Z5211 u86 86),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1911,Z6306,Z1911,Z1911⟩,Z2761⟩,⟨⟨(R u7 Z336 7),(R Z3911 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1129,(R Z5373 u90 90),Z1129,Z1129⟩,⟨(R u100 Z2074 100),(R Z6738 u28 28),(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R Z2925 u116 116)⟩,⟨⟨Z509,Z4610,Z509,Z509⟩,⟨Z1381,(R Z5611 u96 96),Z1381,Z1381⟩,⟨(R u108 (R u100 Z2283 100) 108),(R Z7058 u28 28),(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z680,Z4884,Z680,Z680⟩,⟨(R u65 Z1703 65),Z5844,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2518 57),Z7463,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3443⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3758,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z917,(R Z5259 u86 86),Z917,Z917⟩,⟨Z1959,(R Z6394 u116 116),Z1959,Z1959⟩,Z2829⟩,⟨⟨(R u71 Z368 71),(R Z4070 u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1169 71),(R Z5393 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2123 121),Z6795,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2956 121)⟩,⟨⟨Z545,Z4742,Z545,Z545⟩,⟨(R u93 Z1484 93),(R Z5629 u96 96),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u126 Z2380 126),Z7189,(R u126 Z2380 126),(R u126 Z2380 126)⟩,(R u126 Z3301 126)⟩,⟨⟨(R u7 Z719 7),(R Z4937 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1746,Z5986,Z1746,Z1746⟩,⟨(R (R Z2581 u54 54) u58 58),(R (R Z7595 u28 28) u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3611,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z776,Z5015,Z776,Z776⟩,⟨(R u100 Z1793 100),Z6102,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2652,(R Z7762 u28 28),Z2652,Z2652⟩⟩,⟨⟨Z270,Z3821,Z270,Z270⟩,⟨(R u84 Z1001 84),(R Z5310 u86 86),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u111 (R u71 Z2012 71) 111),Z6514,(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,Z2862⟩,⟨⟨Z436,(R Z4318 u96 96),Z436,Z436⟩,⟨(R u57 Z1251 57),(R Z5435 u96 96),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2213 u44 44),Z6894,(R Z2213 u44 44),(R Z2213 u44 44)⟩,(R u121 Z3045 121)⟩,⟨⟨(R u108 Z587 108),(R Z4800 u96 96),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R Z1577 u29 29),Z5738,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R u111 Z2443 111),Z7264,(R u111 Z2443 111),(R u111 Z2443 111)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3661,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z810 u96 96),(R (R Z5197 u86 86) u90 90),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1871,Z6190,Z1871,Z1871⟩,(R (R Z2689 u20 20) u36 36)⟩,⟨⟨(R u71 Z320 71),Z3862,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u93 Z1060 93),(R (R Z5346 u90 90) u96 96),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u100 Z2057 100),Z6650,(R u100 Z2057 100),(R u100 Z2057 100)⟩,Z2888⟩,⟨⟨Z484,(R Z4451 u96 96),Z484,Z484⟩,⟨(R Z1365 u28 28),Z5497,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u111 Z2234 111),(R Z6990 u116 116),(R u111 Z2234 111),(R u111 Z2234 111)⟩,(R u108 Z3103 108)⟩,⟨⟨Z632,Z4853,Z632,Z632⟩,⟨(R u1 Z1663 1),Z5786,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u111 Z2482 111),Z7415,(R u111 Z2482 111),(R u111 Z2482 111)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3713,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z856 65),(R Z5220 u86 86),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1921 u69 69),Z6326,(R Z1921 u69 69),(R Z1921 u69 69)⟩,(R Z2769 u125 125)⟩,⟨⟨(R u7 Z340 7),(R Z3986 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1139 7),(R Z5377 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2083,Z6749,Z2083,Z2083⟩,(R Z2929 u116 116)⟩,⟨⟨Z518,Z4630,Z518,Z518⟩,⟨Z1387,(R Z5615 u96 96),Z1387,Z1387⟩,⟨(R u108 Z2291 108),Z7075,(R u108 Z2291 108),(R u108 Z2291 108)⟩,(R u111 Z3243 111)⟩,⟨⟨Z693,Z4891,Z693,Z693⟩,⟨Z1720,Z5861,Z1720,Z1720⟩,⟨(R u121 Z2538 121),(R Z7510 u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3469⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3763,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z940 u20 20),(R Z5269 u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1969,Z6414,Z1969,Z1969⟩,Z2840⟩,⟨⟨Z387,(R (R Z4202 u86 86) u96 96),Z387,Z387⟩,⟨(R u71 Z1175 71),(R Z5398 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2131,Z6813,Z2131,Z2131⟩,(R u121 Z2963 121)⟩,⟨⟨Z551,Z4750,Z551,Z551⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5635 u96 96),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R u126 Z2390 126),(R Z7200 u116 116),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3317⟩,⟨⟨(R u71 Z739 71),(R Z4945 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1752 100),Z6002,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2596,(R Z7689 u28 28),Z2596,Z2596⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3619,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z782,Z5023,Z782,Z782⟩,⟨Z1817,Z6126,Z1817,Z1817⟩,Z2658⟩,⟨⟨(R Z295 u69 69),Z3827,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u84 Z1008 84),(R Z5318 u90 90),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u71 Z2019 71),(R Z6538 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2866⟩,⟨⟨Z453,Z4346,Z453,Z453⟩,⟨(R u121 Z1277 121),(R Z5439 u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2217 108),Z6900,(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R u121 Z3055 121)⟩,⟨⟨(R u108 Z591 108),Z4807,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R u93 Z1592 93),Z5745,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u111 Z2449 111),(R Z7297 u28 28),(R u111 Z2449 111),(R u111 Z2449 111)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3672,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z819 1),(R (R Z5201 u86 86) u90 90),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1893,Z6214,Z1893,Z1893⟩,Z2735⟩,⟨⟨(R u71 Z328 71),Z3868,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1077,(R (R Z5350 u90 90) u96 96),Z1077,Z1077⟩,⟨(R u100 Z2062 100),Z6686,(R u100 Z2062 100),(R u100 Z2062 100)⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨(R Z490 u90 90),Z4562,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1372,Z5506,Z1372,Z1372⟩,⟨(R u108 Z2272 108),Z7040,(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R u126 Z3201 126)⟩,⟨⟨Z652,Z4862,Z652,Z652⟩,⟨(R u1 Z1672 1),Z5802,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u111 Z2488 111),Z7422,(R u111 Z2488 111),(R u111 Z2488 111)⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3719,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z873,(R (R Z5239 u86 86) u96 96),Z873,Z873⟩,⟨Z1928,Z6350,Z1928,Z1928⟩,(R u126 Z2806 126)⟩,⟨⟨(R u7 Z344 7),Z4014,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1146 7),(R Z5383 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2093 57),Z6757,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u57 Z2945 57)⟩,⟨⟨Z529,Z4666,Z529,Z529⟩,⟨Z1391,(R Z5619 u96 96),Z1391,Z1391⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z7084,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,(R u111 Z3247 111)⟩,⟨⟨(R Z702 u94 94),Z4897,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1735 u36 36),Z5872,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u121 Z2547 121),(R Z7530 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3475⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3780,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z944 84),(R Z5276 u86 86),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1974,Z6430,Z1974,Z1974⟩,Z2848⟩,⟨⟨(R u1 Z398 1),(R Z4254 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1197,(R Z5406 u90 90),Z1197,Z1197⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R Z6846 u28 28) u116 116),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4778 u86 86),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5641 u96 96),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u111 Z2428 111),(R Z7205 u28 28),(R u111 Z2428 111),(R u111 Z2428 111)⟩,Z3323⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R Z4950 u90 90),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1756,Z6026,Z1756,Z1756⟩,⟨(R Z2610 u116 116),(R Z7733 u28 28),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3635,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z795,Z5039,Z795,Z795⟩,⟨(R u108 (R u100 Z1849 100) 108),Z6142,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,(R Z2662 u116 116)⟩,⟨⟨(R u7 Z304 7),Z3835,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5324 u90 90),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z2030,(R (R Z6562 u28 28) u116 116),Z2030,Z2030⟩,Z2873⟩,⟨⟨Z459,Z4362,Z459,Z459⟩,⟨(R (R Z1312 u28 28) u58 58),Z5462,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u111 (R u108 Z2222 108) 111),(R Z6915 u116 116),(R u111 (R u108 Z2222 108) 111),(R u111 (R u108 Z2222 108) 111)⟩,(R u121 Z3059 121)⟩,⟨⟨(R Z620 u29 29),(R Z4829 u96 96),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1598,Z5762,Z1598,Z1598⟩,⟨(R u111 Z2453 111),(R (R Z7360 u28 28) u116 116),(R u111 Z2453 111),(R u111 Z2453 111)⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3691,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z840 65),(R (R Z5205 u86 86) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1900,Z6250,Z1900,Z1900⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨(R u71 Z332 71),Z3882,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1082,(R Z5367 u90 90),Z1082,Z1082⟩,⟨Z2070,Z6719,Z2070,Z2070⟩,Z2913⟩,⟨⟨Z497,Z4590,Z497,Z497⟩,⟨Z1376,(R Z5607 u96 96),Z1376,Z1376⟩,⟨(R u108 (R u100 Z2277 100) 108),Z7046,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,(R u126 Z3207 126)⟩,⟨⟨Z663,Z4870,Z663,Z663⟩,⟨(R u65 Z1695 65),Z5823,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u108 Z2499 108),(R Z7448 u28 28),(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z3433⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3737,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z887 u20 20),(R (R Z5243 u86 86) u96 96),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6366,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R Z2821 u86 86)⟩,⟨⟨(R u71 Z364 71),Z4038,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1161 71),(R Z5387 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2115 121),Z6784,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z2951 121)⟩,⟨⟨Z540,(R Z4735 u90 90),Z540,Z540⟩,⟨(R u84 Z1429 84),(R Z5624 u96 96),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u111 Z2334 111),(R (R Z7135 u28 28) u116 116),(R u111 Z2334 111),(R u111 Z2334 111)⟩,(R Z3259 u125 125)⟩,⟨⟨(R u7 Z707 7),(R (R Z4924 u86 86) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1740 100),Z5966,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2556,(R Z7589 u28 28),Z2556,Z2556⟩,Z3495⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z3793,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u84 Z950 84),(R Z5288 u86 86),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u7 Z1981 7),(R Z6454 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2853⟩,⟨⟨(R u65 Z418 65),(R Z4274 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1207 u20 20),(R Z5411 u90 90),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u108 Z2166 108),Z6886,(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R u57 Z3021 57)⟩,⟨⟨Z577,(R Z4788 u90 90),Z577,Z577⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5645 u96 96),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u111 Z2433 111),Z7227,(R u111 Z2433 111),(R u111 Z2433 111)⟩,Z3333⟩,⟨⟨Z758,(R Z4981 u96 96),Z758,Z758⟩,⟨Z1765,Z6046,Z1765,Z1765⟩,⟨Z2619,(R Z7743 u28 28),Z2619,Z2619⟩,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3575,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z771,(R Z4988 u96 96),Z771,Z771⟩,⟨(R Z1789 u36 36),Z6082,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2632,(R Z7753 u28 28),Z2632,Z2632⟩⟩,⟨⟨Z247,Z3805,Z247,Z247⟩,⟨(R u84 Z997 84),(R Z5304 u86 86),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1996 7),Z6502,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2858⟩,⟨⟨(R u65 Z428 65),(R Z4295 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1239 57),(R Z5432 u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2189,(R Z6891 u28 28),Z2189,Z2189⟩,(R u57 Z3032 57)⟩,⟨⟨(R u108 Z582 108),(R Z4795 u90 90),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1560,(R Z5651 u96 96),Z1560,Z1560⟩,⟨(R u111 Z2439 111),(R (R Z7255 u28 28) u116 116),(R u111 Z2439 111),(R u111 Z2439 111)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3647,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z807 u96 96),Z5050,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z6174,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,Z2668⟩,⟨⟨(R u7 Z316 7),Z3859,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1023,(R (R Z5343 u90 90) u96 96),Z1023,Z1023⟩,⟨(R Z2053 u36 36),(R Z6622 u116 116),(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z2878⟩,⟨⟨Z473,(R Z4438 u96 96),Z473,Z473⟩,⟨Z1358,Z5482,Z1358,Z1358⟩,⟨Z2230,(R Z6957 u116 116),Z2230,Z2230⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u93 Z628 93),(R Z4835 u96 96),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u30 Z1620 30),Z5778,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R (R (R Z2479 u44 44) u47 47) u64 64),(R Z7409 u116 116),(R (R (R Z2479 u44 44) u47 47) u64 64),(R (R (R Z2479 u44 44) u47 47) u64 64)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3708,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z851 65),(R Z5212 u86 86),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1914,(R Z6310 u28 28),Z1914,Z1914⟩,Z2764⟩,⟨⟨(R u7 Z337 7),Z3915,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1132 7),(R Z5374 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u100 Z2075 100),Z6739,(R u100 Z2075 100),(R u100 Z2075 100)⟩,(R Z2926 u116 116)⟩,⟨⟨Z512,Z4614,Z512,Z512⟩,⟨Z1384,(R Z5612 u96 96),Z1384,Z1384⟩,⟨(R u108 (R u100 Z2285 100) 108),Z7069,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,(R (R (R Z3234 u47 47) u61 61) u64 64)⟩,⟨⟨Z683,Z4886,Z683,Z683⟩,⟨(R u65 Z1704 65),Z5854,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2521 57),Z7469,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3445⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3759,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z930,(R Z5260 u86 86),Z930,Z930⟩,⟨Z1960,Z6398,Z1960,Z1960⟩,Z2830⟩,⟨⟨(R u71 Z369 71),(R (R Z4189 u86 86) u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1171 71),(R Z5394 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2125 121),(R Z6796 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2957 121)⟩,⟨⟨Z546,Z4745,Z546,Z546⟩,⟨(R u93 Z1485 93),(R Z5631 u96 96),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u126 Z2382 126),(R Z7192 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u7 Z722 7),(R (R Z4939 u90 90) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1749 100),(R Z5990 u28 28),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7596 u28 28),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3613,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z777,Z5016,Z777,Z777⟩,⟨(R u100 Z1794 100),Z6110,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2655,(R (R Z7768 u28 28) u116 116),Z2655,Z2655⟩⟩,⟨⟨Z288,Z3823,Z288,Z288⟩,⟨(R u84 Z1002 84),(R (R Z5314 u90 90) u96 96),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u71 Z2013 71),(R Z6526 u116 116),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2863⟩,⟨⟨Z440,Z4330,Z440,Z440⟩,⟨(R Z1256 u29 29),(R Z5436 u96 96),(R Z1256 u29 29),(R Z1256 u29 29)⟩,⟨(R (R Z2214 u44 44) u47 47),Z6895,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u108 Z588 108),Z4802,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1578,Z5740,Z1578,Z1578⟩,⟨(R u111 Z2444 111),Z7277,(R u111 Z2444 111),(R u111 Z2444 111)⟩,Z3357⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3663,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z811,(R (R Z5198 u86 86) u90 90),Z811,Z811⟩,⟨Z1879,(R Z6194 u28 28),Z1879,Z1879⟩,(R (R Z2690 u20 20) u36 36)⟩,⟨⟨(R u71 Z321 71),Z3863,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u93 Z1064 93),(R (R Z5347 u90 90) u96 96),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2058,Z6654,Z2058,Z2058⟩,Z2897⟩,⟨⟨(R Z487 u90 90),(R Z4462 u96 96),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1368,Z5498,Z1368,Z1368⟩,⟨(R u108 Z2269 108),(R (R Z6999 u28 28) u116 116),(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u108 Z3116 108)⟩,⟨⟨(R u93 Z635 93),Z4854,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u1 Z1666 1),Z5790,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u111 (R u108 Z2485 108) 111),Z7416,(R u111 (R u108 Z2485 108) 111),(R u111 (R u108 Z2485 108) 111)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3715,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z859,(R (R Z5236 u86 86) u96 96),Z859,Z859⟩,⟨(R Z1923 u69 69),Z6330,(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R Z2770 u125 125)⟩,⟨⟨(R u7 Z341 7),Z3990,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1141 7),(R Z5379 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2086 57),Z6751,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z2930 u116 116)⟩,⟨⟨Z519,Z4654,Z519,Z519⟩,⟨Z1388,(R Z5616 u96 96),Z1388,Z1388⟩,⟨Z2295,Z7077,Z2295,Z2295⟩,Z3244⟩,⟨⟨Z696,Z4892,Z696,Z696⟩,⟨Z1729,Z5862,Z1729,Z1729⟩,⟨(R u121 Z2541 121),(R Z7512 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3470⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3775,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z941 u20 20),(R Z5273 u86 86),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1971,Z6418,Z1971,Z1971⟩,Z2842⟩,⟨⟨(R u1 Z389 1),(R (R Z4203 u86 86) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1177,(R Z5400 u90 90),Z1177,Z1177⟩,⟨Z2136,Z6818,Z2136,Z2136⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z557,(R (R Z4768 u86 86) u90 90),Z557,Z557⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5637 u96 96),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R u126 Z2391 126),Z7201,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3318⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R Z4946 u90 90),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨(R u100 Z1753 100),Z6006,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2605,(R Z7690 u28 28),Z2605,Z2605⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3620,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z783,Z5026,Z783,Z783⟩,⟨(R u100 Z1845 100),(R Z6130 u28 28),(R u100 Z1845 100),(R u100 Z1845 100)⟩,Z2659⟩,⟨⟨(R (R Z296 u69 69) u86 86),Z3829,(R (R Z296 u69 69) u86 86),(R (R Z296 u69 69) u86 86)⟩,⟨(R u84 Z1010 84),(R Z5321 u90 90),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u111 (R u71 Z2021 71) 111),(R Z6542 u28 28),(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,Z2868⟩,⟨⟨Z454,Z4350,Z454,Z454⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5440 u96 96),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u108 Z2219 108),Z6903,(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R u121 Z3056 121)⟩,⟨⟨(R u108 Z592 108),Z4810,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R u93 Z1594 93),Z5750,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u111 Z2450 111),Z7302,(R u111 Z2450 111),(R u111 Z2450 111)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3675,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z823 1),(R (R Z5202 u86 86) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1894,(R Z6226 u116 116),Z1894,Z1894⟩,(R (R Z2740 u54 54) u61 61)⟩,⟨⟨(R u71 Z329 71),Z3875,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u30 Z1078 30),(R (R Z5351 u90 90) u96 96),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u100 Z2067 100),(R Z6710 u116 116),(R u100 Z2067 100),(R u100 Z2067 100)⟩,Z2907⟩,⟨⟨(R Z491 u90 90),Z4570,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1373,(R Z5600 u96 96),Z1373,Z1373⟩,⟨(R u108 (R u100 Z2273 100) 108),Z7042,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,(R u126 Z3202 126)⟩,⟨⟨Z653,Z4863,Z653,Z653⟩,⟨(R u65 Z1689 65),Z5804,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u111 Z2489 111),(R Z7434 u28 28),(R u111 Z2489 111),(R u111 Z2489 111)⟩,Z3427⟩⟩,⟨⟨⟨Z87,Z3722,Z87,Z87⟩,⟨Z882,(R (R Z5240 u86 86) u96 96),Z882,Z882⟩,⟨Z1931,Z6354,Z1931,Z1931⟩,(R u126 Z2809 126)⟩,⟨⟨(R u71 Z361 71),Z4018,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1148 7),(R Z5384 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2095 57),(R Z6762 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2947 57)⟩,⟨⟨Z531,Z4702,Z531,Z531⟩,⟨Z1392,(R Z5620 u96 96),Z1392,Z1392⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7097 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,(R u111 Z3254 111)⟩,⟨⟨(R Z703 u94 94),Z4899,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1736 u36 36),Z5954,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u121 Z2548 121),(R Z7568 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3488⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3782,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z945 84),(R Z5277 u86 86),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1975,(R Z6442 u116 116),Z1975,Z1975⟩,Z2849⟩,⟨⟨(R u1 Z401 1),(R (R Z4261 u90 90) u96 96),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1203 u20 20),(R Z5407 u90 90),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2160 u44 44) u58 58),Z6851,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,Z3018⟩,⟨⟨Z573,(R Z4782 u86 86),Z573,Z573⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5642 u96 96),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u111 Z2429 111),Z7208,(R u111 Z2429 111),(R u111 Z2429 111)⟩,Z3326⟩,⟨⟨(R u71 Z748 71),(R Z4951 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1757,Z6030,Z1757,Z1757⟩,⟨Z2611,(R Z7734 u28 28),Z2611,Z2611⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3641,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z797,Z5041,Z797,Z797⟩,⟨(R u100 Z1851 100),Z6150,(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R Z2663 u116 116)⟩,⟨⟨(R u7 Z305 7),Z3837,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5325 u90 90),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z2038,(R Z6566 u28 28),Z2038,Z2038⟩,Z2874⟩,⟨⟨Z460,Z4366,Z460,Z460⟩,⟨Z1341,Z5467,Z1341,Z1341⟩,⟨(R u108 Z2223 108),(R Z6922 u28 28),(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R u121 Z3060 121)⟩,⟨⟨Z621,(R Z4831 u96 96),Z621,Z621⟩,⟨(R Z1604 u96 96),Z5766,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2454,Z7398,Z2454,Z2454⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3692,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z843 65),(R (R Z5206 u86 86) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1902,(R Z6286 u116 116),Z1902,Z1902⟩,Z2748⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3883,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u30 Z1087 30),(R Z5370 u90 90),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2071,Z6720,Z2071,Z2071⟩,Z2914⟩,⟨⟨Z499,Z4594,Z499,Z499⟩,⟨Z1377,(R Z5608 u96 96),Z1377,Z1377⟩,⟨(R u108 Z2278 108),Z7047,(R u108 Z2278 108),(R u108 Z2278 108)⟩,(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩,⟨⟨(R u30 Z664 30),Z4871,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u65 Z1698 65),Z5825,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2507,(R (R Z7451 u28 28) u116 116),Z2507,Z2507⟩,Z3437⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3738,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z894 84),(R (R Z5244 u86 86) u96 96),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1951,Z6370,Z1951,Z1951⟩,Z2825⟩,⟨⟨(R u71 Z365 71),Z4042,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1163 71),(R Z5388 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2117 121),Z6786,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z2952 121)⟩,⟨⟨Z541,Z4736,Z541,Z541⟩,⟨Z1430,(R Z5626 u96 96),Z1430,Z1430⟩,⟨(R u111 Z2336 111),Z7140,(R u111 Z2336 111),(R u111 Z2336 111)⟩,(R u126 Z3291 126)⟩,⟨⟨(R u7 Z710 7),(R Z4927 u86 86),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1741 100),Z5970,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2560,(R Z7590 u28 28),Z2560,Z2560⟩,Z3498⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3794,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z952 84),(R Z5289 u86 86),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1984 7),Z6466,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2854⟩,⟨⟨(R u65 Z421 65),(R Z4278 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1215 84),(R Z5412 u90 90),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2171,Z6887,Z2171,Z2171⟩,(R u57 Z3022 57)⟩,⟨⟨Z578,(R Z4789 u90 90),Z578,Z578⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5646 u96 96),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u111 Z2434 111),Z7241,(R u111 Z2434 111),(R u111 Z2434 111)⟩,Z3335⟩,⟨⟨Z764,(R Z4982 u96 96),Z764,Z764⟩,⟨Z1779,Z6054,Z1779,Z1779⟩,⟨Z2620,(R (R Z7746 u28 28) u116 116),Z2620,Z2620⟩,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3579,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z774,(R Z4989 u96 96),Z774,Z774⟩,⟨(R Z1790 u36 36),(R Z6094 u116 116),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2635,(R (R Z7757 u28 28) u116 116),Z2635,Z2635⟩⟩,⟨⟨Z268,Z3806,Z268,Z268⟩,⟨(R u84 Z998 84),(R Z5305 u86 86),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u71 Z2007 71),Z6506,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2859⟩,⟨⟨(R u65 Z430 65),(R Z4306 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1244 57),(R Z5433 u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2210 u44 44) u47 47),Z6892,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,(R u57 Z3033 57)⟩,⟨⟨Z584,(R Z4796 u90 90),Z584,Z584⟩,⟨Z1572,(R Z5652 u96 96),Z1572,Z1572⟩,⟨(R u111 Z2440 111),Z7260,(R u111 Z2440 111),(R u111 Z2440 111)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3649,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z808 u96 96),(R (R Z5193 u86 86) u90 90),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u108 (R u100 Z1862 100) 108),Z6178,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,Z2671⟩,⟨⟨(R u7 Z317 7),Z3860,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1044 u29 29),(R (R Z5344 u90 90) u96 96),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z2055 u36 36),Z6634,(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z2884⟩,⟨⟨Z477,(R Z4442 u96 96),Z477,Z477⟩,⟨Z1361,Z5494,Z1361,Z1361⟩,⟨(R u111 Z2232 111),(R Z6961 u28 28),(R u111 Z2232 111),(R u111 Z2232 111)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z629,(R Z4836 u96 96),Z629,Z629⟩,⟨(R (R Z1631 u28 28) u64 64),Z5780,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z7412,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3710,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z853 65),(R Z5214 u86 86),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1919 u69 69),Z6318,(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R Z2766 u125 125)⟩,⟨⟨(R u7 Z338 7),Z3935,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1135 7),(R Z5375 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2076,Z6741,Z2076,Z2076⟩,(R Z2927 u116 116)⟩,⟨⟨Z514,Z4618,Z514,Z514⟩,⟨Z1385,(R Z5613 u96 96),Z1385,Z1385⟩,⟨(R u108 (R u100 Z2286 100) 108),(R Z7072 u28 28),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,(R (R (R Z3235 u47 47) u61 61) u64 64)⟩,⟨⟨Z689,Z4888,Z689,Z689⟩,⟨Z1706,Z5856,Z1706,Z1706⟩,⟨(R u57 Z2522 57),Z7474,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3446⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3760,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z935,(R Z5267 u86 86),Z935,Z935⟩,⟨Z1963,Z6406,Z1963,Z1963⟩,Z2832⟩,⟨⟨(R u71 Z370 71),(R (R Z4190 u86 86) u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1172 71),(R Z5395 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2126 121),(R Z6808 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2961 121)⟩,⟨⟨Z547,Z4746,Z547,Z547⟩,⟨(R u93 Z1487 93),(R Z5632 u96 96),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u126 Z2384 126),Z7193,(R u126 Z2384 126),(R u126 Z2384 126)⟩,(R u126 Z3304 126)⟩,⟨⟨(R u71 Z733 71),(R Z4942 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1750 100),Z5994,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7641 u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3616,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z779,Z5018,Z779,Z779⟩,⟨(R u100 Z1797 100),Z6114,(R u100 Z1797 100),(R u100 Z1797 100)⟩,Z2656⟩,⟨⟨Z291,Z3824,Z291,Z291⟩,⟨(R u84 Z1004 84),(R Z5316 u90 90),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u71 Z2016 71),Z6530,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2864⟩,⟨⟨Z443,Z4334,Z443,Z443⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5437 u96 96),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R Z2215 u47 47),Z6896,(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R u121 Z3047 121)⟩,⟨⟨Z589,Z4803,Z589,Z589⟩,⟨(R u93 Z1590 93),Z5741,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u111 Z2446 111),(R Z7285 u116 116),(R u111 Z2446 111),(R u111 Z2446 111)⟩,Z3359⟩⟩,⟨⟨⟨Z35,Z3665,Z35,Z35⟩,⟨(R u1 Z814 1),(R (R Z5199 u86 86) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1885,Z6202,Z1885,Z1885⟩,(R (R Z2691 u20 20) u36 36)⟩,⟨⟨(R u71 Z322 71),Z3864,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u93 Z1067 93),(R (R Z5348 u90 90) u96 96),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2059,(R Z6666 u116 116),Z2059,Z2059⟩,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨Z488,(R Z4466 u96 96),Z488,Z488⟩,⟨Z1369,Z5500,Z1369,Z1369⟩,⟨(R u108 (R u100 Z2270 100) 108),Z7037,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,(R Z3119 u116 116)⟩,⟨⟨(R u93 Z644 93),Z4857,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u1 Z1668 1),Z5793,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u111 (R u108 Z2486 108) 111),Z7417,(R u111 (R u108 Z2486 108) 111),(R u111 (R u108 Z2486 108) 111)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3716,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z864,(R (R Z5237 u86 86) u96 96),Z864,Z864⟩,⟨Z1924,(R Z6342 u116 116),Z1924,Z1924⟩,(R u126 Z2800 126)⟩,⟨⟨(R u7 Z342 7),(R Z3998 u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1143 7),(R Z5380 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2089 57),(R Z6754 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z2939 57)⟩,⟨⟨Z522,Z4658,Z522,Z522⟩,⟨Z1389,(R Z5617 u96 96),Z1389,Z1389⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),(R Z7080 u116 116),(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,(R u111 Z3245 111)⟩,⟨⟨(R Z699 u94 94),Z4893,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1732,Z5867,Z1732,Z1732⟩,⟨(R u121 Z2542 121),(R Z7520 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3471⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3776,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z942 u20 20),(R Z5274 u86 86),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1972,Z6422,Z1972,Z1972⟩,Z2843⟩,⟨⟨(R u1 Z392 1),(R Z4222 u86 86),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1182,(R Z5403 u90 90),Z1182,Z1182⟩,⟨Z2145,(R Z6840 u28 28),Z2145,Z2145⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z4771 u86 86) u96 96),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5638 u96 96),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u126 Z2393 126),Z7203,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3319⟩,⟨⟨(R u71 Z742 71),(R Z4947 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1754 100),Z6010,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R Z2607 u116 116),(R Z7692 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3632,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z785,Z5036,Z785,Z785⟩,⟨(R u108 (R u100 Z1846 100) 108),Z6134,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,(R Z2660 u116 116)⟩,⟨⟨(R (R Z297 u69 69) u86 86),Z3830,(R (R Z297 u69 69) u86 86),(R (R Z297 u69 69) u86 86)⟩,⟨(R u84 Z1013 84),(R Z5322 u90 90),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u71 Z2022 71),(R Z6546 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2869⟩,⟨⟨Z455,Z4358,Z455,Z455⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5441 u96 96),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u111 (R u108 Z2220 108) 111),Z6905,(R u111 (R u108 Z2220 108) 111),(R u111 (R u108 Z2220 108) 111)⟩,(R u121 Z3057 121)⟩,⟨⟨Z593,(R Z4827 u96 96),Z593,Z593⟩,⟨(R u93 Z1595 93),Z5755,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u111 Z2451 111),(R Z7322 u28 28),(R u111 Z2451 111),(R u111 Z2451 111)⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3689,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z825 1),(R (R Z5203 u86 86) u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1897,Z6230,Z1897,Z1897⟩,(R (R Z2741 u54 54) u61 61)⟩,⟨⟨(R u71 Z330 71),Z3880,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1079,(R Z5363 u90 90),Z1079,Z1079⟩,⟨(R u100 Z2068 100),Z6713,(R u100 Z2068 100),(R u100 Z2068 100)⟩,Z2908⟩,⟨⟨(R Z492 u90 90),Z4582,(R Z492 u90 90),(R Z492 u90 90)⟩,⟨Z1374,(R Z5602 u96 96),Z1374,Z1374⟩,⟨(R u108 Z2275 108),(R Z7043 u28 28),(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u126 Z3204 126)⟩,⟨⟨Z654,Z4865,Z654,Z654⟩,⟨(R u65 Z1692 65),Z5808,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u111 Z2490 111),(R Z7445 u28 28),(R u111 Z2490 111),(R u111 Z2490 111)⟩,Z3428⟩⟩,⟨⟨⟨Z88,Z3733,Z88,Z88⟩,⟨Z883,(R (R Z5241 u86 86) u96 96),Z883,Z883⟩,⟨Z1937,Z6358,Z1937,Z1937⟩,(R u126 Z2812 126)⟩,⟨⟨(R u71 Z362 71),Z4026,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1149 7),(R Z5385 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2099 57),Z6780,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z535,Z4706,Z535,Z535⟩,⟨Z1393,(R Z5621 u96 96),Z1393,Z1393⟩,⟨(R u111 Z2323 111),Z7107,(R u111 Z2323 111),(R u111 Z2323 111)⟩,(R u111 Z3256 111)⟩,⟨⟨(R Z704 u94 94),Z4901,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1738 u36 36),Z5958,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u121 Z2550 121),(R Z7578 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3489⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3784,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u84 Z947 84),(R Z5279 u86 86),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1976,Z6446,Z1976,Z1976⟩,Z2850⟩,⟨⟨(R u1 Z404 1),(R (R Z4262 u90 90) u96 96),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1205 u20 20),(R Z5409 u90 90),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6884,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u57 Z3019 57)⟩,⟨⟨Z574,(R Z4784 u90 90),Z574,Z574⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5643 u96 96),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u111 Z2430 111),(R Z7213 u116 116),(R u111 Z2430 111),(R u111 Z2430 111)⟩,Z3327⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R Z4953 u96 96),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1758,Z6034,Z1758,Z1758⟩,⟨(R Z2612 u116 116),(R Z7736 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3642,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z799,Z5042,Z799,Z799⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z6162 u116 116),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,(R Z2664 u116 116)⟩,⟨⟨(R u7 Z306 7),Z3840,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5326 u90 90),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z2044,(R Z6594 u116 116),Z2044,Z2044⟩,Z2875⟩,⟨⟨Z461,(R Z4425 u96 96),Z461,Z461⟩,⟨Z1352,Z5470,Z1352,Z1352⟩,⟨(R u108 Z2224 108),Z6933,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3069⟩,⟨⟨(R Z623 u29 29),(R Z4832 u96 96),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R u30 Z1608 30),Z5774,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64),(R Z7401 u28 28),(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64),(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64)⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3694,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z845 65),(R (R Z5207 u86 86) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1903,Z6294,Z1903,Z1903⟩,Z2757⟩,⟨⟨Z334,Z3884,Z334,Z334⟩,⟨Z1088,(R Z5371 u90 90),Z1088,Z1088⟩,⟨Z2072,Z6731,Z2072,Z2072⟩,Z2920⟩,⟨⟨Z500,Z4598,Z500,Z500⟩,⟨Z1378,(R Z5609 u96 96),Z1378,Z1378⟩,⟨(R u108 (R u100 Z2279 100) 108),Z7048,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,Z3211⟩,⟨⟨(R u30 Z666 30),Z4881,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u65 Z1700 65),Z5838,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2509 57),(R Z7452 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3439⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3739,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z906 84),(R (R Z5245 u86 86) u96 96),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1954,Z6374,Z1954,Z1954⟩,Z2826⟩,⟨⟨(R u71 Z366 71),Z4046,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1165 71),(R Z5389 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2119 121),(R Z6791 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2953 121)⟩,⟨⟨Z543,(R Z4738 u96 96),Z543,Z543⟩,⟨(R u84 Z1440 84),(R Z5627 u96 96),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R Z2346 u125 125),Z7158,(R Z2346 u125 125),(R Z2346 u125 125)⟩,(R u126 Z3292 126)⟩,⟨⟨(R u7 Z713 7),(R Z4932 u86 86),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1743,Z5974,Z1743,Z1743⟩,⟨Z2570,(R Z7591 u28 28),Z2570,Z2570⟩,Z3500⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3799,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z958,(R Z5291 u86 86),Z958,Z958⟩,⟨(R u7 Z1987 7),(R Z6486 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2855⟩,⟨⟨(R u65 Z422 65),(R Z4282 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1227 84),(R Z5413 u90 90),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u108 Z2175 108),Z6888,(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u108 Z579 108),(R Z4790 u90 90),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5647 u96 96),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u111 Z2435 111),(R Z7249 u28 28),(R u111 Z2435 111),(R u111 Z2435 111)⟩,Z3337⟩,⟨⟨Z765,(R Z4983 u96 96),Z765,Z765⟩,⟨Z1782,Z6058,Z1782,Z1782⟩,⟨Z2623,(R Z7747 u28 28),Z2623,Z2623⟩,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3609,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z775,(R Z4990 u96 96),Z775,Z775⟩,⟨Z1791,Z6098,Z1791,Z1791⟩,⟨Z2651,(R (R Z7761 u28 28) u116 116),Z2651,Z2651⟩⟩,⟨⟨Z269,Z3818,Z269,Z269⟩,⟨(R u84 Z999 84),(R Z5306 u86 86),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u71 Z2010 71),Z6510,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2860⟩,⟨⟨(R u65 Z431 65),(R Z4310 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1250 57),(R Z5434 u96 96),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2212 u44 44) u47 47),Z6893,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u108 Z585 108),(R Z4798 u90 90),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R Z1574 u29 29),Z5723,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u111 Z2441 111),(R Z7263 u116 116),(R u111 Z2441 111),(R u111 Z2441 111)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3651,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z809 u96 96),(R (R (R Z5195 u86 86) u90 90) u96 96),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R (R u100 Z1867 100) u116 116),Z6182,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,Z2677⟩,⟨⟨(R u71 Z319 71),Z3861,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1046,(R (R Z5345 u90 90) u96 96),Z1046,Z1046⟩,⟨(R Z2056 u36 36),(R Z6646 u116 116),(R Z2056 u36 36),(R Z2056 u36 36)⟩,Z2885⟩,⟨⟨Z479,(R Z4450 u96 96),Z479,Z479⟩,⟨(R Z1364 u28 28),Z5496,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u111 Z2233 111),(R Z6980 u116 116),(R u111 Z2233 111),(R u111 Z2233 111)⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u93 Z631 93),(R Z4837 u96 96),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1659,Z5781,Z1659,Z1659⟩,⟨(R u111 (R u108 Z2481 108) 111),(R Z7413 u28 28),(R u111 (R u108 Z2481 108) 111),(R u111 (R u108 Z2481 108) 111)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3712,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z854 65),(R Z5217 u86 86),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1920 u69 69),Z6322,(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R Z2767 u125 125)⟩,⟨⟨(R u7 Z339 7),Z3939,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1137 7),(R Z5376 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2080,(R Z6746 u116 116),Z2080,Z2080⟩,Z2928⟩,⟨⟨Z515,Z4622,Z515,Z515⟩,⟨Z1386,(R Z5614 u96 96),Z1386,Z1386⟩,⟨(R u108 (R u100 Z2288 100) 108),Z7073,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,Z3242⟩,⟨⟨Z691,Z4889,Z691,Z691⟩,⟨Z1712,Z5860,Z1712,Z1712⟩,⟨(R u121 Z2535 121),(R Z7491 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3447⟩⟩,⟨⟨⟨Z141,Z3762,Z141,Z141⟩,⟨(R Z938 u20 20),(R Z5268 u86 86),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1966,(R Z6410 u28 28),Z1966,Z1966⟩,Z2836⟩,⟨⟨Z386,(R (R Z4191 u86 86) u90 90),Z386,Z386⟩,⟨(R u71 Z1174 71),(R Z5397 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2128 121),Z6811,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2962 121)⟩,⟨⟨Z548,Z4748,Z548,Z548⟩,⟨(R u93 Z1490 93),(R Z5633 u96 96),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u126 Z2388 126),Z7195,(R u126 Z2388 126),(R u126 Z2388 126)⟩,(R Z3315 u96 96)⟩,⟨⟨(R u71 Z736 71),(R Z4943 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1751 100),Z5998,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R (R Z2586 u54 54) u58 58),(R (R Z7650 u28 28) u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3618,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z780,Z5020,Z780,Z780⟩,⟨(R u100 Z1799 100),Z6118,(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z2657⟩,⟨⟨(R (R Z294 u69 69) u86 86),Z3825,(R (R Z294 u69 69) u86 86),(R (R Z294 u69 69) u86 86)⟩,⟨(R u84 Z1007 84),(R Z5317 u90 90),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u111 (R u71 Z2018 71) 111),(R Z6534 u28 28),(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,Z2865⟩,⟨⟨Z452,Z4342,Z452,Z452⟩,⟨(R u121 Z1276 121),(R Z5438 u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u111 (R u108 Z2216 108) 111),(R Z6899 u116 116),(R u111 (R u108 Z2216 108) 111),(R u111 (R u108 Z2216 108) 111)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u108 Z590 108),Z4806,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u93 Z1591 93),Z5744,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u111 Z2448 111),(R Z7292 u116 116),(R u111 Z2448 111),(R u111 Z2448 111)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3670,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z817 1),(R (R Z5200 u86 86) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1888,Z6206,Z1888,Z1888⟩,Z2719⟩,⟨⟨(R u71 Z327 71),Z3866,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1072 u69 69) u86 86),(R (R Z5349 u90 90) u96 96),(R (R Z1072 u69 69) u86 86),(R (R Z1072 u69 69) u86 86)⟩,⟨(R u100 Z2061 100),(R Z6682 u116 116),(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨(R Z489 u90 90),Z4554,(R Z489 u90 90),(R Z489 u90 90)⟩,⟨Z1370,Z5502,Z1370,Z1370⟩,⟨(R u108 Z2271 108),Z7038,(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u126 Z3200 126)⟩,⟨⟨(R Z647 u69 69),Z4861,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u1 Z1669 1),Z5794,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u111 (R u108 Z2487 108) 111),Z7418,(R u111 (R u108 Z2487 108) 111),(R u111 (R u108 Z2487 108) 111)⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3718,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z871,(R (R Z5238 u86 86) u96 96),Z871,Z871⟩,⟨Z1925,Z6346,Z1925,Z1925⟩,(R u126 Z2803 126)⟩,⟨⟨(R u7 Z343 7),Z4010,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1145 7),(R Z5381 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2091 57),Z6755,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u57 Z2940 57)⟩,⟨⟨Z525,Z4662,Z525,Z525⟩,⟨Z1390,(R Z5618 u96 96),Z1390,Z1390⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z7083,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,Z3246⟩,⟨⟨(R Z701 u94 94),Z4895,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1734 u36 36),Z5868,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u121 Z2544 121),(R Z7526 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3472⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3778,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z943,(R Z5275 u86 86),Z943,Z943⟩,⟨Z1973,Z6426,Z1973,Z1973⟩,Z2847⟩,⟨⟨(R u1 Z395 1),(R Z4238 u86 86),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1191,(R Z5405 u90 90),Z1191,Z1191⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6843 u28 28),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4774 u86 86),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5640 u96 96),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u126 Z2394 126),Z7204,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3322⟩,⟨⟨(R u71 Z745 71),(R Z4949 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1755,(R Z6022 u116 116),Z1755,Z1755⟩,⟨(R Z2608 u116 116),(R (R Z7695 u28 28) u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3633,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z788,Z5037,Z788,Z788⟩,⟨(R u100 Z1848 100),Z6138,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R Z2661 u116 116)⟩,⟨⟨(R (R Z298 u69 69) u86 86),Z3833,(R (R Z298 u69 69) u86 86),(R (R Z298 u69 69) u86 86)⟩,⟨(R u84 Z1017 84),(R Z5323 u90 90),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u111 (R u71 Z2023 71) 111),(R Z6550 u28 28),(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,Z2872⟩,⟨⟨Z456,Z4359,Z456,Z456⟩,⟨(R u30 Z1305 30),(R Z5442 u96 96),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u111 (R u108 Z2221 108) 111),Z6906,(R u111 (R u108 Z2221 108) 111),(R u111 (R u108 Z2221 108) 111)⟩,(R u121 Z3058 121)⟩,⟨⟨Z599,(R Z4828 u96 96),Z599,Z599⟩,⟨Z1597,Z5759,Z1597,Z1597⟩,⟨(R u111 Z2452 111),(R Z7357 u28 28),(R u111 Z2452 111),(R u111 Z2452 111)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3690,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u1 Z827 1),(R (R Z5204 u86 86) u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1899,Z6234,Z1899,Z1899⟩,(R (R Z2743 u54 54) u61 61)⟩,⟨⟨(R u71 Z331 71),Z3881,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u30 Z1081 30),(R Z5364 u90 90),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u100 Z2069 100),Z6717,(R u100 Z2069 100),(R u100 Z2069 100)⟩,Z2912⟩,⟨⟨Z493,Z4586,Z493,Z493⟩,⟨Z1375,(R Z5606 u96 96),Z1375,Z1375⟩,⟨(R u108 (R u100 Z2276 100) 108),Z7045,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,(R u126 Z3205 126)⟩,⟨⟨Z657,Z4867,Z657,Z657⟩,⟨(R u65 Z1694 65),Z5810,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u108 Z2498 108),(R Z7446 u28 28),(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3430⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3735,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z885 u20 20),(R (R Z5242 u86 86) u96 96),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6362 u28 28),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u126 Z2815 126)⟩,⟨⟨(R u71 Z363 71),Z4030,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1158 71),(R Z5386 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2112 121),(R Z6783 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z2949 121)⟩,⟨⟨Z538,(R Z4734 u86 86),Z538,Z538⟩,⟨(R u84 Z1428 84),(R Z5622 u96 96),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u111 Z2332 111),(R Z7132 u28 28),(R u111 Z2332 111),(R u111 Z2332 111)⟩,(R u111 Z3257 111)⟩,⟨⟨Z705,(R (R Z4921 u86 86) u90 90),Z705,Z705⟩,⟨(R u100 Z1739 100),Z5962,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u121 Z2551 121),(R Z7588 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3491⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z3789,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u84 Z948 84),(R Z5286 u86 86),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1977,Z6450,Z1977,Z1977⟩,Z2852⟩,⟨⟨(R u65 Z415 65),(R (R Z4263 u90 90) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1206,(R Z5410 u90 90),Z1206,Z1206⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6885,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u108 Z576 108),(R (R Z4786 u90 90) u96 96),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5644 u96 96),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u111 Z2431 111),(R Z7217 u28 28),(R u111 Z2431 111),(R u111 Z2431 111)⟩,Z3328⟩,⟨⟨(R u111 (R u71 Z751 71) 111),Z4956,(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1763,Z6042,Z1763,Z1763⟩,⟨Z2613,(R (R Z7739 u28 28) u116 116),Z2613,Z2613⟩,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3644,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z805 u96 96),Z5044,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u108 (R u100 Z1855 100) 108),Z6166,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,Z2665⟩,⟨⟨(R u7 Z314 7),Z3854,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5341 u90 90) u96 96),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z2050,Z6602,Z2050,Z2050⟩,Z2876⟩,⟨⟨Z462,(R Z4430 u96 96),Z462,Z462⟩,⟨Z1353,Z5476,Z1353,Z1353⟩,⟨(R u111 Z2226 111),(R Z6936 u28 28),(R u111 Z2226 111),(R u111 Z2226 111)⟩,Z3071⟩,⟨⟨(R Z624 u29 29),(R Z4833 u96 96),(R Z624 u29 29),(R Z624 u29 29)⟩,⟨(R u30 Z1609 30),Z5776,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64),Z7404,(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64),(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3696,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z847 65),(R (R Z5209 u86 86) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1905,Z6298,Z1905,Z1905⟩,Z2758⟩,⟨⟨(R u7 Z335 7),Z3885,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u30 Z1090 30),(R Z5372 u90 90),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u100 Z2073 100),Z6735,(R u100 Z2073 100),(R u100 Z2073 100)⟩,Z2924⟩,⟨⟨Z503,Z4602,Z503,Z503⟩,⟨Z1379,(R Z5610 u96 96),Z1379,Z1379⟩,⟨(R u108 (R u100 Z2282 100) 108),(R Z7051 u116 116),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,(R (R (R Z3232 u47 47) u61 61) u64 64)⟩,⟨⟨Z679,Z4883,Z679,Z679⟩,⟨(R u65 Z1701 65),Z5840,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2512 57),Z7456,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3441⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3756,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z915 u86 86) u90 90),(R (R Z5246 u86 86) u96 96),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1957,Z6382,Z1957,Z1957⟩,Z2827⟩,⟨⟨(R u71 Z367 71),(R Z4058 u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1167 71),(R Z5391 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2121 121),Z6794,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2955 121)⟩,⟨⟨Z544,Z4741,Z544,Z544⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z5628 u96 96),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u126 Z2377 126),Z7181,(R u126 Z2377 126),(R u126 Z2377 126)⟩,(R u126 Z3293 126)⟩,⟨⟨(R u7 Z716 7),(R Z4934 u86 86),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1744,Z5978,Z1744,Z1744⟩,⟨Z2576,(R Z7592 u28 28),Z2576,Z2576⟩,Z3501⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3800,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z961,(R Z5301 u86 86),Z961,Z961⟩,⟨(R u7 Z1990 7),(R Z6494 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2856⟩,⟨⟨(R u65 Z424 65),(R Z4286 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1232 u86 86) u96 96),(R Z5415 u90 90),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨(R u108 Z2177 108),Z6889,(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R u57 Z3030 57)⟩,⟨⟨Z580,(R Z4793 u90 90),Z580,Z580⟩,⟨Z1553,(R Z5649 u96 96),Z1553,Z1553⟩,⟨(R u111 Z2437 111),(R Z7250 u28 28),(R u111 Z2437 111),(R u111 Z2437 111)⟩,Z3339⟩,⟨⟨Z768,(R Z4985 u96 96),Z768,Z768⟩,⟨(R Z1787 u36 36),(R Z6062 u28 28),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2625,(R Z7749 u28 28),Z2625,Z2625⟩,Z3572⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33928 ok33928)
