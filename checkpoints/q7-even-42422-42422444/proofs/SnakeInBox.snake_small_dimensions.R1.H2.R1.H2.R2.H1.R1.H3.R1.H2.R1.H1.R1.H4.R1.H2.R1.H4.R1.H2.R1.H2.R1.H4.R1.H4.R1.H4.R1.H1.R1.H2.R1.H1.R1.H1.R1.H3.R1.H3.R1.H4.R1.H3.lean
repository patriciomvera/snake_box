import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s31021 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457383) (lf 90117) (lf 90117)) (node (lf 87046201075363972919820304) (lf 8265006119719660945432) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14295867589) (lf 963886875604074580) (lf 14295867589) (lf 14295867589)) (lf 127558517031076)) (node (node (lf 81000833945388945089052676) (lf 810733698323546123) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11208532105) (lf 8265105201110486532124) (lf 11208532105) (lf 11208532105)) (node (lf 130305886871749) (lf 7674521149379438624776) (lf 130305886871749) (lf 130305886871749)) (lf 15906480301)) (node (node (lf 12013723795) (lf 1008906381149601846) (lf 12013723795) (lf 12013723795)) (node (lf 16040583343) (lf 8043600170231632674868) (lf 16040583343) (lf 16040583343)) (node (lf 14295916691) (lf 8560226075896518934540) (lf 14295916691) (lf 14295916691)) (lf 7986798679)) (node (node (lf 88520954929289) (lf 119856096428122) (lf 88520954929289) (lf 88520954929289)) (node (lf 4362526745) (lf 8265096208204882935862) (lf 4362526745) (lf 4362526745)) (node (lf 15101305051) (lf 7674737355146901635140) (lf 15101305051) (lf 15101305051)) (lf 3260711))) (node (node (node (lf 1335431) (lf 3506545) (lf 1335431) (lf 1335431)) (node (lf 123708011454609) (lf 8265123213309972791320) (lf 123708011454609) (lf 123708011454609)) (node (lf 1035945575395639430) (lf 981902373625217110) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 131407143526599)) (node (node (lf 647185) (lf 810742500255236140) (lf 647185) (lf 647185)) (node (lf 58827026571307) (lf 8264952087519248678956) (lf 58827026571307) (lf 58827026571307)) (node (lf 7449747535) (lf 8781541966586139164680) (lf 7449747535) (lf 7449747535)) (lf 131407076245678)) (node (node (lf 117108525703317) (lf 1035933476472012864) (lf 117108525703317) (lf 117108525703317)) (node (lf 16174686381) (lf 8265060178308352278580) (lf 16174686381) (lf 16174686381)) (node (lf 5839052823) (lf 7674755343157132083220) (lf 5839052823) (lf 5839052823)) (lf 958525)) (node (node (lf 14698111123) (lf 1117015860944044043) (lf 14698111123) (lf 14698111123)) (node (lf 4362575917) (lf 1080963973644107830) (lf 4362575917) (lf 4362575917)) (lf 6510338135) (lf 3473717))) (node (node (node (lf 13221568645) (lf 3359103) (lf 13221568645) (lf 13221568645)) (node (lf 12013854883) (lf 8043555121041219354652) (lf 12013854883) (lf 12013854883)) (node (lf 860229) (lf 8855473103149164445786) (lf 860229) (lf 860229)) (lf 8121032807)) (node (node (lf 1695879) (lf 1080958476085461003) (lf 1695879) (lf 1695879)) (node (lf 90673421238059478307602444) (lf 8486367059599694495788) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 16040845519) (lf 7674512144379207122956) (lf 16040845519) (lf 16040845519)) (lf 1085498367919587504)) (node (node (lf 84023517546404981246148614) (lf 112159246598220) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12282388643) (lf 8265123228703135580212) (lf 12282388643) (lf 12282388643)) (node (lf 712789) (lf 8560181045397803286550) (lf 712789) (lf 712789)) (lf 3227913)) (node (node (lf 88521223348365) (lf 6641530511643681980440) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362592317) (lf 8486466149786613104704) (lf 4362592317) (lf 4362592317)) (lf 6510338129) (lf 3227975))) (node (node (node (lf 9739988966106397196292) (lf 864774695634010123) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11611185285) (lf 8264961085922410414108) (lf 11611185285) (lf 11611185285)) (node (lf 120410416439491) (lf 999876090942701580) (lf 120410416439491) (lf 120410416439491)) (lf 13355938164705535475754)) (node (node (lf 14026940557) (lf 1035926877187244043) (lf 14026940557) (lf 14026940557)) (node (lf 7449485359) (lf 8265123224305089069100) (lf 7449485359) (lf 7449485359)) (node (lf 123709085556881) (lf 7305631306099873546252) (lf 123709085556881) (lf 123709085556881)) (lf 2023603)) (node (node (lf 1677910037) (lf 1117009265149542484) (lf 1677910037) (lf 1677910037)) (node (lf 34638307581975) (lf 7822284278442500816950) (lf 34638307581975) (lf 34638307581975)) (node (lf 991257) (lf 8560054952304818077732) (lf 991257) (lf 991257)) (lf 3195163)) (node (node (lf 6375858207) (lf 8486313005409049673752) (lf 6375858207) (lf 6375858207)) (node (lf 5033730115) (lf 8265105227498765598796) (lf 5033730115) (lf 5033730115)) (lf 7181459523) (lf 3539285)))) (node (node (node (node (lf 286731) (lf 3441003) (lf 286731) (lf 286731)) (node (lf 123705863954589) (lf 7896125281440327368728) (lf 123705863954589) (lf 123705863954589)) (node (lf 954875284410613892) (lf 8486511196778003169364) (lf 954875284410613892) (lf 954875284410613892)) (lf 61029942616135)) (node (node (lf 95118293049477) (lf 918820090991050763) (lf 95118293049477) (lf 95118293049477)) (node (lf 15637733513) (lf 8486484144393913319452) (lf 15637733513) (lf 15637733513)) (node (lf 114912724033677) (lf 7674566185375712411656) (lf 114912724033677) (lf 114912724033677)) (lf 7584211047)) (node (node (lf 7748434236364146507923) (lf 1080963973643681803) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11215908654132681342992) (lf 8855256909476329340980) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698569923) (lf 6125012668180596998164) (lf 14698569923) (lf 14698569923)) (lf 16712130775)) (node (node (lf 87971199107220) (lf 1117012563415990362) (lf 87971199107220) (lf 87971199107220)) (node (lf 8120705077) (lf 8265105215404137693238) (lf 8120705077) (lf 8120705077)) (node (lf 15101305045) (lf 8781587036667273412678) (lf 15101305045) (lf 15101305045)) (lf 3195179))) (node (node (node (lf 1597579) (lf 3424627) (lf 1597579) (lf 1597579)) (node (lf 8265006124671624773776) (lf 8486511163792654336024) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 581701) (lf 1008923971389489238) (lf 581701) (lf 581701)) (lf 135805726941351)) (node (node (lf 647215) (lf 864785690750451723) (lf 647215) (lf 647215)) (node (lf 11745468587) (lf 7084369473998944649260) (lf 11745468587) (lf 11745468587)) (node (lf 6375989319) (lf 8560289124092278980616) (lf 6375989319) (lf 6375989319)) (lf 62129454063665)) (node (node (lf 117110136348821) (lf 1080969471201902603) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953460881) (lf 7896161325630509187124) (lf 12953460881) (lf 12953460881)) (node (lf 118211661586583) (lf 7674566193072293806102) (lf 118211661586583) (lf 118211661586583)) (lf 1933532)) (node (node (lf 18143888236557) (lf 1080990361923141643) (lf 18143888236557) (lf 18143888236557)) (node (lf 4094009373) (lf 7896125303430559924288) (lf 4094009373) (lf 4094009373)) (lf 123710025195727) (lf 3227961))) (node (node (node (lf 11074183301) (lf 3506559) (lf 11074183301) (lf 11074183301)) (node (lf 1351717) (lf 6715425576528734748700) (lf 1351717) (lf 1351717)) (node (lf 663561) (lf 9150666044325327929434) (lf 663561) (lf 663561)) (lf 1908967)) (node (node (lf 7600842271574581133446) (lf 819754097288069172) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 130303739125901) (lf 8043699245025388494892) (lf 130303739125901) (lf 130303739125901)) (node (lf 7583965263) (lf 6125012663782550487052) (lf 7583965263) (lf 7583965263)) (lf 974965)) (node (node (lf 118207768879251) (lf 1080976068271767563) (lf 118207768879251) (lf 118207768879251)) (node (lf 1482805) (lf 9150566944242804670516) (lf 1482805) (lf 1482805)) (node (lf 8120967255) (lf 6125039693076896153626) (lf 8120967255) (lf 8120967255)) (lf 3162383)) (node (node (lf 990878240020267148) (lf 9150287705672744402968) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362592289) (lf 9150566950839874437184) (lf 4362592289) (lf 4362592289)) (lf 1585320401457250336) (lf 3195211))) (node (node (node (lf 1138699) (lf 981868290979348504) (lf 1138699) (lf 1138699)) (node (lf 10847144907794593103878) (lf 7527136358968959959068) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 981896882577490058) (lf 1071971068376105040) (lf 981896882577490058) (lf 981896882577490058)) (lf 1941613)) (node (node (lf 11879587985) (lf 1080962874132037643) (lf 11879587985) (lf 11879587985)) (node (lf 4228243495) (lf 1008900881645305900) (lf 4228243495) (lf 4228243495)) (node (lf 1008921229322190992) (lf 7453250294686092181516) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 135255098540210)) (node (node (lf 1677910025) (lf 1035945568885194763) (lf 1677910025) (lf 1677910025)) (node (lf 105015642742935) (lf 8486367065097252634678) (lf 105015642742935) (lf 105015642742935)) (node (lf 1558297154224275482) (lf 7305766428382346068006) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3375389)) (node (node (lf 14966595743) (lf 7084369463003828371480) (lf 14966595743) (lf 14966595743)) (node (lf 14161584323) (lf 8265123241897275113548) (lf 14161584323) (lf 14161584323)) (lf 1859747) (lf 3490139)))) (node (node (node (node (lf 548899) (lf 3244399) (lf 548899) (lf 548899)) (node (lf 88521223381137) (lf 7896161310237346398232) (lf 88521223381137) (lf 88521223381137)) (node (lf 6912925767) (lf 1035944469642133588) (lf 6912925767) (lf 6912925767)) (lf 108203214782563847118798918)) (node (node (lf 6346382602072256233604) (lf 1008892087766876188) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 15637815433) (lf 8855446047466539712540) (lf 15637815433) (lf 15637815433)) (node (lf 8707854109071898132676) (lf 8191102041038283653128) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7449927759)) (node (node (lf 46731190542357) (lf 918839882200645643) (lf 46731190542357) (lf 46731190542357)) (node (lf 11216124835161333661712) (lf 7896071253637961613364) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 120960574963908) (lf 6272613642368306118676) (lf 120960574963908) (lf 120960574963908)) (lf 16577650871)) (node (node (lf 1269787) (lf 1035951066443415563) (lf 1269787) (lf 1269787)) (node (lf 12819259563) (lf 981884781439172662) (lf 12819259563) (lf 12819259563)) (node (lf 14832803997) (lf 8560226109981379395658) (lf 14832803997) (lf 14832803997)) (lf 3522861))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2617548835) (lf 1035911484293300248) (lf 2617548835) (lf 2617548835)) (node (lf 7047094343) (lf 1080981565830152278) (lf 7047094343) (lf 7047094343)) (lf 9076870068535266394278)) (node (node (lf 1302673) (lf 981879285827190828) (lf 1302673) (lf 1302673)) (node (lf 1417261) (lf 8264961094718503436332) (lf 1417261) (lf 1417261)) (node (lf 14027448519) (lf 6051198665889813790732) (lf 14027448519) (lf 14027448519)) (lf 13577312604388730732592)) (node (node (lf 7822230220957885309074) (lf 1116998270033264704) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 8855301943827497320592) (lf 8855392017465150701620) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 135804116066455) (lf 8781397859094644441110) (lf 135804116066455) (lf 135804116066455)) (lf 210014640521278)) (node (node (lf 10478020867438799962124) (lf 131948912394251) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 12953575607) (lf 9150503900445091135552) (lf 12953575607) (lf 12953575607)) (lf 122610245099727) (lf 3244351))) (node (node (node (lf 188423) (lf 810731499300257799) (lf 188423) (lf 188423)) (node (lf 12148056227) (lf 8043591149838238384156) (lf 12148056227) (lf 12148056227)) (node (lf 50033081294923) (lf 1080987063388291168) (lf 50033081294923) (lf 50033081294923)) (lf 16712081641)) (node (node (lf 3288473609) (lf 864790093830291508) (lf 3288473609) (lf 3288473609)) (node (lf 1062946280693907620) (lf 8855355984270085161004) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62128917192781) (lf 7305604284502109274124) (lf 62128917192781) (lf 62128917192781)) (lf 974931)) (node (node (lf 118209782145171) (lf 1117004867103031372) (lf 118209782145171) (lf 118209782145171)) (node (lf 12148162724) (lf 9150593965840568942644) (lf 12148162724) (lf 12148162724)) (node (lf 8120885273) (lf 7453250302382673575962) (lf 8120885273) (lf 8120885273)) (lf 3293455)) (node (node (lf 2214846487) (lf 9150359763266782461976) (lf 2214846487) (lf 2214846487)) (node (lf 106115691323553) (lf 9150593972437638709312) (lf 106115691323553) (lf 106115691323553)) (lf 123709890896033) (lf 3391821))) (node (node (node (lf 614411) (lf 1008889888743620632) (lf 614411) (lf 614411)) (node (lf 12282290339) (lf 864776897476165660) (lf 12282290339) (lf 12282290339)) (node (lf 44535388921869) (lf 5534689829625983565832) (lf 44535388921869) (lf 44535388921869)) (lf 7584194637)) (node (node (lf 1204243) (lf 1116991672963498036) (lf 1204243) (lf 1204243)) (node (lf 11879702695) (lf 9150620983040286703660) (lf 11879702695) (lf 11879702695)) (node (lf 1080987069898653840) (lf 7453340366678639755276) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 2023543)) (node (node (lf 1677893641) (lf 1117010363385823243) (lf 1677893641) (lf 1677893641)) (node (lf 855784546461073558) (lf 7822338321638029361206) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 122610379350219) (lf 8191291208715307974694) (lf 122610379350219) (lf 122610379350219)) (lf 3522845)) (node (node (lf 12819095703) (lf 8043600154838469885976) (lf 12819095703) (lf 12819095703)) (node (lf 15235342531) (lf 9150593979034708475980) (lf 15235342531) (lf 15235342531)) (lf 15906660517) (lf 3342687)))) (node (node (node (node (lf 1204357) (lf 3408241) (lf 1204357) (lf 1204357)) (node (lf 123708011454621) (lf 9150539907251877609496) (lf 123708011454621) (lf 123708011454621)) (node (lf 127008023044291) (lf 1117009263874359380) (lf 127008023044291) (lf 127008023044291)) (lf 131407277777095)) (node (node (lf 7527046286980775231620) (lf 1116978478555529244) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 127554490237064) (lf 9150666010240467468316) (lf 127554490237064) (lf 127554490237064)) (node (lf 1695823) (lf 7674728314962298044424) (lf 1695823) (lf 1695823)) (lf 131957436235950)) (node (node (lf 117108525670547) (lf 981890277923356683) (lf 117108525670547) (lf 117108525670547)) (node (lf 16174686383) (lf 864790091615698996) (lf 16174686383) (lf 16174686383)) (node (lf 120960574849172) (lf 8781388850795878055956) (lf 120960574849172) (lf 120960574849172)) (lf 16712122600)) (node (node (lf 120407194837147) (lf 1080987064931844192) (lf 120407194837147) (lf 120407194837147)) (node (lf 12752076954) (lf 1008906379203444790) (lf 12752076954) (lf 12752076954)) (lf 53332690034775) (lf 3260721))) (node (node (node (lf 1409392645) (lf 3441021) (lf 1409392645) (lf 1409392645)) (node (lf 11476967587) (lf 6641602571436743295004) (lf 11476967587) (lf 11476967587)) (node (lf 7047012361) (lf 1008926170412744794) (lf 7047012361) (lf 7047012361)) (lf 9076870067985174806694)) (node (node (lf 1433739) (lf 1008900883859898412) (lf 1433739) (lf 1433739)) (node (lf 24741897609229) (lf 7527136367765052981292) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972619) (lf 7010429357724455305228) (lf 14966972619) (lf 14966972619)) (lf 132507057856721)) (node (node (lf 1237015) (lf 1008918475777507404) (lf 1237015) (lf 1237015)) (node (lf 1482931) (lf 8486466143189543338036) (lf 1482931) (lf 1482931)) (node (lf 1108003719927611542) (lf 7305793441184017317910) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3260675)) (node (node (lf 121506840682651) (lf 1117024658043895920) (lf 121506840682651) (lf 121506840682651)) (node (lf 106115691372703) (lf 954868681233039424) (lf 106115691372703) (lf 106115691372703)) (lf 1008928926708908190) (lf 3408193))) (node (node (node (lf 1237127) (lf 819738704125280280) (lf 1237127) (lf 1237127)) (node (lf 1482917) (lf 8855247889082935050268) (lf 1482917) (lf 1482917)) (node (lf 99740291179273090748661770) (lf 9150666050922397696102) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 61030076801099)) (node (node (lf 5436219409) (lf 963869285364187188) (lf 5436219409) (lf 5436219409)) (node (lf 1433647) (lf 9150539918246993887276) (lf 1433647) (lf 1433647)) (node (lf 123709085573325) (lf 6125039685380314759180) (lf 123709085573325) (lf 123709085573325)) (lf 679987)) (node (node (lf 7896026205551489900678) (lf 116555346771979) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1499191) (lf 1080962874132480052) (lf 1499191) (lf 1499191)) (node (lf 696345) (lf 8560226083593100328986) (lf 696345) (lf 696345)) (lf 3227927)) (node (node (lf 4228112411) (lf 7822230218754297856024) (lf 4228112411) (lf 4228112411)) (node (lf 106115624206496) (lf 9150666030031676768320) (lf 106115624206496) (lf 106115624206496)) (lf 123709957996704) (lf 3178833))) (node (node (node (lf 1663115) (lf 1116976279532273688) (lf 1663115) (lf 1663115)) (node (lf 15503646887) (lf 9150503880653881835548) (lf 15503646887) (lf 15503646887)) (node (lf 12249124497688531337228) (lf 5903633718300100444168) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 16175177933)) (node (node (lf 10403094675) (lf 918834384642424843) (lf 10403094675) (lf 10403094675)) (node (lf 12819226795) (lf 7084369478396991160372) (lf 12819226795) (lf 12819226795)) (node (lf 6107619411) (lf 7674755338759085572108) (lf 6107619411) (lf 6107619411)) (lf 8121147447)) (node (node (lf 270361) (lf 1008926172627337306) (lf 270361) (lf 270361)) (node (lf 1107989974220062870) (lf 918834386655871030) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 999920078253867162) (lf 7453367404769078444074) (lf 999920078253867162) (lf 999920078253867162)) (lf 3293473)) (node (node (lf 1318945) (lf 9150404799263056248856) (lf 1318945) (lf 1318945)) (node (lf 5704884293) (lf 1080976068272013388) (lf 5704884293) (lf 5704884293)) (lf 15637979301) (lf 3514795))))) (node (node (node (node (node (lf 155653) (lf 3539303) (lf 155653) (lf 155653)) (node (lf 87046201075363972919787536) (lf 8486367048604578218008) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 117111747289221) (lf 8855401042256591503444) (lf 117111747289221) (lf 117111747289221)) (lf 129757540286628)) (node (node (lf 95118293082253) (lf 810733704162213916) (lf 95118293082253) (lf 95118293082253)) (node (lf 15637733541) (lf 8855401011470265925660) (lf 15637733541) (lf 15637733541)) (node (lf 112713566560397) (lf 8191029983444245594120) (lf 112713566560397) (lf 112713566560397)) (lf 1957999)) (node (node (lf 14161207443) (lf 1008906378532012043) (lf 14161207443) (lf 14161207443)) (node (lf 1450033) (lf 8264961099116549947444) (lf 1450033) (lf 1450033)) (node (lf 14698602707) (lf 5903633724897170210836) (lf 14698602707) (lf 14698602707)) (lf 7986798647)) (node (node (lf 88520954912905) (lf 1080983766396960858) (lf 88520954912905) (lf 88520954912905)) (node (lf 8120705079) (lf 954863183674900534) (lf 8120705079) (lf 8120705079)) (node (lf 14832853205) (lf 7674755369545411149892) (lf 14832853205) (lf 14832853205)) (lf 3309863))) (node (node (node (lf 1597575) (lf 3539313) (lf 1597575) (lf 1597575)) (node (lf 7084274890716363292816) (lf 8486484142194890063896) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 1035945575865442438) (lf 8855419057754612645974) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 131407143526567)) (node (node (lf 385035) (lf 819749693805658123) (lf 385035) (lf 385035)) (node (lf 10994466657705893576714) (lf 810742498040643628) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5302214727) (lf 7674755336560062316552) (lf 5302214727) (lf 5302214727)) (lf 1974385)) (node (node (lf 117108257235077) (lf 1035933474257109003) (lf 117108257235077) (lf 117108257235077)) (node (lf 106114751766673) (lf 918833287144243252) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232641372183) (lf 8560226080294565445652) (lf 52232641372183) (lf 52232641372183)) (lf 892989)) (node (node (lf 8043492070650799079562) (lf 1117015862219309152) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4362575901) (lf 1116992771199942710) (lf 4362575901) (lf 4362575901)) (lf 6376087639) (lf 3506485))) (node (node (node (lf 10000375941) (lf 3383707) (lf 10000375941) (lf 10000375941)) (node (lf 15235080355) (lf 8264916049926136627228) (lf 15235080355) (lf 15235080355)) (node (lf 565257) (lf 9150621008329054142554) (lf 565257) (lf 565257)) (lf 8121098345)) (node (node (lf 1433759) (lf 1080958477897957420) (lf 1433759) (lf 1433759)) (node (lf 97318390292645) (lf 9150449846254446313516) (lf 97318390292645) (lf 97318390292645)) (node (lf 8781650092566125297862) (lf 8191020978444014092300) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1085498367919390896)) (node (node (lf 84023517546408279848181766) (lf 112157300195339) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12282388627) (lf 8486484157588052852788) (lf 12282388627) (lf 12282388627)) (node (lf 8120885333) (lf 8781541974282720559126) (lf 8120885333) (lf 8120885333)) (lf 3260681)) (node (node (lf 720662262378037388) (lf 6715317487938654404632) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 35738356260913) (lf 8855401031261475225664) (lf 35738356260913) (lf 35738356260913)) (lf 6510338081) (lf 3260743))) (node (node (node (lf 10268778629) (lf 864774700667502616) (lf 10268778629) (lf 10268778629)) (node (lf 12148056197) (lf 819740901202378780) (lf 12148056197) (lf 12148056197)) (node (lf 8043708269824413548682) (lf 936859781019861066) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 13355938164705535279146)) (node (node (lf 10805715081) (lf 98965107064884) (lf 10805715081) (lf 10805715081)) (node (lf 3154468903) (lf 981879283881033772) (lf 3154468903) (lf 3154468903)) (node (lf 132505178579089) (lf 7453205258689818394636) (lf 132505178579089) (lf 132505178579089)) (lf 1859795)) (node (node (lf 18143619768329) (lf 981902375571374166) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015642841255) (lf 7896071254737473241142) (lf 105015642841255) (lf 105015642841255)) (node (lf 1794139) (lf 8560081973902582349860) (lf 1794139) (lf 1794139)) (lf 3244315)) (node (node (lf 10805829787) (lf 810731502924365848) (lf 10805829787) (lf 10805829787)) (node (lf 5033746499) (lf 963882477557563468) (lf 5033746499) (lf 5033746499)) (lf 7181459491) (lf 3359067)))) (node (node (node (node (lf 548875) (lf 3457387) (lf 548875) (lf 548875)) (node (lf 106113677910169) (lf 8265060162915189489688) (lf 106113677910169) (lf 106113677910169)) (node (lf 1630279) (lf 1008922871877861460) (lf 1630279) (lf 1630279)) (lf 61029942616103)) (node (node (lf 112710479093893) (lf 963856087935844363) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879620745) (lf 9150566931048665137180) (lf 11879620745) (lf 11879620745)) (node (lf 121510062301325) (lf 6272640657369000624136) (lf 121510062301325) (lf 121510062301325)) (lf 7449960551)) (node (node (lf 1220629) (lf 1116992772206690358) (lf 1220629) (lf 1220629)) (node (lf 11216124835161333678124) (lf 9150404814656219037748) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14698569875) (lf 6272586620770541846548) (lf 14698569875) (lf 14698569875)) (lf 16712130743)) (node (node (lf 84122707067016) (lf 1117012562409111563) (lf 84122707067016) (lf 84122707067016)) (node (lf 8120606745) (lf 963870382929657910) (lf 8120606745) (lf 8120606745)) (node (lf 15101305037) (lf 8560289158177139441734) (lf 15101305037) (lf 15101305037)) (lf 3391789))) (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (node (lf 8265006124671624741008) (lf 1008889886529028120) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 7047012421) (lf 8855446079352376918102) (lf 7047012421) (lf 7047012421)) (lf 131407143297191)) (node (node (lf 81605370723245044590002182) (lf 918828891043889196) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11611234467) (lf 7527091331768779194412) (lf 11611234467) (lf 11611234467)) (node (lf 7449731143) (lf 5534689831825006821388) (lf 7449731143) (lf 7449731143)) (lf 13577312605488510992464)) (node (node (lf 117110136283269) (lf 1116998268757737479) (lf 117110136283269) (lf 117110136283269)) (node (lf 16174817457) (lf 8043735278220454035508) (lf 16174817457) (lf 16174817457)) (node (lf 135804653068487) (lf 7305658333195195957270) (lf 135804653068487) (lf 135804653068487)) (lf 7449862207)) (node (node (lf 15944730714125) (lf 1117019160485757030) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564735) (lf 8265060184905422045248) (lf 1564735) (lf 1564735)) (lf 123710025195679) (lf 3277113))) (node (node (node (lf 13221666949) (lf 3539327) (lf 13221666949) (lf 13221666949)) (node (lf 11611185315) (lf 7084360458003596869660) (lf 11611185315) (lf 11611185315)) (node (lf 7047094281) (lf 1035951066711900256) (lf 7047094281) (lf 7047094281)) (lf 136905372803303)) (node (node (lf 1187857) (lf 819754091852234763) (lf 1187857) (lf 1187857)) (node (lf 130304007577741) (lf 8265060173910305767468) (lf 130304007577741) (lf 130304007577741)) (node (lf 62128917192783) (lf 6272586616372495335436) (lf 62128917192783) (lf 62128917192783)) (lf 958563)) (node (node (lf 100615985504407) (lf 1080976070084001868) (lf 100615985504407) (lf 100615985504407)) (node (lf 3557072917) (lf 8486511179185817124916) (lf 3557072917) (lf 3557072917)) (node (lf 6510272537) (lf 6272613645666841002010) (lf 6510272537) (lf 6510272537)) (lf 3211535)) (node (node (lf 990879889489035404) (lf 6641602569237720039448) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 35738356162593) (lf 8486511185782886891584) (lf 35738356162593) (lf 35738356162593)) (lf 123710025212113) (lf 3244363))) (node (node (node (lf 106507) (lf 1008889885857349639) (lf 106507) (lf 106507)) (node (lf 10847144912192639614982) (lf 8043645193033766928412) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 981897982089117834) (lf 5460866824533992112136) (lf 981897982089117834) (lf 981897982089117834)) (lf 7584194667)) (node (node (lf 14027071633) (lf 1080962875944468532) (lf 14027071633) (lf 14027071633)) (node (lf 7449468967) (lf 8855446056262632734764) (lf 7449468967) (lf 7449468967)) (node (lf 1080978823360118928) (lf 8560054939110678544396) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 991349)) (node (node (lf 1677910025) (lf 117654858416139) (lf 1677910025) (lf 1677910025)) (node (lf 135802505322663) (lf 864791191127326774) (lf 135802505322663) (lf 135802505322663)) (node (lf 1558297154224209946) (lf 7674737338654227218470) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3440925)) (node (node (lf 10671579287) (lf 7527091320773662916632) (lf 10671579287) (lf 10671579287)) (node (lf 15235326147) (lf 9150566957436944203852) (lf 15235326147) (lf 15235326147)) (lf 15504007363) (lf 3539291)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 106113677893785) (lf 8265096191712208519192) (lf 106113677893785) (lf 106113677893785)) (node (lf 56630687948871) (lf 8855473099850629562452) (lf 56630687948871) (lf 56630687948871)) (lf 108203214782563847118798886)) (node (node (lf 7526974222789667537028) (lf 1035913683047514123) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 96768164659336) (lf 9150593952646429409308) (lf 96768164659336) (lf 96768164659336)) (node (lf 8707854109071898132620) (lf 8781397851398063046664) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 110620845065368920025317422)) (node (node (lf 46732801155093) (lf 954868679756480523) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879702701) (lf 8043645206227906461748) (lf 11879702701) (lf 11879702701)) (node (lf 120960574963860) (lf 6493974571253223391252) (lf 120960574963860) (lf 120960574963860)) (lf 2039929)) (node (node (lf 10404098780955983101962) (lf 123154362876000) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12819194011) (lf 8855419040162426601526) (lf 12819194011) (lf 12819194011)) (node (lf 14832738461) (lf 8781587038866296668234) (lf 14832738461) (lf 14832738461)) (lf 3178801))) (node (node (node (lf 1089541) (lf 3375485) (lf 1089541) (lf 1089541)) (node (lf 2885984291) (lf 9150620972045170425880) (lf 2885984291) (lf 2885984291)) (node (lf 5436399625) (lf 1117010363385987158) (lf 5436399625) (lf 5436399625)) (lf 8781695141208057757862)) (node (node (lf 1433745) (lf 981879282806915083) (lf 1433745) (lf 1433745)) (node (lf 26941055131685) (lf 819749697295401004) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966989007) (lf 6124985642184786214924) (lf 14966989007) (lf 14966989007)) (lf 132507192107185)) (node (node (lf 7822230218758660702340) (lf 981896878013235276) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1466419) (lf 9150539922645040398388) (lf 1466419) (lf 1466419)) (node (lf 1108007568553951430) (lf 7305766419586253045782) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 210014103650366)) (node (node (lf 10478020865789331144716) (lf 131950724382826) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953575599) (lf 7896161332227578953792) (lf 12953575599) (lf 12953575599)) (lf 122610245099679) (lf 3277119))) (node (node (node (lf 319495) (lf 810731504870522904) (lf 319495) (lf 319495)) (node (lf 12148121765) (lf 8264952078723155656732) (lf 12148121765) (lf 12148121765)) (node (lf 58829979623499) (lf 1117015860944126048) (lf 58829979623499) (lf 58829979623499)) (lf 1974505)) (node (node (lf 5435957257) (lf 918833285130780683) (lf 5435957257) (lf 5435957257)) (node (lf 1062946280693907596) (lf 9150503889449974857772) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7584096337) (lf 7453178237092054122508) (lf 7584096337) (lf 7584096337)) (lf 974899)) (node (node (lf 118209782210711) (lf 963886877550231636) (lf 118209782210711) (lf 118209782210711)) (node (lf 12148162708) (lf 1035926877456089140) (lf 12148162708) (lf 12148162708)) (node (lf 794709) (lf 7674611231267590848538) (lf 794709) (lf 794709)) (lf 3326223)) (node (node (lf 4228128799) (lf 6715425574329711493144) (lf 4228128799) (lf 4228128799)) (node (lf 106115624206496) (lf 9150620994035402981440) (lf 106115624206496) (lf 106115624206496)) (lf 123709958095056) (lf 3457357))) (node (node (node (lf 1155211) (lf 1035911484024225803) (lf 1155211) (lf 1155211)) (node (lf 15503515811) (lf 8855301932278463594524) (lf 15503515811) (lf 15503515811)) (node (lf 12249124497688531386436) (lf 5903624711100845686792) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 7584194605)) (node (node (lf 1543675923) (lf 864791193073483830) (lf 1543675923) (lf 1543675923)) (node (lf 12819243183) (lf 1080958476085968940) (lf 12819243183) (lf 12819243183)) (node (lf 1728595) (lf 7453376395475658784780) (lf 1728595) (lf 1728595)) (lf 991351)) (node (node (lf 204821) (lf 1117010364661170262) (lf 204821) (lf 204821)) (node (lf 1107989974220161190) (lf 7896125297933001785398) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 122610245066955) (lf 8560226090190170095654) (lf 122610245066955) (lf 122610245066955)) (lf 3178785)) (node (node (lf 14966579351) (lf 8264961083723387158552) (lf 14966579351) (lf 14966579351)) (node (lf 14161633475) (lf 1035940071595622476) (lf 14161633475) (lf 14161633475)) (lf 15235326117) (lf 3408225)))) (node (node (node (node (lf 1335429) (lf 3441009) (lf 1335429) (lf 1335429)) (node (lf 106113677861009) (lf 8265105198911463276568) (lf 106113677861009) (lf 106113677861009)) (node (lf 127008023109831) (lf 9150666041026793046100) (lf 127008023109831) (lf 127008023109831)) (lf 131407277777063)) (node (node (lf 139275) (lf 1116978477548142603) (lf 139275) (lf 139275)) (node (lf 127555161342088) (lf 7084360466799689891884) (lf 127555161342088) (lf 127555161342088)) (node (lf 5436465227) (lf 7674737322161552801800) (lf 5436465227) (lf 5436465227)) (lf 1080995317645164718)) (node (node (lf 117110136283283) (lf 1008911876090232839) (lf 117110136283283) (lf 117110136283283)) (node (lf 132504104607919) (lf 8855301945472603127860) (lf 132504104607919) (lf 132504104607919)) (node (lf 1761367) (lf 7674593213570546450452) (lf 1761367) (lf 1761367)) (lf 2040054)) (node (node (lf 10537361555) (lf 1080987063388209163) (lf 10537361555) (lf 10537361555)) (node (lf 11946770586) (lf 8855446061760190873654) (lf 11946770586) (lf 11946770586)) (lf 6510338139) (lf 3309873))) (node (node (node (lf 9463472261) (lf 3473789) (lf 9463472261) (lf 9463472261)) (node (lf 12013838499) (lf 6715389547731715719196) (lf 12013838499) (lf 12013838499)) (node (lf 663621) (lf 8855446081551400173658) (lf 663621) (lf 663621)) (lf 1908841)) (node (node (lf 1695883) (lf 1035922479140667403) (lf 1695883) (lf 1695883)) (node (lf 26941055082509) (lf 7822284272944942678060) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714443) (lf 7231790286609372577804) (lf 16040714443) (lf 16040714443)) (lf 132507057660081)) (node (node (lf 30238650343447) (lf 1008918473160097803) (lf 30238650343447) (lf 30238650343447)) (node (lf 12148170915) (lf 963869283418030132) (lf 12148170915) (lf 12148170915)) (node (lf 1108007568553853078) (lf 7674728322658879438870) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3318163)) (node (node (lf 86322065875085) (lf 1117024657037197323) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819292319) (lf 9150539929242110165056) (lf 12819292319) (lf 12819292319)) (lf 1008928926440472734) (lf 3522881))) (node (node (node (lf 1368199) (lf 819738698689216523) (lf 1368199) (lf 1368199)) (node (lf 1351813) (lf 9150395794262824747036) (lf 1351813) (lf 1351813)) (node (lf 99740291233317385788735498) (lf 1117024657037197418) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 61030076604459)) (node (node (lf 9731940489) (lf 981883680853491723) (lf 9731940489) (lf 9731940489)) (node (lf 3288719403) (lf 8043744281021662281772) (lf 3288719403) (lf 3288719403)) (node (lf 132505178595533) (lf 6272613637970259607564) (lf 132505178595533) (lf 132505178595533)) (lf 13651122103079349665842)) (node (node (lf 7896026205551422750854) (lf 1080980466318344203) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4228309031) (lf 1116991671688314932) (lf 4228309031) (lf 4228309031)) (node (lf 8120868889) (lf 8781587012478017601562) (lf 8120868889) (lf 8120868889)) (lf 3277079)) (node (node (lf 6375596059) (lf 7896017195049270280216) (lf 6375596059) (lf 6375596059)) (node (lf 12953452704) (lf 954875278302806092) (lf 12953452704) (lf 12953452704)) (lf 123709823778976) (lf 3342673))) (node (node (node (lf 1155085) (lf 1116976278524854283) (lf 1155085) (lf 1155085)) (node (lf 127005875298467) (lf 7896161312436369653788) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912724082885) (lf 6124994647185017716744) (lf 114912724082885) (lf 114912724082885)) (lf 16175177901)) (node (node (lf 12013707411) (lf 954863182198259723) (lf 12013707411) (lf 12013707411)) (node (lf 16040452267) (lf 7527091336166825705524) (lf 16040452267) (lf 16040452267)) (node (lf 14430150867) (lf 8191264172823892541452) (lf 14430150867) (lf 14430150867)) (lf 974951)) (node (node (lf 204809) (lf 1035947767908483083) (lf 204809) (lf 204809)) (node (lf 4362526773) (lf 8855355989767643299894) (lf 4362526773) (lf 4362526773)) (node (lf 999920078253801626) (lf 7674755355251759988778) (lf 999920078253801626) (lf 999920078253801626)) (lf 3162407)) (node (node (lf 18143888220177) (lf 7527136356769936703512) (lf 18143888220177) (lf 18143888220177)) (node (lf 117111747289283) (lf 1117004865827848268) (lf 117111747289283) (lf 117111747289283)) (lf 15906414757) (lf 3359079))))) (node (node (node (node (node (lf 286725) (lf 3359083) (lf 286725) (lf 286725)) (node (lf 88521357631641) (lf 8855301930079440338968) (lf 88521357631641) (lf 88521357631641)) (node (lf 13758931077) (lf 9150548947436481200212) (lf 13758931077) (lf 13758931077)) (lf 129757942939812)) (node (node (lf 112710479126669) (lf 819740897712504843) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879637129) (lf 9150548916650155622428) (lf 11879637129) (lf 11879637129)) (node (lf 121510062301381) (lf 7231844327605877866504) (lf 121510062301381) (lf 121510062301381)) (lf 62129856929895)) (node (node (lf 12013756563) (lf 1035927978913873974) (lf 12013756563) (lf 12013756563)) (node (lf 62125695688749) (lf 8486322028001467220020) (lf 62125695688749) (lf 62125695688749)) (node (lf 14430134467) (lf 6272568606372032331796) (lf 14430134467) (lf 14430134467)) (lf 7986667575)) (node (node (lf 720660063086346376) (lf 1080983764853276683) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 8120623129) (lf 8855392018564662329398) (lf 8120623129) (lf 8120623129)) (node (lf 14832853197) (lf 8191291226307494019142) (lf 14832853197) (lf 14832853197)) (lf 3326247))) (node (node (node (lf 1204363) (lf 3359091) (lf 1204363) (lf 1204363)) (node (lf 8264866511433774596240) (lf 8855419023669752184856) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 8486466157489704943750) (lf 9150566962934502342742) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 127008828350631)) (node (node (lf 385055) (lf 819749699509993516) (lf 385055) (lf 385055)) (node (lf 90068884478223274941366282) (lf 8855247897879028072492) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989323) (lf 8560226073697495678984) (lf 6375989323) (lf 6375989323)) (lf 62129856913457)) (node (node (lf 117110136316053) (lf 105560230330379) (lf 117110136316053) (lf 117110136316053)) (node (lf 132504104607917) (lf 8855355988668131672116) (lf 132504104607917) (lf 132504104607917)) (node (lf 122609976631495) (lf 8781695095570539806740) (lf 122609976631495) (lf 122609976631495)) (lf 208914994790460)) (node (node (lf 1286173) (lf 126450951569419) (lf 1286173) (lf 1286173)) (node (lf 4094074925) (lf 9150666024534118629430) (lf 4094074925) (lf 4094074925)) (lf 105784551419033653416149022) (lf 3522869))) (node (node (node (lf 11074117765) (lf 3408255) (lf 11074117765) (lf 11074117765)) (node (lf 12013887651) (lf 8855211860285916020764) (lf 12013887651) (lf 12013887651)) (node (lf 7046995977) (lf 1080983764853407834) (lf 7046995977) (lf 7046995977)) (lf 16175145191)) (node (node (lf 1695903) (lf 1116987273641295883) (lf 1695903) (lf 1695903)) (node (lf 97318390292621) (lf 7822338316140471222316) (lf 97318390292621) (lf 97318390292621)) (node (lf 1712209) (lf 8559955859918876213260) (lf 1712209) (lf 1712209)) (lf 1085498367650955440)) (node (node (lf 84023517546408279781031942) (lf 112159515033676) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1466531) (lf 981883681927544884) (lf 1466531) (lf 1466531)) (node (lf 5839167513) (lf 8191291199919214952470) (lf 5839167513) (lf 5839167513)) (lf 3293449)) (node (node (lf 990879889489084564) (lf 7084252369413516525592) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 35738356260897) (lf 9150548936441364922432) (lf 35738356260897) (lf 35738356260897)) (lf 53332689952801) (lf 3293511))) (node (node (node (lf 10268844169) (lf 954846692946640920) (lf 10268844169) (lf 10268844169)) (node (lf 1368103) (lf 8855256896282189807644) (lf 1368103) (lf 1368103)) (node (lf 927853687049044106) (lf 1071967769841221706) (lf 927853687049044106) (lf 927853687049044106)) (lf 13355929156955920744490)) (node (node (lf 11879456905) (lf 98963160465419) (lf 11879456905) (lf 11879456905)) (node (lf 4228243499) (lf 8855419034664868462636) (lf 4228243499) (lf 4228243499)) (node (lf 132506252353681) (lf 7674584201973245181964) (lf 132506252353681) (lf 132506252353681)) (lf 1859763)) (node (node (lf 2214797335) (lf 1008923973335646294) (lf 2214797335) (lf 2214797335)) (node (lf 105015642841239) (lf 8043645207327418089526) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232909840411) (lf 8191291207615796346916) (lf 52232909840411) (lf 52232909840411)) (lf 3277083)) (node (node (lf 10805829783) (lf 8855247886883911794712) (lf 10805829783) (lf 10805829783)) (node (lf 13356277955) (lf 8855401037858544992332) (lf 13356277955) (lf 13356277955)) (lf 1892579) (lf 3391835)))) (node (node (node (node (lf 286739) (lf 3506539) (lf 286739) (lf 286739)) (node (lf 123705863954585) (lf 8855355973274968883224) (lf 123705863954585) (lf 123705863954585)) (node (lf 5839118407) (lf 8855446078252865290324) (lf 5839118407) (lf 5839118407)) (lf 57731273252903)) (node (node (lf 112711552835717) (lf 981870486713761803) (lf 112711552835717) (lf 112711552835717)) (node (lf 15637815461) (lf 8486511165991677591580) (lf 15637815461) (lf 15637815461)) (node (lf 130306155323533) (lf 7305658325498614562824) (lf 130306155323533) (lf 130306155323533)) (lf 61030076833871)) (node (node (lf 46732801122323) (lf 1116992771199516683) (lf 46732801122323) (lf 46732801122323)) (node (lf 11216124826914795126800) (lf 7527136372163099492404) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12544308434414017740820) (lf 7010456383720266088468) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 16577781975)) (node (node (lf 87971199107208) (lf 1117012563684425818) (lf 87971199107208) (lf 87971199107208)) (node (lf 8120705049) (lf 9150548930943806783542) (lf 8120705049) (lf 8120705049)) (node (lf 15101304989) (lf 8781695123058330501190) (lf 15101304989) (lf 15101304989)) (lf 3457325))) (node (node (node (lf 1597587) (lf 3449251) (lf 1597587) (lf 1597587)) (node (lf 8265006124671490523280) (lf 8855446045267516456984) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 4765294601) (lf 9150593984532266614870) (lf 4765294601) (lf 4765294601)) (lf 135805189808295)) (node (node (lf 1187979) (lf 918828887084204043) (lf 1187979) (lf 1187979)) (node (lf 11745452195) (lf 7822239236948668891180) (lf 11745452195) (lf 11745452195)) (node (lf 7449862223) (lf 5682263784414951669772) (lf 7449862223) (lf 7449862223)) (lf 13577312605488510992432)) (node (node (lf 6641530511650192507012) (lf 1116998269764829248) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16174686353) (lf 8265096207105371308084) (lf 16174686353) (lf 16174686353)) (node (lf 122609976533143) (lf 8191102048734865047574) (lf 122609976533143) (lf 122609976533143)) (lf 210014640652382)) (node (node (lf 18143888187405) (lf 1117019159478976523) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362592311) (lf 918839884214009920) (lf 4362592311) (lf 4362592311)) (lf 123710025162959) (lf 3309881))) (node (node (node (lf 13221798021) (lf 126452897726475) (lf 13221798021) (lf 13221798021)) (node (lf 1351843) (lf 7527082315773431414812) (lf 1351843) (lf 1351843)) (node (lf 860169) (lf 8855473106447699329120) (lf 860169) (lf 860169)) (lf 16175145191)) (node (node (lf 2214731789) (lf 864790093561856052) (lf 2214731789) (lf 2214731789)) (node (lf 130303739076749) (lf 8486421102795223040044) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510223437) (lf 7010456379322219577356) (lf 6510223437) (lf 6510223437)) (lf 958547)) (node (node (lf 118208171548823) (lf 1117004866834595916) (lf 118208171548823) (lf 118208171548823)) (node (lf 93091568025196665124454420) (lf 1008905279691817012) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 991319) (lf 6493974574551758274586) (lf 991319) (lf 991319)) (lf 3244303)) (node (node (lf 1302559) (lf 6715389545532692463640) (lf 1302559) (lf 1302559)) (node (lf 4362477601) (lf 1008911876761583680) (lf 4362477601) (lf 4362477601)) (lf 123710025212065) (lf 3342667))) (node (node (node (lf 221195) (lf 1008889888475185176) (lf 221195) (lf 221195)) (node (lf 10847144912193109417990) (lf 8265006121918684200988) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1679437) (lf 5534653800828964536328) (lf 1679437) (lf 1679437)) (lf 7315742797)) (node (node (lf 14027202705) (lf 1116991672695062580) (lf 14027202705) (lf 14027202705)) (node (lf 7449600047) (lf 9150593961442522431532) (lf 7449600047) (lf 7449600047)) (node (lf 8855446076609906966672) (lf 7453277316283856453644) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 958549)) (node (node (lf 204823) (lf 1080981565829988363) (lf 204823) (lf 204823)) (node (lf 135802505322647) (lf 8855301946572114755638) (lf 135802505322647) (lf 135802505322647)) (node (lf 1558295504352788506) (lf 8191246172719034187814) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3473693)) (node (node (lf 12819095707) (lf 7822239225953552613400) (lf 12819095707) (lf 12819095707)) (node (lf 13624729795) (lf 1008918473831350348) (lf 13624729795) (lf 13624729795)) (lf 15504007331) (lf 3244383)))) (node (node (node (node (lf 1106053) (lf 3342703) (lf 1106053) (lf 1106053)) (node (lf 123705863938201) (lf 954846691000483864) (lf 123705863938201) (lf 123705863938201)) (node (lf 98531217821735768159698950) (lf 9150621005030519259220) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 128108608643271)) (node (node (lf 7527046280383705464964) (lf 85769020735499) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 127555161342116) (lf 9150620974244193681436) (lf 127555161342116) (lf 127555161342116)) (node (lf 8707854107422429315212) (lf 7453250292487068925960) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 132507192058063)) (node (node (lf 46732801187861) (lf 963875882433953856) (lf 46732801187861) (lf 46732801187861)) (node (lf 132503030849709) (lf 8265006135112823734324) (lf 132503030849709) (lf 132503030849709)) (node (lf 117112082825364) (lf 7010483405318030360596) (lf 117112082825364) (lf 117112082825364)) (lf 991351)) (node (node (lf 10404368998033136959498) (lf 123152416636939) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12752142506) (lf 9150566945342316298294) (lf 12752142506) (lf 12752142506)) (node (lf 8265136760400524181660) (lf 8781650092559614853200) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3211569))) (node (node (node (lf 2483101701) (lf 3391869) (lf 2483101701) (lf 2483101701)) (node (lf 2886000675) (lf 1116976278525526040) (lf 2886000675) (lf 2886000675)) (node (lf 860231) (lf 9150666042126304673878) (lf 860231) (lf 860231)) (lf 9076843046387410583718)) (node (node (lf 1695889) (lf 981879286095626284) (lf 1695889) (lf 1695889)) (node (lf 33538393350187) (lf 8855256905078282829868) (lf 33538393350187) (lf 33538393350187)) (node (lf 16040730831) (lf 6272559594774731063308) (lf 16040730831) (lf 16040730831)) (lf 132507192074449)) (node (node (lf 7822230220957683957892) (lf 981896874993221643) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3691421747) (lf 8043744285419708792884) (lf 3691421747) (lf 3691421747)) (node (lf 999917328870719638) (lf 8560145016600784257046) (lf 999917328870719638) (lf 999917328870719638)) (lf 3187075)) (node (node (lf 10478020867438799912972) (lf 136347495776267) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 12953575583) (lf 8043735284817523802176) (lf 12953575583) (lf 12953575583)) (lf 1008928926708973774) (lf 3309887))) (node (node (node (lf 581639) (lf 810731499300257803) (lf 581639) (lf 581639)) (node (lf 11611185285) (lf 8486313007608072929308) (lf 11611185285) (lf 11611185285)) (node (lf 58829979639883) (lf 9150666047623862812768) (lf 58829979639883) (lf 58829979639883)) (lf 2040041)) (node (node (lf 3288604689) (lf 954862086109429812) (lf 3288604689) (lf 3288604689)) (node (lf 1062944631225090188) (lf 8265096202707324796972) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7583965201) (lf 7674539165976971395084) (lf 7583965201) (lf 7583965201)) (lf 811091)) (node (node (lf 6715326495144419672198) (lf 1008922873824018516) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 99517749035156) (lf 8855473082258443518004) (lf 99517749035156) (lf 99517749035156)) (node (lf 8120967253) (lf 7674701303260138422298) (lf 8120967253) (lf 8120967253)) (lf 3162391)) (node (node (lf 6375612447) (lf 7084360455804573614104) (lf 6375612447) (lf 6375612447)) (node (lf 12953567408) (lf 1080969471202246720) (lf 12953567408) (lf 12953567408)) (lf 123709958095008) (lf 3490125))) (node (node (node (lf 1269899) (lf 1035911486507892760) (lf 1269899) (lf 1269899)) (node (lf 12282355879) (lf 9150449837458353291292) (lf 12282355879) (lf 12282355879)) (node (lf 12249124497688531386380) (lf 6272559592575707807752) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 7315497005)) (node (node (lf 1812127763) (lf 864791188308672523) (lf 1812127763) (lf 1812127763)) (node (lf 16040468655) (lf 1116987273641803820) (lf 16040468655) (lf 16040468655)) (node (lf 5839167571) (lf 8191246158425383026700) (lf 5839167571) (lf 5839167571)) (lf 8121147495)) (node (node (lf 2214797321) (lf 1008926172358901850) (lf 2214797321) (lf 2214797321)) (node (lf 1107989974220161174) (lf 8043699250522946633782) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 122610245001371) (lf 8781587019075087368230) (lf 122610245001371) (lf 122610245001371)) (lf 3244321)) (node (node (lf 14966841503) (lf 819738702179123224) (lf 14966841503) (lf 14966841503)) (node (lf 15235375299) (lf 8855473095452583051340) (lf 15235375299) (lf 15235375299)) (lf 15906709701) (lf 3473761)))) (node (node (node (node (lf 1597573) (lf 3457393) (lf 1597573) (lf 1597573)) (node (lf 123705863905425) (lf 8855401009271242670104) (lf 123705863905425) (lf 123705863905425)) (node (lf 963883583311200390) (lf 8265123247394833252438) (lf 963883583311200390) (lf 963883583311200390)) (lf 135805324288199)) (node (node (lf 253969) (lf 1116978478823964700) (lf 253969) (lf 253969)) (node (lf 127555161325704) (lf 7822230229749414133804) (lf 127555161325704) (lf 127555161325704)) (node (lf 5436465223) (lf 8191246156226359771144) (lf 5436465223) (lf 5436465223)) (lf 131957436039342)) (node (node (lf 86321931657349) (lf 1008911878707740736) (lf 86321931657349) (lf 86321931657349)) (node (lf 12953460909) (lf 9150449850652492824628) (lf 12953460909) (lf 12953460909)) (node (lf 6376054855) (lf 8781397857995132813332) (lf 6376054855) (lf 6376054855)) (lf 16712122600)) (node (node (lf 120407060603027) (lf 1117015860944044039) (lf 120407060603027) (lf 120407060603027)) (node (lf 104465551409306) (lf 9150593966940080570422) (lf 104465551409306) (lf 104465551409306)) (lf 53332690034719) (lf 3375413))) (node (node (node (lf 10000343173) (lf 3506557) (lf 10000343173) (lf 10000343173)) (node (lf 15235063971) (lf 7084324429206577840156) (lf 15235063971) (lf 15235063971)) (node (lf 7047094341) (lf 9150593986731289870426) (lf 7047094341) (lf 7047094341)) (lf 66528037642343)) (node (node (lf 1302663) (lf 94565113888779) (lf 1302663) (lf 1302663)) (node (lf 90673421238059478307651596) (lf 8043645201829859950636) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14966972615) (lf 7305577262904345001996) (lf 14966972615) (lf 14966972615)) (lf 132506789224625)) (node (node (lf 84022336846697872777953286) (lf 1008918476045942860) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12148170899) (lf 8855401024664405458996) (lf 12148170899) (lf 12148170899)) (node (lf 9076798001593970114710) (lf 7674737329858134196246) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3482023)) (node (node (lf 121506572230805) (lf 1117024658312331376) (lf 121506572230805) (lf 121506572230805)) (node (lf 864796144030826654) (lf 8043744292016778559552) (lf 864796144030826654) (lf 864796144030826654)) (lf 1004422578034032798) (lf 3547567))) (node (node (node (lf 1630343) (lf 864774695634010119) (lf 1630343) (lf 1630343)) (node (lf 99517413499013) (lf 7084369465202851627036) (lf 99517413499013) (lf 99517413499013)) (node (lf 120410416455883) (lf 792710508083281932) (lf 120410416455883) (lf 120410416455883)) (lf 58830516477995)) (node (node (lf 10805715085) (lf 1008905281637974068) (lf 10805715085) (lf 10805715085)) (node (lf 3288719399) (lf 8265105209906579554348) (lf 3288719399) (lf 3288719399)) (node (lf 132506252353743) (lf 6493974566855176880140) (lf 132506252353743) (lf 132506252353743)) (lf 2023651)) (node (node (lf 1253401) (lf 1117009264881107028) (lf 1253401) (lf 1253401)) (node (lf 4228309015) (lf 9150666023434607001652) (lf 4228309015) (lf 4228309015)) (node (lf 991329) (lf 7674728328156437577760) (lf 991329) (lf 991329)) (lf 3293463)) (node (node (lf 4228112407) (lf 8043591147639215128600) (lf 4228112407) (lf 4228112407)) (node (lf 1597507) (lf 9150539935839179931724) (lf 1597507) (lf 1597507)) (lf 1859683) (lf 3424597))) (node (node (node (lf 24740957921293) (lf 1116976279800709144) (lf 24740957921293) (lf 24740957921293)) (node (lf 8486322024707295297670) (lf 8265096193911231774748) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912724082829) (lf 7231799291609604079624) (lf 114912724082829) (lf 114912724082829)) (lf 1941709)) (node (node (lf 14161191059) (lf 963870384875814966) (lf 14161191059) (lf 14161191059)) (node (lf 12819226791) (lf 7822239241346715402292) (lf 12819226791) (lf 12819226791)) (node (lf 14698586323) (lf 8560199054298754662412) (lf 14698586323) (lf 14698586323)) (lf 974935)) (node (node (lf 88520954929301) (lf 119855827992666) (lf 88520954929301) (lf 88520954929301)) (node (lf 3691421721) (lf 9150503894947532996662) (lf 3691421721) (lf 3691421721)) (node (lf 990912328639266970) (lf 8560199070791429079082) (lf 990912328639266970) (lf 990912328639266970)) (lf 3211559)) (node (node (lf 53330676293661) (lf 7822284261949826400280) (lf 53330676293661) (lf 53330676293661)) (node (lf 13758931139) (lf 9150666036628746534988) (lf 13758931139) (lf 13758931139)) (lf 129757943185604) (lf 3408231))))) (node (node (node (node (node (lf 155659) (lf 3391851) (lf 155659) (lf 155659)) (node (lf 106113677910173) (lf 9150449835259330035736) (lf 106113677910173) (lf 106113677910173)) (node (lf 14295801989) (lf 9150566961834990714964) (lf 14295801989) (lf 14295801989)) (lf 1892455)) (node (node (lf 112711552868493) (lf 864776894657298443) (lf 112711552868493) (lf 112711552868493)) (node (lf 15637815463) (lf 8265123215508996046876) (lf 15637815463) (lf 15637815463)) (node (lf 130306155323589) (lf 7305631303900850290696) (lf 130306155323589) (lf 130306155323589)) (lf 7584211051)) (node (node (lf 14161240211) (lf 100062672109579) (lf 14161240211) (lf 14161240211)) (node (lf 62126769446957) (lf 819754095341912116) (lf 62126769446957) (lf 62126769446957)) (node (lf 14430134419) (lf 7674521155976508391444) (lf 14430134419) (lf 14430134419)) (lf 16712130791)) (node (node (lf 720660063086346376) (lf 1080983766665396314) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 4362510361) (lf 9150539923744552026166) (lf 4362510361) (lf 4362510361)) (node (lf 14832853149) (lf 8560226107782356140102) (lf 14832853149) (lf 14832853149)) (lf 3162411))) (node (node (node (lf 1335435) (lf 3391859) (lf 1335435) (lf 1335435)) (node (lf 8265006124671624773784) (lf 9150566928849641881624) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 5436399685) (lf 8486511197877514797142) (lf 5436399685) (lf 5436399685)) (lf 135805726941383)) (node (node (lf 647199) (lf 864785690750451719) (lf 647199) (lf 647199)) (node (lf 10994736874783047434250) (lf 9150395803058917769260) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7449731147) (lf 8781587002582412951560) (lf 7449731147) (lf 7449731147)) (lf 62129856716849)) (node (node (lf 117108525670533) (lf 105562445267008) (lf 117108525670533) (lf 117108525670533)) (node (lf 132503030833297) (lf 9150503893848021368884) (lf 132503030833297) (lf 132503030833297)) (node (lf 122609976631447) (lf 7231844335302459260950) (lf 122609976631447) (lf 122609976631447)) (lf 1941725)) (node (node (lf 18143888236565) (lf 126453166194790) (lf 18143888236565) (lf 18143888236565)) (node (lf 4094074909) (lf 7822338327135587500096) (lf 4094074909) (lf 4094074909)) (lf 123710025195735) (lf 3178809))) (node (node (node (lf 13221601413) (lf 3473791) (lf 13221601413) (lf 13221601413)) (node (lf 8338730055520019054755) (lf 9150359765465805717532) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 860241) (lf 1117012562409242714) (lf 860241) (lf 860241)) (lf 16712016103)) (node (node (lf 1695919) (lf 1116987274916986924) (lf 1695919) (lf 1695919)) (node (lf 95119232770189) (lf 7896125292435443646508) (lf 95119232770189) (lf 95119232770189)) (node (lf 6510223439) (lf 8781316788803793485836) (lf 6510223439) (lf 6510223439)) (lf 1085497268139327664)) (node (node (lf 100615582834835) (lf 1080976069815566412) (lf 100615582834835) (lf 100615582834835)) (node (lf 1466515) (lf 8855419039062914973748) (lf 1466515) (lf 1466515)) (node (lf 794711) (lf 8560226081394077073430) (lf 794711) (lf 794711)) (lf 3178765)) (node (node (lf 990879889489084556) (lf 8264843990133075312664) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4362592305) (lf 8265123235300205346880) (lf 4362592305) (lf 4362592305)) (lf 6510223393) (lf 3342663))) (node (node (node (lf 684626317392527492) (lf 963853892201398296) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 10846928735012479320070) (lf 9150404801462079504412) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 981897982156300426) (lf 1044949470611832912) (lf 981897982156300426) (lf 981897982156300426)) (lf 13355938164155175485482)) (node (node (lf 14026940553) (lf 98965375500340) (lf 14026940553) (lf 14026940553)) (node (lf 7449468971) (lf 9150566939844758159404) (lf 7449468971) (lf 7449468971)) (node (lf 1080987069898670284) (lf 8560027917512914272268) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 1728691)) (node (node (lf 2214797335) (lf 1008923970718318603) (lf 2214797335) (lf 2214797335)) (node (lf 100617327796375) (lf 8265006136212335362102) (lf 100617327796375) (lf 100617327796375)) (node (lf 1558297154224275530) (lf 8781695104366632828964) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3293467)) (node (node (lf 12819112095) (lf 9150395792063801491480) (lf 12819112095) (lf 12819112095)) (node (lf 13624713411) (lf 9150548943038434689100) (lf 13624713411) (lf 13624713411)) (lf 1859779) (lf 3473755)))) (node (node (node (node (lf 548883) (lf 3539307) (lf 548883) (lf 548883)) (node (lf 123708011454623) (lf 9150503878454858579992) (lf 123708011454623) (lf 123708011454623)) (node (lf 6912860231) (lf 9150593983432754987092) (lf 6912860231) (lf 6912860231)) (lf 61029808136231)) (node (node (lf 112711552966797) (lf 1008892084880637963) (lf 112711552966797) (lf 112711552966797)) (node (lf 15637717129) (lf 1008892085552283676) (lf 15637717129) (lf 15637717129)) (node (lf 121509793800333) (lf 7453232278088559411208) (lf 121509793800333) (lf 121509793800333)) (lf 7449960527)) (node (node (lf 29139004497941) (lf 1116992772475125814) (lf 29139004497941) (lf 29139004497941)) (node (lf 11216124835161333678096) (lf 7822284277342989189172) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 121510330671253) (lf 6125039689778361270292) (lf 121510330671253) (lf 121510330671253)) (lf 16577781943)) (node (node (lf 87971199090824) (lf 1035951068658057312) (lf 87971199090824) (lf 87971199090824)) (node (lf 1405189058732671000) (lf 8265123229802647207990) (lf 1405189058732671000) (lf 1405189058732671000)) (node (lf 14832804045) (lf 8191291228506517274698) (lf 14832804045) (lf 14832804045)) (lf 3506477))) (node (node (node (lf 1597603) (lf 3187075) (lf 1597603) (lf 1597603)) (node (lf 1335331) (lf 9150593950447406153752) (lf 1335331) (lf 1335331)) (node (lf 663623) (lf 9150621006130030886998) (lf 663623) (lf 663623)) (lf 9076870068535266394310)) (node (node (lf 1187975) (lf 918828891312324652) (lf 1187975) (lf 1187975)) (node (lf 783720904639398026) (lf 8043600165833586163756) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14027448523) (lf 5903624713299868942348) (lf 14027448523) (lf 14027448523)) (lf 13577312605488510795824)) (node (node (lf 7822122132367603810436) (lf 1116998268757737483) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 132504104607889) (lf 954862084163272756) (lf 132504104607889) (lf 132504104607889)) (node (lf 135804653068439) (lf 8560036930209727168534) (lf 135804653068439) (lf 135804653068439)) (lf 210014640652350)) (node (node (lf 10478020867438799962132) (lf 1117019160754192486) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 11732417495893667069982) (lf 8855355995265201438784) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 123710025162911) (lf 3162431))) (node (node (node (lf 73735) (lf 702645114081869848) (lf 73735) (lf 73735)) (node (lf 11611185315) (lf 7822230220953321111580) (lf 11611185315) (lf 11611185315)) (node (lf 1663051) (lf 9150621011627589025888) (lf 1663051) (lf 1663051)) (lf 16712016103)) (node (node (lf 2214731785) (lf 864790088797028363) (lf 2214731785) (lf 2214731785)) (node (lf 792728653582860428) (lf 918828889097732140) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7583965261) (lf 7231817308207136849932) (lf 7583965261) (lf 7583965261)) (lf 974947)) (node (node (lf 118209782161559) (lf 1117004865827602443) (lf 118209782161559) (lf 118209782161559)) (node (lf 99517816152213) (lf 8855446060660679245876) (lf 99517816152213) (lf 99517816152213)) (node (lf 712729) (lf 7010483408616565243930) (lf 712729) (lf 712729)) (lf 3260687)) (node (node (lf 2214846491) (lf 8264916047727113371672) (lf 2214846491) (lf 2214846491)) (node (lf 11806208975238779502624) (lf 8855446067257749012544) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 123710025113761) (lf 3375437))) (node (node (node (lf 352267) (lf 1008889885857349643) (lf 352267) (lf 352267)) (node (lf 88859811120685952352403462) (lf 8486367050803601473564) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388921925) (lf 7453115184498247565320) (lf 44535388921925) (lf 44535388921925)) (lf 7315742765)) (node (node (lf 7674638256168252833928) (lf 1116991671687872523) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11879702699) (lf 1035922479409578028) (lf 11879702699) (lf 11879702699)) (node (lf 1080987069898670224) (lf 8560081960708442816524) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 958517)) (node (node (lf 2214797333) (lf 1117010364392734806) (lf 2214797333) (lf 2214797333)) (node (lf 135801968320663) (lf 9150449851752004452406) (lf 135801968320663) (lf 135801968320663)) (node (lf 12765570287405265141786) (lf 8560181054193896308774) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3490077)) (node (node (lf 14966579355) (lf 7896026202248525037592) (lf 14966579355) (lf 14966579355)) (node (lf 14161600707) (lf 8855446073854818779212) (lf 14161600707) (lf 14161600707)) (lf 15638225093) (lf 3318163)))) (node (node (node (node (lf 1138821) (lf 3375473) (lf 1138821) (lf 1138821)) (node (lf 106113677893777) (lf 8855392002071987912728) (lf 106113677893777) (lf 106113677893777)) (node (lf 118211393151171) (lf 1080980466318524500) (lf 118211393151171) (lf 118211393151171)) (lf 128108608643239)) (node (node (lf 7527046286980976582794) (lf 1080949679992307723) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1044931881714614408) (lf 1116978477548781596) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 8707854109071898083468) (lf 7305793433487435923464) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 131957436235982)) (node (node (lf 117108257235091) (lf 963875879145439243) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953460911) (lf 8486367063997741006900) (lf 12953460911) (lf 12953460911)) (node (lf 990909030104334484) (lf 7231844334202947633172) (lf 990909030104334484) (lf 990909030104334484)) (lf 991337)) (node (node (lf 10671595675) (lf 123154631311456) (lf 10671595675) (lf 10671595675)) (node (lf 12752142490) (lf 8486511180285328752694) (lf 12752142490) (lf 12752142490)) (node (lf 1826911) (lf 8781695128555888640080) (lf 1826911) (lf 1826911)) (lf 3244337))) (node (node (node (lf 4630585349) (lf 3416479) (lf 4630585349) (lf 4630585349)) (node (lf 11208532131) (lf 9150666008041444212760) (lf 11208532131) (lf 11208532131)) (node (lf 581641) (lf 8486511200076538052698) (lf 581641) (lf 581641)) (lf 9076870068535266164902)) (node (node (lf 1302667) (lf 1008900883591462956) (lf 1302667) (lf 1302667)) (node (lf 26941055131661) (lf 9150404810258172526636) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893198023) (lf 6493920523659648335884) (lf 13893198023) (lf 13893198023)) (lf 132507191877809)) (node (node (lf 7822230220957885309060) (lf 981896878281670732) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12282405043) (lf 8265105214304626065460) (lf 12282405043) (lf 12282405043)) (node (lf 1108007568553951382) (lf 8781505945485701529622) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3252619)) (node (node (lf 88521223397517) (lf 136348770959466) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691372719) (lf 8265096213702441074752) (lf 106115691372719) (lf 106115691372719)) (lf 1008928926708973726) (lf 3350935))) (node (node (node (lf 1122439) (lf 810731505138958360) (lf 1122439) (lf 1122439)) (node (lf 1417381) (lf 810733701947621404) (lf 1417381) (lf 1417381)) (node (lf 99739700883462732043010058) (lf 1117019159479009382) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16712081641)) (node (node (lf 5436088337) (lf 954862082686615563) (lf 5436088337) (lf 5436088337)) (node (lf 1062946280693858444) (lf 954857686116761644) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 101553901350691461298487312) (lf 8781343810401557757964) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 811059)) (node (node (lf 7895918115861830975622) (lf 1035944469373550603) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12148048020) (lf 9150620987438333214772) (lf 12148048020) (lf 12148048020)) (node (lf 991317) (lf 7674755346455666966554) (lf 991317) (lf 991317)) (lf 3211543)) (node (node (lf 2080595991) (lf 7527082313574408159256) (lf 2080595991) (lf 2080595991)) (node (lf 12953567392) (lf 1116998268758081600) (lf 12953567392) (lf 12953567392)) (lf 1013431976714698912) (lf 3539277))) (node (node (node (lf 1400971) (lf 83569997447175) (lf 1400971) (lf 1400971)) (node (lf 15503581351) (lf 8265060165114212745244) (lf 15503581351) (lf 15503581351)) (node (lf 12249124496039062568972) (lf 7674512142180183867400) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 1974509)) (node (node (lf 10134659219) (lf 864791193341919286) (lf 10134659219) (lf 10134659219)) (node (lf 11745452199) (lf 9150666019036560490540) (lf 11745452199) (lf 11745452199)) (node (lf 6107603027) (lf 8560181039900245147660) (lf 6107603027) (lf 6107603027)) (lf 8121147479)) (node (node (lf 2214797321) (lf 1008926169741606923) (lf 2214797321) (lf 2214797321)) (node (lf 1107986125593821334) (lf 8265060179407863906358) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 999920078253867210) (lf 8560081977201117233194) (lf 999920078253867210) (lf 999920078253867210)) (lf 3277089)) (node (node (lf 8191210140627843104918) (lf 8855256894083166552088) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1613893) (lf 9150621000632472748108) (lf 1613893) (lf 1613893)) (lf 15906709669) (lf 3490145)))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 1204359) (lf 1204359)) (node (lf 123708011454617) (lf 9150548914451132366872) (lf 123708011454617) (lf 123708011454617)) (node (lf 1035941177349128326) (lf 8486484176279750525014) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 128108608413863)) (node (node (lf 385041) (lf 810742494416699403) (lf 385041) (lf 385041)) (node (lf 1400875) (lf 8043591158634331406380) (lf 1400875) (lf 1400875)) (node (lf 6376005711) (lf 8560181037701221892104) (lf 6376005711) (lf 6376005711)) (lf 1080995317645164718)) (node (node (lf 99516339658901) (lf 1008911876090232843) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879686289) (lf 8043699249423435006004) (lf 11879686289) (lf 11879686289)) (node (lf 6376054807) (lf 7674737328758622568468) (lf 6376054807) (lf 6376054807)) (lf 2040040)) (node (node (lf 14698127515) (lf 1117015861950873696) (lf 14698127515) (lf 14698127515)) (node (lf 4362575925) (lf 9150620988537844842550) (lf 4362575925) (lf 4362575925)) (lf 53332690001999) (lf 3424565))) (node (node (node (lf 11074084997) (lf 3539325) (lf 11074084997) (lf 11074084997)) (node (lf 11476983971) (lf 7822194192156302082076) (lf 11476983971) (lf 11476983971)) (node (lf 5436383241) (lf 1035947768177016922) (lf 5436383241) (lf 5436383241)) (lf 7584161895)) (node (node (lf 1433735) (lf 94567328989228) (lf 1433735) (lf 1433735)) (node (lf 90673421238057828838834188) (lf 8265006130714777223212) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16040714439) (lf 7453151215494289850380) (lf 16040714439) (lf 16040714439)) (lf 1085498367919587536)) (node (node (lf 84023517438318590189256710) (lf 1035940071326973963) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1499315) (lf 9150548929844295155764) (lf 1499315) (lf 1499315)) (node (lf 6510272597) (lf 8191246163922941165590) (lf 6510272597) (lf 6510272597)) (lf 3178761)) (node (node (lf 121506572230797) (lf 6346382606463792283672) (lf 121506572230797) (lf 121506572230797)) (node (lf 1581121) (lf 8265105220901695832128) (lf 1581121) (lf 1581121)) (lf 1843297) (lf 3211591))) (node (node (node (lf 1122313) (lf 864774700399067160) (lf 1122313) (lf 1122313)) (node (lf 12148121765) (lf 8043600157037493141532) (lf 12148121765) (lf 12148121765)) (node (lf 120410282221763) (lf 936825696159399948) (lf 120410282221763) (lf 120410282221763)) (lf 13355938164705535475786)) (node (node (lf 11879456909) (lf 1008905281906409524) (lf 11879456909) (lf 11879456909)) (node (lf 4228259887) (lf 9150548925446248644652) (lf 4228259887) (lf 4228259887)) (node (lf 132506252353741) (lf 7010483400919983849484) (lf 132506252353741) (lf 132506252353741)) (lf 2023635)) (node (node (lf 18143619768341) (lf 1117009263874179083) (lf 18143619768341) (lf 18143619768341)) (node (lf 3691307031) (lf 7527136373262611120182) (lf 3691307031) (lf 3691307031)) (node (lf 794649) (lf 7674755349754201849888) (lf 794649) (lf 794649)) (lf 3326231)) (node (node (lf 6375596055) (lf 8264952076524132401176) (lf 6375596055) (lf 6375596055)) (node (lf 4765294659) (lf 8043744298613848326220) (lf 4765294659) (lf 4765294659)) (lf 7181492323) (lf 3490133))) (node (node (node (lf 42334217805837) (lf 774704907143184412) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879637157) (lf 9150539909450900865052) (lf 11879637157) (lf 11879637157)) (node (lf 121509793849541) (lf 7305586267904576503816) (lf 121509793849541) (lf 121509793849541)) (lf 1941677)) (node (node (lf 10403111059) (lf 981884780365135883) (lf 10403111059) (lf 10403111059)) (node (lf 16040452263) (lf 7896026217641687826484) (lf 16040452263) (lf 16040452263)) (node (lf 14295916739) (lf 8781559983183671934988) (lf 14295916739) (lf 14295916739)) (lf 974903)) (node (node (lf 84122774184073) (lf 119853881704459) (lf 84122774184073) (lf 84122774184073)) (node (lf 8120623157) (lf 8043735279319965663286) (lf 8120623157) (lf 8120623157)) (node (lf 999919527894007962) (lf 8781505959779352690736) (lf 999919527894007962) (lf 999919527894007962)) (lf 3227943)) (node (node (lf 87045020344130017658339344) (lf 7896071238244798824472) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 14295802051) (lf 8265105231896812109908) (lf 14295802051) (lf 14295802051)) (lf 129757943185572) (lf 3424615))))))
set_option maxRecDepth 524288 in
private def p31021 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25a0abc05902ad068e03a81a288430174210442380ba108a20ec05d083937b61f68dec9b47016c6d14ef78076036c0334ef586023a523c3c78705493aae33e87289caf079402c817d1cad1e3640f878c9ce701640f2818102a91f6616f80d507960c223c4c35b0f051d26739878889af076402983611d5502ae055849f0b8a1d2441787730fb2080c18384d69de7007c016841e884b01742124ef19cd61ec2777c5b90b763a76281857c8f6b1fbc3da478385d2014c0ec8e9d075d1d9e3b387829ddb0d7c72a477f8efe20ac3d847cd8f6e1f32775c07503de3b5a774c1e501913b9e0a381089dcb01046e34ee385f61a82770c0e300cd02ae06c849f01553b7e31f84f08e9f1d3c0554edd80a60d847334edb81da3b6625880c89daf03b476ac4b301913b4e18c80c89d3b3a743d84ed1809e3912767c06f1d191efe3b087be9d9b146c2de4ea380b63a8a753cea704053af61f18ebc9ccf399c0554e4b85c6392a765c0ed1d9520c63df87c990621f22765c07705de0322233c07908cd0c9e19380c89cd302ac734813e88d701e42354ec980b60bc40644ec7896616f2762c3611ca93b0e1b08e8c9d83196441247538ea602aa75fc04f02c604fa75ec65b08b53aee15983089c9b1d2405548279c9a09a236dc837104e1b6a75bc04f1d6d3ae63a087969d6f00d40304eb582c6033c16e8e549d670f2c1874e55809e39d43f7878304ce00340028e549ceb013c3a2875d1ce9399e733826c8f67204c3d94e59815639641014eb19cd61d8a757c2f50d411f1e3db87c68ecf1fbc3b3474b8e9602aa756c2f50d7d3aae07a813c9d5313e42cc8568854701bc1514ea79cd61dd2752c6470e313a8e30f84229d43087c2ed47e5908a20dc3f247518ea202aa74fc4b30bb537ee08f83528f0f1e1c6fd83089d3b20ac3bf8e4a9d3708641ec4e998dfa1684398483390661c9274bc6b50d393a5625a80c89cf7036c73d4e93905e1e1a748c2350c1e09ba747c82b0efd1d0641587409d1b01440558e6902893a2e3c48e73061936ee723830c904b1b6c3928dbb10493a2642087309d0f1bac71c88418e4a36ec420483990721c9273bc06f00a608d473b82a50efa3a1641887889ccf399c3bf4e8384320f6a740c0531ced39fe32986c09cfb095c1684e7b80e600ec048474d8e9a02aa3e0c82b0f8139e63c187ef0f8939de11a82689bef0f8c29184148eb305a47224737807a37da39ac05101a205a405587490e9a1cd439b873f0eb239d60308003027939ce41887949ce301e4737c4af019139b673480aa8f371e6c0554e6b90561d62734c7591ccf20ac3a6479b8e9e37d409e473b8e761e6a3aac82f0ea939960288035019e058c722c0610156391439f476590261d92731c3f70c0539860eb813c80cf015c0334e5f879a0c223bdc82f0ef51d8641887609cbb02ac3b088310e9507fe02983cd04ce07fc3bd882f0ee5396e0ff80ab1cb339143b94e5781ee05523adc75b10261e0272ac13d00c2394e3aa882f0e7d394639d87829c9f2114403c837100d39363c180ab0e761d42725c23504cd39261848e4781561e4c722c82f0e91390e32a8718903b1ab439ec73d1039390612c83509c7f163c28842438482090c3744e3d80ca063271dc14f06ed38e637987309c6f19a43944e3583f20f6a19bc33706a5389639285c91c4a20d2719c70b0e3538c611e80309c5f1c2438d4e2d8dfe1cc2715c11f1c4d38a609485129c4f0ce41a94e25906e1fca711c4fb1c43164409085129c3f0ce409283529c3b1614394482990521b6a3b5c76b0fbb20b43ee464b8c96378a3f1c8430fc5386e10c85da9c330e5c1cc8345055d1e7e416879e865f0cbc18d80c89c2f0bdc1574e158b1e19f4200849089e31cb435588411086205a273c4e7016a13c2709c5fd1c231c9c2884e0f803200b4204423b847608e41cd4e0d872e0e6c705c07704720be41574e098a5a1494084434f869e03ec0964dd587da3752703c079096e0fb42354e0582fa380e07b812c9c03327c6528435193537fe1868dfd8ef637ee41787928f5f20bc3d74225816a03141124c9f888e10bc64f4df980ba107c386841c9bef015c071818300cd1f0e3e18df590261d6a30ec41f0c2b185430e86e89be70ce41a84df183d216e26f7c0bb018200c211ec23b047a1ba229ac70d0a6a017425b841e9bdb017425b841c9bd71c242da4de98d7e1b1c17a8de7898203226f2c6dd0dc614da6f1c7070e39378624d84d69bbf166c2e4422d815e02f41144227845a02c41134ddd8b9e376e25984ee9bb3030c1144dd785ea1a7a6eac079096e118a29dc53b0dbe14d22e8c5d10e51374e25984ef016216e26e8c5370a6a1c346e74dc580f20f9c6e24dcf896216de02e83e5083d16d62db80c50b6937360f485cf1b9712cc2dc4dc980ae12c420f4dc780ae039c0334dc588f612bc231426389621072128c26304a200c26e1c5930e513706229866d1b7f159c6dec7250fc636ee42188329b7319b422986629b6f1c943c6881f107536d63408db38b161ca26d8c6e70dbe09e41bb4daf88a615b26d6c62b1b4536ae42188409b5336a46068543185536a62a485551805369e27f85010061369633983070d61368e11f82f704f936862cc8d9f89f2159a6cec67108e5366e2a6855d177d2e262a6855d1711366626784d317e1) (ReplayFast.packedGroup 6 0x19dc363496987ee24fc7e089690a1e3f3c3944969927e3f0402583f700e201ac4ab840907ce25a44d2847692d301b403887cf0fc615047b389690aa625ec7a389909f9f01c403586691f5e3e7c23b49a993521ca223ec47d09cd1ac639c873d0d613f3607080949f971b742ff4fc98ca21c7a7e3c6e50c053f067e08fc592ae3f0e08f89ad0a8238bc4b44fc180da01c40358fbf12f63f042c78589127e26442668f970fce1f4c4d284749f83144c36f811f0e3626b27dfc58309fa144a7dec339073515be2d1856e9f5719ac7d54fbb89fa145a7dcc06b00de3e127d7c07100de19a47d74fb784be0d524d2c66d13493ed633789a49f67097c1ab4fb1833e072208fc11f0aba2642331c66f10661fec3314fad852a0bfc3504fa98e220dd27d3c32b0d8126a6038806f0cd219f433b893f135226947b98f9f1f553e6627d85149f2736dc15f4f898e72201433243e98dc617fc2fe804d07d2102208fc11f0aae15344ab89691eff16247bcc4fb0a25156e2008602823f042c036806b0aba264408f87230ab606cc449858d1c6d21ce388814f06e9156e3b4811f0fc615744c88f7f1c6d047e2ad811f117621cc44983a71f2521ce439855d132223862c687288ab73de44bd810b0dd601b4038806b0ab521ce7bc897b02161bac036807100d619fc45d811f0ab720cc41d87e30ede3d9c0d98f9912ad047e1d483a511262384094811f12ae156c4394f799f4e3de47d486eb00e201bc7c488330ff63eb27c4cfb11f5215744c885810de601c403789a50d0e3eac40288470e5a165c2bc867f1f1222ea7d8c4fd0a06255c2a189689f5f19dc4d48fad934a3eae34386629f5319a47d3c55d13223e962c087289f4708641eb4fa18ede20ea7cfc7fb0f9d3e76388814f0a6d3e667cc88929f3717a40184f9982520484470838b10e53e5e2cd856a9f2b0cac1ed4f9391c23e4612f8df29f1f13447c6c67108e93d262f48f489f171fec419432789fa15da18ac315064d3e261d4819f11253e1e33b87289f0b0c1c15e4f83822a06ca7bfc06d00e216042c48f7e9f030c941ed4f7f92f63d9c4ab4f7d8ca21c627bdc32507b13de633b89a89eef08e41574f7380e201ac7b94f75863a0f527b9c4d108e93dc6036806b07463dbe0fe81b09edb12cc27280c89ed7161c7b4c19f0af13d9e27b856c9ecb1f4c3b64f6380a61f143e08e510e9a3d8600482689ebf01c425387bc9ebb011c0494f2781d63c9a7adc1e901d63b523e1c0510a4620d43e181448e8f1d543a34f5985be0f2c1d74f5785be0f2c7aac7510f6a0eba7a9c03b01253d462d88f4f8a0615da7a6c0b501661a727a5c35d02793d262f380309e8f140c2c085a70aed3d1615982331d153d0e06384ea9e8317bc3744f3f8a3e0512313c6210c4e1ba279ec5910e510fc61f883ef0dd13cee1f584089e7312c420f4f3789f6144279ac4bf083d3cce2c98eaa9e630d7c09e4f2f86be392a796c35b1c953ba602c8ee88d771aec3944f2b818e13a2794c56303293c9e2e782289e4b163c3944f23876a0322790c2f303ea3b5a78fc6791b85379e0fa8de69e3b19e43944f1b81ee056a77ac1f100b23bd278cc607083d3c5e0ab802d08393c5600c80669e27130477e4f1187ca1072787c2dd0c161a943494de78602379a785c4bd1e153c363ad826c9e1714b42114f0986be3982783c58f0a253c16296841c9e0712c42744f018d721ca26ffc2dd0c161a946ff82689dff148c0a24efd86021a7a77dc3e508493be625f85b69db707c475fc0f702a93af618084bf01913a2e16d8e8b05493ad6070848901291e1e03782b304661e1a1f5c3eb07d21ba2166c2cd0e513ace0308e531cc13a46420872c9cef03ac2744e678faa20ea732c03f00cd39360b18e6086f31c441b9437186e21b841bc4e018e2e0e3a6fbc4331ae102ae06c80aa83ff03540ff478785b61e1a413c053104d36760298e668c3b017430e4c9f807a019a421c1d11cc914d629a8536907f0b7c759483d80e23af241bc0551d2120d62528df6905f18ec700482d80ba3b6a415c1d11d7d20a60e88eb4903f0b8c73b48158892327a030c04f00c1064e036819284cf014c13342a580de0a920cac06d032911660388458882b015420a426b80a609aa137c05304dd09a6029826884db014c136414580a2051209fc051027d05060288140828701440a1413d80a204f222bc07108ad02060358080902713446ce434d8dde0d32286c6ed0a190a9e03782a688b701c422d480b905a20a23ffc82d0ffd1fe641b88348fa320dc3e8478b906e1e2a3d4c82b0f511ef64178e4c8f771ef43dd47a58f7a1e923c8c7bd0f211dc63de87708fef1fe43fb47e98ff21fa23efc7f90fbd1f563fc87d48edf1fe43b74805903e202a400c81f10011f4e40f87d28ff7210c40247f190861fea3dbc7b710291fbe3db87f08fb71edc3ed47ad8fde1eb23d5c8130f551dde40987768e4b20fc392483b907a1c9241ac8350e491ce641d872480271ce40094e4b80a6392a730c0f500a23982751c4b11d45385e03b8e16869f01241a7426380ba098a6eec0eb1bb9118e03c8462813301cc04c409580e602526d6c05b1b59119603c846488d301e4234427d80b609f2157c077055d107e02e841e82ab01640aa415980b205620adc05902b5024e0398092812301cc048409780e6)) (q (ReplayFast.packedGroup 6 0x115e1f2826287c30f842378456a193186479a4e17847e385a863c2e906b63672862c175019e0182861c4b90aea16e2860c07900b20dbc1b382430dd20fd40184699846e09f234bc697018e1a62758ceb1032942fe023809092ab01040334953a17e25542a48952a17f15542a18964a0eb183c83a50bd8b26072a855c059215610b42198d3aa17708c483e44818182008c2408464a17315d40d150b783a2035473450b580b2017429d80c1017a3efc2dc50b383be42c6291813e810306b40668080a15f17f4856c6e30a2d42ae02c805718fa109c64050a986c220a2853c6890c21429634483ad1ff5428e06882dd0f7a39a439f800300c1428611a88269d030b8c74048318e2220c2007c00f0829427e33d8728a13b3a3c134509b8046005433e84089a8b10cc6a25099889211346c350978bca17fa84ac6e30dba14e2849c01f002a370c097463785d23b12319c6370dba18ca848ccaf03a232aa847c7550279400e27d8f069b171bcc3964c9d83ae400a63cc67908c9241648286550e3231e464e4ca98cee17f20b7c05900ae05ba64ec05d00ae32a46c5844b193932a62198431195142363848718a1171c246b8508980ba016c02b842f08923232681c0c1017a017402c85bb1a0616e26b8c05d00b235b627d853898f3030405e87090b75241638d8c79018202bc383870b0e3e195c2778d711ada2412681c5030a7131e606080bd1c5e16ea639c16d18f105be6818c7302de05946384c7380b2340c02b8c7902c231ca681c17502e205a4681507f84de1d6c0a24d85818202bc277867909d135c630380c1017e02bc02e805b09de1a7c6b88d850c1e36526b6c05b00b241fa69fc05d00b6016469f835f1ad9421e3858718a10b161c3944d2980b2015c6948c8102ca3222694c17502d234a2841c67f0c0942062f28634a0ff35c41af8d449eb3074c7ac507d85ba209a776c1691dd941ee37186e7048d41e619f8396a0ef08c483ac2eb04d141ce00e8023005200bc6d38514a0e337bc20f49c5939227141c489c0a0df02d405986a0a0db0f9c2314e5b83a60f2472d506b878e0c3a834c5650329419e0eb80f50289419602881df0ea1418e1fa86e882fb05f40ab506185c609ba82fc23f055d41760ee8144a0b7161422e8f50a0b3101c0248602a0af088427085d6a0ab12ec1fa8464a0a720143f35051939a01fc4e1476b80fe0ea43b5504f8cea11ca826c4fb20971c44374453d8a0615dc391853ca093079c7f150458cd6166c82286d50da2411e32f8e4f0e5941162cd866b1f8240e2821c3a9207d410639381c7038a010c04a503f8cea01fc81ec7390fa611e281dc7110a65046e19e811b06a940e62cd85669027399c40950378d0a177c32f476b836a1dac2865035808e0262819c3d506061ab2129c07300ee19fc1294d37843e0f5a698cd3706b634c2818c58f1d5540be38185df104940b626786aaa05701e403a85870af5342e2c58d0aa053087c0c450278656409610f83daa04736ac397501b8cea406a685c6791a1522fe33688bea043095c16742d380e601dc19282d2a03b01cc03a901ca03f1c943b881b29a1701e403984df0925336e03b8d0b19b606a40d58d1099b7342c0398077196a069c66d501d8b1a08640e3501b8cde251280cc4530cbd405e2298566a02b01e403a858309fa15f2809c7390e7a1aaa169c67b05a5402640e87389a970cac1ea4d0b80e601dc03a8ccb1a9606b46854d4f9f16198266fc8410e5d26ce39c873d0d5d230e46189b30ce622fa461c66b0cde230a129c25305a9333666690091a2a06ac66f4ccd999a353a808c2590531403e03c80751d39403610983d6a017243c498837b11e1343618186ae999b34340d68ccca013069c0d48cb8a00f011c04a4831829e13ec28885370a7212f42db445b8cde1a2c3fc88451ff50f8e25183e3082a20c422d5005894e0f8c3078414a00703d4734500188ca11ac2c281369fff01c425287bc9ffb0ba40f0874c82d705ac0a142c581be0b1404a4ffb8df61cba7fcc1e701913fde07481e901913fd625f84229fd701647f54ff38a063da2714c58d09f638a27f8c47108de32ea7f7c16b19553fb63f285689fd7017429d4fe981d603746604d439a82350c3058d2a9a3b0b741708d1c9fcf01240994fe58c5609f27f1c07705f203227f0c0f301ea32b2246c48d012a19ec2764e6980a239a27efc5eb1fbb1c3c3744fdb85b60c243a482a29fb31a9c1874fd783d603fc0ad4fd5897a108a391c4b70e4539b60e88e6d02853f163308fc387560a7c1ca4fc18fd221243f388050d0e197c367872c9f6b0ec419f83949f5f3ebc1ed4e43843e16247214faf9e42176a4c8c21f132126b62c689689353084c4c8c31d07b525ee2c4872892af1624288493f8e163df209bc5030af104c609b80190261248e343872e91770f5438c83ab0de21cba449c4fd0a2121362c38f868e470fb420f411f9f82042c036807100d6047c4c8884d1f86255c2c785910b0624fc449897b099a3e5c3f387eb0fa61dc423a87230365213608f89a91321047e42680691f8a26b445d811f07520e8444989230432390e2ed85d507b63c841eb49ad9f8a25a633f8728823f047c4d68e431f8a25a436f8fb50e5214447d78957100a3f4e37687389f8b16247e24fd18a223f3e36f871a92d325a42008fc4934b) (ReplayFast.packedGroup 6 0xfd41f391758ca617f25b0c4090c052bf657e8b3322ea2eea57ecb6115f91b6636c834ca3230e248b9518f86f62e728c6c3211cf91b6636c850ca3170dec5be51898bca19142ff511d895e44728c3c50b034215e25bcc37f16f146161d883d4a30712bc232518187560f52892c66d224945fe386862ea2fb0cfc7ef517b87da12dc23251798dce0e5a8bbc4bb0d4145d61bd8b86a2e70dec533517186f62e528b7c543150145b62a18c28a2d7163c23d84af0a2213fc27e846aa07740ec29d5169816a11aa8b3c4af0ba545961c58a00a2c701e46d385110a260f9c8b0c1190061457e2d18566a2bb1bf42d18e88892f11ac25784969dcf045c7735151818a0ef287ed15117ad29c653890fca23715742a68c28a1ef43dc58c50b9a172446c8adc92d06fe23ca8acc6eb0dde23b28abc02d003a04ca4fec389071627f25b0c38906fe2d825b2c37f16c945561be8b94a28b008c8a25153863a0b5a8a8c387146944b65ae912d16a1453e12b8602a29b0e0c58b514b8ff6205a8a4c6ff075a1cba57ecb0f07062bf2899d13316292c061c18b00840b08140645147842204ca8a2c0c108d53e2638485328feb1fd436586cd0cca414c2b647f590663e243f187f4a28711fc39451418e1e0dca89fca5507462c5a5c2c37f170944f637186dd0a6544ee1ba913983d603fc0d15137875a2c1a89ac2490c05398e1248e62a2670e0c5815131874e0e7c53a512f94b60e8c58e512da08a2d22895c65504ae1812894c1910756202c1998396a24f201c40c86aaa24b177c7c44c178df61a243964c119822305a1ddc3bb06e929ce1d3839f14e530463448c10a2471a1c3458c4c98271a1c3458c1296ab1a1c3458b54a24300c41a3882f8a0e1ba240ac82f1029447e6d58e9aa23b12ec3614f1b9e360632191c32305ad446e1c4911986f6242a88bc4110c21199e2ef868b0ccd445611c860296d70e245b5511386ee0ef2888ca5907462c6a887cfab0d0e2014423872ea21b10141308602a2172a6408a8c1aa2131bac3768b32a20f1a247fd510585f61b0a881c389176d44061bf8b989cdb014473650ff93fe10445014f8b9f5619ac7c54a71874e0e7c53850fd94ae0e8c58c50fb85f61b0268ac32507a9344e68983c71a2943e60fe8bd8a1ef0e0c58350f396362c241c18b5ca1e3078c11450ed900a3da24eac9e713aa0e0c4e9501f8dda0e9c08a901e96d70dfc5b550eb85f61a72861c5550a7e2cfa85cc8cd11da0e0c46450a78df6429a835c2df20d53f6606c8fd89ffb014c7fe4e5f81aa397a3e1c1df0f8541163439044a0d3076c8344f3f83be3cfa7e0c66b1f813d2e0ee8f4a8adf13e42b74f738ce23dca85ac2e5054520fe06a883e907b128c41e483785ce20da41ac05510691f5e2c387d6a06f160c87543e189360f827f9c1ef21853f960f790b89f733dfc85a4081807202020bec1e502f93da633590369e4f0bfc7f24e9b875a38b26d0c5871fe5234e0f48f26917f19d445f42cb859622f404a48c188ce11941f98f68917b006c00e88ad855e031c23247f58daa15b23ebc19f0af512360cf85790dce0e6a165c0b3016a0abc017846485930b24165867713610b2e46982c90cee1bbc45682cb0cfe19a4460873900e201ac037878d0fa6201415f84770cca09241fb85dd0bbe1804324811e85970e9433f867711810b2646988ad0e4e01b4038806f21da1f5c2cb8da11f7215ac4bf90f10f9e1f4c6d587f521ee0e9487988bd033e0b2c4ca84d10b9207e40e382c9010602246a88d5309721232165c5970e4e169c10c896b038e1bf4165873107563a6a87bd0f10fa61bbc3348738a1e343b403680711b4222b437787270cd201ac7b98475132a13142ed81f9043243cc44a87250ee206c27dcd0ed115a1c9c334806d00e201ac3f387eb0fa61dc47b98475132a13142ed81f9043243c26d0c67f21ee43b46d086ef0cd222f46db8fb8a1ef43b44924da1873e24923ebc8d30fae43b46d08995115a1bbc393866900e201ac492839f0e721f4c23a84c50ba5368687688ad0cd23dcc3e986ef124a0e7c39c48b380e225ac6d0897e8faf234c87688ad0cd21f5c4ca8f730f9e1f4c6d587e321ee19fc4598727033e3fcc2bc86e7072e0eac74c896a91671bbc33488b3074a1ce2459c06d00e23e5c45950f7a1da1bbc33490f30e7143d618183d8a1e70e9c44a47d791a643b445687270cd201b4038806b0ba6175426281f9043211d43eb877121e322541d381b0a1df01b403890eea1db43b445650ef89e613f42b68976a1db19a4038806b00de3eac40687d5099e11d2875c19f219922b6377866900e201bc33f86770cfa250c4a488ad074a43a67c58faaa1cf36dc15e50e3867e0dca7e8c30307b523963938fd091a7239433e88d291cb01c403586690cee23a426784750f9e1fec87188e4a1cb1bf439650e38cee438c474503ba076395a410c7d510411c7628886df0e39193e3278de2a1c701c40378faaa1c30d7c86c50df8dce0dda86ec339072d3c6e0ac8f1b031d436e0708096a1b308c413350d7898243560fa85b8a0c308d483050d3809204d284cc3a707522a9a638c5890a2505ce0b98c70994b1c443878420905f42644174815a13220546525099886e4262868c75b0285433e11882e904cd3d4e06d8f52a19b13f42bc50cb8dd20fac237c5ed0061))) (q (q (ReplayFast.packedGroup 6 0x48c461d868715c22ac48a28591057e2fa445c8c3d1e6e24e45e391bd171e1464090837d144124f668683d8927324e41bd8b8e92732b841838c1d0dfa47cc1d588bd8e5e211c39e84cf0d5d22e69188ab115c230ec34383a50dde0e245e38739100a46c47da829f1c2e19843c585df0e1e30da3c5c3b121c50afe1d2897512f2164433e8e15092a131403d808b116e156c2fe82490c761aac40c878b05820afc183829f178e3ed432a9220916f164437185e90bce458428b46d5979a48c48a281b7177e100427386d5074a22dc57588b915da2b2c6b28453099e2b742d18d8e8dab2efc2008bcd036e48c455886ef0b2222f43438739106620146d587e30daa2fc449c893d1872359620383ff0b2213ec7c48f79023231343848031068a1ba2626c5e90bca41c245ec40115621bbc5f78c5508a61ca439c85f5100a22f46f18c4c977f2f3491885911e662efc1d28aeb15963cdc2299226977f2ac43778591177e1a1c39c8833100a36ac3f186d51e6e30e65f08c298b46439236ac68708a636e490d865f053e0eac36a8399032236ba5dfcbef08a63cdc4198c2b0fc6457a162c4b509dd06de9188ab1036e0fdc2008407058a0e945758acb0d0e114c267864308e6208435542c595621bbc1bf838b177e30e4162845318521ce4419833f100a36ac3f1921e858b16445bb8a0b1f6a0ec4090821303960b141e94c3997de2e6c229919d1f6a064414f87f49853114c7c5873910660a7c4028dab243a0e52558c66b0cde2baa0dbc591036e0e7c1d28abf06fe0e2c5589205139d06de3799231228a1bbc5df81b706fe0e2c39c8833100a36ac3f18c290d0e362c39785a3075630e45bb8453243d30e67da829f1c2e36e4871871117c130a65cd8a2d076240320dbc5910cfa1254039808b06fe0e2c0db890113e6048428b86e32416369a0dbd19d1f6a0ec40db911505de0f4a5dfc6ef07160e245008bcf1c461a1c4198bbf1b56168c6c54bcda4621bbc2c88c5115d230e41d28673245e314c5e683f708022fb427384cf207a1ca42fa85fb245235942d18e2f185148a633983a50dde0aec35887190c7e1c1c6254bcd95d219cc1d286ef0b223cdc61485a30dfa13e49148bcd237a2e6419a88331d1220946d587e30756177460b872d0ad2312c34181910c8e1c1c3188e17073148a62c88f3718521bf42d18ae90ce620cc6d58e9b1d1248a45cc52358d1218f43554b67a31e0dfc1c48b66a46718d431884bf083948c62c88f86a45f446c2b08e231455451603c914509723fcc2dc922d818607d470c522b86fe2dfa914c3ab23e540e641987e30e7220142cd8f972072064436a86d10cca3a248efc29f23bd489e56e922589f2168c7e08566a43f2e6c90f8b8ea4470e2c4f95221a36230f28b1c37f1735451681b91450b223aac234802f003a458a90fc6871f56486c32f829f07561b541cc81910ad948761d5921aa2bf13e48af521b8d0e197c367872ea35b0ec47da8711235948661d59078a42f133423a417d860e1aba042c587091a05f433e8084a42b316c3398af4a3e70cfc38591f2a2034674880520780620d148654bf9a40e2fe433a8af2a427160c449521187620f5a907c58309fa48362008510a41709342ad520987ce11a2903c6710ce62b3a7c4c4fb1f1148167da83b10242385c28b92038dbe438a900c59b1d1147fe0908518a3fb0e9455f51fb97920e1c51351f9874e47de1d28a46a3eb2e541d68bc8a3e746b41ca51f1873e0e9456145ed8e1e17b4374518fa31e2f428f7c5a30b3630b28b8d171179147b61c689e0a3d72a841d08b14a3d306ec28b51e787360e5c8f2c2f9055d478e1c4837f071627a28f0c33f2099477e1d583989e4b19e479251dd86fa2df28edc10b036547661bf8b769edf01fc7b751d78bd209342ff51d58cee179432285fca3a70dec55b51d18e1a1ba28e7c38515f1473645e8c4ea3971c3c8654e4f8d1622f47278ffaa3930cfc38586e8a22b4454157439d867e0e728e3c8bd1c9e470a8e2c4f709ea309251cc3f30a6509161228a390742292a51ec39f074e0e9451e48c18cee230288ac5e92229470e34586fb0e5947061bf8ab0a3630dfc5c7519b84f2466a8c9c07f036945de0c883989d5b3ab48bb51138b1646c2460d1132326230423551138cee444a8dfc523198546f619f8fb507621c2c70b8372a377168439651139c3a444a8dcc38914cd46de2ef868b222d3e6e30285ff080a3e6a8c3c37f17013abe1d88d4a9d5b3ab436344838ca61b1a22eceaf0d8d02162c2918708ba067c24685790dc61b9c70683970c060be42418405055e071c0428021209146d619f870f06ed451e3848f7c83933ed41d891ac810b02140e39147039146ce26f85d6865f0cbc1ed51b189be174a8d7c4df0d7d3b4e1968ed2a35b385c87151ab808a02628d4c37f16e12ab61bf8aaca34f087c2ea51a58dc21c62246c5870919418e1f99062a227464c460846495371ce440288bc918312bc25d86530d7d22f62ef868b0cbd22b603f847685971a0c317424587520e8c54d417d915a22f41658e1700f223040cf8da1038e031c06284611bde15e40e48e19048a1b7c099817d0426444a8d1c39f074a2aea8d0c7a50699467e19a834ca33b0cfc1d88396a3371c3c871519980fe3e4a456c02b005a22b28cbc07f107646563ea8476a327) (ReplayFast.packedGroup 6 0x46740cd81970762438c1b88711201a055a618c4f71b5d2fa634386aa976b006c01784088a4f149c3744abb8aae2aea5d3cbe91c1a17fa55dc6ef1e6603348d18389176e2ee45da8abb174e114c337903897db17947ee4acb97da19b43378aca97db2fb433a8ae89847194c12d8604984347c458e83a1154d307e2ac8b34983b17a4126860297ff154c5ce4bf9874a116a5fac37f0aaa2f1a5f9ce571ba12fa637285e923cd2f962ae8bb697c730f427b8c0e97bf14346074bcd979a2d442a98b32979b15742ab8b2c978f155c5c04b35945e154c50c49d592fa2752579c0b7245928c625c85ba91bf28c42a9855d11bd2bbe4c1839495c70dfc42c4a3195c6155c5184ae5838a3f5c0c44ae397fe15346074ad1883a18ca563c05900ae062a518c5411859264e1bf890091bf151c60246db80ae016c14d40cd95a21b6c51883ff080e033456384fb1c46422c38488bb1326237c2af8856958f1b6c200859114623e1c57180cd158e2b3c2c881211f9e144a518cad10db62b8c51848df91be23744c94ae38b2213f481b819f0afa12e44584a31819a1b6c200923114622b8c711855d15c92b8e5718ac695cb15844ef4ae38aba151c59f48938bbe1a14330438193ce2c2c1c08b1c8db7164444986da95c3190c31f8b5695b718d431782770d391b6e36d8ad1867204a41a946db9e661b6c2c88f371f0e03345638acf8abe151c4ed4acd8b42166c59a4ac9899a1aaa563cb41166e2c845a68b4f157b114c9124ab988a640e2555c5910a3128c65ad8b49164e114c8964a219fae061250dc397073201dc4c1499780ea01dc1cc4993930600c40cd91e6930f15842a68a1a916b22d461e4983868a0d1c018497d92fa26061df91e306f60e1c4fc497da3c62dbc1be8a06892f125c24a494b85de0aba4a3c39f23f9251641987e31b5d033606684fd0b22067c2be9037097222c42884941921624de1be8878926719dc8ba48b1880221a61f384648beb1a1c6c541b786fe488a066d145019a17d42da8e230a3622c449b81b710d248c415f855d128225142af8932928b1bbc2299039208a0e9457b49418abe283a434c55d0abe28d20dbc0cd116224dc2da8e23036e30f42b08a20836f21a48a280cd0bea48c415f88b1126e0fdc0db88b4926f101c1ff85b509f6165c2c88deb120a144c08c88bb006237bc05b85b891770d142f486e8916b1bbc62a8bf115da114c1d284cf1cce413a434d145019a17d491882bf1162101c1ff85b509f6165c377859110d2264c6288ae9132e37ac1d28513106604646d59207182e312a458c0cd0b6a13ec455c5910a2121de229904490d348bc62945f5880238542fa8dd28db716448ff44518c76378a066c8bb01990afe5fc866d0cde19ac56840cd8db60afc8a286ef178e0334918845110d20e9445a88b115ce35942a38ada90d321dc26687390e7a151c45586870d5618ec2af863f126624dc8458e2310d2359249bcde3183d24ce5138e23184922ae4c3898318923594611487788022fac49989371aca151c5ef445188021bbc22883a515c241142298ad3115e22ac6b28547158d11462cd8739106640e44028dab0fc6114c5f985470802252c4a38bfd1aca2f92066cbc70db60afc8a29231019a311c4be89811aca151c61040cd8802139c1fb86ef0b2206942cd8acf106636ac3f18941099a40f47128d8f00d601ec06681f908a2071c0e58191024215a43688e890e5a0bb40bc88771cb52506200894512822fec6b2854717c526262ef868b1f8a3fea36dc6db1177164471b48b7a42a19bc3358af68e3b1c74336866f15a51c7657a867517f51b6e5e382bf0b221b6c45b839f074a2b8c55e8ae7237a1ca479b8f87155e19f456d8ae50dfe2b242d0868709a213c431d871c916f1b6c5e382bf0dde16449188f3314622aac34388b70b421bf474848b78b221bbc5558687116e3cdc5ef8adb09a21ce4419873d1b561aac357863b06060c1c45d8bbc916f1bbc2c88ae7131a26245f58c250e721c9426884fb0e7a1e9435785170d560c1c08581270c762f2445b8601235a09248cf8b949557311c79b8833184236ac2d08c170c9e30fa518c6ef0b2231146248f371066308c6d585a12386193c62046db978e0afc8a286ef0b22166c9188a31073e0e945678aef15c21a1c822845315a62ae479b91bd158e2aac37e84f9066a1cb442286db0bbe193c5664aef8b223aaa567c3a515e62bd4394867d159e1344327869715de1a242738d94946348c42cd86ef0e7220cc4028dab0fc62f3451890392386114c5f48bf38d0e1cb439986cf0da20eac3308569053e45da5f4cbfd0c9e2fd2518c6ef10661f8c6d5859b0b222fa460b8bf309a238940bc85110a321b7c0908a351d4a28c25f9cbfb0c9e2fca5f4c5911e6e30c47548e9903220eac1cb86e70a212f362c8867d092a144428c86e30dce06ec706855a978f157415f4bbf9082362a570c59b15a2114c27384cd1b1d25e637986890c7a13c24bac70f04f224e62f286490c6122e61bf8b928dab114c8e345f58cee164470a84951e0217f430286e30dca47a470642bf8b2248c45e68ab10daa30ec4bc89750d0e0afc2008be9099e22e461e8d65183a24e437e8bc7237a1ca45c785f515c2205c6d5872f07560df41eb821314412b86355863f1bc630da45cc38b0a9a28847118c1c857f)) (q (ReplayFast.packedGroup 6 0x27562c38f5092fb18142ff85e708110e061c0897d13a9490633b9038a47f19dc2038c2290e315742b08870944328840e1523d8bd209341388246a43b238490e500f8b0e403a811c6f3204518a631486e8a20713dc2864023802a008c2044f51a20615f47a881ef019148ee387863497ff05340c64bc7978e2ffa91cc5e9049e17fa91bc04b0265307e8f78c1f1879403e807819d006148c62da84c2a45f30543458c1896c317a45b0522d867e362a5fac71117e948ae2a08bc49767155c5d952298b4e04da913c1211f7d489633b88e0a4470ffc27f8516a44301d403b839a96c319dc5b051ff80f247fa74ece9d0af612cc2dd504b8a06412a568d0bd15a1487e777857a987302c461c521da31e41bc3605219a0de463a90ac1eb02ad482e0f580ff02a948163f18f96a3ff0f9c01851fd88d2179c1f3860296c3006c0178b60a3f703cc09f51f387e6118a1a9c6e706a547c63718602978f15745e351eb83e6061a752c0b11d4944263779108a0471bf48114d039a063faa518ca310af947a618086a0a3c712f420f51d38a46327288ec53b11bd06762c3850b033a44748e7cab90af944762c391030af211940ce8dee833306642bc4467a23a119a8c7c6c7231e1b028e6c70f23161ba28e0c675058146f61f29070930f15744c351b188b6314a417c37702061ba219ec711105d0cee19d833d0061462e1a0918a9d6b011c75a51ad95da154c56c51a983e606328cfc711029e213429c80c5083d463e25a84e8a3170d0c01850a380a6428a60fc5a118492cd660f8b350abe303a8c3c11b06aa0cec01851778e22141c1a186e8a2eb2f341c48be4a2c7053c7ce853b0a0a107a399c7331ff6310c2cd8c4ea2c3053c1b8515f979a2f941c4837b17ff2ffc5c34be597ca45165dd855317a12f962ab8be493bb27742d189daa25b056c0c540fd81f603f43744f898de63e22115c0b5018a08aa88bc6470e0e18d2108c1e90b7508161088204a207161c2bb51018106071a791c3b31e451f5e7b587d70a121192845c68709e12cf62a68b3c9a77422c2ac8d3aa1cb15844ec4a158aae158450a4a118aae158450850e38aae15346004bb38a9a2eca85ec70d0c61422e602854f143134ee2a08a1e9a7334ec63e84331a713f5e7eb81c4a0a7478c4eac71313aa0e348e7504f833e15f281cc8e10025408e37d8c2ea01b02cc05883bc9fdb08542ed4fdd87ca10827e8c29b1cca0a52595d22b16552dae5b5838307122c1a5b5cb6b16313f3e34291169b43169c6d04fc5870e2cca7c4c6fd0dfe2e32780cfd10d593aa637e85a309f23fb43964ea5816a16f274cc841220d398e3438cde89c3138426c80c89cb7177c3304c45875a311271dc32b230138361c688cc9bd70e1c517446f8e1a1ba42f5846e9ba7153459b4dd1871a277a6dec38513c90e064be83809b73474c5614dafa3f62d226c7cbc907422b9a405c3350dfe202a6b2cd651761362e3888e3a96cb463c5a84b0196ca0e245804b6596ca2c4a6b2d18b164d31468b88b489897408c40b4c458dfa13e42d18fed0e61251e4a391ea8117022c85e4a2586fa2892382c3350e0a202a620c5971d1130fe37f8e8898773d9c5d3d0530cbd11ce229847295e70fc4212484d8a6e14e425e85b8819b133c2394085838a071c021813280272e9c00980cd010a21347178587033e2bcc2dd84b91f9e15f25d3c013033e2e9a61cc0c509d113b606284ec93670c1c1d089b2986f12e4233401397b6004c618c3391c812fd628286e897c712bc2334bdf8fc606446184bdb8caa1c7a5dfc30720112e9e19c8e0d1be515a66de856895af1a1c8a44abb860e1ab2556c3ab220d1fc63f88816916b133c358484d819a2f3479980cd0026213415f819f0b0e2ab48ce80850b2e22d456b8abb074a2b6457a8ad315ee2adc2688b7f108a21243e887f70b9214fc0fc8ba715bd2aee37782bf0aa62aea5d3c1c70a0601ec2be844f08e92dfe34386ff0e592aee60c8c1b15762e1a56bc6ef057e2bb46298c55173a0e9455dc6ff0d0e3a4245ac55d0026067c556919d116a0e948e048b58026067c0668f33109a0afc556919d22c61bbc0428597116a4402556c6ef155a47c455d8f33019a004c42685530e3a306456c8bdd1776306c18384d10d0e26ca55dcaad23e23ccc38e86ef17a21fe442280cd0026213462a8c53033e02142cb86871d361ccc90c8b9c957312e42324085833e161c042857a955b155c2ae80cd220522d63438bbe904b0dec5e245e38472252a2f0c5e50c0111de1098f94832719dc8c4410d8cee1812009c013019a2f32009c8b51e6603345568553002500e62ee8e628027033455681a51596004c1d291c115d9004e377883b0faa1f7c3f48bf5173a2fc44d0899d17c630f46298ba7066a0fe437f8dc1104a114c23b8bdf03b6178c2f08039021a064c3b28012955b2aec5568b7f06fe301a556cac515720e945568ad895731bbc56b8c1915722f7256bc6ef23520dfc55c8b82958b2b1433a866d15ad2b165ed866f15892aee8c38c0e916b03345e68f33157622d22b4c4f70ad12e9e5f88be3187a36bc62948b5986e033461c833f23e2154c38e86ef10661fec41d87e9019a2fc45f18c3d18a6114c1fc8daf239a22d40c886450cee2e9a61cc71d0dde301c6078c1915b22f741d28ab895772aec61bcfb51c2e) (ReplayFast.packedGroup 6 0x206c40b88070ffe36ac7b48611182e113c229851d0b2e2a1c7a78a808be322442f88a6d0c9e2a4c6a0832b0c9a0a5413c8a609a8329b43278a93112217c42f28649138e2986530837f1be6294a69fcd851245271e13c870f1a7d17c6536825914a6271c3278a9306fe298413c870f0cee19242f88d3fa47618c425f869d05ea0edc1ea49c7951a096452986ef138e0eac33f8a4317f22a3a4e3ca6d04b2294c69f89c7152534fe1ea8317051a0c7438c86e11eee0e52448c8911a7e09645294d3f938e34d65ed8a92938f29b41bf838b14c2271c1d8833f10e634fa448c89114d934be1dc83d29a4b09941b948919a6a2a4c379889110da32445488d2f1a8235148eb85ff0c0a177437285e50bce3904546869714a618f46b3837f06962984692804b006203dc1bb837504ca0eac3098ffb1adf20044234d459a8234d454986491a8a1b8c37285e70bde3904529837f071629846b789c69b0b0eac8fd4d6f8a9a155c5408a7d2426467a6a2cd450c0535a626792349a8b2244436854d0aae2a0453e84fb080e0ffc374918b067629841bf8a529a8334d454986e11c82294c1bf8a610e2234fe2a68a809a6b19547e587189a630cac73f4d2f8d0e2a3a696c6490bfd324619581930ca61b1c36084b51f59320e3278655210e368c14a4c7b84260f4a571c6870de60f5c1d58923108e1cf47804ac7a24e197a4ccc04d23fd264e5cf8bd306f62d5a4c7c1e300ea03ac73749658c3e16da4b1c0e700ae07d476a490b80ee0bdc064490583be3bfa47ec4d11c4923562c190cc90270df4485471b867e0dda2a5c671102512060cf9178845b1204116854710d908b6482896f045a2362240c86d0266168446c871b12de08b61c48481122904ce1168709120a21b4385899302661c4c47e85a1131d08b646a88ed026623f4436805900ae2594116896312de152c0c6887892cb1b7c4b2886d225e152c7108878931f0dec46c4965826623f4476896f12c71c4488c48fd90da24b4482870911f924de472885e91fb168448a48e587163832099c86d0aba04ca42cc37f07162162240c05b00b20dfc4cc88fc826704cc436848111da23642d0890491330d746b4448189022264099912f12dd2266099886d120a1c2c4c980bd00b2015c00f801506fa22646978f1a91331684433448182661b7c43680c1017a16ec44c87271b0a24dc4b285a10b36258c2bb848111c925962d0896e926f030405e85bb10da016c02b890512de263c20889ab0e1e242c49b835f1bee324249bc05900ae35146414899818202f42dd896510da2b1c4b785a1131e10444d5870f0dde1bc448589370e52164474483a71131263e2d0805b00b234fc4c749658cd221b44b28ac790da24142d0859b12c6267e2c187289327168447e498f9332242a4b2c54712dd24de02d805906ba0d6c69641338de221b4060805900ae1c24388915902662354476890b06fa21e4711818d1fd622640fc8df10b2e0e9c2c18e371c4a3a241ad908891ab157443641338e1221b409988ed0aaa235248ec01f002a34c2099c133123a1c4402c8057126e063457149378e22016402b801f002a34bc571491d871604ce3888709121604cc56389368267016402b801f002a04d409982130319237633c8e1c90db263c4cf886d12ca247446e8c7b0e22264a63dc98f133e31ec48e88dd0dce016c02c8377132534c60c68d2f8316084c09a4c7b90da259402e80590a712476436896500ba016448e8e410dce14e248ec6e11c8124062c1857690db263c4cf805b00b231ec436838d070a240448e4c7b931e267c28d8c7b12a524064cc890098f7016402b818b031a263c4cf812502422374116899300b601644ccc3b106e1263e48285971332263c7f58964933334c402e805b00b2015c63d8d2b08721954697498f9a62241405f80bd00ba016c02b85231c6624041ae8d69222e19544c7829b1ade0ef431f832b133134c66988e33120134c61af8d410caa421c480805b00ae0a6c06080bf017a02bc02e805906b649ac277832b0d6e0ef43198d311a6a18244c7526b8caa017402b88149a831954843890100b6015c14d80bf017a017402c8d4106b634cc1de864f0656263c31f8998a4d319ec19286c0a22f179402e805b222d47ee18183d4a26319fc8568602a25f146c4a9895d0a7e267a827d131225d3f661708fd882bf057c8fd4c238b0e413a51ec6771845091651e8244a21b1a04886512b8cfe44aa2adc67d0ab548a62c09228a47319fc91c40ab83aa02aa3cdc0510f353d5e0e98f5683ff0b740ff526786b6433a8fdc1d123f549963c0874300c200141344c9d80da3272718c03f1c61498e0258408a4c303ac74a525f8cee194c2ff525d87420c1c1e74ff785ea3fda92dc31707a5117622e86bea4b3438c2d392578aae15746055255a4aa316c3388bfaa4ab19ac3368bfc9c5b166c716432381060c8a929c0c3018a1a72928c07300f21252927c07500f215f2926c151249714e48f18536a4931c3c13c815106ed491e8c5833c91ef23dc498837b121d23de1bf838911ed49060a78f9d0dce3ea234ac41b0d2a45fa90ec6df0dc204228c4c677080a308a78fcf1f0cee194c92082570642462490e524590fa24c41c388f0a4870e341c48856a4571c3c13c923281b7036c04a51338bce0ffc2fe4f51a4562eea5b3cb672265)))) (q (q (q (ReplayFast.packedGroup 6 0x474243fc21f07a5218e43f83a710c521fe44183a91141188633e862090c70e9443f41a98e2e06a2310c58f08024942228d24310c60e2c46841a988a206a443e8ca111e2323c165c37d121d06a622889610352164444e8ba712a240544c68621134602ec056807900e600a403a84e9099a26dc2298d5719f211040d58d830a1e34820d4c451174e25444b09015131a18844d182cb017601e4039802900ea31d420e84cd1c463de444e89b708a6355c67c844d0352328c0c18d5e98eb02b47814ba792c22e9c2c78621017602b478e84ee974f01e470a456788a619b45d3856692c311443108960989b02ec05b807900ea487a4b0c9610aa6268a228c2cb0052009400b802708a241c2427c07300ea070c03b884f18e9188616580bb005218ec310908d083918866268d0b12a2188446389b70596336480e889d00fe34144c68453194235346bfc5891f0d3536478889d00f201cc012801712c204d408a8cbe9a0b02ec014807524521072310cd05059618ec3108c4d0cf618ec688c3210d8131366478c4c8c431884935439d80ea0e72626c9b7137a0b2c05c80ad0052009400b863b189a49ac4638d1112620cc41838931136e243c4de80bb017202dc34e83bd0d0e0eb46bf4d11921e2b6c4cb8ca1203a0eac47891f90dde1bfc7314d05859600a400b8027004a41c2165cca10595337637086e50c5d336e18e926c992309e414d42cb991e0b2a56dc66b136d0b2e64888f1121e0b2c7de48c380fe11e2165ccdb1922243c47886ef132e0eac66e889d074e0b2c16988c7136e2bec337868310831bfc66f42cb99b618ec461805f132e324447886ef19ba22741d382cb07a202e4013829b04fa02ec03b8075073617943708ada85973e541ed89bd132e0eac487807700ea0c74463839b0ce61bfc37086e51082441c39782cb135d337680e821307b60c740094cdb992223c4487837d10f9324631d8c9099b302e405b807700ea323c1de8398992301dc03a87190dc20e6a427c07719b634446828163109d323666e81ab1a99230e64788c297f319dc64849a783563362461c63b17f2230c2f2926b134e179405d807700ea0e6c370832b15b5269e05c80ad0662064c12c8de32015230e31d8bf9118601dc03a89a70735230e0398077118619fc12b82d491870a2c65080b9015a18ec46183310cee17fc36e87192015230e03b8075132e0cac1d5839b1186469447888c7135e26f437783a51d312fe603b80750c76265c1d58c8d194240841cd86e10e3226dc47888c7135e1bbc5fc4c8b816e0ef24d3c9a70dc2322a646c0bb00ee01d431d85e5204232841cd8de30dc223c44638adb0dde0e9433b91d50e5240e41fb86c7113a1314242903f12a1269e05c80bb0d42009c13e8c8d0c1a269a810c07300ee408294dc5bb192716042be4c8f867e4882645c719135d269e05c80bb0d4202e4013827d00f2323c03b8c8b192618244d34c8b9916196c6494fbd86f624c2650c07700ea3ef23dfc8350f7e41a2646cca10c163232643c165190d3e6e33e8f9aa53319f42fe5297822e05240c550ad8b1e1004856855aa52b19b43fc52938d02370a50dca1b05562bba50dc0310342286a948c2d5251f037c049424f8bd2093c2ad528d8dd618f4804528b87521fe2944c35f1c814a1e2e281d504054a1651784d1141d4a0e25f8ee8a503067c8ce527f8432175293ec3a714fd12262448f5ca4f72a4c08a8c0e92a7254c4b7527994fe044c52d4319863209d414d4ff79fee1afa93bc41b0a75391e06c8e46a4eb0c7c16b527387e615cc23540fd81fa00c26c1c45308d2360a938c2ab073549be021809894030e24500526d84ae19fc16b526b84ae496e33f85fea41b163c9065247a48e00c27fbc4c11fed3f3e31f8fce9d733ae475b4ee789fa0cfc0d08ee6a47713ec06dc711029e14e201dc03b01b5486e27d8f9ca42b3dfc2c4919f809614428bcc4f9202d459e0a7818a8cc31a1c330515989823f2a893c67d0c0944662c8851699930d6c86641ad80ee0bec93041a7835a069c664511786b62dba866c2e904d942263359089100a197c90d86cb1081422642387390d921cba843c4b1084541b613c8294a067174c07585d49fb71bb43fc4d099a1232ca687c0e704c600a406483b724b5342668481a91a1d3f2e180869c9f5b1ddc3cc440f80aa103c3de4f4f897241b2753c47b1d4d3bfe2b181a29d733ae418444878e52121c77f4f018eee080a77fc6bb01da13aa76ac0b1018a13aa753c4af10d13a2603f89d09cff0da41e94e6f9d1e41da723c2e11c8e3f62724c23305663f6a720c1d11d4e04f2706c06f05b60acc7244e0385b60c3a44cc35f113137de33f85fc9b9707cc6e54df18bca191c2ff4d6781fe48526a2c03d1c05350625b83ed084934d60058d318022209a696c64d0afa15e43008b5f87ce2ae257dc6771a612a462f28d2c951f3bdc1494a8d8b52459c2bb4a878af215f425c83e71e46286a540ca8116be0e2457d4a8187060dfc5864a77829e0632536c12506ad29862f5918b1b15224613b80c88bd717ac20c86348c9b1b8c2bc857d07ea2ae22f8c6e70dc214da22dc3ab103240ca15acd350be22a3444887270cd229b4375867715221a2433f867d14862a3c53b85df0c9a0c0c1ea83ab220e21144038661056a116a326c5df0c7a1a2437d86ad1032) (ReplayFast.packedGroup 6 0x3a046fe830c8c730b6417882f3196632e411a836104de1d6c8334525998e02cc25084ab095a129c6608cbd198632fc8bd8e072006169c6ed864b0d1e496462984198aa630620b5c6070a3632cc11a8cab02d632e4180870d03be330c20c86e30a4a18e220cccab03be330c0eb8cad014e181c28d823502d632e41798cb70602331c38680c7017e02e429c84191fea32fc32d881f196208f401881050c3a331434992cd889a31aa0b5c2d9016607741b0826f0f0237d40a1816b02ba019c63552cb889231aa963c6a30d4e4b162778cc0a58707440e98cab06d232e295ac62b197a350463580e724d9350631592b485cb0394635803501d232bc0768cc1019602cc0e88163258632cc172849b093a4b1465f8cbd04fa35041ac851b00c2394c68542e58196039463580e9195e4b0c659816303a200d403780b501664b2c65e92c704fa0d6403088430e7e0b943aa8cb902860d8c1b5851b15e54b2e0728c6b01da4b262198cc0a58f00bc05a841ea58b126c24e849f197e32f4661852b1a814b0e0e882e31dd94b060ae8163257f055465552bd85b64aee15982a2a57341bc6f352b78eaa4adc1ac836902d632aa95bcdad1b464ad665e861b256710e466252b1a0ce32aa957c4a119814a6e94d85bca55b3bb465950e18a360bac955826d0c16331414790e119614aae3c08df506be050a136c2eb06be09b2954c00d04d14a9e02b80e501913b2e0e982df0f791a6e30d869a83ff07fc6358ecb254b10dc65e4ecb829e126421181ff18d64a9466384a71d9632fa952c61923f311346625073887e32ea765c14f086e47e23c1c2dd05c632dc7658cb483ff053c0c08783198207fc65c836506da41cc65e84ab1bba0c04663507387e2098a3c1c14f093a126c65e8ded197d07fe0ff80e7031d07fe0c78caf029e051c0a5805902ba0d6405384990792343c65e84a3095212ac65f8cc3198e01e406482ff05f60bd46598cb5196e08d40ff8783034a3f946564d0f9a1e098c22b908720e62ecc3278f5087d7016c75b8061196200cc11b803700620fac65d52a3a1b20a3c65852a185ba490a94fc3cd04054a762178fe8a37f379c8df4ddd89523774661400f801e32cc68e8e79886e31aa68ec2892041003e0b682dd06be003c86c8cc70f021dec6fa873f20ce05040a18cad000602740ee81df00ea018465c8cc3085e31ac180896319811f16341929f1a3a32ac1488cb70f8a0574921800f85c212ac307835f04da1e043c28df50f8e003c0a047c5a53a038c4aa8cbb253e00fc658924307be183c3e28e5120ed3476663929f01c606044aa8cbb085e33041478dc71962006414882891ce632dc6598d1d06b20f7c73c90d8a53f146c2908cab03ca06040ab8019253b371c936c42f198149461488cb6a4870a24659521f81c6015c77480c9195607a48df430d85660c32215c42b197547e66f68cbca3cb0a2c65851a5872632d2850c06f214142760378071196a32fc2578fe2a0ab0a3c810c4351989402e2188cc508660a3c635481f8566207a74bc4b300ae039c1808de703523a5c6624ddd8946127465f8cc100f2258a349c6830c760c0c25e86931f7a036406a8cc1195e173c6ee8e770cf21b02349c4bd03ea1a9430582dd0d2632b40e781d7195e32ac29681811e2d1a4e1c98cb51d021e143db86930cb632fc7fac5751c0d3ef6352860b045e3e56037806d1c6332d43f6c393195908be16e8053104e36ec11782350562479465a447b87da12dc02e86a50c161a0c0d48fe3196a08d47408dff0f020acc6fa8cb122f611ec65d844518d6098c73287ed1bf2146c281815d195638c41af80f10281377606c8ddd19813b166558fef1d893d3e2198c6a9cc70c3c1e68cae881f07c42078155003210bc21b8cc11b8e31aa207c06d03e2016421b8c6b030232bc2178435039e330466280e7051e12cc1488fe319620a2465b8cb5056632cc16e80d51cbe3a042078792902312742558cc1198e379c82a84e31e990a9611a82a520ea32f2152c23505d60a3c65882b304d2392c30383590e4632fc32d82a51d0a1e544088cc11b9200b47398e5f195d20463538e628fdb331c131852d19861fb43958cb88fdb331c131852d198612b46e486070a52146c25880e700b207c47f18cb505ce20442b18f4f0c3e18746598365020208d47398caf03aa170c2d2909d0fd93d3e66381f101ce12c402c8fe3196a0b9c131852d198612b46e48607198a06a406482fd196608d413487850f6e1a4c32d8cbf22f611ec737c4411975204666381f101ce12c402c8fe3196a0b9c131852d198612b46e48607102233140d480c905fa0bcc6598cb7046a11ac1348cbf0f0a196c3db8f0e9023331c0f880e7096201647f18cb505ce098c2968cc3095a3724303861f051e32cc6588e07197e196c3498e6f10210f7e30783df0956105274cc52d1d171cac6614b35966a284e2ab85610aba284a4fdc9fb1d160e2c1c38bb09d172c341c68b268e671cbc37987328a57149429582429cc703647454c7382f631ca6c1cbbb14ea045458e4d5fa3163ea26a6c1530e2214da0ccc5870331349e3158ff49a4305d40b48d2693f7283c4eb838913f5342e0b181429a0b12b43de4cd9809604d2651c39b03da0e5263ac20d0bb12e9e2dc8c4d01912586377904288ff11fc2b88f4e928b19b44a2488389f6)) (q (ReplayFast.packedGroup 6 0x3802209c27906b203646578285196e0f3406a80c503e239fc1b3836f02a6052c65c885d13fe2bcc4308a03197a104c7ab4e6f82d231aa421d25119891a460f981f503d232ac07a8cae8617162428b42ed82ea32bc0f28fee83ef32ac0f28175195d026e04d81e703da07d46578cad19860c2c03681630d2631aa04dccb905da026c06c8289050a32bc6628cb702ca0f2c35280d506ba0c3c3cb8e6b1cc232b43958e6e813732e463581f700da0004003809b195a078c657816300c21cfc3aa8f4a83ef31ac0b48cb903ee32bc0f48e8a83ef31ac65c82ed027207e407a8cc5050e0a0c65b818507a632c41e5884303ee1a44501430b83da07d46568cc300da0c2c349c4ad05120a146628cb705c21a9406a83cd20ca1cec187430b83ea330c25681ed195a01b40e680c518d6033c17391d30d2632f2173c2e105ce0c2a74cc35d197107de63580f510863314255861f197903d665c835d01ea331c63580cf039a07dc65880351d660184656873f03de1d546618d0b0a36148c6938cbc83ef03d46638c6b03ee39ce21c8cbc9c9b39346564e6f83de330a3dbcc6b19720f2c16f80cf0f6e32c475c82b11bfb0acc82f8cb481eb31ac06780f5195a07bc19ece8b197107de3db835918d6033c0fc813919720734315827f196e0f4c0c28e750796280c39d87ad071e18f483540f599720b9c0fb8cbd095603d20fbc1f9027206440fb806d05ce0314635833d005e08dc2958cb1084a18b44218243094e49cc65f433d99720b9c63580f50942129c6608cbf067a32c401a835d1d6527a6352830e867b0fb406280bd035231ac3db8445197601346e791ff2316189419e841c8f6f07e409c8cb904fe32dc1e9818507960d744f440f581ea01b40e6835d0f350b9e06280b1018602f431d8c6b013e0b9c17682e1196a32e465b823f209207c40f681f5195e32ac6568fe11986058c13f8cb1006a0184759873f06b21d5413e882b2166146c65e86251e221802349c06d193a3b4428d80371e2232ea23dc05d035203247f182d905fa0bcc65a8cb3196e08d4349826901a21e143db844508963c3c65d8cc10cb632fc23d8dc48043009c0108dfd0c564ad48df8cbc9bfb146c0178ddb0a4232f26edc4bf08490b961738cc705b632dc95a82e495a306a416c882d197a0a144aac43918d5207e0748ee88f8b034c0ba92868b3b10cc65e430b998a09b61438cb6835b0a242188cc482d70d7411882e904ce1e047478df50e9a001c09e40e386ba32aa007c521001d03660718cbd01b24082071c16b01c60a1465b40e381c6036466281a902d606b41368cc7030216744aa8cb90d4a1f141e3830a8f8b331465d84b10e9310f4660430b82d60a04658895519720b7c0f280e300ae242c65a82b304660c2c3a490b484db0bfc94141ad82d6255465c80d9198a06a40718cab035a330c0f484bd1d9232dc136816b00ae038c0f480d9198a06a406482ff198e3b2465b895519721ea43cb87a70eaa07a40ee835d078e05b47ec81431982146c1f0c5cf0b7506b60b58955197232ac0d682a38e56331a0d6c1ad0eba1eb40b58955197203646628285196e09b61ae83c702da38020d6c16b12aa32e406c8cc50352038c02b82ff097e03240f18fe106ba3cfa0b5c0d9198a39bc06c8cc5103e03646628ddb04da12d42ce8181195605740208cb301b233140d483e11b9e115c65a86070a3606b474092ab196e07340b5882c84db32cc06c8cc50352015c663860b054601042ce815d030232ac1af826d088e10d43c08cc1197a37d46e7845709620f943868ad10a361b8c372814101e2432a2cec0411dc10a8e06c8e6f198906b611a82dd01b233140d480e300ae05740c08cab06be167413380c90f020c043d58cb9078e380206cc0d9197a0a8c0d68cb881b3490c071828f1962036465c8291196e0d6c93383c70f0237d43d58dfd198e432400e806703021f126fec28f1962036465c92670f021eac6fa8291196e0f1c1ad8dfd0f8b1f146554dfd851e32c406c8cb924ce3a3c3cb8291196e0f1c7ec8cc1096207940c08e991e2d1f1665c816d03ba0e3c2a68142835b0a240d68cb285471f14663895519660a8c6f0c4b524d925561448cc512aa376e21a8cbc92ab015c07181e703520bf406484b1103f111c66047db9e1a050a06cc0d905451a3e3918cbe8b3b0b6c0e681e903ce078c0f28cc3197232ac1e3835d1fc20ebc3d88e6b1e7d0f8625f80e300ae01dc82482fb1972032477482e9039a07a40f18cab19860d847f08f3f0eba1ed472890d919620a2c65b83c7075d06b61478cb124ce1e046fa877d1d0a0a4465b835b05d208c43e28cc707c232d403b82fb035a03140f181e5243e4ac465641ad80ae06b493643e1851e4aec65842a381c60a3c658823104ca015c8248cb505c60a4465b868f0566099c3be8e850545036692184b7096212f424c805701c6079c40f8cc724a20bac1478cb1046209940298cbf00e2330c66080d90d4e255465d8ff10d1e099c3be87851d1e1f243ed874d07c216746f04955996208c413280e312aa06043478cab04ce3944832481f8602432425f802901911a4e0d4860d0c1632f475e8cc68d1f0d640718cb306be32ac73981811e2909be0ee805106c200243a68e8d1d1e00341374009800e002483f430d8d4e036416c82fd05f232cc65a900b1962) (ReplayFast.packedGroup 6 0x8465981e518d6079c16e8cb7051632c41188cad019e330406c8caf0b8a127c07a8cbd039a03141af8f090eba1d7c72887ef04d6181c21187230a3632fc2b285a483cf32b40368fe1019e330424f809b004232cc0e6835f0f35079606784491981035e1e48e4081a7008465980cf1982026c05181cd05d23b72051c0cf1982026c07a8cbd004232cc062807100da028c65f8cad07da07ac0f68cab197209bc28d841c8137034c06b809a83c7181c34f40f5a4da033e0f381e3196e033c6358021196603d465581f11972499c8f240f5819e31ac06c81e703c632dc07a8cc5004232cc058813906be06241458cb1046209ac0f2801d00cd079e0678c6b01b232bc0108cb3039a1e046fa87b305da32ac0b28f0906be32b40f68cb905d2079a176c021196607c465c82e9019e31ac3c087b301b232bc0e681f786b6079e1e483ae83c7033c63580d9195e035407a8cc5004232cc0e680c50162079c27785bf03ee05740f182ed062232e41e582030eea1ea41ad8cc90c7a0e3a188c15d0b7e036465780d5004232cc0f881ed19563f841e6928885db057406c8caf01aa07343c08777253d07de05881e71daa03d40678c6b1dca399489341e58c0e18340f241e78d46078a0f2cdc91979078e01080cf18d603d40f183030529078e06c8caf01aa008465982dd039a02c4732815d079a0c3c3cb87991cd61ddc10181e30b86330a0f1c1f51c0232e207ac0cf18d60364657802119660a4465b82dd01aa033c635828f196203646578021196603d40b28cab03e207ac0f981e5197232b46618e8f00da07dc7fe40f5804232cc1768cc303ee078c0368007195a07ac0f68cab197203d41b081e685db0bb40f98caa85db07bc65681f519720084659836109ae079e3ad81e683ef12a40fb8cbc83cf008465980cf254631aa0f1c0cf18d60a3c65880211966014c0e6874f0ea237d472881e503c632aa0f2c021196607c465c835b21b1078e0678c6b051e32c40108cb300a6073407a8fe103da05ac65c40f5804232cc0e68f30819f008465980f5197207c40f68311195632b40678df51e11033e2268cc501ea32e40fa8cc3062207b40f38caf019e078c65e81f7195a01b40108cb300a607343a18eb7196207943a741f7895a129466382ed197d07960108cb305ba0cf20f1c0f5197207b4656806d03ce32bc06781f5198607c46558fe10622113466280211966073425485232166428c6fa8cb70e863adc1468cb081eb113466280211966073406280b105d2078c65581eb03e607946568cc3195e01b406781f701ea32dc35e83c90c6e1dcc10185bf09dd18de0108cb300a607347ff87bd197e12b42548cc7197a0bb61f690c881eb07dc0f18cab03ca32bc06781eb195a01b40f98cc3089a33140e680c501620f2c07a82030b7e13bc0108cb305d2014c0e686a30d6a20fc6638d050f2503d60fb81e31956079465780cf03d632b403681f31986008465982e900a607343b987770f7a4994254860701ea32f20fbc1f703c70bb40108cb306c20ba40e6863703c632bc0678eec8c6f1d74728802119660d842268cc5039a18dc86780d119620cf61468cb68623079c0f88caf02c632aa173cf2908d503d6252868e8043008407a8caf01b207947f78c6a81eb05e4010c1cd06221d5419e8cb7050e0a146628c6b00421a4402787ab1972330c3a187410eee1f6465780cf0792080c07a87c50b7e32ac66081eb195a01b44f486b7198e0b9c256874c93d3031405884ee8fb3079407181e2867b0cf4209c0d501a2026e65780d918d500861888755082607340f881ed13d232ac7f08cbd013604fc66380211e4d0cf619e83cd078e32bc0f38cb8867b0c443aa81cd0fb21e5c3cc87410eee1eac63580d9195e080c6fe833d197937f64f48cb91c0237f46614e0183e607bc6558fe11e9537f606c85c3195d0cf62098dfd0c56331c04d8cab03e207cc19e4dfd818a030c13e802f083d1f6618184130fb237f465e8e0119620a7430f8da3196a0b6c75d4e01846e0a0c7938cc510ba331a6fec7d918d60c443aa89e919720b7c1848dfd05064aca6fec2b1018637f465847d986221d5420980c301b20a241408caf198a32c442e8cc70d5232d411f8dad197a27a465c87d905620aba4f4c1cd03e207b40fa8cab1fc242c466143118826073439f87730f261eac63580d9050a0a046578cb719620f3406a82030b7e0c446d18cb50d530b6c1598e5e86230a246628285196e036465783cd01aa030c13986a90622380c15882af19691aa606280b10d461aa4962485d85c227a23d5c44d198a0a1c1418cb71962034475b441384f2104c63587ab050633142228cbb089610e47008cc08f57104c635827906b232c401a8e4d196e0a1c6628ebd0e7e1d5442e87aa9d7b018406984450872330475cccbb1c03373c65e47ab9972104c6588e4d196e0a1c6628c6b006a0d643aa81e3195e0f2486287430f5638020f1c1e503c632ac7308cac9c9b104c635803506b2073406880610e7e1ebc3aa885d0c8232e242ec1e703e207b46578e4d195519061e382df075d104e13c835901b20a241428413195634bc0c480d9195e32dc1e68cc5039a217428d81430eba1eb41c786411405217606c8caf196e0f34062885d195a07b40f783d3198627fc2918861884632f242ec0d9195e0f34730875d0f5a))) (q (q (ReplayFast.packedGroup 6 0x7c01080d50192032c31b8cb901a232cc07f8cad020610f4016860f09564a7465781cf081e1dd20e1c571198e129c012801f0042035406480cb01a232cc02980ff195a01b4080843d01e21f6465e81fb1c12070c66141fb8ae2331c253844f004a007c01080d50192032c0688cb301fe32b4081843d01e207ec94d8cc28fb315c466380d11966183c3ec457181aa18dc65c8103020203fc01691e90d3a181c3138cbd0fb232fc3ba846b18f215c439447d9804a007c01080d50192032c31b8cb901a232cc07f8cad087a03c425181fb1986103c0e787bfa53a32ba207c05300da36743a883591ca2103a0fdc05300da070e0ed874f0eca41a206ac7bf01a203fc081809b0e92330425884b3095e32f42bf8e79195a026c66084af197e12cc66185650962331c06c8caf0386035465b81fb052218ca0fdc0d9195e035465b8cb3013633042588cbd0c1e2a240fd828b1446002c65847bf81fe32b43df81db03df330c25e84b303dd1efe3df84b7095e07ba3e2c68122851efe07f8cad00da10f424c80d11966014c3a787650ea2394405a8637197203c400c8cbf20d2330c25e84b3197a33042198c6b081e051c03347ab83b210f4078802d21421e660ca84a30f07158c2358cbe8eeb11ac23285850af10d961b28dda8ebf14b46ed4749803e009401080cb0136032425a8cc08d6f32f430790c68c6f03fc1d58101072d135e08080ff005a12b425084ab1986330465e8e0904c50346068827901a20da465c801f004a008426b80cb0136032466084b509663a2c66344d789ae32f493680ff195a03441ac83691972135c65e8637198e051c0a8801f004a008493084b5195e03241e480ed01ce39fc635817521fd18de02a81d900da10f400f8025004212ac3a887b50c2e330431b80c91fd203b46578f59196d18de66084b31d15185e0d68f4e89af03441b48cb90202040c1b786e902a200b43128ddb084a331c25e8e8a81a3040c080802b04fa034465e840b8c4a18b437440d182060404015827d09ae03fc656843d0c6e079463580d10816076c66184b3259103460688cb7050e4aca205c4d703ca31ac66384ab00aa01b430b86b683cb331c2558055081601b406c81e5051232bc65b8cc5039e0f3406a87510e76217231bc01f004a0084064863718d606b40738cc08c6f009400f80210192032c0818101005609f426b8cc70956015407f8cad00da10f430b86370d6f391421c80350d2333141418cb08c6f009400f80210192073c65784331fd1185e010815d02b21c343748617256518a629081448c47330407389548b4b4acc63544c7803e00940738ed8887b10f401084c7198e0b8465b8287050a33146358ad10896330228eccc320d232fa263c4c7096a12fc0f744c7804a0b6400f843d005a00644c184c70d42135e3118628898f00b421e82d901e20084081850b020e141c655846b195a32fc35086070c5632f43df85bd198510f616c801f004a00ac0108cb305d60b741718cc7196e32d421e82af062a1a7221eccb305d6331c25f8cbd003e49b4211c2eb198e008425a878286cb12ec800433d995e07447a5813d19720d64806431183ba014404d873f000e1ef417482df196632dc1428c6b050e0732176c03504d709fc65841eb897e008417a92a7035207aa005ccb3046232f483a87851d1e1f1c005826b0a3a330a135c15d01ea07be66081ed885e32f20f5c2911989002e25582eb0c1e05740298415001607ac66180f524d907ae06c8caf03aa1d3406a8cb7052240820f3c2f51d29079614882850c6507362258cc481eb028c65e902124a20a3c65880e70966028c65e80d9195e0354950828919660f3407a8cc71d2e1ad465c84ef03a6499c2df8f010f0103d606c8caf079a08c406a8057004241d43c08e8f0eee1e5c354830f196a4b1c7f185bf1972074c10140a381b232bc02b8021097a028c016801d01ea33141488cb7039a371c0c483cd0a5a343c0ad41cd87ca32ec21d8cc081eb028c1f28cbb0e92028c1f7802d097a03646578057004203d46558f0b0a5a056c6878fdf07920d9465c40f58146039c00e806701b204e40c440a3897a015c01091e3014632cc30f8cc50352111c66080e71121028e8f180d9195e028c66080f503ca331430c8cc705d607320f2c0f50146330425e80d9195e00840d481cd05b20b749538cb6839b478c30384bd083a146c2968cab03a2035c65c809b2142327471840f581b232bc25e841d0a5a32ac0e8851b23c6181c054835f0fb5035e1b090d12199028e06c8caf097a10742968cab03a2146c8f1860700ae008407380a3198e432474b8cc5197206a41b080c902860bec3ae8cb5019f394483040a381b232bc65581d121c100860e680211966033c660809b03ca31ac06c8caf0146330c0f981f503de32ac65c8cad1fc20ba41b0806d01ea1e6c26380d681eb028c66181f31956079463580d901a7059c65740a383ca31ac0678cc1013603d465e80211966073406280b1093e034c0ae8e6500ce32c400e8041083e32ec303843d014642ec42140d3819e33040f28c6b01b232bc2e2849f013600846598053039a034c65581f103d632e465682e900da1d3c3bb83c90405034e0678cc1093e079463580d9195e026c07a8cbd004232cc06281e703da32e4174836101a6181c21187230a3632fc0388e6c83cf) (ReplayFast.packedGroup 6 0x141c29c413f820632cc0088cab03ae034c65e843d0c1e12ac09f81e5196e104c1738361045e32e20f2c13f01a632f40818cb30c1e004465582ef196a148431c413f81a632f40818cb30c1e0044655813f06be041a09fc0111956040c659835f05cd041e0698cbd002232ac078801f004a0084065809b0192330425984af19861f0c65f410381a632f40088cab01e2007c012802b0042040c08380cb0136104c6608cb705e23b240f38ed704fa12bc6638cc306b20a1c65f8cc50c121f0a083c1910206041c0088cab027e0bf465c835d028104fe03680111956075c21e81910206041c0698cbd01e200ac13e8359027d041e0698cbd0022007c012802b0042126425584a9198e330c17f827d01920d0c084850b020b141c75241038322041417e826d002232ac0eb806d01a632f4028843d020e331c08181e509560a0c63587bd19621cfc0b48eb6820f0d94660810505fa034c65e801f004a008430d84b5020e33121b2c0d30c2e32f2136c0d30022104c3a48cb7050e040a082c105198a0d94209826c86cb32e40828cc50c36331c07182e781a632f4255814181a632f40088cab00da075c078843d027f14847464105997206440698cbd0022007c01280210c76040c17f810509321274083c6230191041600880d3032218ec08182ff0e9232ac0eb806d197a014421e80f10e9e37d407186288207487466e862f0dc60422069c0111956014409f814101a632cc0828cad03ae10f403681070e961d84316862501e200b400c801f004a00ac01089832242102c28581950206381c2de851c820f05040698cb304ee007c01280210196026c06484b11981041608281070815098e008835f195508be17982f9196e32d420990a081a70044655835f01a504fe0698011195608bc74c813f18d612640a0802d003e009401082e701920c042928cc704c64aba173c0e70146330424f8cc2845f04fc63580d9195e00440b28caa827f004465581690142029c24c81410c0e0044655843d01e200b420e851b045e04fa152ccb91fc632d20e1c0111956007c0128021038505060168141083d070e79080ed19723b241b08cb28283034c1ac8011195600ac063827d06be32ca069c0d3097a330c0088cab0932077c2588cc1013603c421e84b7197e01c43cd815d016a00640338e6e81a70044655843d005a0064010841d083e146c30380d31982050463580d9098e039c657806703a209dc0ae87db196505060e18cb7082600b420f8607083a004421e8fef028208be6fa92651966187c8fc41c381a63304016841f083a007c0128021038603b441681e70a49034e0088cab045e330c96580d901a6028a117c09b005a107c303841d0a0e146c0088cab087a03c40ef849f1d1a01b40048cad1966041420541fb92ca33120a0c011195603c428d8fef0281070e0088cab01e200b40e182f105e60bbc6598cb9196a107420f851b0c0e41740ecc75b20c1070e0088cab087a03c4016801f004a0084064882d254e032c0748cc118d632bc0b181d10f3601b46568105020e112c30e8cc481c7004407141598816107a081c4bd096e330c2b28cbe81ab1d8c747823501a30d841334011887a03c401680ff195a01b406881c30022331c17a82ff196e32cc209805301aa040c65e875f19860d9465f9069094a3972081c0d10022331c17f8cb3060232e417d8cb51e5a03440088cc705fe32cc02980ff195a0bd465b84130386031c036843d01e200b43be8e8f0ec21e643a640d581a2004466382ff19660bec65a823505ea32dc20983011972031c07f8cad0206040421e86070c4e32f43d5876704d100460688011196e0bcc17782f1197232d465980d50efa0564303835b20c1056606a877d01a2004465b82f119660bcc65c82ef196a056465e835b106d056606880c71de5035607f8cad01a2004465b82ef196a0bc465982350386031c21e80f1005a3a143b082a7032a196c3c1401181aa32f40088cb301a2031c0168277083d03560088cb301aa31ac02780ff195a034417e8cb905ee32d420981c300da10f425587510e760f1c2098e4910ba1a4206ac0d1002232cc17e82f7196a32e406c8caf0796104c72482811961004620981c301a2031c07f8cad00da10f401680d5198612b40088c6b02b232f478c8413214232d417c90c719710566209860f2176415465840118386014c07f8cad00da10f43a687c10ea2394401081d9197a183c83a8d9d002200141ac84151c8a146c0ae815883b303440638103020200b430e91f881ab00b406a84a1095633042078cbc81ab014c20981c301a203fc656806d0206040421e802d0ea2394406a8cb9038603fc656806d01a2031c0168f050d6d035620980c701660be47de8cb5198a08d4152907518d6035465e41c381a2031c05980ff195a040c080802d003e009405381db039e07646618caf1972379c06c8cc718d64a9406ac02108f614b466286150849034607f8cad005a03540fd8cbd01a2076c7828cc281a3009400f802101aa03240e18caf1fd215c4663881f196e1a9c25080cb0c6e32e40688cb301fe32b403682e7045d070e2b88cc709ae070a207c52d04c50b9e0fd8cbd01aa00b478c41c381fe32b40e780d11966014c07f8cad00da10f4012801f0042035406480cb0e9e1d940e18cbf01e200b417341fb838632fc2b88cc7004a)) (q (ReplayFast.packedGroup 6 0x1ad425a810301c60f3465780d901a9040e0f18e8081c70b7420980e281e3104c16c830105f60bfc65c8cb519660d6c1e38e4b01c73a3c3cb8309056632c414780d598d6110c21b8cbb197a0f9486440a1998a1ad425a80ed01420a4430c8c6b197a033c21680d3890e32ea067c4eb0b1613ba050c4b5198a1ad46eb402581da079a008cc6b0142029c0548025002e008400882f51dad005e0048027002e00a403c81a9197e33142518cbd0c3241c2012c05b255900466578c6b196e004424c8021019e32cc01280d501a63db46a0869e81a70d646578c6b002204e40538499004216ec2dc80d30a36158c7f08cad1d62342a06acc6b0022058c3db40d3893200842dd85b91fe632fc2518cbd0c5614ac13e80d50d3d00966578c6b019e32cc24c8021002204e406985bb21ae00947f98cbf094632f4315852b04fa3bf406ac1871f7e24fc59a402580423f840128cac81a731ac0108f6d1a823c4a067c0a1014e02a47764025814e12642dd90d70a36158c758882a80230bfc1808cb3215232e2004c021004a007c01680111956034c65e80d5195a002424c84ab0952128c24e8cc7198632fc660857508c637347f98caf09c20bfc17a830102ce32cc65b8cb901ea42a4635400981aa32b40088cab087a03c400f80250042002466181d7019e038c663813f098203240818cc11fd23bac0738caf196e31ac0b190b68207034c0f640e381a632f40828cb30c1e002466180cf01c6075c0088cab087a007c012810303a2041c65740cf83ae041465980d3197a0044655843d035a033c0ec8cc70c1e09bc65c82f305f232dc65a830d1d0233043c287c7200a0f7c65f8dc51975033e06381d7020a32cc0048cc301a632f40088cab01e2027404d8413198232dc0e182f505de05146638cb50eba183c06741d983ae04146598011195610f4078830105f632e465a81dd06c23b3a0d6c1d7020a32cc0048cc301aa32b40088cab087a03c42ba8cbf00e206b40ec8cc7060232e40ee8ec283b306b406a8cad0012330c2ba8cbf0ac6075c0828cb301a632f40088cab087a183c13783e31972196c17c8cb4835b031c0eb80091986004465580f1013a026c2098cc1196e070c17a82ef028a331c65a87570f9206b20ebc0d3197a00442908caa820f3d6c93641058012330c08282f7196a0bfc663806f087a0bc465b8413002232ac02882fd197207743a987cd035a031c0788021020e32bc76681d6835b035465680d3197a158c2ba883d197d041e0088cab01a632f429080d918d604141788cb70826004465582fd1972077417b8cb500de10f40788fef1cd10416082810718d6034c0d68cbc820f034c65e8433020b002466180e301a632f40088cab003e00940108cc11eb612cc65780c903a2039c63581630a42002466180d5195a034c65e8011195610f40788e6900e210b465f8cbb0aea3712071c01f004a0084065809b019212cc660400981a632f40048cb301c6104c65b8287050a1692071c0d5195a038c08283590056002465982fd04fa0e4c65a806f0c0e004465581df01a632f42918051087a03c400f8e690ea6185c3e38cc1106a32fc0b2898f195d04160048cb301c60bf40088cab03be034c65e852301aa32b421e80f1020a3a3403791a4820b034c65e84130e92041c65b81d9198d038e0048cb301a632f400f8025004232e407181050196026c2098cc1196e079c1788cc7020e07663048195850e3312082ccb901a632f407880111956038c0ef8523087a3a3409f82a28013098c0828cb701a632f40ca8cc70c1e07640088cab03be148c21e80f1020e002474641d981a632f40088cab01e20bbc1798cb519720d840ec8904832b041465b80111956077c0698cbd0a460354656843d01e2008417a8749027e39a4746819502ba0d846578cb907a203a40cd8222827f0354656802d00e204fc65f4195820a32dc17a8749002232ac0ef80d3197a148c21e80f103ad04160088cab03be034c65e8523087a03c4209810518d60364657819503af0594734419580de32d406a8cad01a632f40088cab01e20e4c65c8361120a05067788f58820b104c082413f897606842354105802232ac21e81df1dd9040e7b18d35082903560698cbd002232ac028843d00da075c0818cb305ce32dc0f284130c0e0354661852309521d4c3e38d31082903560a08cb9004a0b9c00f826d03ca04fc66381030022064490e80d3197a00b400c80d50946127465f8cc1102218d435a90eb045d035601282e7196e035400f8021082609b406480111956075c036819100a210f4078802d00321d2c3b08983032a04242b1810482830b9c65b810319660044655836102810b9e09f8cc7020632cc0088cab03ae10f4012802105ea1d2413692a71dda31aa136c13f198e034c6f08cbc83cb0044655810319660d7c0f2422f93060e6a0f2ccb701aa040c65980d3197a0044655801f004a00840a08cb903ca126424e8ddd01923fa46358829195d079665b81411972104c09f8cc7002232ac0eb806d01a632f421e80f1003e009474685232572330a0a0c0d50826040c659814101a632f40088cab003e00940108499093a032466080e71fd231ac8548cae81ab104c09f8cc7020632cc0088191243a32ac0eb80d3197a10f40788021018e0c0417d8cb9196a0d8406a8141032a12a42b18cc30b7a) (ReplayFast.packedGroup 6 0x41c66040d381460bdc65a82ff198e0094209800b18d6034c66286a501ae32c47a2865b197e3a9c2228cba81af034c6628237001631ac05180b900b600242228cbb009a00c41f28e7281a7028c17b8cb505fa32e417f8cc7004a027c65e861f0e4632fc32d8283196a104c65883c70f0d028e051809b1982016c01084b1019200a40d48cc50c3e3ce2012c09d196e028c0128cc5001631ac35e84b1019e110c06940a3997a027e0058e78813b330404dc00b259501569608cae80a701740648029083d01460ca802580164b32007c15d02a9002e0288cc50352036465780570042003c65b8053013633040128cc7001620b41798cb90e56061a005c00f196e0a2c6588285196600840288cc50352015c029809b19820094663860b20ee1e043d9809d013e0364657800b254e0bcc0fb8cb8801732f40078cb7051632c41428cb30042014466281a900ae014c04d8cc1004a331c30590770f0a1f1c00484af096632fc6619005106a146c655800b02ad014e0078cb7050a32cc0288cc500ae014c21182eb1982331c0f5816a80a7014466281a90042003c65b805700a6331c01281eb02d63302029c051198a06a4010800f196e01549538499050a32cc029828b19620364657860b20ee3a3c051874d03aa07ba051ccc51966182c3418071023e32fc25b863280ab003c65b82851966014466280d9195e0b6417a82f305de331c65c8cb50c16074c85084a1095a061c660400f80a233140d480d9195e015c0108413027e3304073800f0962032416c8055198e035c1408e6519660574029860b079a06b4051885d19861e5c39d84ad1d1e3d843a840d780a2331402a8cc70d4a06a402b813f1982039c010800f0962032416c8413060603646578cb101ae32cc48582fd04ee0f4c65a82cf079a06b403782b31e8a229c6dd868d1581035e0288cc50d4a0b6420980d9195e182c11882691bfe3a3c1598797196a20fc17c8cb880ab03646578051198a06a402b813f1982039c010800f096203241808cb905fe32cc17d8cb5046a0b641ad82670f021ecc7ac400f827e3304073841300a233140d480d9195e015c0048021197a015400780d7198e12d406482ff05f60c046598cb5197201bc11a8e810796074c83e8781094612a43bb8cbf198608040d28fe50f1232b206bc00f197a04fc6608051198a036465786a505c210ac772815d01ea330c0ea81c31f5a075a007c13f198232f402a8051198a16fc007815d1dca10aa02ac0e700a233140d48057004218343048cb3198e0bfc74a400f997a003c655813f1982039c0288cc50352015c01080d700aa01bc038811f196a32fc25780c912160bec31940d7895203d4661405581b232bc06b8cb907960b7c02a80e7082601446628ecb0f26070c42e86a3058a331a06bc05501ce104c0288cc50352036465780570042427477a8cc70d4a0b8425581c30f2a1e4c3e487bd03aa073c6618cad1b9612cc7f985631fc632fc41e8cb4801f104c18180d9195e0f340ec83d301ae0a040078cb081af32e41ae80d9195e074409c8051198a32cc1b8860d11ea431c20680d683b304fc660830300a2076482a829483b3008402b80e7213a014466281a901b232bc17e89630192330c25a8693198d070e20980d91cc505ae2188cbc827f0144083c4471989014606c8caf020e32ac02881d1027e330404d829105120a3c65b8cb31962059495083cd06be43643c08e8f1ca237d43bb8797027a075c187800709961d4209fd2510c76028466381071956036465780e702ca03d466184ad051e32c40e8805100ae008420992a1051232cc1af90d902d63a3c65c909d0e99041e31d81071982028466380e7027e330c0d6828f196203646578057004205e42e181c309620a4465b81d70ef21cec3548cb50e563f8c65c41c3820e330465e81c3008210a465d41d788264a7a0e1c63b0142331c1478cb101ce019c144800a827f036409f8cae835b036465781d5030f330c09fc17901e9041e09f80d9195e041c0ea8cc30a5a07b209fc0090042055c0c38cc1027e07b20c3c13f197a18ec14780a11962331c68e800a827f0024010815b02ba036465780570146330c0ea8107198212c468783cd24a1041e928810725420364657809b098a10bc65e83cd027e05740518cc30bb2127c06c8caf079a0574101877325420c0c0c387bd00a6490a0c3c06f00da247c65a8cad02cf0e4c1e9413f995e026c26280090042055c2968cc30bb205e424f886f10d63962083c0d90b8e32ba02fccb5196e017c65c839d027d017e16d806f02ea4b0c0fc83590826017c004836906d60d8c0838cab030a1cd41e6816707d609e443a416789320d64010873f0e861d543bb81430406146c2df859f0b76330a0a2c279196e0f340ba81f900be05140b38cb906d206141d88a0282cf32dc03b813e828b01dc0838cb9027f05d496183590826002419f8f590f621ed43a08e7507d60dbc6554107879a05d496181f906b2104c02f800906d20dac1b18cab030a39d439d87ad071e041c65a884f07d61cfc3aa8e610fd9041e1e684131c061aa431e8690820b0e4c65c41039956077476240f1886e110c75c40d59b9e32ea050c0a101aa3312071c5f90525035606a86b51e99035665b86b5096a008407880e3019201dc65a80d50d3632ca071c05700ba4a9463540d581e2))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd465d8cb10bf20732002c00d001d000e00082df19720b6c65a82e1198e0b7465980a5002e32ac00780cb016a02b40058c6b001218ac6d6836306d62bcc0b4851b07d64adc39f4001801e0034000800b004a003c0778007197e32bc0088cbd002e32ac63580051966000c39f87550ef637b4391851b0c0e4aa44154007802e32ac00584a7094a001a001ccaf000a32cc00b8cab001631ac0b18025001e03bc0198001002232f406580610042000c65d8dcf08ae181c28d92651bea20aa002c00b18d60014658828323f1001600b8cab001631ac0b18025196e003c0658eb70e7e3a4c02780051969013e3a2873b004a32dc0198001002232f400780cb1b4636b430f8cc7198a1a9442e883f077e403465c4025804a003a019c00106b200cc65980a7002e32ac00780cb001631ac7f78e5480670d640088cbd014e005c655800f0196002c63580331962026c6608fe901da32bc0b18eb701ae39d402f873f1fc21cec3aa81430a363a8c662804f1a4e331a027c00f013633040768cb71fd232bc352883f020900ce007800b18d609fc0198caf08923fa2019c00b18d6051402f4011802e32ac007800b093a12ac2548cc11fd2001e66380111985000600b8cab001631ac0b480510001001611992bc8003001c0008cb31f2a003c065800b18d6013c7228033006e00d404e8cba8003002c6358017195605a4003800100aa1cfa000c00f0196002c635806100a2000400240558ef61d5400b8cab1e5e3c247184051801e005c65581d1195e003604d8fe8800b003465b80171956003c06580b5001631ac027874d1c8a428c74780050a3609a4208860710c1003600b8cab001e032c0058c6b01d232bc0e88eec800f003c065800b18d6013c00b8cab19720774003874d1d1e39ac3de873f00a202d40108cbb00aa32cc1b08d9d01a2034c303800d0866417465e851b1df501560288017195632e40ee800b18d6013c00780cb000e1ef439f8021197601540198035013b32c411b800f015e02b40058c6b001200c41f28283256632f202ac017195632e40ee800b18d6013c00780cb000e1d62010c00b18d600dc010400780a232e400b8cab001e02bc0058c6b001201bc0388001000e32d465f809d196208e44cc8cbb00421cfc3aa81691e95008600780cb001631ac0048021087e01847f48054813b32e40058c6b002e32ac0b4800b18d6001c00b8cab03ba003c065835d01ad014600b8cab1972077400780cb015e002c635800906b2027465980a300de01c40038cb5197e08fc06a8cbb133232c40288fe9195e058c06b4051801e002c262805101de002c635800f016a4a7404f40d7827a394c75b40d5801e002c63580d5196e03b421f8cc081ab028c0038359002e32ac0ee800f001631ac06c8fe9195e058c0a0813c81a7003c065800b18d6013c6608fe901da32bc7ab8cb68147005c65581dd001631ac1ac80510e6a32da04fccbd089607ea04ec01704ca0dc200bc00f002e0096076809c802f32dc00b8cb305ba002c635800f019611246608fe9004a32bc078877702ee181c9324025804a027c65e852d198632dc0058c6b001e03ac657817703aa170c0eb4017804a003c06580ad001631ac0048021002e05543888367014632f4069873f07d605d43df40d3814632f465b80170f5e0084004815506d232e41ac800f0c824b0c3df40a38042002400b815506ce0094388800f016a14a41f88158804b00240108157002f003c005809b1fd2063a007c09d002e027c65e805d004a028c65982dd001631ac20980210962003c05081a901920bec65a80d32142181c22280d481a7003c04f8cbd00ba12c401080a10352032418080f4801f027c65e84b100ba002c6358025014632cc2098021001e03d47f18cb5020e181c6e78cbb006e035c3e587411d1e01840698e4a81af027c65e84b1020e181c20f83dd210e035c65f8cc70042017400780f51fc632d432d8103198a005c22c846d09d63c0c35c8139198607542e88cae827314b42e79090820f035c65f8cc7013e32f4258802100ba003c07a8fe3196a196c0518cb3046a009416e8e810efa3a14153400f81ae32fc038809f197a12c400b805d004a028c65982dd0826008408390a1001e0a92083c00b18d6181c078400f802e00940518cb305ba002c6358413009e002401088271b3a00141ac83611c8a003c655410381ae32fc0388cc7013e32f42588017004a028c65982dd001631ac209804f0042182c23d8cb901ea3d7c6ce83ad0f26217207accb9096200840ee81e103a632ac6618caf0a5a0f8206bc00b18d63a9c2218cba802f027c65e80d71982005c0838cc7094e1a3a06bc0f5198600940518cb305ba104c0058c6b01ae040c65c809f197a0174250849b198e32fc03c8de6820f008404f8cbd00ba005c66384a7197e39c42928dec802f03d46618025014632cc16e8413001631ac06b81031972027c65e805d002e379a07ac025014632cc16e8413001631ac06b81031972027c65e805d0042127c25684a51982331c65f83011ce10366005843f18d5035e04f8cbd001631ac004802101b2035c0ab40d9813e32f40058c6b001200840ff815b01af14b4661849f095a3304663844d0141034e1ac80090042057409d92be8147002c63580d3198216740698cc10146031c0058c6b01ae259483940d781a6) (ReplayFast.packedGroup 6 0xcfc0258041083a031489643438176260a19ec117024600c2193c9971c310c963398aba800b03ac00241cd8df6073206bc34301ad0c4632b8d10861f19dc241430d8dfa46ea184c66b0cc10bfe2c08a8c833b00ac0ce42f78d023872177c17f1a890bb638685ea85d712ec87542e98b16415a0e0c583064d024e0e0809285cf13ec90a42e581c21222171c50313a90b861a1882e85bb19cc4d942db87da28e216cc3a11edd067600c819c858b1bbc40542c18dde1c12153c3a71f050a962289244830f061c69d42a3868217b2141c3e507de145a06ec0dd1eb909de37586ef169109be5808c5084db13ec7118901034509ae36f90de84d309a421b842f08523262134c269088610ec64d42699b02112464b41038dba1b9408142678026099633f8f3c84c719ec79e425da526004a128c401225508fe1fb904284070cac4d241e58d1206520eec1dd169a151c0f241f78d062bea0f2c1e51675079e3388ac883cb38bc5ad81dd0aba2d320eec1e516b607747178b3a83bb07945ad864f0a3607945ad81dd03ce2d6434b8b531faa1a2431f84110caa36320f2c20303ee079211bc58d1f5e3e8a0fbc23703ee087c58c8383160e16240ee85ad09f603d412e923a83ef077411f8117024609440c681f304c62c641c18b0714ee0e0c583858903ba165c0f38b5911c6239c2ed84c5096616f427e9213067e472c0fb426391c6239c721425191c6239c1288b070706390c58c425184a208fc0bf85890a9a2cec38884fb0a7203d412ec5b70a2109462c48e9f03b908fe7bf82378a9a2cea11ac121031d08ce2c68e1a845f17942ad4201878e20720fdc67d1b6507760ee89e303f616242ac8b2e83f708bc5ad81dd03f62cbc71789e30a8a2cea0fdc22f16b638cc0ee89e3040207ea117c1dd040715844f141eb8b1a49fa0eec1dd03d62c8c1018b3b0ba6175426c821f163208bc8b18b07070608da117cb190c9e2d6c1c18b071f3a053c6d84203846e080c11a90f6840738cc2a68b5a83ef2d4c71b897883d707740f58b2f04062cec0ee81eb165e174c1198b45046a175410a8a711632079c5ac8671045e168c11f8e3316b63a1c4bc83ab03ed08fe2d191371d0e08de5ed8b5a82ef13ec0bb4233a4263a9c19341eb846a2c640f38b590ce2077411786ed0baa07e410a8a710e4a20cc39c87bb1b561cf4119925d220e07ac5514235a34e077611781e716b21c9c2c4858d0b162cbc52b8b2303ba2c6410f86710dda0f6c181831d15460ea40e1903f0d6209241fb863b0c0907760f38b590b162c8c3388589165e1bb42c08b450b1a295c1d188330e7236ac39e823322ba441c59d8b5301ea2c1c1c181dc8467079c5ac83ab226e38cc5ad923503ed08c62c485d2845f13140f38b590ba6162c2678b2284470ea43398838800b12d40024203a43608067bf84fb03ff05dc4ab41fb8a9e2cea0fbd19b16a507be2c491a683db162c8d941eb801a2d4a0f3cfc916b635fc0f2c557165d078e20091d483bb38bc5ad41d98cfe0c7473e41d7a06613ac2e941d5a1e6074e0e98b6d07122e920e9c37b06fe2f620e8c1d118b21a2c62d41d18d0e1a2462b41cf8e1a14e20e6c5df0d16184a0ccc5b30331070e1d4807f1b6e0b020d6c67b04ae064c771918c832b312c35541878a9a28420c2cff70d8d05e627e90151efe169c9148f47242a03e47f583e71d4e14d42ec8e5720760cfc8e5872282ef174c5f985d482eb17948e841738cee17fa0b8c59711a905ae1d8815482d3170460b41638d16396a0b0c00f0c61056e2c881ca82b31acc3944155867e21ca0a2c02b005e3e6c5da414381ba025a0a0c18106e104fe10d8e3c827b09d41db9160827716b42ec84b10a7504e62c481250a261b9c27f850104a20d52095c67b133d041e7a4825f0069041607c81a281270374021809282070fc421040ff8e4e0cac241405584be1c9c02a8fc706a903d613c922c81e32d9c5b240ef97d619d457340e987ea11a206cc6791b65035e1d8919d01fe0dd206ac4fb09fe48aa069c14b067e0eea068c67b064a1b1a01fc049007e062a054c6eb2011029e34082d6814b16242ed40a3899e404a050c02d003a04b2001c00319de339c1598cea813f027c68381711901027e0b0816918ed027636f86e706e9026e2298fc10ad501860bc8c7280bf13ec906405587fe101c287918680a30ea433a9196809f0ea433a9198806f19ac44940358cfe180a019cfd70309009612e812b06a900860708090802f1bb42b44011983e1cb2007c6e50dba0dca006c67f04ae2a42005c16d02f605ca004c22d0266340a003c49f03c21ef2002c3011ff1000e0018d770572358a001c2bb056e3582000c0171956002474c80071966005c655800b18d6001465781630002003c065800304fe32c401a82e500c232d439f875507260ca47f0833c8007002c63580050002000c0074009801631ac0028001001e0024001ccb701de0b840018cc7197a10e40504009800e32cc00080171956003c0048cb505ca09aa004c0091972001c65980171956002c6358005195e058c00780cb072632b41768eb28013003c0768cc1000e32cc00b8cab001631ac0028caf02c6000405480a501960bb4030873f0622423a003c00105d20b8c65c8cb50fda005c655835f0002003c05784231982002c6358005195e058c0658eb3006e)) (q (ReplayFast.packedGroup 6 0x245d3448780124482240c00915dd10ae0048a8687a30024807420580120812171c00905c50f3e00491fe86a30024791433b80120cea197c00909c10c56004918a84d7002419742598012260a116c009240d05be0048f9a82cb00247f1412f8012390a071c0090629033e0048de68193002479040c1801237a205ec009019100c60048030815f00246d3409f8a12460a02ed0db012e037c361405b8d02023c16a405787564582021c099206a010c28b40238902308a00fc009091a3dac1558458802b0fec71f400997b60022005c5df1f9d002600480150046086400f8591001602f406780c1098e044424385da804721b42ae800a803f007c06780c100120cac215801500ba015c134909b1b86008a00fc00b017a007c2ab886480b3042c713401f802a002410c858d019e0cac394909b018202bc1e7805a8017005405e800900b2015c43c801f01c604a404f800a81c702f41358878803f007c00480bd10f2005402c8057045a027e10c806080b7059402e80571a5212a4213843f190d007e05e805d00b6016400f816f094d007e05e8879002a002400f895d0016163410c8729213605941fc81fb1299002e05e8879019e002419580c100ba016402b842b04d2002c84d90930045007e00a80cf00120cac05e80c11c5204a4215809e802b038c12c80bd01c612ac02e8059003e00541ab8351025e1b846b6426b80b2132a071c015003e02f409683d1095602f402e805b00b2038c429885902df09ac388853881c7005400f80bd025a0e2c05e80cf0012016c02c84b702de038c46444cb80ae002a1e8c8ed017a21e4067800900b601640b783d106e2204a255c4ab017a131a255c0bd10f2153c4b743cf83f613aa071c3d106e102f606780e3051a017402c83cf017a0d4453686e70dc214e425540e3817a016c02b9010817b0f3c004805900ae02f448e40cf819e1b6a05ec0bd0459033e07180c1015e194c27580cf1d5512a602e805900ae42ac69c84a91a79131e2b0854d10cd027e436805900ae21e404f84d3099a26e4792894c896f0e141bf885286cb1b9c1b240e380ba016c02b826901c62052258c21307b502f605e8fb8895b19b480c44aba25e254a254c43f18fd129e4a088ec879f002402c8057043e06321adc5831f7504ce2d3853c814f023c05340bf8cde40ba05ec125026500266188bdb217200245ed88ed11ca214c253854d11b1002602b805917b602f41c4838710f206340fc818b00b642e41b883ab04d6017400f8015001246d49168215204626ac4b781350822255c05f8731220e3fec28f89b90d06194c6a140bf873e016c02b884b0f760f3c18180e3053502f605f80af00b6015c05e84a906b60a6c12b8330895319544968c31119a456c49b84a70a9a2452253c05b2459059602c80571a4231f40b28c8486b7016c02b8298817b02f4389835b22b630c4466435b86b6016c02c871a86b71b8405e871300ba016402b835b122a1c44479915b070a233442f8dfb031a3fac469865310290d6e2a680bd817e02f402e805b00b224b47178915094e1c1c38583bd124223cc20888991a660d6c69544a79efa24b2252c66b0d0a1aaa10bc2172201128652283a71549102e194840a883b04947d9440b84360f6a1efc67d0802163c85743478ce240b213dc8bb2241090e140800305121782120cacd07be2d020a2c4a11c8d00f662a85571819000e1f282890502015c13d803d0006368c7ee91e3083e1c8c05d80c7018a09f40158241028a09b41cd4003807a09ec142804107ca0a241408057094a000c05d841b04e6369c1a3840a80070f94252862d083a13ec6f184a7024a045c121803100ee01cc0d482cf00062284463837f114900f602083e505120a0403380ad016a37e420f841d0c4a09cc01e84a7894a3de43939096894b102433e909684f7010413d8067008209c41f2827920e23f7428391e31f3909ee1f2804100ae02b405a918b083e107413d8625090510ce2198ccc89472ecc7a8449f9d4a176224ec06b00e2334a24dc573097247ca24cc6872111124e3888539212a1b9c24144899b4e145a241cbf5248d11ee19e851488c71ba422cc50b0a1200c222bc5df0d0a159a228d0d319b2180a225c44b073e0e9c534444b961a0e8c52644498ac2153450e435d887a0d74502838b16350d761c4835c888b1394361443d946e2f641c38b5c887336a462a8c350a7e306a149cda3052510ce1e483ab078e323468943df8b462cda07ec3df1bc900f602b803d01f910c62818536885b2adc553837d13a110ae07684ee884b1c9c7f644238b16137c363849301be124c85f8490882b19c44194413a41a1b8c2ad440f8df6166c398440d881a157c2ac8b2c881b277c2a989d887eb13ec7bc923b067a0f9428843f18c7649aa172c2570642043418782e505ad0fb62d78d4c87d719ac3368b2487c719ac0ee43e18d0e19ac80943dfa3c6425212ad1b91491092e125825500610f767078cd8822313ec4ab410f87ba49e4088810f16650f7650c89c9022a279a1e6d17314b50eee6f58b50873b27141ce8a5b071a292a1cec9c507160e1c53a437389be1b1a1b7c65524d50dae5408d64826704cc6b8436998aa43e454c43658dc214e21b1c55716610d861c48bce86bb0e344f243558a7614dc1f684b71bf10d1e1a286e700ba0cf44c18515068e) (ReplayFast.packedGroup 6 0x2543a48e2b16d50d4e04a8b6a84a70f1c35640959862025209cc3f700a102563898779083a1d241a98749012a10742d581390e2e1c4c375866100be04441fb81790e82100c40c867906d62c041b986b908a607540068051114a094a3a0c66912f5198604a854d0cc118be87687388b57388c3b2440388061fe22aac621215a156c08b8123094d10762d58c310aa9100e3ad844b15f218bc52e4139827210743ad8af9074e297209cc7530e8102561c18095124e100c3b387490272155c5dc47758b0e067c3264403812a2daa130d0ad0802093c130800885ab01dc03982d4812b30c404a84030e26017c3bc475796260e9c535409598620e0c3ba8095048a1dec38b8756812b0e0c3bd87170eae1d2420187751c46155c04a477b87061dec3a4876706fe234412947759f221dd43bdc7130ef3155c57e47578eae1bac1bf87f9161a2c6c3bbc81906e51dd63b387738cfe25ea3b3c3830e262f942d5c7490aba1c4c70f80f08aab1c4c078855515f9100e1c184028ad3155c2a68b288a93153460145438aba153461344238a862ca42a48b2c880730c43b343fb8c42093c1fd43738d0e0d1a19dc67d0c4210049068c1d0805094e33b865323ae48fc8998618841b19dc329863d084615a41b984bb099611ac10685ab03d90156200835a804b0154129825f004a3edc911840706751d9e1bf854d16211d962c6821502422b923b1c4fd239e23523b0c54d14111d7e2668b24824f049c08c84a68ebb003412b867f020d1d6e1d1839f14911d6626984a48eaf19ac178c66d175d09f6178827c8eab194c086475387460e8451d411b815e0aac83d410785a20b5c6d18a8e804b046c08380350dca0092172c65305c91a462f280fc8c5f1bbc317416185e2058200fd02b003d05be31e816e8c2f185c34847518b0e3ec23a7c5af18e90c4633d8310833b00b40ce463d8bce18f224ec06d0939131e38884c68857493c215474d8cd62b1a17ec2fd13251d163a291ac85b71c2416d405584a60152083c253020d12ae4cb84aa8903265c240400b8e02002a3a5c6490d3d1d2661890528e8b155c2ae8ad48c2b18542aa854914f51d0e2f288828bc319242f0474194ba0ea4554473f8ac21cfa340c681010e49d239fc54d13fd00f6389803c865f0cbc2eb473b8aae158450b4353824a0d4c63847358d0e20644228d3f0d59164e12b831d053902568d18a9d07422c3a019c0330b260252398c1210b220712186c687061900ce1098032812b084c510840b01291c6e085835a8e0f152454145438aaa150c59b4705969e155459846e7a27e0e9c1cf8a6e8dbf063c07b818c8db712d434e419b833600c235ec5550a9230020d3cd09034e269c6a446b98dd60bf45b58b010b6e2a0234cc4f7202d0bf617e837f22990bf65b4838916090a6e195829d05361a6417e83d48397401c0e546b783ea07c429d46b587122d8a0ffc5a703fd1aa633f86a88d67052407e46a9814e0b5c044897c85cb19ec17246a78bea3eac2cb85348d4b06440d9469f8bca18ca34dc4cd047d1a4e349837f1b791a4e584838b13ed1a462d781fe8d1f0cf47bc468d82620002318cb7b06fe2c92250c4a10c620ea452c467984aa2972330cb6307122bfa320c03b039518f61fe929887d70fac0ee46398bca42041f292328c6f141c0a344a987fe12a2319c401253118b60d4863b0c3618b4288463186920e94250462f874e4a52316c4ff0c57140430f4629863a3a0a313cb2503ba114c5a34625867e120a311c3e50925187e12d824d0061186605786188193087c81283d70baa03242ed461b8c0218143718e108953179420384a8807b157401e438d93fa0e3230cc33d18e1185e27d83ec8ae30c6405e43b986562bec6a5857113490e364ec838d161d052e1dc814a8c2b45bc53e41478e224932084d133247e02bc19e83150062051c08481890316019487845ed8c7644cc0d485fd0dc617a423d45eb835218ec30285ff080e129a2e3d06f0d89001693480d1000a345207ec5e701f9170e27184db0179170605a80c5045116ee501838b162d16de3368453153516962b4867909be3ab4211459f871247b22cec389167115d66b383708ae71bcc66f41998a0606622b8c00507b5029610f80a4895302bc254414b82960dc228cc7270b961afa1fdc58f0806144c28883fb0679100e2c784ff015e0cf420185188ad319e48d74545a33e144a29ec7270d8114d622781c0846b085411a4361867e0ec489d919c85e70d845a741c38cea070a0b0c70f05e60bd40b0452d877202f2295c3a31fb514a6110832907b5079e34381e68a4b0fdc291c4d1208514861a884808a3f165c0ff43738cf20dca0ffc4fb0b1207fc7bf451d8b4e10c2135c31d151e454a11bc219203a08dc0f540eb81d609aa28bc263002513be19483170179138639382d6863f02cc7a1431386260c7c05e44d781663762244c1210b2208540e585db1d6a2aaa06ac6e301a9037e06f80968013002424444938012124a231c00908c51166004845889070024241447b801211ea13dc00904f50fd600483f484970024125433d80120cf21a1c009068500160048004846f002411b418580120612265c0091da504e6004813880ab002402a41078012041a237c00908dd131e0048a60896f00246af44ab8012286a254c0092399129e0048f48891b))) (q (q (ReplayFast.packedGroup 6 0x45d4388814f00ca458404e924104ea14e41f685ad00a5049e916828922cd03b63718127223100f609a818e801f1cc418e8731001e3c7c009823301da07aa007c731063a1cc404a8c31007a0d8c40f8843029621c44c3882f062e051c00783ab0a4e15742b091231455051e27d83ff028e038620383ff01c1052e1b18c31103e00f4398809506560c5c1f3814a801f186c1439203001e19820a5c32b06060efc7da919d053e252c70b802b0296068c42186eb0e4a1e4422487ed0fb60af403f87070569112637588330ff61fe442286a722350f9e27d921b2476053c8f1869107fe19821b1c03d0e620c0c04a8c310e2e1bac2c4883d106e0cac18b82bf0a8a0d8c45a8448807b1cc41818c310e2e1f641f3803d142a02a4195873a807b30c41f387d90e620c0c38b849124ae02a4195803c89231f64398809518621c5c10f860121c60cac571849081531a1c0544601843e1d842b98a7707ba0a44300420f841e34ba421c55d159520fe1d88f74862f1c3c32482790bc20c5c31c474984324842076c0ed0e910c5e387864904f225d418b908108361a722a4c33f07623ed470b8548907b07bc05280ed09660cac275482f86561cc2416c64920d920ae5af9212902313ec388814f1099151627d8f790a8a2042414cf7f05ce13ec408c0a1028e04b2302c29d12fa010430240db829e062c06d804123791d860a78690826716040994731a30a02522b9c21f029e0622293c6eb0ae505060a083d2840f081c69743638ac21d82083c7110a4e3ea204ac363012a204433f8363001a0c74258810682cf076418e875d0426059c39848119022004c1b1481d8fde388c40ac55d13bd20461b182370129202e1fb85e08eef164401a8127226110ae22c842a8e6b2a7c1d48a5087cf155c1f34631874e1fe2313c5d507a607d42de436386a60d8c33f915303b20034237c31d05250d8e1a98bf906c50f9e31383a7074a28fa1b1c3e7186211bc1b18557170911be15f83e70e2e11bc31886eb0aae0dfc3fc8b710eee2e0a318c3a7074a155c51f446f857e0f9c1a98c310e2e0774379846f0aae189e54e83a9149d11be37587f90e690f9e1a98bf907ce11bc2fa8c3106fe147a2fac55d1735147e2ae8b4e88df30c41f38353107e18c425082bf08de1bac39c837f0fa62e845328ab51726202c03f8453087611d2237c6eb167a29645528627027204421f3c2bf06a630c438b851f105a30c438b8353057e147c40f86eb103a40542c184fd1f7e484c2a2810b07fe0f9c0c881a104b217d41bf8b89102a1fe439c846f108a20144c4882a8beb1bac0ee87ef0ff21c9439c846f10321dc4402882910223da425284710365147e41e882f10862de42a686eb0ff20dfc4228b730a3e17d2421c6eb03ba1fe43798734907f162480a84fd1f7e484c2a283e7034204bc096483d90c604bc41bc561106b20d41d383a5137d20d64e583a9138120be41a882f099e1bac3439012905f153426786eb06fe1ce45c58ab314c61f4c41748358dd607743fc8776905f04441fb88c2905b20b42ae91d8905b1574590481f8aba204c52183a514a5204e1d48812903b30c440e8c310dd61ce43e98805103e114c7b4882b0bc20fdc066482b90520dfc2ae8b96905315745a5481f903e209e1bf855d171d207e2ae8b40903b07741bf88158aba2e62409c3a7154120460ee8a530eb22952405c8ad1186114c2628b93014a28923f7c55d1ba515a65d983890ad11fb62ae8bee8fb7157457542ad855a148202ec09720de01723ecc55715891f362c085788f972f7403f8ad889db02c42764463894e118a3e4c14321b6176a3e3ca2708a6283a3e1cbb117ae114c5e447c18d0a114c3a647b795b22b7c29f8aec80ab2e1c3db8b8c808b015402247bf8b12488a3ded16d18151eee6198c530a7e30623dbc53f173913a607684e8830b234c0c247b5952629fc29f8a848f6702bc63845758aea2b4c3388af68f3719cc3cd47b18cd61a146a747afa38a14323d6cc05082230523c3c5a31d2115d633a867317f9111619684448a9315d41cb44918aae1522010c0210921111683784448ef71dec3c38ac2820b479c3d581048f0f1dec3c346c589961b123d5c0c3055e328a3cdc3a1177d1e667bb83bd872a328c1de4795946a1a1c51b47939cca0a2c27286c68f1346a478d4331818e454217acc131821087617a833080cb019410e818c8f0f0e8c523478581da0cc23c1c68718351e0694882d085273d4c149427d853a09f414c477da03622fc457477b87520e8453a47798b12175a3b3d20b1db60e5a3b2caf507522a5a35cc3d504fe0dc20f2c6fb03c90b8e51885788333066435c82e28eb713443584753a0b60d4235dc5db0baa03b435d8749896613aa3a0c07f23811b6e1f28df8893f127c51684cf141500160028f808d73118405e4679943e168c51346618a221c9c301449f899a134c5064495930e127a169c58f0929001616980048bc7438c619854118310b0e16185e28a3b1a1c0ca449f893e157c2a38a1e893f28bc2a78c2c88d7456436d85d8883b13345fe4403899e0fe4461424f8e22053c28e40e1894e0c548264045808a42b205ad0071f9a127a022c6210802163c33e9223092e0114004824f012202d4070846b1c2905e60bc811087cf13f43b183e70af90dce37a86f717810d4e6188352812b) (ReplayFast.packedGroup 6 0xefc2af8b35071e28dc4e882df0f523c7c1958bf90ca619dc8c78a0f0f2e272412480cb0386380c02740b5a42602d40a3413d8aaa003a008c2a31061001e09e800700220fb44a383eb02aa2a8458a83870ce611ec5a5415580220fb41f589470e2e0e2455f83870ce62f2c37585bb0296133c16f8baa80231a8c71980110e6a05545e684c70391055635180110716055424f816b1425127e35187350e2e131c51489cf074a1bac35185bb05be127a263c83107ce160c2a840118fde1a8c719801102ab2ac43398ae8802300441d288df0d461cd438b86eb0ff220642a6854305be15ca008c54d15b9001e09e8e3316a22bb437783a50ce605545e883bb060e00441a084f1070e001c62743878c92027413c825b098d001e5768b51074a19cc5e8838706b2001a278c14f0d46017c1fa82d30d221c9c8bb80e10bda1ac2008caed185a2f4433983a50dde15043fc8c0f108a00441f780b5189d0fbe377863f0401004661686fd183e004460b868312ea313a0aacaed074a1bbc1df8aed0ce626844ce86a306b21cd43fc8c4f1032211431f85bb0d121ab460b910709aa132418281e11ea904f62ae813d02aa1c3c32485e5013a09e431a82e10c3e0fbc8be41559c66308426984f102aa1b2436586ef163a2b845ab8aa71b4a0794344873110360eac2d087ff167e184c19f87111a4913c635188b682ab134c351871517a62bc40e882dc827b1a8c39a8e33027a0554339855d154d05562ae8ae109a62d5c34481e50df60eac27885a1167e05542af89e68e6b19242f289c6827b15743518e33116e38cc39a86ef09a61a8c2a9855f027a18fc39d83a502d6274209eca33182a04f439fc55107cd1cee0e890128e2b134c38a47358aba38cc39a86730a8e2b7a39ac6ef09a6151c0098c2f0dc61c5216fc015082618ac90640078d121bec31f87350dda16ec7488cdf0e721fe426a873d04a61ab448d891f071e0b7c00387a68e6b2cb45db86ef0401040e0818fdd0bf91cc63448ede8e2b18fc2dd47078bfa17fc02684828def1bbc2db46f5952e045460c46e7982a045454a46e3a13247da35ecad9022a291a100c39f04010a8e27d82a307e90a0e05082828393072438885488d6b0cac90c8fa6896f418c234415382a612da129c819108a094a359c6fd0f0d1a9e59f8a1f070e2f12320ca3317a60e1c5ab43bb87762f4231bd0fd03b9188e4e88aa7070e2b0a30dca191f8a2eea09acc31046e04d2300cc4b0649171e93e8b3284031bec34487390402337a2ddc6892025094e34482528b672d441cf8bd08b3f2eec1cf8b328b3b12943f8800a8ae7046c5f0425384a6441a248c5a11d2110765a890c31665060e0c183470bb50b8e2c182e285a7366420e8c548043163c01082d285c713f417144318ac2207209ec711029e04f4218813f0b6216cc05e43418682124211ac589042a0484320823487a31c4415f884d0a0a00c20ccc19907a1154690d923b097a204486a81e922c20a0453b40c581860314350447b8d124a341e3852687db0fb423d4545847a00c229cc6bd0f79022e08e808a89ff1cd41d38735074a2902254c1c3154912461388d8a8913160484f42678b46099a23dd1651629015e13a805687070e0c1bf86b487072c441c18afe82d3211440c816924690b3e03f845319f90a5618e829d052a0f547a982cf0762368a225c55721c904d610f857314ee0afc031813488930d1c3c44373870a0e2c2a88afe868f039c275419980520662178c5830ec50afe0168636802b13fc00a42b58cd62b8a152c5e50d650a6640982b484cf13e42b3421d80f63e3a08dc689068d0396073918e80e7037c86d85c7012d003e039800d001d02d680a84fd24260a8c254400f812a003c039809d83261924416827912ea0a64072821c80e7003c04a8c310e26027405a811b00e60a94178877680e7027405a809500e6099a08dc00f1862046c09380b5001e046c1b98111057d0fb61c48dd086e71c4c04a80b50236003c61882a505e3051c093415b8016077208dc0b5013a388c0078c3109120faa05ac00f18620af405a811b013a003c04a8c310ad2052c10a814f0ec2019409d860309d6109208dc00f18620af404e800f012a30c42b4814b042a2ed40a78a770312010493180290c4502d678f809c80e70854711922702423884555840702b601cc05a87b304e2046a054c59f0b75027600780a9013a0afe61882458ac2157450089de813b30c400780a9012a027417a81278a9a158439f838913b502a604e800f012a02a461883e707d502a600783731862025404e82f50e2e02a4178824514e2112c37382bf099e1a2c2ef854d0a3a25e43a683c10b2e113c22981c1177902a617882450dd61ce4419873d1b56049c1c481dd167a02a41e3892286e730c4007809d012a0f9c1b983eb9b360e243f743739afe02721b1d1f112ad0c5e27d847a85eb16244188828824f15345e18bc117520bd46b4409d9862003c2b4809d001e02546188557024e0e32178c3eb07120c5c1788bd4862f19c43358bac85eb2f0c3388ba8824f19fc3b080350bfe0f7409342bf94e6444204ec09d001e30c415ec5570719091637b86f50b3a0dca0a5c71322e9027604e83ab001e30c4122814b057a1c5415f86eb19bd0af62ab82f48297003c61880950ad21d8492f409d801e30c404a87130ad2)) (q (ReplayFast.packedGroup 6 0x16ec0f283a7075631ec542410784ae155406a863b001e00340838c5518b2316c2d080ca81ab0c74006825701aa0a52083c00d20460c7412b8555001e0b4c31d925503a246040ca40d5876231ea054c66b07dd004600382570022003c719800d107e0274353835d13f618fc267859d0c6d00460088db5000d02760548640807f16642b340119c661252003c0d5013a001c0a78011001e00fc1a087610c49040e15f8761020501362088cf6800f013404e8011000e041c007825b049a15a4057c5890c3202bc1ff8510820f013400882df0ad102760838011024e02740038557016a0e32093c011024e041e0038011020e0cac1078133001e194c33b830f0f26139418c4133800e041c19584df061d041e003874901aa0044003800f026a096c1268459020e1c447a3873502661e2c06b90c0826b041c3888360820f004406a81cd001d03560fd800680af0c540834011809a004402b809d8c920a8c04e405780ae194c33b91d70022001c719804d1e3e0bd42d280d500e71d8415f815080af001c719804d002230840398341029e1d8409a82bf2212040c2ba81690e721fe439e87b9028e015c0a8858d042a29dc0c4813b0305015e1278e33029e019439381d102ae0b74262874f0ba6176c2d681f9017a015c92e415798b231245fe85b718b5054609a814f08a2459c031803109260f94301828f0bf9051e0a88af682070d0409a867d0206459c53b821508a1040e33e8063006218f41fe828f0c0501ce0038e33009a0044610843d0c461904339863f00e627ec26780b5221216ea05ac147022101ce21e86410c46017c884861b0d1218fc3cd8559140d004605a80f5016a00440038e33221201346108f1f030e083403981030a822cfa081cc21221201cc78f86770ca60fa40818adf17ce2a1433a83f900fe045441d8051203e1f7c227819119261eba081cc2122121504039cf1f0ca601cc33b83e902062eec56c8c050f5a305453f8bdd0f961c0433a87250ee2055c67083c9245e337a0abca7f03f206140d88cf50322168c3e68c06816b001c02680b50e1e09e43248975013a1794840825b049a12fc17080310c7a0f942fe872704f2494c7e5869d1e9a0dc40b084eb02ae32440c085da816b056c719804d00222ccc5ae8b1d16ae02d46108ae11fb6094a0adc011009a38cc0848e3302b630bc0e4c5411829056e719815b15be2f1433983ee82b7056c7199109094618fc0e8879a82b738cc2a08ad881ab27ec311839d0262043c1504011800e16247c380d51c6600445538b5d009a2c7459f8b5715c20b7c59384cf1b4a206c3ff815a8023004406ac70f04f219242f280d522fa48ca008c04d000e38cc610858900220b7c11a85750dde05a42ba86ef05e608040e483ef186908062ba87390fa62bc462c8bf7060e133c45a88c307ee18b20e4c6ef0aea0bcc37785750e7220041f78af717fa072431683f7088e410a0e4d023236e316a0b4cbd317b2028c5d840119c66013461083590d4e10f431186410dfa18fc33986890dde080466f8e910e720784400880500222f5a09ac58907e9013600381690e920724195804d0ca619dc5fc820f061e0bd409a84451cca0c6626e857083931d2439a82f5026a0722179ca95153229e4051c63f0d12028a150c07f00020a7673d80df23560a720e6d19d0762359c35c4169800e152410f921082ab087c39c8e9119be1cf42cb83ab0bae21fc2628d0c82a32b4c57881418c7e046a05acaa70ce62d72008c1cd006e00443bf8e4a81331bac3fc8168802300dc15083ae800f02d404c8141000e0bcc1f681510022052a0a8c14107d602620a0c15502a203d40a04155816a02640038b4f071628b40b5854d18550046008815485db19dc32991d7231218f4018415197f2194c0a882a384b60bb20a0c65306562bec18784b50d4241bc8f48275063205047e84229854617a431940b58aba026671980b5000e315404c8229009b47543228193009a0bb613c82ed062a492430f42299c66313c5a88aed074a1bbc0a883bb067e21cc1d591b082a3194c33b832b17f22bec18784b502a218f435a415184b61c4430f831502a247a41ba4099816a38cc0038c5501ea02647198eaf0776237c33b865323ae48fc8998ee7006103d638791d50c8a0e1a04cc0b51c6630b40038c55189e10442da8e33183e3c7c33b865302063abc1dd88df0cee194c8eb8a9315da48fc151809917e201fc67a40d38bbe353a065c6fd238635bc8db40118b06004205ac0cb1c6602d419e838f166a03d478f8eaf0cee194c8eb8711067e48b4069870710e609d42f383df23ce0684231861f00c628f430283dd065a08a40c743dfa0b6170c8f486c4871f38cc003855318350e1e13c8638867b38cc46f4109986a150460d40b5819602d406584fd000e38cc16f8547092a388461a810909fa19dc3299133247e0c545f686b48197001c71980cb16ba3c7c7578bcd0abe04244f341558aa2064c1f340cb800e38cc06581550aa6151c19e8f1f0ca619dc8eb810911be053c1c38691057e497c65484510c3e141406d41098cee194c8eb8108867b306c61a83870e7d0a8e31e833d07bd05567198c210dde001c21e86231b5e166c78f839d0abe2cd416f8a07141e07f433a84cd1c49032e0038e330196154c2a38eaf0e6a306c39f8c34819738cc377800706b2) (ReplayFast.packedGroup 6 0x12d48f441a39eea00e20aac03902aa3dd20c2c66b0dfe166c845415598b200e40038b9f07561bfc33f8c5703a219ac4918845108e201c39e8155152a23846278185053e0c242ee84d307e21aaa0c2c1d9007105560038b9f0dfe30c45ab86ef074e337a073c4f9058100e60aa818500723c945fb403988da061401c80070cee0cac329830f231e039c14d4185800e2e7c0b08039189e05545788c590ce606145fb84d118622d5c19a86ef15e22a545fb807f075226bc81e883907ee1e7c1be8a330a8e30bc27d8f990a22042c09181170e4e0d342539134830b05544d782de82ab00e46278553182900e60aa8c4302c22a54578818503f62fdc03f80390e4e19dc8d387c918ae1a5c0e88c3708a633fa01cc155188607ec5fb8af102c22a5433a8c3116ae1bbc1d48007173e1ca42c48c150dce20e427b83350f3e1f74162834d0072440a0c2cc3116ae001c0c28b9e82ab2bc462b866f0b0230c45ab86ef02c22a541d48007173e3e1c62c81d10dfe0df40aa8a3283331bbc41c419580fe19d439281c30ee2061e1818e35036906161be8a32814f30c405340ff800e2bf2053c5d3014e001c07f8352814f3f24053412994ce04545c340a7814e174c2c0858d0462444c2ec81f90252296c5a48b27166613dc1fc81850ed6095c5534185a2262c9c1188b3307f2174c2c08b4909ee163452d91090bb2043c10f904f03ba19b42298945107606ac8ca4129846244242e985810b1a444c2ec818707ee47540ca8129021e1b9c10f904f030a04541fc8a78830b2f742db86f48253174c11881852226174c0c383f723aa029c2c685d90d060fe453c8bf7074e04a4401842908822fec2ef86fb0c21065660383f917d5061e05385d30b02163411891130bb206540c38c071516045409487e10a1a1ebc2ac84f3144e3e7410f9170832b413c2e383a7043e15644e441878462029c2e9858d222617640c3810f043e360c0c2811506f6001c53341878b1a04a43f09103030b001c07f8afc825309240fc87710f4a0d34003833504ae04a2053c5d30b02163439382312226194c08685ff16c20b9470786e5014d060e0038383167e20945c6418188a6319201fc4f9007d05a618e8161846e004a0adc5630b69055e5fb8c1717f9054635e8aa6829f1b8c84c8a5a82971c4c0a54121801a076466d831d04ae059c149408b8aaa1884200858f0426022c090824d0011052e2188bcc828f27044e581c313ad04d630a87b48253299c55b919316f9049e323925a820704a40908102821330c4081c007070103f6003835281c33cd479c86be81b70c743ae40d78dde0e9c39c40d5a3f61aba05ac4bd23c637e449c40a78f56068c8f340a381663caa04ec2830841024e2009126800f323c003407395b626f2003cc31000d016e22c87cc80234a1451b400781aa0044003809300e618a402d8257013a036c007405b800e024c0398629002238bc04e805b06b9027633f814f042a1a44084926a80b7001c04980730c520044717805b13f619c4006809d0d121bec31f811b099e206439e81950fa202d4884861b07f21ce406683c11b421f0a02dc011012638bc003800d00e618a404e868904ae029c02d863706060a7c31f866b0d5a452c01b40738126001c00880d70146095c006867f001e01cc06dc05f0579028e06b8011012638bc003800d0cfe01cc051835c80e70d0403940a381b6001c00680d70022024c71789fb1c5e19c404e904f1052442405140db800e003412b80d70022024c717805f03a21a5c081835d2212413c04e8131021e18dc31f8d190df619ac2ef87390ff2337c2dd82531d22353c39e81e1099213544958e0d0d59035e41f80068127001c0498257001e4a4c00380110126095c007800d01ae09141f3814a81af336c046871101ae129c19f904b06c1024e003801104ae003404980e11c5e0f9c09380db05a6442433f9085228a03f42cf85530b6503f60e892550ff2055c40c88450d5e0f1c39940db801a095c1a083e7029e19fc4b485950a0603f470783dd01b5049e0068257029e19fc09380fd81fa180a093c341001a0ff420282bf0061038600380110126038433f800d1c6610f404e89fb05a618fc59a843d0c6e177c342874d08a6267c6d740e19c6640c459a409382d6049c18e825719b619fc006826b04e209d40498207064602240cc82bf07a2129c1b384828127095c18e81d919062cd466d831d0e22035c1d880e106c20f4c049835a824f05ac12b831d03b2320c59a8cdb011a095c18e80a70e22400c06b812c821329dc148828f05120b446c5839122c1004600880d5800e02a678f82e48023001c12b801101aa2644054800f0aaa15a2054c011000e035471980a9021219fc12b812706c504ce14f80368153004406a8e330266001c4c8800d026a30cc59f8c2f01522f1209ac5e31ea20724335854107de2cca099c00704ae19fc06a801106c6001c093c40707fe02bc18a8107855648f206ace3311be03540038257002215540078e33001a041c5e28be7186a2cfc6168c2f073e19c43778714820f38cc008800704ae155400781070a8e3152083ce3301aa001c00690230022095c2aa800f05a6139c92a869703a231a4132904f0ff2337c0b48819078e1aba06ac011000e38cc12b855501aa18ec18e800f05a600340838be7186a2cfc61786710dde)))) (q (q (q (ReplayFast.packedGroup 6 0x1b0428c86ba812f037c75280d905ca025c33b865301fa30c461b80a723aa192c07a835303aa03040f9897b07ba062400440fd81be194c0538203065613742e5862681bf19dc06f830f0b961ca206fc65301b2451c78f82e50b5a16bc61b832b0996037c07e40c19d4a3b1c060412982522c2a053c6530cee029c2e785cd0d8e056435f40a78cee06dc05340fd81fa07560d488c7113a26dc4a882cf131906de33b85d0814f029c35f41958bce180a0c3c007174505ee003836a82db19d441c4147941e3a244e440eb84720abc4a590fa803300640fd8c3101d5036e0ae80da828b194c1dc401998620064075c55f16a100660ea815d0212001c61880eb085a08d433a80190a5218ec329864916ba00e426781e507563e8c1ea829102d903ae0ae809281b7157c048c04d00121c7c048837d070a30c45a84091800e28bc0db8c3113bd01360048007009a024406d871f1739036e003838b18622c0a064cafb06561b1c8c78c39096a02b407540918abe013202dcc3103b9013638f800713f200242ae89f28013001c00c805b00121c7c4fc400980320244004805b0e3e2722004c71f0032016c00481fb141d0026004804d01270424033c00701b501360f8800980b60064004871f13a1002602d80190e3e002451b8091186201fc02d846d053a35fc1184009812230c403f805b08da0a7438f82310b1200640048249099e019c1fb81110bc2013401c406792c2279a004c0191862016c4f38335012201fc11880670032016c0848c3113ce133c049810b10fa19d403f83a90f7e002418187410f1e1f5423c83f70616027631585e08013006402d84cf0b1230c44f386ef10fa042433a809d04423f44139903d07ee002412d85e0813b0f6c084409380fe0ea41a687a10f461e343b781870e81019e0488c3100fe016c00c89e7066a04241d4803900ce042c1a687a10f3a1e8c3c68dab0ede1d040da830303f22ab41e94067986208c42c48f7f009b287c118809d0c7e013202dcc3100b60dfc00c800703f627ac048800f04ae273433a90510492270c03389f10a9a27bc91481ff0322407c4f64067874e1bac1bf800700ce27bc27c85a31b8227d2033c3a70dd60dfc3898109000e065408581151efe27b202dc1fb0032215c04889c10e260424375800f13ae092412b824d04b620d44e5807f0cea019c0a3883b06061dbc1ed83d503f20eac0d88e870322165c02d89dc80cf00640488007001e27044eb871304ae20d44e5867500ce276403f824913a61be442a885102120efc37581471fb620ec18188450ede0f6c1ea81f9075606c42938e390d06076c57d81450e2e077428e89e480cf162408885fb0e510066618820f211a001c2b08019059623c200cc20f211a0424294817b00ce0064049820f211a30c42b081090a52327c7bf80911dee08c40648007046a01fc66d842c82f71584107908d021230c429480910b2607ec0b6c007085a032404b823500fe08c47bf861702da05ec75f8c6c846b001c8ee8b268463043c346420f800e30c41b9871f041e001c2a78b8c845b09240ca420f86fa0e1438f81d59862153c59f40c981920df41c28c3114b503260038a67071630c45244091846e1c7c084408b83ba022c3828713041a1bac0fd8b25001e0924048858d14b2083c8128257060612a2048c091046e08b2048c09103f62c940458b31168e13dc3758dc10b2e0752048c8eb0a3e160404880c9041d08b64b484a083ab469c107408b8a3e022c475800f041e093412d80ae81231c4c106408b81221c4c00381d50116083a048d20f041e0114200867d0b1e048c00a83fb092e02448b48020841f001c349420d800e0752103c32b061d080629c87ba834708b432a822d03462b540f8c7190dba0dba0d1c00703460e940f841a3970208040d1820f181d068e1068c0d0c7e068a100cb8118622cb41038201176e1bbc1068c0d0ce61ce43fc873d108a068c34491071b0a1ab2116cc0f000e2e04107c37f03e108366188b2d000e2e047e4820786fe303a100c00717020dec0f8cc31165907866b98d970c1e361a0e6cd750c1a36220e4c9a5051605ca0e1d03b0bb103e6211841c8097012c03a80f90459068e3278c0882df001c6188afc812718f430f816e80af095c02b9127080a48e400686810126019c003827c812719fc12b805705aa07ec93586dd0e32024a083c63f03a9024e12b809302de49ac15288de80af095c33f865500ae041c66d81fb20620b5404684a711be0a9459a410783f6095c08385550caa30c4003915e820f1954084405784ae19fc01a8057020d05562ef87b082a7442c5ae41078e52123c16b40578cfe095c01a831d0caa05540a980bb03f6041c0d1828707fa156c886800d18621ca424280571fba457c18a837880af02ec18e86550986237c02b81c882a7095c33f81c304ae00d41fe8107063a156c886865503f6237c0e480b702a50726618915e820f095c01a83fd0ab619540068107083e07240f881f503f644720e4c10704ae19fc0e1c2d50625041e0d18155050e095c01a83fd221a19fc1a1810703860ddc3888ca50e5207ec2c284852461070e18e8330820f0a1c18e8331221a095c01a83fd06860db417081071bdd068e94982e5001a1a5a0aac2570f8a00d2068c453093100e601c800718620bf201cc03902aa068c32980d124d2) (ReplayFast.packedGroup 6 0x3eac8e488051206211c8a4429580d215f4285850904a50a1e036807100d63e3c13787cf240a25fa04dc06d127626544cd809b12ed0a0e7178966850301b4038806f050209d449489b1130a0cdc33687f5073e23a213ac28104ea24a2140c07100d63e3c13787cf0fc622ca13ac06d130a2424622896c837f01c4037891f132a266c7d58805108e2b5c481819f0e160cfc25b41bb80e225244a19045033e24d20b5c1bb037e1ca41668357059104ae618812a80472f6c011412b85922382011c12b004609d40b5897b12bd09d6011803b137626d4038806f101a3eaa0b5c02300da01c43f48f671f4a262a011cbdb041e01c4036802304ea2f6c4c5828112be3d9c3f48849050609cc43d828712e205ac4868e2d07561fac3b8806b054e226c10982951ef626d47e089ba852b01ac03680711ece1fac3b882a70026226a143c27517b60a0429f895e8507008c13a8bdb0b36262a140c02304ea2f6c139887b1c3e23bc377898b00da01c47cb859b0fc60a0444d83a7106626d4038866d1f82253c79289ba8503008c13a8bdb131601b40388f970fce2014037851713763eac4da42798c9e047a13acbdb1341008e5ed802284e730c400c412b98620b22011c9b50256226c2c389a100264a0448686ff0046427c4dd4023833e01b4038806b00de1a8c343826f221e253c1d5808f00460e641758cd684e3001c486426f80e201ac0378f8f1f3e3eaa095c12b041f30c4477412b80da01ac37783a70256231413787251076407c3b887d512be06cc107871a84df231433789b482570e9c137812b12bd09be036806b203e09bc4a7866d136909be46e89bb0cd626d2095c6ef00e201bc09589bb1f1626d2107c3f700e2083c200894e81bf001c4424067876e14b200cc06706fa0e145ed801880cf09c4033826f0716057402686490071019e138800704de0e2c0ae804d0ca62e9437d810900ce037c33983a50dde18ec344824484e3057432a804c84df057402686550ac200620bbc5891efe0444003817684d714ec36d853682cf388c7178109000e059a130d08b0d0e1b3c3a642559c5e0422129c03104b249c2128c3e30115093e92a9293116d092e27e8ec68203141c29b81011e81091666f87f908b509061058bfe82db0e940b642378e26024a116c37f045908d66d58e2c846708cc10c8eb5038d08b661880148453099433f8fe7246e180a110c00704a9069e1d081a6841f19d445642038c7e1d62093c5e5024d0416310810483ff188411441f1800e2602045c08b16b9076e003826e83af02e415641d5860211aa066c671019906de33a88c2835b19b423941a78ce63e120cdc3030ce21d6a0acd2210336479a0aac25702b1052e27d8f7f01820b9c0f58e050a6d03f6172825704c603f2002c6530009032e2ef84ac809f032c027811b16a2095c007806706762f3208dc04f019603ee18e81d904ae320a078cfc122f1032e0658b4b001a013a065c0cb0e2e2d4431d8607009e03c433f8321062241bc02b918e81e318fc5a740cb812a181c58a80cb169e03c40d186ed023642948838b0307560cfc0ee83950cd6262414f880702aa20641e180fa8237211c39e884501e2068c0658b4f162a013c08d8b212526294c1f1852a81e3032c5a78b15000e2c0c85288470e7a013c08d82511641032e32b804f0cf60c4419086c7096a06b204ac00701e101463818689075a1802027c04f16a2193c04a8b4f03ba013c5a88655154219bc0288e2f0d2e2cdc5a58685001618fc20880cb0ffa36342cb82411fb61c8c0e081a2812b013c7e48b50809f0144550804f0e261bac0a58bcd0fde001c0788a531f32017c04a810b045a2c82027c713009e10045e640519026004c529404f8296003c1248b211542077433783f70de61c4c3758a531026014402784530cb619745a08bcd10663a443fd85970a6a197a0c7c6ef074a19cc41d415980ae003a086cc31041904162c7826081fb194417283210d5103ee5aa86ac81bf001c21640d9a2aa2d2204bc34d000e0cd44fc4015812e38bc00a8acf13bd005607d809701be279442b801505be133c4eb409781f6279c07e809700be036207ec81513cd03ee07d86550896279a07dc009081903d6338840281bf037c56780f51c5e279a07ac55d01bf00ec4ef401581be005432789e0802b276c37e885701ea005490684130a0213f412589dd139619cc39840f593b61bf42c486a313ae19c4398859713ba075c27e82fe81bf215c38484fb0222423417383ff0bde09ea04bc0d9012e003a06cc54d13b5025e04b8110818b1a1c0ee403b8cee3e9401d40a783420bc204bc5f9001100ee329803a80831f1c51a403b8012010404b801d014e17542c4803b01b203140869263031d031602080a7007601240c74041812e029c2ea858d01b2162433b897d00761b7c0c78c3121a500ee04b80d9014e19dc329803b0bfe043437286dd00823cec060c5890ba900ee33b865305161b1c272825701b200ec060871f18621b042338281014e3c7c81280c5031244e4003835303aa3bd406f83cd14e9037e00381a7199a10cc88b40c58cee194c6188097014e17542c48f1f04ae475c86980fb02090306329809701b2029c33b87930bfe04342f380411dca1de420440979e3e19dc06f86530182025c06240c1818202ec2de40c58ca619dc06c80a7018a)) (q (ReplayFast.packedGroup 6 0x122c247911506364412023c01f0e2e19dc038806b00de35f467486451cf601742458c95091e35ec21f8d78804b23a41bf890880470a8400f800706fe23d200fc051004600940368fc90c9e24a408f8689003e2464754811c803f008c0288c310106016400f804711520ea4036806b23b63efa041c02300a2007c02388a907521db43b8880501362492028c051008e020c618889e8107011c028800706f6228a028c02500a2020c035806f034e1e44411871f0c9e18ec08f86890649020e1bd8e331f922422028c007186200944658c310c9e1c7c7e4811f0c760144474401f803e03a400f802301fa221a02cc01f004601b40358887119e0a9c4894047811e020c012806d00e2038c4bb80470ed21f8c2b78282808f023c071808301be01640d180250046247c036806b074625dc0d9810b003e01a403881050ade15ac87789670b2e3c1c28a8709211a14cc08085371baa0f9489c804709390416012808f01c6037c011891f00da01ac1d180830366042c713811b0dde01640d187e91076041449d866d132901664bb8023123e0e8c036807100d63d9c3f58771054e06cc02c804e823b38bc48b40e38106037c071880d0faa00ec08e8985024e07ec49a411d807619fc04180df01c620343f4811d0ff6008c03680711ece15b4366897b1226256c1d1866b1065038e012808300e201bc071812b023b01b4038897f1ece15bc2b5895912d6165c0bb40e38fc6008c33f803b01c624944d883a30e5207ec2c4894312b21bb420a40e3804a01c4037812a81bf023c00f807100de223c06f87e7100a22547d5803b112d037e0128083003e223403680710ade38bc445408f8106007c011808f110e223407180de811f020c011806d00e204741d183a71232233c7cb87e7100a2494012807100de199c047811e808f011c129411d810630c40368071023a3dc43b487e31f2e236c1bd800711fd0476041802300da01c403588cf12321bbc7cb87eb0fd21dc441d82a7122624940118071208a19b44948f25122103f61bd80de81d330c4440408f8cfe04da041c01f05ee0474041808f01fa03a44ca40fd80e201bc7d5880d0faa03f4093c07100d6133c7c640fd81d224ea047c0fd0cd609bc047888881fb22544a18f711eca3dca041c11d05ee009407e89b1213e16042c1899512b2194429f808281fb03f40b5866d024d05ae49d84891291049e012801f00da01c4035806f024e427c33d85810b06223c0d183a30dda407c892811b023e04de12f8df0824f03a44cd408f80e201bc1d18f710eda1dc4402808e81fb0094093866d01fa2522093c02500e201bc093812b8cce09e2093c01f00e201ac407880d0ee21f547b892171111047617b8023124a244408e8929213e19ec4cf85811226154c48f411d804609bc48f80e98b0225a2012c11d004624bc07489bb003e226c1d1806d00d601bc01288c50ce6069c3c7878d0ede06cc0858fbf1fa6257a012c9b5004624bc07489bb003e226c1d1807100de19ac8748023125e03a44dd807100de007c44d83a30cd601b403586ed0d961bbc4af866511de203c012877123b50476011892f01d226ec00f889b074601b4038806f131626d433587f481d3008c497801f113601b4038803b13423dc43b487e301d23e5c4c540e9803e226c011892f007626847b8876d100a1dc41d1807100de23744a789b50cda023a00fc01f04e2007c1078023003e0dec497401f804604ac00f40e3875a01b40388f970fca38b200fc01f0025026e038806f0cde023e33286cb0e49020e846896a803f0974003801f00d601c4047806f19d212741c98cf1032e020c071859701d216e404d84b3037633e42688929075a2422074d1470b69038e047807100d6007c67d806f19d212741c98cf101c6427c3958cff0c9e1a5a071c08f00e201ac00f8cfb00de33a424e839319e2020c0dc80e3023a338a047c083003e01b40358dd5186e2f8c074920908d223041f991c905b6023c6688ccf084e3352047c083037e023c14081ba823b01b4038806b00de1cac67f84b519f2171448f893b12ee26541e2866d0fe9038e00f806b00e212740378ce9072633c40cb808300d216e408e8cfb213e038c0dc8ced19c60f2c48c859b123d0476035807100de33a487585b919fe1cac67d408f810606f484f81bf04ea06ea041c01f00d201b4035806f0b0e067c3a8849d038e332c15582a904ba067408e822b010601a40cf849d00da01bc0358ccb055209743eb8587038e1d440478210823b081408e84611bdd023e2c3819f0c9a1c2409b85030dd22ae42d88339040a455a041ce2f0b0e071c46a81e905c5007e0b5801f04c619ec044808f00da01c4037865111823544163897c803f05ac00f8083011e049c4bb809b0b460a0a093c071050e24d48228942810701b4038899b125226147cb859b0fd2212474d8909067e41e41cd83ab058e103c093811e803f05ac0478295053624a44a484cd003e0eac1d690791211007e04785870546020c044806d00e201bc6ab8d531aaa0be400f84b903ea123214dc089011e0a6a151c47d09da3a72150cc31119d0a6e2c38069003e0674326859704a614248e4829b122209bc492429b80e201bc14d894311f21bfc1d6910e85373dcc13787cf223e241a14ac58702d60224047807100de247c4cd8295003e19344ca849b0d0e) (ReplayFast.packedGroup 6 0x11e425283f70c76420a04fc00701b2027c6248c470d0e2b9c04c80ef172a1bfc0758c070dda337c1d28c31169103ae00880130b56036e139804081b3004400983ab1f460eac04f8c49188e1a1c573809901de2fac5e48d8f23ea0c1c19f8395053e036460386ed0cc6439c23882dc81b3004419f83951c2e0a7c04f8c49188e263406d91e1184a450401c803710121ffc005409f9e3e004204cc67d1b860042037c715007101b61be8040802300446188bdb03b501ae61881da8023001c0358bdb186201b40088bdb00d603645f5806f03fe07ec04f8c3c80df01ac5ed8649007203645f5867d00de36cc61e406f80de01ac5ed809915ce19cc618827700da1c5206cc06b17b602645738a8b186201bc13b806d01b230f426886730e72410c3e9873d07ee03d460385470282309401c84fb0bca192470940d997b601ac545806f01322b9c6188b490d4609dc0c787d501b2010407580f5180d03ae2368089014a0444262823e8133015c006825703b211bc66d406b97b603ac035823701320dfc4c88bc6813330c4075806f0d462f6c03680ed03f600340278b4304a20262035c0eb00d608da076c257001d03ae0758c310aae2caa075c0eb104e30c407640eb80de30c45ed827701d62abc81886730c8601b45ba87f9099e20645f48b9081d701bc3218c3117b609dc036837f01362c7c26783e103b9026e2c48eaa80230064008406f82322f6c0378c4901362f6c0028677131a0bb48c48bf90ca6081c01680eb09c6136c290409b97b600ec61e8b95151630c413b809b007630f40028ae717d60df40208677131a151c2668c2520862fe4329824d07ee44cc18b406f823201bc08c803b104d04666188bdb168e2d24618803b01db1574027406d986201b41d383a3162613fc07d8155169101b627f8a5100da03b407d8a8a81db001c52f837f14a1036e07685e70bd2101c0ac404d81b60132040c15f0e8e0202082c7831831040612084ee80e3139c377807118d103f627a82c080e301c402740f1801a0764099803881d338ec90040918aae0242072c013029d038e33888fc818303040f0403d8dbe00f206fc29107a503360b484b0818f006402640c1839a182c3048d6a803f077c00f40ab877a1b9437084871916120204fc55d0137154c603409798622f6c07f40938cee17fc01d828b01ca0722048c55d0345007e00f8e68811f007c0554061844e0182044c21f03de02942598448810b161c0cf821725261dd433f81d919b6095c15580890856180a041c5810b4e469a038c4d30ebd01be00388b880db0e7c3ab406b84ae04f2034d16b08c90136026822d0081016601d925480a32a643438a96808330c400a806b00da01a427e8011074e272481b882b184500460288a2f008228dc0368011141e28d43368c31002a1bbc3fc873910321f4c402879517d21abc31d8059089e152c7c78fab0cbe0fdc15b85dd1bee274202cca35008201b4507866d18620054377879500d601a40e0859700b23a42034c051145e010451b806d141e28d443b8a2680833c7c04989c913a201b45078051145e28d461880150dde01042ef80390d364752020c06d141e28d4618801513a20e94377866d0e72201433b8069140e01ac4cf804103ee197a036c06b1e4a28dc028825d146a19ac0288a2f00d630c400a86ef139201141d386310e4a042c40c87a5012e080c124822f007101ae59a805180a207ec049814700d6010450789c9146a19b46188015007628dc26784750fa6035a035c06b007628da035c58112d228d434381fb141e01444e48c31002a0e9c33686ef028e01b40c8922900d6287c0a186fd046205c4748406d80a207ec0a389d1141e272461880150dde0e9c51a866d0e4a1dc406b87d3203e06cc50c810b09fa0c2c1fb84cf036d01ae51a86870b0207ec5078051139230c400a83a70cda1bbc9148a1f0dfa3a442cb87cd0af6027c2eb4051946a07ec507866d00d601a4503858d043200ec51b8051033a01b427e819f19261f34696844f0b2e18ec267826080db30c40cf808480a300ec51b81fb141e01ac51a8069140e289c0288a1900da01bc2f0803880df13dc22b859703d501b65138051143207ec020803b146e01a450382190b1a283c51a8c3107ee383c066808517be1f3a028c1fb008200ec51b8069140e08642c68a0f146a30c402883f7019a1f3c3f187fb00da3da40c88039038a179408c82290465014601d8a3703f60444028406d83f60104513856b0b2e0302035c06b0b7e01b42fb809080db30c439488e10b12043a035c24918620054035879f012e0e941d389d1135a2722035c257007628dc618801513a20e9451a866b0331016637f805880d330c40f8801480bb1bb43924059800e27e2028ca1f146a283c51380410cf203c2023cb2714b601fc55340238cde058a00fc007008e008c00f83891862232a012c66b0ff1008e0038051003e30c4011802480a3007c00380471862006442d8051027a155c47d40519862232c00f86eb00d601bc1248257114619cc1d28f92808f007c1c2837f18620054023825b049a007c03485570aba235c057804e808f30c400f813d0aae235a011c023000a007c78f86770e5200ec460804700a2003c70582c31eee0f6406382fb1cee1b0a028c6770e52007c78f88c1008e1c5c038806b00a2194c67e40518cee))) (q (q (ReplayFast.packedGroup 6 0x4207dc503002103c607d80f081331bbc31840918cd62fa2034c6ef02d9007600e8090805312bc034401b8036026200ec01d0051038e0038106819707f4071402d96fe0562005c0a90116003402b86a30d2e00e402c85df0d12069c06581c504ce00440058847182e165c01681798a820552016c2570cfe00b40e085eb089e133c3a6400b9002002a065c25700b200e434486a3034e19fc12780cb030205e40f3804f1e8e113c31741e78e7213442dd87f9100a18ec42289890dca49aa0bcd10902f201c20c0c01123fa06042db40cb80721a240d3867f049e1c840f380110482032c027897b02a9079e12b8039034e140c10e844f1e8e308c02781f5000e0c7466d81d901e2368c7a98807052e206431d81e6843b19fc12791c71ed2165c4068f6b0faa07d47d28cdb043a013a065c5df0df6032c22984f7101230ec8948e4e84a3013c5e6854700be0712127c05904a219bc05480ec8483016412082438b7e2f32120c877034e134c0038159030a18ec34f8ae0847f001c0ac42378dde011c62f40a786123f0c4914087810e07fa016c02d014d08ce08080eb04430dec110423191ee07c20a3c0af01d905068c8810080b3001c02c814080b7003401c405980b2051c1bd805a801f003c93d4105801e0412057c00f015d08be00787b680ab003c02a40f1801e03c2023c00f008d04a6007812880a3003c0284041801e0102116c00f049d08ae007823082a3003c0a84153801e054a01cc00f0071055e007815680e7003c0394229801e1af20a7c00f029d089e007910a842f003c3bd4213801e0b4a108c00f0ae9083e0078368821f003c08741d1801e0742103c00f1b05081600792548407003c6104201801e22da0ffc00f0e3907ee00791ee83eb003c82741f3801e25420f8c00f11e107ae007890e83c3003c44e41df801e268a0eec00f12e5076e00789bc83af003c49541cd801e24c20e5c00f180907260078c34838f003c5c641c5801e2cfa0dfc00f17a106f60078bd88377003c5ee41b9801e2df20d9c00f15a5069e0078b26833b003c5f34199801e2ec20c3c00f17f905c60078bf082d7003c53c4169801e2a4a0b1c00f1531057e0078b1c82b3003c5854155801e2cca0a3c00f17ad05060078ba2827b003c5b74137801e2e1a099c00f15b104ae0078af6824f003c576411f801e2b0a08ec00f118d046e0078c548233003c55b4113801e2e92080c00f14e903be0078ade81db003c55340eb801e296a072c00f150902360078a66810b003c53f406f801e306a036c1fb010d016600780e500b218a462985531832059c0754059801e039402c80871b6a314c20c80e500b2021c042835918620fec0364059801e01bc02c8c5280df003c61881dd152e021437783a700de1bfc008920107563dd40724087801e021a02cc00f01ca36d402c8c3103ba2a5c1d380ed0109021e0029254810b003c0c3406f801e01bc07289b7000e0c740428cdb04ae0764006829280df003c072867f1f4a314c0028c5b010e4a4c6188a9703ba1bbc1d3800d00dd021e00789b701ca001492a86691f4a314c66d8257010e023406c854709561d4c619406d801e2e8c03681dc81cb30c400780e518a6001c5d18af503ba0e9401d88b701db003c4db804d06fa010409780092049013600786ff0dde337c1d5804c81cb001c02d800f0832003c5d183350dde03b42df80130eca2a5c57a89b709f609cc02080e50e4a1e940778c5b0202042c08b8123069a092402f84a717f614943304101801e3e6480183f70a462fea077c00f136e0512072c00f01c903b600780eb8a8e30ca072c145116d013669b806c80130cac61880c5063a00cc1d280088067003c57b868715e90026007832b020a00cc0e886830c92013461880c50dde0c7445b883900121f7404185e30a821a1c61a40838bca192404190bd002209fc4059102809b003c19581051862031437781d10d060c7445b80e510721e7c3ee86490bca25d4019804d01d6425c2f0872707ee440c0088c4d01da42f48bf824308360402076c4390d0e0802075c00f049209fc1a690bd01d500ce007832b03a21a0c4ba85e50c9230c4062831d0652042c08a811300a2010410980ed04b60a2c13f90bd006503b632490970bc21c9c33e81ca81d70cd402a40c5818a022a06dc00f01b5036633e83fd0329032627e8010801f001c00740c78aee0042059c8d5002102be0038db8813f36fc7608e90813302cc0eb402f97b630c40c14029805e00a4057409181421efa029c1490a62151201ec5850021003e6188713001e00ec2ae80912062025400ac6770076194c064400f801e07ec8188090801f0d4c1df8c310e26003c12b801500a6004c01e855d053100f6618871306a6003c00a80530e2e1bac01e40538b121ca42fd85f702220224063403d8aba013c1bf85f517322ddc26783e0802b0054048401980a6105c8384015801e0d4c6188713002a1c9c2fb80c7043e1aec812401586a630c400788e1002a087c12d803d0516409200ac019002a0dfc2ab89ec80d707bc0f9902880232f6c04c8011000e01ac6188019013e27c423b821317261c5c15a8b90813f30c400c801106fe005423b8213168e077438b82b4813330c404f867f01322fac00880a9188e312412781db11c230f42688257001a336c078803900f6203440387d51032) (ReplayFast.packedGroup 6 0x12f40258737000601e409f80b5019e0f5a025c0271c5e09cc020801b0be20d9425e84fb00323cdc1ff86e1249602840c6820b00960ffc05b401b9c5e006401382730082028410984e71e6e0ffc08b812309f602c40c6820b043605d406f80b300f202f400d8030816f2ae405b40b3898212f40e880b281bf006479b81171c5e13ec81d83551df2031c13681d11b26356c2b28d94816338bc013827300821a4400c80a10426139c79b83ff07ee045c0918c310052001c39b8f53016237bc090814f042208dc060853b24ee000c12380c3853e0822060ce2f09f6165c0f384bd039e20ec3fc80590faa21140d68156816338bc050821309ce3cdc1ff84fb04d601e40188691027e1d0c717803923c602c434b83db050a0302058c0df05121adc0b282468143087c750813b068e0632014ce2f1c46036a013ce2f000e017c01381671c4608ac75f80b10025009e00380a10246017c07b80191c5e016401385e9094e01d406140278032001c0508f3707fe0534091817f00be03dc71784fb004e01d412c827b02ea14bc298826d1182119401484bb03a2070c10980b39b1210dc65340279c5e016400c800701423cdc1ff812302fe049402f80f709f6030c01383451176094c0ba852f0a62053c81a81ff007202cc13080ed027204b437b80ea8273069c3778218825b114c03f8c6f086e33ca076ce2f01da1bdc0d940c39e6e0ffc71784fb0d1e0f3c03b81f303c2097c22980c3023a19fc3c040c383e21bbc09c40a181ee482c76d8ebf21ba030c0968407072e1b9401a832680c338bc06d402b840a082200cc4fb0e4e143c00c802b0cc2065437285e9000e1d9c91083168057006407b850f0e4e012401585fd0dca4884253402b803216440038e570a1e163c2c48e2f0c76095c9378c31029e0bbc3298649051a084c273821100720f6c11b8251041e06c4342805880330064348850f0e4e453a00cc59102da1c9c28786910c0600ac2c4858f0472139c82c85fd09f601846188649051e0a3413483d507b60ed41d98019069e0284112861c8033045c205801880c338bc00386910472163c108859124de1c9c28786030b12139c10985fd042e01840928237012a0a3c41d818d0fee07e426b85c90b2e17c43cc406180820a3c03042398a1e24ca015c02b068a08ec11c8ca31dfd02de131816d1ddd01e603a8079016e3bba128c4e71aba110c64442098072082402c424b807e080a065c15f03ea03ac07c85970195050e0a1817084430884080422d841a19c40bd422b807e40e2104c1d101a507c665081f0832f05641d6815e816302c41048197208108760f6803f1862051a10cc68b0df6034c8ef8cde83df0324059825f12ae08744344119800e04620f6c1eb04320f5c0f5803f1e6606cc0f68007023204ac4708669075600cc37f8e83060622f20f6d22503d700fc00941b98256022c1d28cde8363084c809820c81cf06e4073819c82ef052c0cc9149037100fe7c880a900b206c40bb89ad007d06c6132862913522cd20c2c171037614fc0ce4181830e05c40c281b8807f4a4c04a820d02f6003401c85df0d0a154c01f80ff02ce00ba0bbc18112d1054631f86ac825f3c7c11640cd89ea1432039c3ab014a2f6c61880cd029e165c003902700e60d442d6812f0cd236cc108412f814a2f6c7c48c310b2e03340a78073025e30c40528bdb221203340a78c408263114c02c407383e207ac03986ef187d043e08c807f037101ae2278f8c80132f6c618806b0216043c8128d3707562644003812902a204c40a791090dfe002466f41318ce600ec0a94091835a2084048410b819a02965ed80da80d72f6c098810b17b6036c7bf80a518e201ac125414b8d0e061a063c16d018d050e8218126822303240b68512818b019c1d580f902be002c0a780eb049e031402387250ee206d40858f7f1a6e043a062c0f902be162c8d3817702860102033c0f902be002c0a7824f0076022c0338111008220cc6d58251220e056401c870f018a07140a581438ab20552062c24f018904462c591a6818b1bf40628cde80cf002c08890db008e069c07c815f00ce13140a780eb049e1c9481e8771036a06c4085819103da08ac7bf8143016507b60f781ec822303e40af800b00ce04442c585d7043e036a0a1d15d03890446088813183de036a088c047034e05541fc8111043e1762088c22b021e04c481a81431a2d019e01d800b00ce011c0d380ed029e03ac127808b0e721f4c26790431f1a0fdc22781ed0b1204440e2915d0192031a0f6c1a707f20552033c00b01f2057c0fc814f049e07c4174858b03da175c26284d90e7220cc39e8dab04a2056403390f50116093c06286ae84a31bfc062872e847f162c19740f981f208fc01d808a847f002c351814f049e20cc6d5823f018a452207cc0f904a203ac027800b01da053c12781a71f420b6207cc19101f2097401e826700210976027800b01da03ac127928b108a166c0fece9b047d03e600580ed01d6013c0fe824f2516053c39c87d30fe606440d3804701f213346ef40f9809e093c05980f901f60974227921684cf03ec06480f884c7158c2dc42618ac611a2008c5790021097e2be801084bb15fc008424188be004210ec5a90021079e2d880108383169c00841a1834200420cfc19f002106062c3801082db160c00841078b02)) (q (ReplayFast.packedGroup 6 0x407f8335029e1bbc00c84f70b360164337809e8033073400780fb007a0bb446081a104bd003e007800306920834000800f00de006400d84f70006001c08983350256089c1a4814f0dde016410080bf06fa20ec01c80410fbe34dc10f902503aa020a00cc00f023600042a9806e802f016441d876f0072082410c82b90d49003e0038003001e02bc00080030692003c0a78141031e1f5400f8137003204f409b8349025219cc37787390e7a20e43ee879f002e092436c84410876369200bc13d060e19cc00b401f8ce61bbc1a4814f0e721cf44198dab031e1f543b788390f3e1a8c000833506f60df40eb8207012e0d34124801908da19f400b8a91060a0aec01c81b5182e023c0254019869203d40bd40178cfa2a4401c868902a1003e00b800f00b21a1c00c40178d4600cc00b400f80b2000c0008009001e0d240948229029e1a1c37780250dfe20643398cdf0756134c06a401980061bbc1a4814f004a211433588330ff6009c40c8019003e00e2013c6d706661b4c053401f80061bbc1a4814f10721e7c0c787df00020d34124801f004e1b44405850c804f000c1a4814f0dde337c1d583d5048a0c0c22386ae803f09241a4814f0dde021409b8a910bc2013433e83f70346148c0dd40198cd6000c3778349029e20e43cf88330ff60094422881901a600641a682b302a1006637d85df0666029a00bc1190002000c02c866b0692053c057804d0e89000e6188017000607dc12780012212053c00381590dfe337c1d580171a96000a00bc00102aa005c2a9804e802f093c0009109029e1ce439e808b003207e4001801b002e165c03385d907561cac262893c8037041c0e091a701b5005e1279109106636ac0aa801b002d0066045800301d6053c1278001221220ec419876f1b56006400480c5035e165c00dc191233a00b402c4019809e00041214003800244240af80f90b2e05540a7824f1fb621140fe40019c5e00647bf90030036139c109802700c23de47cc872702da101c1ff80010bfe00ac02c8261054a3644253845303e50006000801900c23e641ff8f7902da388c0138e2f1efe400c00d821309ce13ec0018257206a3404014801f08fe0d5200fce2f0032400c7bf801b09ce084c01380611f323de40b683ff0006388c0008257206a34040148d471862053c633815d0a36364402c80f304221154229816b030e05c40d980810d620c1403e801f1c4900a60a681491dfe187c6ac81ab03c1000e001828b003201847cc8e232006095c81a8e2f003608440d483ff1efe084c27384fb1862187c0a782370292062401485c107aa0eac024853724ee1bc401c81d10c7e06e2024c0191f320fdc7178f7f2006006c10980c0805300647bc816d1f323dfc27d826b03d2098a001c01900c23e640d483ff252e187a000c01900c23e641ff84071c5e388c0138f7f2006006c10984e7000e13ec6918029035210d468f80031a3600ac0298d0704ae3d4c000835f021e0232015c01900c23de439380270bfe0a942f5402998ee1134691402780323de400c80270bf23e62013c63b003200a40138f98805300647bf90031c5e05b400d8213000e060402c4027809218ec013802b1c5e006461887270036400c7bf80290116017c8a9812a80bf084c273807f00020d2c672402987ee38bc00c8c311efe400c00d82130ce200a402786ef074e050c358830309c100a67178019186205b42c88f7f2006006c10984e70052002c27086ef074e066a014c14f046e00a2024ce2f003205b42c887270c763dfc801801b042605ac0b1804907ee024402c402b82da16443938e2f00323dfc801801b0426001c03d802b02d602340b181690ce201241fb840701ba11e494783d90f9e0eac11a40498c062a442ee80590f8200e2015c0191f3238bc00c8c310b221c9c00d900309f6101c81a80dd251e1e0400583d9053e1bbc1d3839102ea00aa014c1310a95009e7178c310e4e2a4401c8019000e38bc7bf90030036084c2c881f500f1006e32980191f32101c33b91330032400c7bf8e2f1ef205b406d801b0be6024c013870d0d2a00a413181e923d500a600c8f7f0cee44cc7bc816d003613ec11e9003000e14dc299805300ee02b405c918f065602aa013c0191ef2400c7bf86772266101c0b68e2f01b6006c2f98093031600647bf86772266101c7bc816d1c5e400c06d801b0292009c22e80a309d21a8429e40278cee44cc05d861e803719dc0c9817301c217a41528691227a37bc0a68262803338bc06d84fb1c5e006400d80491c46017c08b8f3707fe009c12682570c3e0f3c6f791ab023a01d405681f303c2076c275825f00b201fc267845319f1009e00c8f3707fe38bc08b812500be006c003861f002a08c200dc02700361a4492f401b80361554030401b9c5e00a401380190036028408481251e6e17c41b281f5045a05ec10683f707fe478c25e8649001a133c14e8059116202c40e0806508a606b42758c631ccd02c60bd820d099e08b40fa84e7012a08dc065903d044201fc05740a19c5e006c05080b1024a05ec267820c8163006c12a40a1803638bc0848e2f000e02c400d874300521dcc10b8125014102c6717801b000e00a410987431be607d4050c03900f30814025c20d01c616ec0f286ef032d006e00c8e2f04e6010479b83ff004e028400d85f106ca) (q (ReplayFast.packedGroup 6 0xb7200cc005000600040c185470129005e001816d03d6067c0f74015800600240888003000a040a005c0030012032420088ab000600240648f070c42100433e80050212155408b81230c3e090401040098006002481881fe8013000c0008013001600ec78f815b002e03e400480050406005c41987e31b5620e40018001007607ec61480151b3d005e0018001007607ec0ad86ef034e011c00c8c61206a4752005c0130006000400586ef038a005c0d3400b8026001410180030002002c014801b0d66071200dc013000a080c005802900060004419837b1b5630a4016400b800600040e4818709f2002a00cc003000200ec0fd80390daa016200bc08b157a016200ac003000201648bc8659000e039a005c5a30015004e8188002802301fc0a3400d8a8e06fa005cdc100b1002600280030002060a002c003002200140068012800b009400c81eb002a006c1088009029e20ec3ea8059000600040038f890422000c000801700461a1c00f8e910b2e07ec002800b00fe01aa012c01b002a084a011c003000207242a3811a8033002400c401b80061d2c00940198dde000c00081c50a8e013a00ac0130006078c00a4017800600040ce854702e1004e00c80170656004c33b8afb0ca6486200cc0031e4a005e06d8017010e004c0e886970006000401c86fb03d6002403880070242053c00d81c90922046a00bc01303a2000c00080390df607ac02c85df080218842aa867d008a307412b825b022e00c410080210482113c0fd90468027000c008c001014a005c0098010802f409c05240138136000a008c0070111002e06480c68013000c70f80da800b049c2d080ee800730c4002800302f20712001c0030022001600983a70012001400c800a802700cc00486ef000a009c0094009801200643a24009874a006400486ef000a009c3fc884500b200dc00b830d02d1005e01b82b10006008c1248005031e1f7c1d286ef004e1fe442280250d46045401583f70bc2005a01bc2b10006008c1248009000a063c1d286ef004e1fe442280250faa006435180e5022a005c548867d01ea0612012c019000a068c01281ca80470ac400183a500321bbc00280270046068c0e580358ff22114012c30d00b1008e00482b10006008c00c813480470ac400183a500321bbc002811504461e7c003834d066a015200cc0330032001c0128003004500961a48009029e00cc00286a3004e009409b8105009900960018033014a087c01383490012053c37787390fa60094002854103ba34dc20583b300e60ed411f80f50339009600480850006150407240238266150407740138e72201407880588013042c0194005986200cc00480050026053c884802700762bec7578025178d004e78f800980660024618808b074e0e940f681628013016403786ed0066009c618800903b200340614009811601bc376802710761f7c39c88050e4a1e9441c8033004600e400380350226092419a834d002600240f540238256177c011829f00063ed40e480fd022500d603780330bc20fdc00181c909ea14340048438806705bc00780030a8200ba016c007038d00a63438058804f009c01481ff005a02a4086402d8052021a015c115019900a601480a9005500a600180288057015c1004029805600a402c866f005a0014117402d80520164337800f045d00ae0148027087100a602c866f004e00ec095806d0219009e33580588037084c31f901280332644052400b800e00fc0b4800f000a014402c800b053e0062005c03f011a1bfc0f0801b100a211c396859b04ae002a00dc03700b500660ec800e8027058c089806f02a60e9c19a91a100b9002e005810712d1002e007800b0dca004c06c910d04b1004e3728035007e0c740ec8cdb072203741ec400b801e00146f9800b007e016400981630236006404380d70132201442289890072006c2a381c8803300f44b4401380160064009401f82d2151c072401b81f605d2009c059001e001401f80390bbe1bec009863f0cfe00e402c866b0d0e1bbc25286ad06060b4414f8209074e134c0b440198cfe2a42009c819102e201c6d580a6801f003c008cf910015003e0038349015200fc0fa800b0dde003c00886e50ff21ff440c820d001a49ac02c80390c76177c853842f0949003e02c800f0015004602c803f03ea002c37787f9106621143fd898900b5003e33581d28007000c0b08003002608ac393800f00220064618824a803308ac33b86ed00b219f409787f9106621143fd801b0032001c0bb401989ee1bb44a281910031006e11586770219006622980d123be3eaa008c011000230c40aa401180020d2407f8003045619dc10e83a50dde004c393800f00b219f4097883b0e7209cc3f4873d0082085421285d5098a165c34c8187029605f40cc400f81f607040cf80108007003c01d800f000e000c000801900362f1c00f8349029e1bbc57d80258d06352c1d58840803f1df40a2401b80060004003800f00322f1c00d8f1d007a0d240a7801f0dde1bfc074401b8002009400d8132804b003c00c8553003f077c0a2401b8cde016200cc001000e2f1c0018349000200641bd82068033000c19a800f000e0d240a78001021202bc00c817b00d21e7c1a6824916c2194c0c9875524be09f437286dd00c63cea00cc00306921bfc04a837b015e) (ReplayFast.packedGroup 3 0xbdb000a003c6188005001200040098198800300140048003000200bc003803b0019001e02c8009000a080c08f8007020206f40018001005e11b455e8016800f00140de867502be1bbc0018001005e07340d280d70fa6002c0df801d099e001c02581b700720fdc04e8956801719d401a4009800a006401d80090016133c086400b800a002c0bd4009801600140bd8015000a00440044015802a00141194009800a051c00c803b000a0024183810c8013002c00c803b00060024064816d002a010c002801f0036043200fcc5f18ba0c7c3c2401b8052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31021 : (runProg 6 (evenMask 217) (s31021,get4 s31021 0) p31021).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H3 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6669 := (m.poolC false [36, 54] [57] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h36 h44 h46 h63 h64 h84 h93 h94 h100 h114 h117 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u29 := (R u93 Z1447 93)
  have u108 := (R u44 Z2242 44)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s31021 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3789,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z782,Z4831,Z782,Z782⟩,⟨(R u114 Z1755 114),(R Z5757 u117 117),(R u114 Z1755 114),(R u114 Z1755 114)⟩,(R (R u114 Z2610 114) u122 122)⟩,⟨⟨Z269,Z4059,Z269,Z269⟩,⟨(R u84 Z999 84),Z5022,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1956,Z6759,Z1956,Z1956⟩,(R u126 Z2818 126)⟩,⟨⟨(R u65 Z427 65),Z4342,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1175 71),Z5319,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2119 121),Z7029,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z3032 57)⟩,⟨⟨Z577,(R Z4636 u117 117),Z577,Z577⟩,⟨(R u28 Z1400 28),Z5466,(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨(R u126 Z2377 126),Z7798,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3831,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z804,Z4876,Z804,Z804⟩,⟨(R Z1815 u100 100),(R Z5792 u117 117),(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2651⟩,⟨⟨(R u7 Z306 7),Z4192,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1027,Z5201,Z1027,Z1027⟩,⟨(R u7 Z1987 7),Z6868,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R Z2877 u117 117) u127 127)⟩,⟨⟨Z479,Z4450,Z479,Z479⟩,⟨(R u84 Z1221 84),Z5366,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u44 Z2198 44),Z7158,(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R u62 Z3190 62)⟩,⟨⟨(R u93 Z644 93),Z4667,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u62 Z1515 62),(R Z5503 u117 117),(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R u63 Z2407 63),Z3568⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3880,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z851 65),Z4929,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u44 (R u36 Z1832 36) 44),Z5829,(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,(R u36 Z2674 36)⟩,⟨⟨(R u71 Z329 71),Z4243,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1102,Z5242,Z1102,Z1102⟩,⟨(R u71 Z2023 71),Z6896,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R Z2926 u128 128)⟩,⟨⟨Z517,(R Z4538 u117 117),Z517,Z517⟩,⟨(R u121 Z1276 121),Z5390,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u44 (R u36 Z2244 36) 44),Z7276,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,Z3353⟩,⟨⟨Z689,Z4735,Z689,Z689⟩,⟨(R u28 Z1607 28),Z5620,(R u28 Z1607 28),(R u28 Z1607 28)⟩,(R u44 Z2459 44),Z3645⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3999,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u114 Z909 114),Z4959,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1908,Z6089,Z1908,Z1908⟩,(R Z2741 u61 61)⟩,⟨⟨(R u71 Z364 71),Z4295,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1139 7),Z5285,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2071,Z6939,Z2071,Z2071⟩,(R u121 Z2957 121)⟩,⟨⟨(R u28 Z549 28),Z4584,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1358,Z5433,Z1358,Z1358⟩,⟨(R u44 (R u36 Z2262 36) 44),Z7510,(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,Z3443⟩,⟨⟨(R u7 Z725 7),Z4794,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1666 1),Z5718,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u57 Z2524 57),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3805,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z788,Z4850,Z788,Z788⟩,⟨(R Z1760 u100 100),Z5769,(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2619⟩,⟨⟨Z290,Z4079,Z290,Z290⟩,⟨(R u84 Z1006 84),Z5031,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1963,Z6788,Z1963,Z1963⟩,(R u63 Z2830 63)⟩,⟨⟨Z436,Z4359,Z436,Z436⟩,⟨(R Z1203 u20 20),Z5324,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2126 121),Z7055,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z3047 121)⟩,⟨⟨(R (R Z595 u92 92) u108 108),Z4642,(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,⟨(R u28 Z1407 28),Z5474,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u126 Z2386 126),Z7826,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3837,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z808,Z4884,Z808,Z808⟩,⟨(R u44 (R u36 Z1820 36) 44),(R Z5798 u117 117),(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,Z2657⟩,⟨⟨(R u7 Z316 7),Z4203,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u93 Z1051 93),Z5209,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u7 Z1995 7),Z6881,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2897⟩,⟨⟨Z485,Z4459,Z485,Z485⟩,⟨(R u84 Z1225 84),Z5373,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2230,Z7197,Z2230,Z2230⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩,⟨⟨Z654,Z4699,Z654,Z654⟩,⟨(R u62 Z1520 62),Z5599,(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2429,Z3583⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3885,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z864,Z4937,Z864,Z864⟩,⟨(R u44 (R u36 Z1836 36) 44),Z5835,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,(R u114 (R u84 Z2696 84) 114)⟩,⟨⟨(R u71 Z333 71),Z4254,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1112,Z5260,Z1112,Z1112⟩,⟨(R u36 Z2036 36),Z6919,(R u36 Z2036 36),(R u36 Z2036 36)⟩,(R u57 Z2933 57)⟩,⟨⟨Z523,Z4543,Z523,Z523⟩,⟨Z1288,Z5395,Z1288,Z1288⟩,⟨(R u44 Z2248 44),Z7294,(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3382⟩,⟨⟨(R Z703 u94 94),Z4749,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u28 Z1612 28),Z5630,(R u28 Z1612 28),(R u28 Z1612 28)⟩,(R (R Z2478 u46 46) u64 64),Z3663⟩⟩,⟨⟨⟨Z194,Z4020,Z194,Z194⟩,⟨(R Z940 u20 20),Z4980,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1922 u117 117),Z6685,(R Z1922 u117 117),(R Z1922 u117 117)⟩,Z2772⟩,⟨⟨(R u71 Z368 71),Z4303,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1146 7),(R Z5294 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2078 u100 100),Z6976,(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u28 Z554 28),Z4603,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1384,Z5438,Z1384,Z1384⟩,⟨(R (R Z2318 u46 46) u61 61),Z7598,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3451⟩,⟨⟨(R u71 Z740 71),Z4800,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1694 65),Z5725,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 (R u114 Z2542 114) 121),Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3821,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z795,Z4859,Z795,Z795⟩,⟨(R u36 Z1773 36),(R Z5779 u117 117),(R u36 Z1773 36),(R u36 Z1773 36)⟩,Z2634⟩,⟨⟨Z294,Z4096,Z294,Z294⟩,⟨(R u84 Z1015 84),Z5039,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1971,Z6815,Z1971,Z1971⟩,(R u63 Z2842 63)⟩,⟨⟨Z453,Z4427,Z453,Z453⟩,⟨(R Z1208 u20 20),Z5343,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R (R Z2183 u108 108) u122 122),Z7070,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,(R u121 Z3060 121)⟩,⟨⟨Z599,Z4655,Z599,Z599⟩,⟨(R u93 Z1484 93),(R Z5484 u117 117),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u126 Z2393 126),Z7835,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u1 Z814 1),(R Z4894 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1824 36),(R Z5811 u117 117),(R u36 Z1824 36),(R u36 Z1824 36)⟩,Z2661⟩,⟨⟨(R u71 Z320 71),Z4222,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1076,Z5215,Z1076,Z1076⟩,⟨(R u71 Z2010 71),Z6887,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R Z2904 u64 64)⟩,⟨⟨Z489,Z4464,Z489,Z489⟩,⟨Z1232,Z5379,Z1232,Z1232⟩,⟨Z2235,Z7226,Z2235,Z2235⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R Z676 u46 46),(R Z4711 u117 117),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u93 Z1580 93),Z5606,(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2438,Z3609⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3985,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u114 Z899 114),Z4944,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1873,(R Z5847 u117 117),Z1873,Z1873⟩,(R u114 Z2703 114)⟩,⟨⟨(R u7 Z340 7),Z4264,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1124 u94 94),Z5265,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2044,Z6925,Z2044,Z2044⟩,(R u57 Z2940 57)⟩,⟨⟨Z535,Z4548,Z535,Z535⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z5401,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R u44 Z2252 44),Z7337,(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3388⟩,⟨⟨(R u7 Z710 7),Z4782,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1640,Z5636,Z1640,Z1640⟩,Z2495,Z3672⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4024,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z945 84),(R Z4987 u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1928,Z6731,Z1928,Z1928⟩,(R u62 Z2786 62)⟩,⟨⟨Z387,Z4308,Z387,Z387⟩,⟨(R u71 Z1161 71),Z5305,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2082 u100 100),Z7003,(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3018⟩,⟨⟨(R u28 Z560 28),Z4615,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R Z1388 u92 92),Z5454,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2323,Z7624,Z2323,Z2323⟩,Z3458⟩,⟨⟨(R u71 Z748 71),Z4805,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1701 65),Z5736,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u114 Z2593 114),Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3827,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z800,Z4866,Z800,Z800⟩,⟨Z1805,(R Z5784 u117 117),Z1805,Z1805⟩,Z2645⟩,⟨⟨Z298,Z4114,Z298,Z298⟩,⟨(R (R u84 Z1020 84) u92 92),Z5054,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z1977,Z6858,Z1977,Z1977⟩,(R (R Z2873 u117 117) u127 127)⟩,⟨⟨Z473,Z4439,Z473,Z473⟩,⟨(R u84 Z1215 84),(R Z5348 u117 117),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R Z2188 u108 108) u122 122),Z7094,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,(R (R (R Z3119 u92 92) u122 122) u128 128)⟩,⟨⟨Z629,Z4662,Z629,Z629⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5490 u117 117),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,Z2402,Z3548⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3876,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z843 65),Z4921,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1828 36),(R Z5819 u117 117),(R u36 Z1828 36),(R u36 Z1828 36)⟩,Z2665⟩,⟨⟨(R u71 Z325 71),Z4228,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1082,Z5236,Z1082,Z1082⟩,⟨(R u71 Z2018 71),Z6892,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2916⟩,⟨⟨Z493,Z4526,Z493,Z493⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5385,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R Z2239 u108 108),Z7265,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3323⟩,⟨⟨Z682,Z4722,Z682,Z682⟩,⟨Z1585,(R Z5613 u117 117),Z1585,Z1585⟩,(R Z2451 u127 127),Z3615⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3990,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u114 (R u84 Z905 84) 114),Z4949,(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,⟨Z1894,Z5866,Z1894,Z1894⟩,Z2731⟩,⟨⟨(R u7 Z344 7),Z4278,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1129,Z5275,Z1129,Z1129⟩,⟨Z2058,Z6933,Z2058,Z2058⟩,(R u57 Z2947 57)⟩,⟨⟨Z544,(R Z4575 u117 117),Z544,Z544⟩,⟨Z1341,(R Z5412 u117 117),Z1341,Z1341⟩,⟨(R u44 (R u36 Z2257 36) 44),Z7390,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,Z3425⟩,⟨⟨(R u7 Z719 7),Z4789,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5650,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R (R Z2505 u108 108) u128 128),Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4042,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z952 84),Z5010,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1950 u46 46),Z6749,(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u126 Z2812 126)⟩,⟨⟨(R u65 Z418 65),Z4327,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1169 71),Z5314,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2095 57),Z7022,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u44 (R u28 Z565 28) 44),Z4624,(R u44 (R u28 Z565 28) 44),(R u44 (R u28 Z565 28) 44)⟩,⟨(R Z1392 u92 92),(R Z5460 u117 117),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2344 u125 125),Z7661,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3473⟩,⟨⟨Z758,Z4811,Z758,Z758⟩,⟨(R u36 Z1723 36),(R Z5747 u117 117),(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R u114 Z2602 114),Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3792,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z783,Z4833,Z783,Z783⟩,⟨Z1756,Z5758,Z1756,Z1756⟩,(R (R u114 Z2611 114) u122 122)⟩,⟨⟨Z287,Z4060,Z287,Z287⟩,⟨(R u84 Z1000 84),Z5026,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1957,Z6761,Z1957,Z1957⟩,Z2825⟩,⟨⟨(R u65 Z428 65),Z4343,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1182,Z5320,Z1182,Z1182⟩,⟨(R u121 Z2121 121),Z7038,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z3033 57)⟩,⟨⟨Z583,Z4638,Z583,Z583⟩,⟨(R u28 Z1401 28),(R Z5469 u117 117),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u126 Z2380 126),Z7803,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3832,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z805,Z4878,Z805,Z805⟩,⟨(R Z1816 u100 100),Z5793,(R Z1816 u100 100),(R Z1816 u100 100)⟩,Z2652⟩,⟨⟨(R u7 Z309 7),Z4195,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1044 u29 29),(R Z5204 u117 117),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u7 Z1990 7),Z6869,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2878⟩,⟨⟨Z481,Z4451,Z481,Z481⟩,⟨Z1222,(R Z5369 u117 117),Z1222,Z1222⟩,⟨Z2207,Z7165,Z2207,Z2207⟩,(R u62 Z3192 62)⟩,⟨⟨Z647,Z4668,Z647,Z647⟩,⟨(R u62 Z1516 62),(R Z5504 u117 117),(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R u63 Z2413 63),Z3569⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3881,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z853 65),Z4930,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u44 (R u36 Z1833 36) 44),Z5830,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,(R u36 Z2683 36)⟩,⟨⟨(R u71 Z330 71),Z4244,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1103,Z5245,Z1103,Z1103⟩,⟨Z2024,Z6898,Z2024,Z2024⟩,(R Z2928 u128 128)⟩,⟨⟨Z518,(R Z4539 u117 117),Z518,Z518⟩,⟨(R u121 Z1277 121),Z5392,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u44 Z2245 44),Z7277,(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3355⟩,⟨⟨(R Z699 u94 94),Z4736,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1608,Z5622,Z1608,Z1608⟩,(R u44 Z2461 44),Z3647⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4000,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u114 Z910 114),(R Z4962 u117 117),(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z1919,Z6653,Z1919,Z1919⟩,(R Z2743 u61 61)⟩,⟨⟨(R u71 Z365 71),(R Z4298 u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1141 7),(R Z5288 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2072,Z6940,Z2072,Z2072⟩,(R u121 Z2961 121)⟩,⟨⟨Z551,Z4590,Z551,Z551⟩,⟨Z1378,Z5434,Z1378,Z1378⟩,⟨Z2295,Z7520,Z2295,Z2295⟩,Z3445⟩,⟨⟨(R u71 Z733 71),(R Z4795 u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1672 1),(R Z5721 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u57 Z2525 57),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3806,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z790,Z4852,Z790,Z790⟩,⟨Z1765,(R Z5770 u117 117),Z1765,Z1765⟩,Z2620⟩,⟨⟨Z291,Z4087,Z291,Z291⟩,⟨(R u84 Z1008 84),Z5034,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1965,Z6806,Z1965,Z1965⟩,(R u63 Z2836 63)⟩,⟨⟨Z440,Z4362,Z440,Z440⟩,⟨(R Z1204 u20 20),Z5325,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u121 Z2128 121),Z7056,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z3048 121)⟩,⟨⟨(R (R Z596 u92 92) u108 108),Z4643,(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨(R u28 Z1410 28),(R Z5477 u117 117),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u126 Z2388 126),Z7830,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z809,(R Z4885 u117 117),Z809,Z809⟩,⟨(R u36 Z1821 36),Z5799,(R u36 Z1821 36),(R u36 Z1821 36)⟩,Z2658⟩,⟨⟨(R u7 Z317 7),Z4210,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u93 Z1054 93),Z5211,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u7 Z1996 7),Z6884,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R Z2899 u64 64)⟩,⟨⟨Z486,Z4461,Z486,Z486⟩,⟨(R u84 Z1226 84),Z5374,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2232,Z7220,Z2232,Z2232⟩,(R u63 Z3231 63)⟩,⟨⟨Z657,Z4702,Z657,Z657⟩,⟨Z1553,Z5601,Z1553,Z1553⟩,Z2431,Z3585⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3886,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z891 84),Z4939,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u36 Z1837 36),(R Z5843 u117 117),(R u36 Z1837 36),(R u36 Z1837 36)⟩,Z2697⟩,⟨⟨Z334,Z4255,Z334,Z334⟩,⟨Z1118,Z5261,Z1118,Z1118⟩,⟨Z2038,Z6920,Z2038,Z2038⟩,(R u57 Z2935 57)⟩,⟨⟨Z525,Z4544,Z525,Z525⟩,⟨(R u28 Z1302 28),Z5398,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u44 Z2249 44),Z7295,(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3384⟩,⟨⟨(R Z704 u94 94),Z4768,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1614,Z5633,Z1614,Z1614⟩,Z2482,Z3665⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4021,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z941 u20 20),Z4983,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1923 u117 117),Z6713,(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u62 Z2774 62)⟩,⟨⟨(R u71 Z369 71),Z4304,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1148 7),Z5295,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2079 u100 100),Z6980,(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u44 Z555 44),(R Z4607 u117 117),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1385,(R Z5439 u117 117),Z1385,Z1385⟩,⟨(R (R Z2319 u46 46) u61 61),Z7613,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3454⟩,⟨⟨(R u71 Z742 71),Z4802,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1695 65),Z5730,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2547 121),Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3823,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z796,Z4861,Z796,Z796⟩,⟨Z1782,Z5780,Z1782,Z1782⟩,Z2635⟩,⟨⟨Z295,Z4103,Z295,Z295⟩,⟨(R (R u84 Z1017 84) u92 92),Z5040,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1974,Z6817,Z1974,Z1974⟩,Z2848⟩,⟨⟨Z456,Z4431,Z456,Z456⟩,⟨(R u84 Z1209 84),Z5344,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z2185 u108 108) u122 122),Z7071,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,Z3071⟩,⟨⟨(R Z620 u29 29),(R Z4658 u117 117),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u93 Z1487 93),Z5485,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u126 Z2394 126),Z7836,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3545⟩⟩,⟨⟨⟨Z35,Z3873,Z35,Z35⟩,⟨(R u1 Z817 1),Z4896,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1825 36),(R Z5812 u117 117),(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z2662⟩,⟨⟨(R u71 Z321 71),Z4223,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1077,(R Z5218 u117 117),Z1077,Z1077⟩,⟨(R u71 Z2012 71),Z6888,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2908⟩,⟨⟨Z490,Z4522,Z490,Z490⟩,⟨Z1235,Z5380,Z1235,Z1235⟩,⟨(R Z2236 u108 108),Z7258,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R Z677 u46 46),(R Z4712 u117 117),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u93 Z1581 93),Z5608,(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2440,Z3610⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3986,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z901 84),Z4945,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1879,(R Z5848 u117 117),Z1879,Z1879⟩,(R u114 (R u84 Z2705 84) 114)⟩,⟨⟨(R u7 Z341 7),Z4271,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1126 u94 94),Z5266,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u36 Z2047 36),Z6926,(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R u57 Z2941 57)⟩,⟨⟨Z538,Z4554,Z538,Z538⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z5408 u117 117),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R u44 (R u36 Z2253 36) 44),Z7338,(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,Z3390⟩,⟨⟨(R u7 Z713 7),Z4784,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1653 u92 92) u94 94),Z5645,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,(R (R Z2501 u108 108) u128 128),Z3675⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4031,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z947 84),Z4988,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1945 u46 46),Z6733,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u62 Z2787 62)⟩,⟨⟨(R u1 Z389 1),Z4318,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1163 71),(R Z5307 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2083,Z7016,Z2083,Z2083⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u44 (R u28 Z562 28) 44),Z4616,(R u44 (R u28 Z562 28) 44),(R u44 (R u28 Z562 28) 44)⟩,⟨(R Z1389 u92 92),Z5455,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2332,Z7625,Z2332,Z2332⟩,Z3469⟩,⟨⟨(R u71 Z749 71),Z4806,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1703 65),(R Z5743 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u114 Z2596 114),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3828,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z801,Z4869,Z801,Z801⟩,⟨Z1808,Z5786,Z1808,Z1808⟩,Z2646⟩,⟨⟨(R u7 Z302 7),Z4115,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R u84 Z1021 84) u92 92),Z5195,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R u7 Z1981 7),Z6864,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R Z2874 u117 117)⟩,⟨⟨Z476,Z4441,Z476,Z476⟩,⟨Z1217,Z5349,Z1217,Z1217⟩,⟨Z2189,Z7102,Z2189,Z2189⟩,(R (R (R (R Z3120 u92 92) u108 108) u122 122) u128 128)⟩,⟨⟨(R u93 Z631 93),Z4663,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5491,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,(R u63 Z2404 63),Z3550⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3877,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z845 65),Z4922,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u44 (R u36 Z1829 36) 44),Z5820,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,Z2666⟩,⟨⟨(R u71 Z326 71),Z4235,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1088,Z5237,Z1088,Z1088⟩,⟨(R u71 Z2019 71),Z6893,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2920⟩,⟨⟨Z499,Z4527,Z499,Z499⟩,⟨(R u121 Z1270 121),(R Z5386 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2240 u108 108),Z7267,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3326⟩,⟨⟨Z683,Z4723,Z683,Z683⟩,⟨(R u93 Z1591 93),Z5615,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R Z2452 u127 127),Z3619⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3991,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u114 (R u84 Z906 84) 114),Z4950,(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,⟨Z1897,(R Z5869 u117 117),Z1897,Z1897⟩,Z2735⟩,⟨⟨(R u71 Z361 71),Z4283,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1132 7),Z5277,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2059,Z6934,Z2059,Z2059⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨Z545,Z4579,Z545,Z545⟩,⟨(R u28 Z1346 28),(R Z5413 u117 117),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u44 Z2258 44),Z7391,(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3427⟩,⟨⟨(R u7 Z720 7),Z4790,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z5713 u117 117),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,(R (R Z2506 u108 108) u128 128),Z3696⟩⟩,⟨⟨⟨Z247,Z4043,Z247,Z247⟩,⟨Z958,Z5012,Z958,Z958⟩,⟨Z1951,Z6751,Z1951,Z1951⟩,(R u126 Z2813 126)⟩,⟨⟨(R u65 Z421 65),Z4331,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1171 71),Z5316,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2112 121),Z7024,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u44 (R u28 Z566 28) 44),Z4631,(R u44 (R u28 Z566 28) 44),(R u44 (R u28 Z566 28) 44)⟩,⟨(R u28 Z1395 28),Z5461,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R Z2345 u125 125),Z7673,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3498⟩,⟨⟨Z769,Z4827,Z769,Z769⟩,⟨Z1743,(R Z5748 u117 117),Z1743,Z1743⟩,(R u114 Z2605 114),Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3801,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z785,Z4835,Z785,Z785⟩,⟨(R u114 Z1757 114),Z5759,(R u114 Z1757 114),(R u114 Z1757 114)⟩,(R (R u114 Z2612 114) u122 122)⟩,⟨⟨Z288,Z4063,Z288,Z288⟩,⟨(R u84 Z1002 84),Z5027,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1961,Z6785,Z1961,Z1961⟩,Z2826⟩,⟨⟨(R u65 Z430 65),Z4350,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1186,Z5322,Z1186,Z1186⟩,⟨(R u121 Z2123 121),Z7041,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3034 57)⟩,⟨⟨(R Z593 u92 92),Z4639,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u28 Z1404 28),Z5470,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u126 Z2382 126),Z7824,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3833,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z806,Z4880,Z806,Z806⟩,⟨Z1817,Z5794,Z1817,Z1817⟩,Z2655⟩,⟨⟨(R u7 Z314 7),Z4196,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1046,Z5205,Z1046,Z1046⟩,⟨(R u7 Z1992 7),Z6876,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2885⟩,⟨⟨Z482,(R Z4455 u117 117),Z482,Z482⟩,⟨Z1223,Z5370,Z1223,Z1223⟩,⟨Z2226,Z7172,Z2226,Z2226⟩,(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64)⟩,⟨⟨Z652,(R Z4695 u117 117),Z652,Z652⟩,⟨(R u62 Z1518 62),Z5506,(R u62 Z1518 62),(R u62 Z1518 62)⟩,Z2423,Z3570⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3882,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z854 65),Z4934,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1834 36),(R Z5832 u117 117),(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R u114 Z2693 114)⟩,⟨⟨(R u71 Z331 71),Z4247,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1105,Z5258,Z1105,Z1105⟩,⟨Z2030,Z6899,Z2030,Z2030⟩,(R Z2929 u128 128)⟩,⟨⟨Z519,(R Z4540 u117 117),Z519,Z519⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5393 u117 117),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u44 Z2246 44),Z7284,(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3357⟩,⟨⟨(R Z701 u94 94),Z4738,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1609,Z5623,Z1609,Z1609⟩,Z2463,Z3649⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4010,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z917,Z4963,Z917,Z917⟩,⟨(R Z1920 u117 117),Z6669,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R Z2744 u61 61)⟩,⟨⟨(R u71 Z366 71),(R Z4299 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1143 7),Z5289,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2076,Z6954,Z2076,Z2076⟩,(R u121 Z2962 121)⟩,⟨⟨(R u28 Z552 28),Z4594,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1379,Z5435,Z1379,Z1379⟩,⟨Z2310,Z7558,Z2310,Z2310⟩,Z3446⟩,⟨⟨(R u71 Z736 71),Z4796,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1689 65),Z5722,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 (R u114 Z2535 114) 121),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3808,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z791,Z4856,Z791,Z791⟩,⟨(R u36 Z1770 36),Z5771,(R u36 Z1770 36),(R u36 Z1770 36)⟩,Z2623⟩,⟨⟨Z292,Z4091,Z292,Z292⟩,⟨(R u84 Z1009 84),Z5037,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1966,Z6811,Z1966,Z1966⟩,Z2837⟩,⟨⟨Z450,Z4363,Z450,Z450⟩,⟨(R Z1205 u20 20),Z5341,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2161 u46 46),Z7059,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u121 Z3058 121)⟩,⟨⟨(R (R Z597 u92 92) u108 108),Z4644,(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨(R u28 Z1413 28),Z5479,(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R u126 Z2390 126),Z7832,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3861,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z810,Z4886,Z810,Z810⟩,⟨(R u36 Z1822 36),Z5800,(R u36 Z1822 36),(R u36 Z1822 36)⟩,Z2659⟩,⟨⟨(R u71 Z318 71),Z4211,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u93 Z1060 93),Z5212,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u7 Z1997 7),Z6885,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R Z2900 u64 64)⟩,⟨⟨Z487,Z4462,Z487,Z487⟩,⟨(R u84 Z1227 84),Z5375,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2233,Z7224,Z2233,Z2233⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z663,Z4703,Z663,Z663⟩,⟨(R u63 Z1560 63),(R Z5604 u117 117),(R u63 Z1560 63),(R u63 Z1560 63)⟩,Z2432,Z3586⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3955,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u114 (R u84 Z894 84) 114),Z4941,(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,⟨(R u44 (R u36 Z1838 36) 44),Z5844,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,(R u84 Z2699 84)⟩,⟨⟨(R u7 Z336 7),Z4262,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1121,Z5263,Z1121,Z1121⟩,⟨(R u36 Z2041 36),Z6923,(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R u57 Z2936 57)⟩,⟨⟨Z526,Z4546,Z526,Z526⟩,⟨Z1313,(R Z5399 u117 117),Z1313,Z1313⟩,⟨(R u44 (R u36 Z2250 36) 44),Z7296,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,Z3385⟩,⟨⟨Z705,Z4769,Z705,Z705⟩,⟨(R u28 Z1623 28),(R Z5634 u117 117),(R u28 Z1623 28),(R u28 Z1623 28)⟩,Z2484,Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4022,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z942 u20 20),Z4984,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1924,Z6714,Z1924,Z1924⟩,(R u62 Z2780 62)⟩,⟨⟨(R u71 Z370 71),Z4306,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1149 7),Z5296,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2080,Z6986,Z2080,Z2080⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u44 (R u28 Z556 28) 44),Z4611,(R u44 (R u28 Z556 28) 44),(R u44 (R u28 Z556 28) 44)⟩,⟨Z1386,Z5440,Z1386,Z1386⟩,⟨(R (R Z2320 u46 46) u61 61),Z7615,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3455⟩,⟨⟨(R u71 Z745 71),Z4803,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1698 65),(R Z5734 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z2548 121),Z3753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3825,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z797,(R Z4864 u117 117),Z797,Z797⟩,⟨Z1791,Z5781,Z1791,Z1791⟩,Z2642⟩,⟨⟨Z296,(R Z4107 u117 117),Z296,Z296⟩,⟨(R (R u84 Z1018 84) u92 92),Z5049,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z1975,Z6823,Z1975,Z1975⟩,Z2857⟩,⟨⟨Z459,Z4434,Z459,Z459⟩,⟨Z1212,Z5345,Z1212,Z1212⟩,⟨(R (R Z2186 u108 108) u122 122),Z7073,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,(R u44 (R u28 Z3081 28) 44)⟩,⟨⟨(R Z625 u29 29),(R Z4659 u117 117),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5486,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2396,Z7847,Z2396,Z2396⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3874,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z823 1),(R Z4899 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u44 (R u36 Z1826 36) 44),Z5814,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,Z2663⟩,⟨⟨(R u71 Z322 71),Z4224,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1078,Z5219,Z1078,Z1078⟩,⟨(R u71 Z2013 71),Z6889,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2910⟩,⟨⟨Z491,Z4523,Z491,Z491⟩,⟨(R u57 Z1239 57),Z5382,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2237 u108 108),Z7263,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3318⟩,⟨⟨(R Z678 u46 46),(R Z4715 u117 117),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u93 Z1582 93),Z5609,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R Z2448 u127 127),Z3611⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3987,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z902 84),Z4947,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1885,Z5850,Z1885,Z1885⟩,(R u114 (R u84 Z2707 84) 114)⟩,⟨⟨(R u7 Z342 7),Z4274,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1127 u94 94),Z5270,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u36 Z2049 36),Z6927,(R u36 Z2049 36),(R u36 Z2049 36)⟩,(R u57 Z2945 57)⟩,⟨⟨Z540,Z4562,Z540,Z540⟩,⟨(R (R Z1339 u94 94) u122 122),Z5409,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u44 Z2254 44),Z7365,(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3422⟩,⟨⟨(R u7 Z714 7),Z4786,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5647 u117 117),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,(R (R Z2503 u108 108) u128 128),Z3677⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4032,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z948 84),Z4989,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1948 u46 46),Z6736,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u62 Z2792 62)⟩,⟨⟨(R u1 Z398 1),Z4319,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1165 71),(R Z5308 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2086 57),Z7019,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u28 Z563 28),Z4622,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R Z1390 u92 92),Z5456,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2336,Z7626,Z2336,Z2336⟩,Z3471⟩,⟨⟨(R u71 Z751 71),(R Z4809 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1704 65),Z5744,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u114 Z2598 114),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3829,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z802,Z4873,Z802,Z802⟩,⟨(R Z1813 u100 100),Z5789,(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2647⟩,⟨⟨(R u7 Z304 7),Z4116,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R u84 Z1022 84) u92 92),Z5198,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R u7 Z1984 7),Z6866,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R Z2875 u117 117) u127 127)⟩,⟨⟨Z477,Z4442,Z477,Z477⟩,⟨(R u84 Z1219 84),Z5350,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u44 Z2194 44),Z7106,(R u44 Z2194 44),(R u44 Z2194 44)⟩,(R (R (R Z3121 u92 92) u108 108) u122 122)⟩,⟨⟨Z632,Z4665,Z632,Z632⟩,⟨(R (R u93 Z1499 93) u125 125),Z5492,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,Z2405,Z3563⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3878,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z847 65),Z4924,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1830 36),Z5821,(R u36 Z1830 36),(R u36 Z1830 36)⟩,Z2671⟩,⟨⟨(R u71 Z327 71),(R Z4239 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1100,Z5239,Z1100,Z1100⟩,⟨(R u71 Z2021 71),Z6894,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2923⟩,⟨⟨Z514,Z4528,Z514,Z514⟩,⟨(R u121 Z1271 121),Z5387,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2241,Z7273,Z2241,Z2241⟩,Z3335⟩,⟨⟨Z685,Z4724,Z685,Z685⟩,⟨(R Z1604 u127 127),Z5617,(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R Z2453 u127 127),Z3620⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3997,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z907,Z4953,Z907,Z907⟩,⟨Z1899,Z6057,Z1899,Z1899⟩,Z2738⟩,⟨⟨(R u71 Z362 71),Z4286,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1135 7),Z5278,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2064,Z6935,Z2064,Z2064⟩,(R u121 Z2955 121)⟩,⟨⟨Z546,Z4582,Z546,Z546⟩,⟨(R u28 Z1347 28),Z5415,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u44 (R u36 Z2259 36) 44),Z7463,(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,Z3428⟩,⟨⟨(R u7 Z722 7),Z4791,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1659,Z5715,Z1659,Z1659⟩,Z2507,Z3710⟩⟩,⟨⟨⟨Z261,Z4044,Z261,Z261⟩,⟨Z969,Z5014,Z969,Z969⟩,⟨Z1954,Z6756,Z1954,Z1954⟩,(R u126 (R u114 Z2815 114) 126)⟩,⟨⟨(R u65 Z422 65),Z4334,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1172 71),Z5317,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2115 121),Z7025,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨Z573,(R Z4634 u117 117),Z573,Z573⟩,⟨(R u28 Z1397 28),Z5462,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R Z2346 u125 125),Z7676,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3500⟩,⟨⟨Z774,Z4828,Z774,Z774⟩,⟨(R u114 Z1744 114),Z5750,(R u114 Z1744 114),(R u114 Z1744 114)⟩,(R (R u114 Z2607 114) u122 122),Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3803,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z787,Z4836,Z787,Z787⟩,⟨(R u114 Z1758 114),Z5766,(R u114 Z1758 114),(R u114 Z1758 114)⟩,Z2613⟩,⟨⟨Z289,Z4071,Z289,Z289⟩,⟨(R u84 Z1003 84),Z5029,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1962,Z6786,Z1962,Z1962⟩,(R u63 Z2827 63)⟩,⟨⟨(R u65 Z431 65),(R Z4355 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1197,(R Z5323 u117 117),Z1197,Z1197⟩,⟨(R u121 Z2125 121),Z7048,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z3046 121)⟩,⟨⟨(R Z594 u108 108),Z4640,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u28 Z1406 28),Z5471,(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨(R u126 Z2384 126),Z7825,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3835,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z807,Z4881,Z807,Z807⟩,⟨(R u36 Z1819 36),Z5797,(R u36 Z1819 36),(R u36 Z1819 36)⟩,Z2656⟩,⟨⟨(R u7 Z315 7),Z4201,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1049 u29 29),Z5206,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u7 Z1993 7),Z6877,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2888⟩,⟨⟨Z484,(R Z4456 u117 117),Z484,Z484⟩,⟨Z1224,Z5371,Z1224,Z1224⟩,⟨Z2228,Z7194,Z2228,Z2228⟩,(R u126 Z3207 126)⟩,⟨⟨Z653,(R Z4696 u117 117),Z653,Z653⟩,⟨(R u62 Z1519 62),Z5598,(R u62 Z1519 62),(R u62 Z1519 62)⟩,Z2428,Z3581⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3884,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z859,Z4935,Z859,Z859⟩,⟨(R u44 (R u36 Z1835 36) 44),(R Z5833 u117 117),(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,(R u114 Z2694 114)⟩,⟨⟨(R u71 Z332 71),Z4248,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1108,Z5259,Z1108,Z1108⟩,⟨(R u36 Z2035 36),Z6900,(R u36 Z2035 36),(R u36 Z2035 36)⟩,(R Z2930 u128 128)⟩,⟨⟨Z522,Z4542,Z522,Z522⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5394,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u44 (R u36 Z2247 36) 44),Z7285,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,Z3372⟩,⟨⟨(R Z702 u94 94),Z4744,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u28 Z1611 28),Z5625,(R u28 Z1611 28),(R u28 Z1611 28)⟩,(R u44 Z2472 44),Z3651⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4014,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z938 u20 20),Z4964,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1921 u117 117),Z6681,(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R Z2745 u61 61)⟩,⟨⟨(R u71 Z367 71),(R Z4300 u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1145 7),Z5290,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2077 u100 100),Z6957,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u44 Z553 44),Z4595,(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1381,Z5436,Z1381,Z1381⟩,⟨(R (R Z2316 u46 46) u61 61),Z7566,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3447⟩,⟨⟨(R u71 Z739 71),Z4797,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1692 65),Z5723,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 (R u114 Z2541 114) 121),Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3809,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z794,Z4857,Z794,Z794⟩,⟨(R u36 Z1771 36),Z5772,(R u36 Z1771 36),(R u36 Z1771 36)⟩,Z2632⟩,⟨⟨Z293,Z4095,Z293,Z293⟩,⟨(R u84 Z1012 84),(R Z5038 u117 117),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1968,Z6812,Z1968,Z1968⟩,(R u63 Z2839 63)⟩,⟨⟨Z452,Z4364,Z452,Z452⟩,⟨(R Z1207 u20 20),Z5342,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2180,Z7069,Z2180,Z2180⟩,(R u121 Z3059 121)⟩,⟨⟨(R (R Z598 u92 92) u108 108),Z4654,(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,⟨(R u28 (R Z1419 u20 20) 28),Z5481,(R u28 (R Z1419 u20 20) 28),(R u28 (R Z1419 u20 20) 28)⟩,⟨(R u126 Z2391 126),Z7834,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3866,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z811,Z4887,Z811,Z811⟩,⟨(R u44 (R u36 Z1823 36) 44),Z5809,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,Z2660⟩,⟨⟨(R u71 Z319 71),Z4212,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1072 u117 117),Z5214,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2007 71),Z6886,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R Z2902 u64 64)⟩,⟨⟨Z488,Z4463,Z488,Z488⟩,⟨Z1228,(R Z5378 u117 117),Z1228,Z1228⟩,⟨Z2234,Z7225,Z2234,Z2234⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R Z675 u46 46),Z4704,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R Z1574 u29 29),Z5605,(R Z1574 u29 29),(R Z1574 u29 29)⟩,Z2434,Z3606⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3976,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u114 Z897 114),Z4942,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1871,Z5845,Z1871,Z1871⟩,(R u84 Z2701 84)⟩,⟨⟨(R u7 Z339 7),Z4263,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1123 u94 94),(R Z5264 u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u36 Z2042 36),Z6924,(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R u57 Z2939 57)⟩,⟨⟨Z529,Z4547,Z529,Z529⟩,⟨Z1322,Z5400,Z1322,Z1322⟩,⟨(R u44 (R u36 Z2251 36) 44),Z7298,(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,Z3386⟩,⟨⟨(R u7 Z707 7),Z4777,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1630 u64 64),Z5635,(R Z1630 u64 64),(R Z1630 u64 64)⟩,Z2489,Z3671⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4023,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z943,Z4986,Z943,Z943⟩,⟨Z1925,Z6725,Z1925,Z1925⟩,(R u62 Z2781 62)⟩,⟨⟨Z386,Z4307,Z386,Z386⟩,⟨(R u71 Z1158 71),(R Z5303 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2081 u100 100),Z6990,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u28 Z558 28),Z4614,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1387,Z5441,Z1387,Z1387⟩,⟨(R Z2321 u61 61),Z7616,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3456⟩,⟨⟨(R u71 Z746 71),Z4804,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1700 65),Z5735,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u114 Z2589 114),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3826,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z798,Z4865,Z798,Z798⟩,⟨Z1802,(R Z5783 u117 117),Z1802,Z1802⟩,Z2643⟩,⟨⟨Z297,Z4111,Z297,Z297⟩,⟨(R u84 Z1019 84),(R Z5052 u117 117),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1976,Z6856,Z1976,Z1976⟩,(R (R Z2872 u117 117) u127 127)⟩,⟨⟨Z470,Z4435,Z470,Z470⟩,⟨(R u84 Z1213 84),Z5347,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2187 u122 122),Z7074,(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R u44 (R u28 Z3091 28) 44)⟩,⟨⟨(R u93 Z628 93),(R Z4660 u117 117),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5489,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2401,Z7848,Z2401,Z2401⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3875,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z840 65),Z4901,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u44 (R u36 Z1827 36) 44),Z5818,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,Z2664⟩,⟨⟨(R u71 Z324 71),Z4226,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1079,Z5220,Z1079,Z1079⟩,⟨(R u71 Z2016 71),Z6890,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2914⟩,⟨⟨Z492,Z4524,Z492,Z492⟩,⟨(R u121 Z1265 121),Z5383,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2238 u108 108),Z7264,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3322⟩,⟨⟨Z680,(R Z4716 u117 117),Z680,Z680⟩,⟨Z1584,Z5610,Z1584,Z1584⟩,(R Z2450 u127 127),Z3613⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3988,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u114 (R u84 Z903 84) 114),(R Z4948 u117 117),(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,⟨Z1893,(R Z5864 u117 117),Z1893,Z1893⟩,(R u84 Z2710 84)⟩,⟨⟨(R u7 Z343 7),Z4275,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1128 u94 94),(R Z5273 u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2054,Z6931,Z2054,Z2054⟩,(R u57 Z2946 57)⟩,⟨⟨Z541,Z4571,Z541,Z541⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5410,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R u44 (R u36 Z2256 36) 44),Z7383,(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,Z3424⟩,⟨⟨(R u7 Z716 7),Z4788,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z5648 u117 117),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,(R Z2504 u128 128),Z3679⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4033 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z950 84),Z5005,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1949 u46 46),Z6743,(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u126 (R u114 Z2809 114) 126)⟩,⟨⟨(R u65 Z415 65),Z4320,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1167 71),Z5310,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2089 57),Z7020,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u44 Z564 44),Z4623,(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R Z1391 u92 92),Z5457,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R Z2342 u125 125),Z7641,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3472⟩,⟨⟨Z754,Z4810,Z754,Z754⟩,⟨Z1712,Z5745,Z1712,Z1712⟩,(R u114 Z2599 114),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3830,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z803,Z4874,Z803,Z803⟩,⟨(R Z1814 u100 100),Z5791,(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2649⟩,⟨⟨(R u7 Z305 7),Z4191,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1023,Z5200,Z1023,Z1023⟩,⟨(R u7 Z1986 7),Z6867,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R Z2876 u127 127)⟩,⟨⟨Z478,Z4443,Z478,Z478⟩,⟨(R u84 Z1220 84),Z5365,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u44 Z2196 44),Z7153,(R u44 Z2196 44),(R u44 Z2196 44)⟩,(R (R (R (R Z3123 u92 92) u108 108) u122 122) u128 128)⟩,⟨⟨(R u93 Z635 93),Z4666,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u62 Z1513 62),Z5501,(R u62 Z1513 62),(R u62 Z1513 62)⟩,Z2406,Z3566⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3879,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z849 65),Z4927,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1831 36),(R Z5828 u117 117),(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R u36 Z2672 36)⟩,⟨⟨(R u71 Z328 71),(R Z4240 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1101,Z5240,Z1101,Z1101⟩,⟨(R u71 Z2022 71),Z6895,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R Z2925 u128 128)⟩,⟨⟨Z515,Z4535,Z515,Z515⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5388,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u44 Z2243 44),Z7275,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3351⟩,⟨⟨Z687,Z4734,Z687,Z687⟩,⟨Z1606,Z5618,Z1606,Z1606⟩,Z2454,Z3644⟩⟩,⟨⟨⟨Z141,Z3998,Z141,Z141⟩,⟨(R u114 Z908 114),Z4958,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1902,Z6081,Z1902,Z1902⟩,(R Z2740 u61 61)⟩,⟨⟨(R u71 Z363 71),Z4288,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1137 7),Z5283,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2070,Z6937,Z2070,Z2070⟩,(R u121 Z2956 121)⟩,⟨⟨Z547,Z4583,Z547,Z547⟩,⟨(R u28 Z1349 28),Z5432,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u44 (R u36 Z2260 36) 44),Z7474,(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,Z3430⟩,⟨⟨(R u7 Z723 7),Z4792,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1663 1),Z5717,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 Z2518 57),Z3713⟩⟩,⟨⟨⟨Z267,Z4056,Z267,Z267⟩,⟨(R u84 Z997 84),Z5019,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1955,Z6757,Z1955,Z1955⟩,(R u126 (R u114 Z2816 114) 126)⟩,⟨⟨(R u65 Z424 65),Z4339,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1174 71),Z5318,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2117 121),Z7026,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨Z574,(R Z4635 u117 117),Z574,Z574⟩,⟨(R u28 Z1398 28),Z5465,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R Z2347 u125 125),Z7704,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3501⟩,⟨⟨Z779,Z4829,Z779,Z779⟩,⟨(R u114 Z1746 114),Z5754,(R u114 Z1746 114),(R u114 Z1746 114)⟩,(R (R u114 Z2608 114) u122 122),Z3787⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31021 ok31021)
