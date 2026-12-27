import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s34045 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 94567060275244) (lf 127557846040656) (lf 90117)) (node (lf 56628003282983) (lf 7895981175048344272936) (lf 56628003282983) (lf 56628003282983)) (node (lf 8043708269824413548682) (lf 116561923440716) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023603) (lf 8781532961585907662860) (lf 2023603) (lf 2023603))) (node (node (lf 774704907479523466) (lf 1053958870366240852) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 97318390292645) (lf 810742497369554988) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107603027) (lf 126451891093600) (lf 6107603027) (lf 6107603027)) (node (lf 3244315) (lf 891802890870751254) (lf 3244315) (lf 3244315))) (node (node (lf 46731190542357) (lf 819738699897421848) (lf 46731190542357) (lf 46731190542357)) (node (lf 93091568025196665124454420) (lf 100067638165556) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6241869909) (lf 936823494652641288) (lf 6241869909) (lf 6241869909)) (node (lf 3375437) (lf 7674701306558673305632) (lf 3375437) (lf 3375437))) (node (node (lf 1286173) (lf 94568469331996) (lf 1286173) (lf 1286173)) (node (lf 1564849) (lf 119858981978166) (lf 1564849) (lf 1564849)) (node (lf 135805726941351) (lf 1044946173351772168) (lf 135805726941351) (lf 135805726941351)) (node (lf 3473789) (lf 972886382572257322) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1597587) (lf 1053941278180196404) (lf 1597587) (lf 1597587)) (node (lf 1035927981531652230) (lf 7527091329569755938856) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 112713566560397) (lf 126457528238156) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577781943) (lf 891794094777614356) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187975) (lf 1138784) (lf 1187975) (lf 1187975)) (node (lf 7449468971) (lf 7822257251347178405932) (lf 7449468971) (lf 7449468971)) (node (lf 12544308438262509879316) (lf 720650715424620552) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 3309863) (lf 891820483057057814) (lf 3309863) (lf 3309863))) (node (node (lf 954848893111279762) (lf 10201137176) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 135252212596902) (lf 918833287546896436) (lf 135252212596902) (lf 135252212596902)) (node (lf 122610245099727) (lf 7231844327605877866504) (lf 122610245099727) (lf 122610245099727)) (node (lf 3359067) (lf 8781587015776552484896) (lf 3359067) (lf 3359067))) (node (node (lf 87971467526284) (lf 7822257242551085383708) (lf 87971467526284) (lf 87971467526284)) (node (lf 15235375299) (lf 8043699252721969889338) (lf 15235375299) (lf 15235375299)) (node (lf 109412288167125515646877738) (lf 6493920523659648335884) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 963853892201398296) (lf 8191291214212866113584) (lf 963853892201398296) (lf 963853892201398296)))) (node (node (node (lf 1122313) (lf 981884783653765174) (lf 1122313) (lf 1122313)) (node (lf 97318121824393) (lf 92366493515816) (lf 97318121824393) (lf 97318121824393)) (node (lf 7449731143) (lf 116556286394452) (lf 7449731143) (lf 7449731143)) (node (lf 3195139) (lf 7674593213570546450452) (lf 3195139) (lf 3195139))) (node (node (lf 2214731789) (lf 6346382606463792283672) (lf 2214731789) (lf 2214731789)) (node (lf 62125695688749) (lf 918828890037256236) (lf 62125695688749) (lf 62125695688749)) (node (lf 119311441748167) (lf 936859781422514250) (lf 119311441748167) (lf 119311441748167)) (node (lf 3506485) (lf 15571025942) (lf 3506485) (lf 3506485))) (node (node (lf 2214797335) (lf 83570400690200) (lf 2214797335) (lf 2214797335)) (node (lf 1531963) (lf 12080382004) (lf 1531963) (lf 1531963)) (node (lf 1892579) (lf 7010510420318724866056) (lf 1892579) (lf 1892579)) (node (lf 3408231) (lf 972891879727824932) (lf 3408231) (lf 3408231))) (node (node (lf 14966579355) (lf 8043735265026314502172) (lf 14966579355) (lf 14966579355)) (node (lf 98531217821735768159698950) (lf 12483231802) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1957999) (lf 936825693675896844) (lf 1957999) (lf 1957999)) (node (lf 963856091224653852) (lf 127557845893182) (lf 963856091224653852) (lf 963856091224653852)))) (node (node (node (lf 352267) (lf 102263642062906) (lf 352267) (lf 352267)) (node (lf 129204361732267) (lf 117659019165736) (lf 129204361732267) (lf 129204361732267)) (node (lf 53331750395977) (lf 126458199326806) (lf 53331750395977) (lf 53331750395977)) (node (lf 3293453) (lf 972891878654083092) (lf 3293453) (lf 3293453))) (node (node (lf 11879587985) (lf 6862963498122637312024) (lf 11879587985) (lf 11879587985)) (node (lf 1466419) (lf 94565516967980) (lf 1466419) (lf 1466419)) (node (lf 14564376728) (lf 7674476113383164837896) (lf 14564376728) (lf 14564376728)) (node (lf 3547567) (lf 8191246166121964421146) (lf 3547567) (lf 3547567))) (node (node (lf 50031738724379) (lf 7895963154052764991516) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094124061) (lf 12214403126) (lf 4094124061) (lf 4094124061)) (node (lf 61029808365639) (lf 7231979435594699227144) (lf 61029808365639) (lf 61029808365639)) (node (lf 3482023) (lf 972886382303821862) (lf 3482023) (lf 3482023))) (node (node (lf 2617548835) (lf 1035913683048071196) (lf 2617548835) (lf 2617548835)) (node (lf 1477224663142137864) (lf 119854821228616) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 1657386792662171728) (lf 6272631652368769122316) (lf 1657386792662171728) (lf 1657386792662171728)) (node (lf 918826692020633640) (lf 972891882009526342) (lf 918826692020633640) (lf 918826692020633640))))) (node (node (node (node (lf 155659) (lf 1053936880133685292) (lf 127558248759390) (lf 155659)) (node (lf 88859811084653856798556166) (lf 774711502937882664) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8634058124478159274122) (lf 117661435084876) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 135255098540210) (lf 7674755338759085572108) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 918828892453707914) (lf 14228185172) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 792728653582860428) (lf 810742498980167724) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698586323) (lf 8053981280) (lf 14698586323) (lf 14698586323)) (node (lf 3522845) (lf 891806189405683734) (lf 3522845) (lf 3522845))) (node (node (lf 83417800140907063963435012) (lf 819738702581776408) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 99517749035156) (lf 8633913994989921583156) (lf 99517749035156) (lf 99517749035156)) (node (lf 6510321741) (lf 1071931485487022088) (lf 6510321741) (lf 6510321741)) (node (lf 3490125) (lf 972885282389524512) (lf 3490125) (lf 3490125))) (node (node (lf 18143888187405) (lf 8043591149838238384156) (lf 18143888187405) (lf 18143888187405)) (node (lf 4765294659) (lf 126456051843126) (lf 4765294659) (lf 4765294659)) (node (lf 9076870068535266394278) (lf 8781587002582412951560) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 9060286475) (lf 8781587021274110623786) (lf 9060286475) (lf 9060286475)))) (node (node (node (lf 2483101701) (lf 98965375615028) (lf 2483101701) (lf 2483101701)) (node (lf 22542605918217) (lf 819747498674798632) (lf 22542605918217) (lf 22542605918217)) (node (lf 114362968260748) (lf 112158240014412) (lf 114362968260748) (lf 114362968260748)) (node (lf 1007723) (lf 6272586620770541846548) (lf 1007723) (lf 1007723))) (node (node (lf 1302667) (lf 128652189499498) (lf 1302667) (lf 1302667)) (node (lf 11879702699) (lf 837764096207568940) (lf 11879702699) (lf 11879702699)) (node (lf 117112149942421) (lf 936825696159399948) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195179) (lf 999906875724562454) (lf 3195179) (lf 3195179))) (node (node (lf 30238650343447) (lf 112160387203096) (lf 30238650343447) (lf 30238650343447)) (node (lf 8120623157) (lf 954862084565925940) (lf 8120623157) (lf 8120623157)) (node (lf 122610177982622) (lf 8191075019440519381000) (lf 122610177982622) (lf 122610177982622)) (node (lf 3490139) (lf 1044957170078826528) (lf 3490139) (lf 3490139))) (node (node (lf 4228128799) (lf 837755300114546716) (lf 4228128799) (lf 4228128799)) (node (lf 46734412161093) (lf 8634031091878768312378) (lf 46734412161093) (lf 46734412161093)) (node (lf 129207851638955) (lf 7453151215494289850380) (lf 129207851638955) (lf 129207851638955)) (node (lf 83571944325144) (lf 127557845778480) (lf 83571944325144) (lf 83571944325144)))) (node (node (node (lf 79790579942186610048679940) (lf 100064618741814) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128104984289445) (lf 7896125290236420390952) (lf 128104984289445) (lf 128104984289445)) (node (lf 14966989007) (lf 1053958868554301524) (lf 14966989007) (lf 14966989007)) (node (lf 3350935) (lf 7231916391796985692180) (lf 3350935) (lf 3350935))) (node (node (lf 3288473609) (lf 702645112806801432) (lf 3288473609) (lf 3288473609)) (node (lf 62125695639569) (lf 954857686519414828) (lf 62125695639569) (lf 62125695639569)) (node (lf 122609976631495) (lf 127557308473424) (lf 122609976631495) (lf 122609976631495)) (node (lf 3227961) (lf 7453205266386399789082) (lf 3227961) (lf 3227961))) (node (node (lf 2214797321) (lf 1053925883205468184) (lf 2214797321) (lf 2214797321)) (node (lf 94905178124558541550600218) (lf 128654940913716) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15504007363) (lf 7674593206973476683784) (lf 15504007363) (lf 15504007363)) (node (lf 3441003) (lf 972870989140803622) (lf 3441003) (lf 3441003))) (node (node (lf 53328528777241) (lf 954848890963263516) (lf 53328528777241) (lf 53328528777241)) (node (lf 127008023109831) (lf 1035940071326974024) (lf 127008023109831) (lf 127008023109831)) (node (lf 110620845065368920025317422) (lf 7453178237092054122508) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 10470088732) (lf 8781541999571487998020) (lf 10470088732) (lf 10470088732)))) (node (node (node (lf 1400971) (lf 116557292929096) (lf 1400971) (lf 1400971)) (node (lf 1053937981860438154) (lf 92367030583336) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 62127843385361) (lf 117655798153302) (lf 62127843385361) (lf 62127843385361)) (node (lf 3260687) (lf 1071975468502990868) (lf 3260687) (lf 3260687))) (node (node (lf 1204243) (lf 774702705234247704) (lf 1204243) (lf 1204243)) (node (lf 12282405043) (lf 1053936878321745964) (lf 12282405043) (lf 12282405043)) (node (lf 104576584825608357357961290) (lf 5903624711100845686792) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3211591) (lf 127557845598234) (lf 3211591) (lf 3211591))) (node (node (lf 102815008792731) (lf 756690506821730332) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564735) (lf 8633995060882726027318) (lf 1564735) (lf 1564735)) (node (lf 131407277777123) (lf 1044939576281907208) (lf 131407277777123) (lf 131407277777123)) (node (lf 3375481) (lf 8191291208715307974694) (lf 3375481) (lf 3375481))) (node (node (lf 29140078338083) (lf 10469769244) (lf 29140078338083) (lf 29140078338083)) (node (lf 99740291179273090748661770) (lf 15435874376) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 958547) (lf 6494019602851450667020) (lf 958547) (lf 958547)) (node (lf 1053934681110429736) (lf 127557845958726) (lf 1053934681110429736) (lf 1053934681110429736))))) (node (node (node (node (lf 548883) (lf 11543863340) (lf 548883) (lf 548883)) (node (lf 100617059377319) (lf 810740296735686696) (lf 100617059377319) (lf 100617059377319)) (node (lf 42336231399437) (lf 981896877006602316) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023543) (lf 8781587004781436207116) (lf 2023543) (lf 2023543))) (node (node (lf 647185) (lf 14362001419) (lf 647185) (lf 647185)) (node (lf 96768634421388) (lf 7527091331768779194412) (lf 96768634421388) (lf 96768634421388)) (node (lf 14430134467) (lf 126451891175526) (lf 14430134467) (lf 14430134467)) (node (lf 3277089) (lf 882802288551657494) (lf 3277089) (lf 3277089))) (node (node (lf 99516339626131) (lf 102264782405656) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228309015) (lf 918833285130944564) (lf 4228309015) (lf 4228309015)) (node (lf 6241755165) (lf 7010456377123196321800) (lf 6241755165) (lf 6241755165)) (node (lf 3375445) (lf 972886381901168672) (lf 3375445) (lf 3375445))) (node (node (lf 88521223397525) (lf 810733702887145500) (lf 88521223397525) (lf 88521223397525)) (node (lf 13356277955) (lf 12214730806) (lf 13356277955) (lf 13356277955)) (node (lf 9076870067985174806694) (lf 1044957168468213768) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 756688309610414104) (lf 972881984928333872) (lf 756688309610414104) (lf 756688309610414104)))) (node (node (node (lf 4630618117) (lf 12080734260) (lf 4630618117) (lf 4630618117)) (node (lf 3288670245) (lf 837761897184313384) (lf 3288670245) (lf 3288670245)) (node (lf 5436465227) (lf 963886876543598676) (lf 5436465227) (lf 5436465227)) (node (lf 1007709) (lf 7231844334202947633172) (lf 1007709) (lf 1007709))) (node (node (lf 1433735) (lf 8053981195) (lf 1433735) (lf 1433735)) (node (lf 11745452199) (lf 94565516771372) (lf 11745452199) (lf 11745452199)) (node (lf 972894631594852500) (lf 114357464334358) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3178801) (lf 127556636950550) (lf 3178801) (lf 3178801))) (node (node (lf 84023517438318590189256710) (lf 954846691940007960) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3557105689) (lf 963869284357554228) (lf 3557105689) (lf 3557105689)) (node (lf 53332689952801) (lf 7010501413119470108680) (lf 53332689952801) (lf 53332689952801)) (node (lf 3342687) (lf 7674593222366639472676) (lf 3342687) (lf 3342687))) (node (node (lf 6375596059) (lf 85769960620060) (lf 6375596059) (lf 6375596059)) (node (lf 14295802051) (lf 981886979791339578) (lf 14295802051) (lf 14295802051)) (node (lf 129207784521898) (lf 1044916486805815308) (lf 129207784521898) (lf 129207784521898)) (node (lf 10201686040) (lf 972885284402790462) (lf 10201686040) (lf 10201686040)))) (node (node (node (lf 79791760605869320014209030) (lf 12214919222) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1044931881915957412) (lf 918826691014000680) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 16040714443) (lf 14227996756) (lf 16040714443) (lf 16040714443)) (node (lf 3227913) (lf 8781442893991406600212) (lf 3227913) (lf 3227913))) (node (node (lf 5436219409) (lf 756688305114120216) (lf 5436219409) (lf 5436219409)) (node (lf 11216124826914795094032) (lf 8634040091381441675308) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1108007568621101266) (lf 15571026043) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3391803) (lf 7674593216869081333786) (lf 3391803) (lf 3391803))) (node (node (lf 119307280490633) (lf 10201464856) (lf 119307280490633) (lf 119307280490633)) (node (lf 105015911211163) (lf 8633913996089433210934) (lf 105015911211163) (lf 105015911211163)) (node (lf 15235326117) (lf 7674611221371986198536) (lf 15235326117) (lf 15235326117)) (node (lf 3244399) (lf 1044931881713664038) (lf 3244399) (lf 3244399))) (node (node (lf 88521357631641) (lf 963856089681149980) (lf 88521357631641) (lf 88521357631641)) (node (lf 1035945575865442438) (lf 116554675683400) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 131407411994831) (lf 6493974566855176880140) (lf 131407411994831) (lf 131407411994831)) (node (lf 810740300963545128) (lf 1044949475913236548) (lf 810740300963545128) (lf 810740300963545128)))) (node (node (node (lf 42334217805837) (lf 9060614216) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055131685) (lf 92367030714408) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027440332) (lf 1053962166686449754) (lf 14027440332) (lf 14027440332)) (node (lf 3162391) (lf 792721498568917014) (lf 3162391) (lf 3162391))) (node (node (lf 10403094675) (lf 94568200896536) (lf 10403094675) (lf 10403094675)) (node (lf 12282388627) (lf 11543642156) (lf 12282388627) (lf 12282388627)) (node (lf 122610245001371) (lf 972858892499451912) (lf 122610245001371) (lf 122610245001371)) (node (lf 3342663) (lf 6494019613846566944800) (lf 3342663) (lf 3342663))) (node (node (lf 120409073885339) (lf 6862963500321660567580) (lf 120409073885339) (lf 120409073885339)) (node (lf 11732412989545260630046) (lf 8043735279319965663286) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 131407277777095) (lf 972885280778911752) (lf 131407277777095) (lf 131407277777095)) (node (lf 3473785) (lf 1044957170481479718) (lf 3473785) (lf 3473785))) (node (node (lf 10773096719422698307588) (lf 85769960947740) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 129206509478091) (lf 8053981256) (lf 129206509478091) (lf 129206509478091)) (node (lf 1007715) (lf 7010555458514021908492) (lf 1007715) (lf 1007715)) (node (lf 92368305848360) (lf 1071984267951456326) (lf 92368305848360) (lf 92368305848360))))) (node (node (node (node (lf 1204359) (lf 98965106786356) (lf 1204359) (lf 1204359)) (node (lf 819750800968704134) (lf 810740299420041256) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 100344827939107644646129676) (lf 112158239883340) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7986798679) (lf 1044957168736649228) (lf 7986798679) (lf 7986798679))) (node (node (lf 647199) (lf 14630838362) (lf 647199) (lf 647199)) (node (lf 4228259887) (lf 819749697698054188) (lf 4228259887) (lf 4228259887)) (node (lf 8043744303020015894674) (lf 15704391786) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3162407) (lf 891817184522125334) (lf 3162407) (lf 3162407))) (node (node (lf 117108525703317) (lf 981868287690866712) (lf 117108525703317) (lf 117108525703317)) (node (lf 135802505322663) (lf 7822338320538517733428) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332690001951) (lf 8781343808202534502408) (lf 53332690001951) (lf 53332690001951)) (node (lf 3490133) (lf 7674755349754201849888) (lf 3490133) (lf 3490133))) (node (node (lf 720662262378037388) (lf 8633895967397272535068) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13624729795) (lf 102262098165818) (lf 13624729795) (lf 13624729795)) (node (lf 61030211084331) (lf 5903624713299868942348) (lf 61030211084331) (lf 61030211084331)) (node (lf 819738704393715736) (lf 7674737344151785357360) (lf 819738704393715736) (lf 819738704393715736)))) (node (node (node (lf 581639) (lf 954863185889493046) (lf 581639) (lf 581639)) (node (lf 10920688686960707141640) (lf 954855485617012776) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 5302214727) (lf 981901275053113428) (lf 5302214727) (lf 5302214727)) (node (lf 892989) (lf 972865490374623252) (lf 892989) (lf 892989))) (node (node (lf 1695919) (lf 1106040) (lf 1695919) (lf 1695919)) (node (lf 16040452263) (lf 8043699245025388494892) (lf 16040452263) (lf 16040452263)) (node (lf 52232641372183) (lf 936842188833816618) (lf 52232641372183) (lf 52232641372183)) (node (lf 3309873) (lf 999913472794427414) (lf 3309873) (lf 3309873))) (node (node (lf 1253401) (lf 117657945423896) (lf 1253401) (lf 1253401)) (node (lf 1405152774043533336) (lf 981883682867068980) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 1585320401457250336) (lf 7674584199774221926408) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3473761) (lf 972874287541518372) (lf 3473761) (lf 3473761))) (node (node (lf 10805829787) (lf 918820092333621276) (lf 10805829787) (lf 10805829787)) (node (lf 56630687899719) (lf 12483035194) (lf 56630687899719) (lf 56630687899719)) (node (lf 7315742765) (lf 792710503452557324) (lf 7315742765) (lf 7315742765)) (node (lf 819740903416971292) (lf 8781541996272953114686) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 92368641532038) (lf 102263910105146) (lf 92368641532038) (lf 92368641532038)) (node (lf 1400875) (lf 954855488033030184) (lf 1400875) (lf 1400875)) (node (lf 8781650092566125297862) (lf 119861129461846) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3178765) (lf 7674737328758622568468) (lf 3178765) (lf 3178765))) (node (node (lf 14026940557) (lf 756688308335345688) (lf 14026940557) (lf 14026940557)) (node (lf 97318390276241) (lf 981879284283686956) (lf 97318390276241) (lf 97318390276241)) (node (lf 119311441764505) (lf 6124949611188743929864) (lf 119311441764505) (lf 119311441764505)) (node (lf 3244351) (lf 972874286870429722) (lf 3244351) (lf 3244351))) (node (node (lf 118757524668552) (lf 6862945485923151052828) (lf 118757524668552) (lf 118757524668552)) (node (lf 104466155389082) (lf 100062001168438) (lf 104466155389082) (lf 104466155389082)) (node (lf 127558517031076) (lf 7305703361494888349704) (lf 127558517031076) (lf 127558517031076)) (node (lf 3375473) (lf 7305793449980110340134) (lf 3375473) (lf 3375473))) (node (node (lf 10805813401) (lf 8486484144393913319452) (lf 10805813401) (lf 10805813401)) (node (lf 44535120453641) (lf 14227767368) (lf 44535120453641) (lf 44535120453641)) (node (lf 1076488969238724782) (lf 7674566187574735667212) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 819747500486737960) (lf 1044957172494745668) (lf 819747500486737960) (lf 819747500486737960)))) (node (node (node (lf 95118293082253) (lf 1138760) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055082509) (lf 6862999537914772619308) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027440272) (lf 1053962167626055770) (lf 14027440272) (lf 14027440272)) (node (lf 3293463) (lf 118757993480214) (lf 3293463) (lf 3293463))) (node (node (lf 14161240211) (lf 810731502253277208) (lf 14161240211) (lf 14161240211)) (node (lf 3557187605) (lf 7896026217641687826484) (lf 3557187605) (lf 3557187605)) (node (lf 122060489179290) (lf 855758700152012808) (lf 122060489179290) (lf 122060489179290)) (node (lf 3162443) (lf 972874287273082912) (lf 3162443) (lf 3162443))) (node (node (lf 8043492070650799079562) (lf 8486276978811053899804) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819292335) (lf 8486466144289054965814) (lf 12819292335) (lf 12819292335)) (node (lf 128108608413863) (lf 8191246156226359771144) (lf 128108608413863) (lf 128108608413863)) (node (lf 3375485) (lf 7674638261661448142890) (lf 3375485) (lf 3375485))) (node (node (lf 12148088997) (lf 6862963506918730334248) (lf 12148088997) (lf 12148088997)) (node (lf 120410416439491) (lf 954875277631717452) (lf 120410416439491) (lf 120410416439491)) (node (lf 679987) (lf 972874285930905612) (lf 679987) (lf 679987)) (node (lf 11275427880) (lf 8781587038866296668234) (lf 11275427880) (lf 11275427880)))))) (node (node (node (node (node (lf 155653) (lf 94567328710700) (lf 1071975472529522768) (lf 155653)) (node (lf 56628540153895) (lf 8486276985408123666472) (lf 56628540153895) (lf 56628540153895)) (node (lf 8634004080183119200394) (lf 8043744298613848326220) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1859795) (lf 7674737324360576057356) (lf 1859795) (lf 1859795))) (node (node (lf 918820095555379338) (lf 116557293158484) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 97318390292621) (lf 8486313016404165951532) (lf 97318390292621) (lf 97318390292621)) (node (lf 5704933395) (lf 15435874400) (lf 5704933395) (lf 5704933395)) (node (lf 3293467) (lf 936839987327189014) (lf 3293467) (lf 3293467))) (node (node (lf 46732801155093) (lf 7527091320773662916632) (lf 46732801155093) (lf 46732801155093)) (node (lf 99517816152213) (lf 7527109350565335220276) (lf 99517816152213) (lf 99517816152213)) (node (lf 6241869901) (lf 118756382785544) (lf 6241869901) (lf 6241869901)) (node (lf 3391821) (lf 1044939577892519968) (lf 3391821) (lf 3391821))) (node (node (lf 18143888236565) (lf 6862999529118679597084) (lf 18143888236565) (lf 18143888236565)) (node (lf 1564833) (lf 1053942375477149750) (lf 1564833) (lf 1564833)) (node (lf 131407143297191) (lf 972891877848776712) (lf 131407143297191) (lf 131407143297191)) (node (lf 3506557) (lf 8781541985277836836906) (lf 3506557) (lf 3506557)))) (node (node (node (lf 106662426919046) (lf 98965107114036) (lf 106662426919046) (lf 106662426919046)) (node (lf 1384489) (lf 7822239234749645635624) (lf 1384489) (lf 1384489)) (node (lf 114912724033677) (lf 1053954470507790412) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577650871) (lf 936830091722407956) (lf 16577650871) (lf 16577650871))) (node (node (lf 1302673) (lf 126453166309478) (lf 1302673) (lf 1302673)) (node (lf 4228243495) (lf 837764095133827116) (lf 4228243495) (lf 4228243495)) (node (lf 12544308434414017740820) (lf 118756383612936) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3326247) (lf 909834881834975254) (lf 3326247) (lf 3326247))) (node (node (lf 954862087250813074) (lf 918817893310365720) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 135252682399910) (lf 918833288083767348) (lf 135252682399910) (lf 135252682399910)) (node (lf 122610245099679) (lf 7305631303900850290696) (lf 122610245099679) (lf 122610245099679)) (node (lf 3391835) (lf 999917875270238240) (lf 3391835) (lf 3391835))) (node (node (lf 1302559) (lf 837755299040804892) (lf 1302559) (lf 1302559)) (node (lf 8338874188302428700867) (lf 918836586081779770) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407411962059) (lf 7010429357724455305228) (lf 131407411962059) (lf 131407411962059)) (node (lf 981868290979348504) (lf 1044949474571059248) (lf 981868290979348504) (lf 981868290979348504)))) (node (node (node (lf 40133852209157) (lf 100064618610742) (lf 40133852209157) (lf 40133852209157)) (node (lf 128104984289447) (lf 92367030386728) (lf 128104984289447) (lf 128104984289447)) (node (lf 7449862223) (lf 14227865684) (lf 7449862223) (lf 7449862223)) (node (lf 3227907) (lf 7305676346494193844244) (lf 3227907) (lf 3227907))) (node (node (lf 3288473613) (lf 6641530511643681980440) (lf 3288473613) (lf 3288473613)) (node (lf 26941055115281) (lf 112161729380396) (lf 26941055115281) (lf 26941055115281)) (node (lf 122610110881991) (lf 118761215451216) (lf 122610110881991) (lf 122610110881991)) (node (lf 3522869) (lf 130856380121110) (lf 3522869) (lf 3522869))) (node (node (lf 1677910025) (lf 83570937561112) (lf 1677910025) (lf 1677910025)) (node (lf 34638576050203) (lf 126455917625396) (lf 34638576050203) (lf 34638576050203)) (node (lf 1925347) (lf 7231871349203642138632) (lf 1925347) (lf 1925347)) (node (lf 3457383) (lf 1044949473765752868) (lf 3457383) (lf 3457383))) (node (node (lf 14966841503) (lf 954848889352650780) (lf 14966841503) (lf 14966841503)) (node (lf 118211393151171) (lf 954875276826345544) (lf 118211393151171) (lf 118211393151171)) (node (lf 62129856929895) (lf 118756651221004) (lf 62129856929895) (lf 62129856929895)) (node (lf 1053928084040663068) (lf 1071975471321563198) (lf 1053928084040663068) (lf 1053928084040663068)))) (node (node (node (lf 614411) (lf 12483354682) (lf 614411) (lf 614411)) (node (lf 129205167038635) (lf 981877084186689576) (lf 129205167038635) (lf 129205167038635)) (node (lf 62127843418185) (lf 1053959968065929302) (lf 62127843418185) (lf 62127843418185)) (node (lf 3162383) (lf 1044949472692011028) (lf 3162383) (lf 3162383))) (node (node (lf 14027071633) (lf 774702703623634968) (lf 14027071633) (lf 14027071633)) (node (lf 3691421747) (lf 94566053838892) (lf 3691421747) (lf 3691421747)) (node (lf 14564360344) (lf 972854494452875272) (lf 14564360344) (lf 14564360344)) (node (lf 3178821) (lf 972891879056736282) (lf 3178821) (lf 3178821))) (node (node (lf 85231410240267290920763402) (lf 8043537106642709839900) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4094074925) (lf 7822338321638029361206) (lf 4094074925) (lf 4094074925)) (node (lf 61029808136231) (lf 7305766411889671651336) (lf 61029808136231) (lf 61029808136231)) (node (lf 3506545) (lf 1044943976341749798) (lf 3506545) (lf 3506545))) (node (node (lf 2885984291) (lf 1053928081825988636) (lf 2885984291) (lf 2885984291)) (node (lf 1663051) (lf 14630469704) (lf 1663051) (lf 1663051)) (node (lf 1657386792662171696) (lf 7231862344203410636812) (lf 1657386792662171696) (lf 1657386792662171696)) (node (lf 954855489039663144) (lf 8191291226307494019142) (lf 954855489039663144) (lf 954855489039663144))))) (node (node (node (node (lf 286731) (lf 94567329038380) (lf 1071978771601277022) (lf 286731)) (node (lf 88859811120682653817520134) (lf 94569274638376) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1679437) (lf 981896875395989580) (lf 1679437) (lf 1679437)) (node (lf 991349) (lf 972891878117212172) (lf 991349) (lf 991349))) (node (node (lf 139275) (lf 1035945571368353878) (lf 139275) (lf 139275)) (node (lf 96768634470564) (lf 98967589650476) (lf 96768634470564) (lf 96768634470564)) (node (lf 14295916739) (lf 917600) (lf 14295916739) (lf 14295916739)) (node (lf 3178785) (lf 936842186350477334) (lf 3178785) (lf 3178785))) (node (node (lf 86321931657363) (lf 100065759117336) (lf 86321931657363) (lf 86321931657363)) (node (lf 12148048020) (lf 837768494254080052) (lf 12148048020) (lf 12148048020)) (node (lf 6510321693) (lf 5903651732698609958920) (lf 6510321693) (lf 6510321693)) (node (lf 3178833) (lf 8191237162221244547104) (lf 3178833) (lf 3178833))) (node (node (lf 51129505521677) (lf 810733701276532764) (lf 51129505521677) (lf 51129505521677)) (node (lf 5033730115) (lf 1053942375879884854) (lf 5033730115) (lf 5033730115)) (node (lf 8781695141208057757862) (lf 999917873659625480) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 702645113813434392) (lf 999917875941326890) (lf 702645113813434392) (lf 702645113813434392)))) (node (node (node (lf 4630585349) (lf 12080021511) (lf 4630585349) (lf 4630585349)) (node (lf 3288670247) (lf 819747499211669544) (lf 3288670247) (lf 3288670247)) (node (lf 112713499443340) (lf 13691125836) (lf 112713499443340) (lf 112713499443340)) (node (lf 1007707) (lf 7453178241490100633620) (lf 1007707) (lf 1007707))) (node (node (lf 1433739) (lf 128652189565034) (lf 1433739) (lf 1433739)) (node (lf 11879702695) (lf 837764096744439852) (lf 11879702695) (lf 11879702695)) (node (lf 119311307415701) (lf 936825696562053132) (lf 119311307415701) (lf 119311307415701)) (node (lf 3326251) (lf 936857579513495574) (lf 3326251) (lf 3326251))) (node (node (lf 47830836387863) (lf 7896161310237346398232) (lf 47830836387863) (lf 47830836387863)) (node (lf 3691323417) (lf 954862085102796852) (lf 3691323417) (lf 3691323417)) (node (lf 122610177917086) (lf 1044923083607244808) (lf 122610177917086) (lf 122610177917086)) (node (lf 3244383) (lf 6272640672762163413028) (lf 3244383) (lf 3244383))) (node (node (lf 6375612447) (lf 837755300651417628) (lf 6375612447) (lf 6375612447)) (node (lf 11953832472922519257092) (lf 954865383637680186) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 130857656139978) (lf 7674512144379207122956) (lf 130857656139978) (lf 130857656139978)) (node (lf 83571944390680) (lf 1071975470382039088) (lf 83571944390680) (lf 83571944390680)))) (node (node (node (lf 79791760533807327459983364) (lf 100064618807350) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128104447385737) (lf 918826689403387944) (lf 128104447385737) (lf 128104447385737)) (node (lf 16040730831) (lf 1053958869091172436) (lf 16040730831) (lf 16040730831)) (node (lf 3482023) (lf 7305703368091958116372) (lf 3482023) (lf 3482023))) (node (node (lf 5435957257) (lf 85772107743256) (lf 5435957257) (lf 5435957257)) (node (lf 11215841098488869093392) (lf 954857687056285740) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 135804653068487) (lf 1071971068376105040) (lf 135804653068487) (lf 135804653068487)) (node (lf 3277113) (lf 972865490777276442) (lf 3277113) (lf 3277113))) (node (node (lf 10330320810210796666888) (lf 1053925883742339096) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 94905178115550791936065562) (lf 98964100481076) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15772442819) (lf 972868788104249352) (lf 15772442819) (lf 15772442819)) (node (lf 3457387) (lf 1044928583178731558) (lf 3457387) (lf 3457387))) (node (node (lf 53328528777233) (lf 116558702215196) (lf 53328528777233) (lf 53328528777233)) (node (lf 963883583311200390) (lf 112157702848584) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13503521126143666798638) (lf 7674539165976971395084) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 10470121500) (lf 7674755369545411149892) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 1663115) (lf 117656804573256) (lf 1663115) (lf 1663115)) (node (lf 1053944578930204810) (lf 11275075624) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 101553310987325458780586000) (lf 14362214486) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3293455) (lf 1044957169273520148) (lf 3293455) (lf 3293455))) (node (node (lf 1543675923) (lf 8633850929201975492632) (lf 1543675923) (lf 1543675923)) (node (lf 12550840499) (lf 1053936878858616876) (lf 12550840499) (lf 12550840499)) (node (lf 104576584825608357357961242) (lf 7231790284410349322248) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3227975) (lf 972867690203217952) (lf 3227975) (lf 3227975))) (node (node (lf 120407194837147) (lf 756690507358601244) (lf 120407194837147) (lf 120407194837147)) (node (lf 11732412989545260630046) (lf 918834387058524214) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 128108608643271) (lf 8781505937789120135176) (lf 128108608643271) (lf 128108608643271)) (node (lf 3408249) (lf 1044949473899970598) (lf 3408249) (lf 3408249))) (node (node (lf 29140078370853) (lf 126454307012636) (lf 29140078370853) (lf 29140078370853)) (node (lf 99740291233317385788735498) (lf 128650377510984) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1007735) (lf 7305676342096147333132) (lf 1007735) (lf 1007735)) (node (lf 92368037347368) (lf 1071975471858434118) (lf 92368037347368) (lf 92368037347368))))) (node (node (node (node (lf 548899) (lf 819754097288069172) (lf 548899) (lf 548899)) (node (lf 127005338443943) (lf 7527082322370501181480) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535388872717) (lf 119860458373196) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121147495) (lf 999917873928060940) (lf 8121147495) (lf 8121147495))) (node (node (lf 385035) (lf 14362435670) (lf 385035) (lf 385035)) (node (lf 1433647) (lf 8043600165833586163756) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 15435956326) (lf 14430134419) (lf 14430134419)) (node (lf 3293473) (lf 891809487940616214) (lf 3293473) (lf 3293473))) (node (node (lf 117108525670547) (lf 918817891968155672) (lf 117108525670547) (lf 117108525670547)) (node (lf 3691307031) (lf 98962489540660) (lf 3691307031) (lf 3691307031)) (node (lf 1826911) (lf 7674539163777948139528) (lf 1826911) (lf 1826911)) (node (lf 3391829) (lf 8191246169420499304480) (lf 3391829) (lf 3391829))) (node (node (lf 88521223397517) (lf 98966515908636) (lf 88521223397517) (lf 88521223397517)) (node (lf 13624713411) (lf 12214796342) (lf 13624713411) (lf 13624713411)) (node (lf 15638257833) (lf 1071984263790706696) (lf 15638257833) (lf 15638257833)) (node (lf 810731504870522904) (lf 7305793455477668479024) (lf 810731504870522904) (lf 810731504870522904)))) (node (node (node (lf 73735) (lf 837769595309211702) (lf 73735) (lf 73735)) (node (lf 26940786647049) (lf 837761897721184296) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436465223) (lf 117661971955796) (lf 5436465223) (lf 5436465223)) (node (lf 1007677) (lf 7305631310497920057364) (lf 1007677) (lf 1007677))) (node (node (lf 1695879) (lf 9329115248) (lf 1695879) (lf 1695879)) (node (lf 12819226795) (lf 94566053642284) (lf 12819226795) (lf 12819226795)) (node (lf 117112082825364) (lf 999883787524096026) (lf 117112082825364) (lf 117112082825364)) (node (lf 3211569) (lf 1071965570347876374) (lf 3211569) (lf 3211569))) (node (node (lf 84023517546404981246148614) (lf 116558433779736) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8120606761) (lf 117659824472116) (lf 8120606761) (lf 8120606761)) (node (lf 53332555735073) (lf 7231862342004387381256) (lf 53332555735073) (lf 53332555735073)) (node (lf 3375457) (lf 972868789983297572) (lf 3375457) (lf 3375457))) (node (node (lf 4228112407) (lf 10469572636) (lf 4228112407) (lf 4228112407)) (node (lf 14295867589) (lf 8634058113476532584506) (lf 14295867589) (lf 14295867589)) (node (lf 1071985919098699946) (lf 8781316788803793485836) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 756690508365234204) (lf 7674737351848366751806) (lf 756690508365234204) (lf 756690508365234204)))) (node (node (node (lf 92919001391241) (lf 12214255627) (lf 92919001391241) (lf 92919001391241)) (node (lf 1044928033423917192) (lf 112161460944936) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14966972615) (lf 14228062292) (lf 14966972615) (lf 14966972615)) (node (lf 3260681) (lf 7305793440084505690132) (lf 3260681) (lf 3260681))) (node (node (lf 9731940489) (lf 7895963151853741735960) (lf 9731940489) (lf 9731940489)) (node (lf 11879702701) (lf 963864886311043116) (lf 11879702701) (lf 11879702701)) (node (lf 1108004270019068102) (lf 5460866824533992112136) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3440955) (lf 6494019610548032061466) (lf 3440955) (lf 3440955))) (node (node (lf 119307817394313) (lf 10201530392) (lf 119307817394313) (lf 119307817394313)) (node (lf 102816351084699) (lf 837769594302578742) (lf 102816351084699) (lf 102816351084699)) (node (lf 15637979301) (lf 972870987127537672) (lf 15637979301) (lf 15637979301)) (node (lf 3285391) (lf 7674701309857208188966) (lf 3285391) (lf 3285391))) (node (node (lf 10805829789) (lf 963856090218020892) (lf 10805829789) (lf 10805829789)) (node (lf 8486466157489704943750) (lf 1053958868151468104) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407411994799) (lf 7231844329804901122060) (lf 131407411994799) (lf 131407411994799)) (node (lf 810740295393411083) (lf 999917877686157380) (lf 810740295393411083) (lf 810740295393411083)))) (node (node (node (lf 80999653353768227677749252) (lf 9060679752) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 33538393350187) (lf 11275206696) (lf 33538393350187) (lf 33538393350187)) (node (lf 114912791199888) (lf 119854821277786) (lf 114912791199888) (lf 114912791199888)) (node (lf 3211543) (lf 882793492458504214) (lf 3211543) (lf 3211543))) (node (node (lf 12013707411) (lf 6715425574329711493144) (lf 12013707411) (lf 12013707411)) (node (lf 12550824083) (lf 11543707692) (lf 12550824083) (lf 12550824083)) (node (lf 120410684874907) (lf 720650709317632008) (lf 120410684874907) (lf 120410684874907)) (node (lf 3408201) (lf 7010555469509138186272) (lf 3408201) (lf 3408201))) (node (node (lf 120409073901723) (lf 774704902646890524) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325111) (lf 954863183003811894) (lf 12819325111) (lf 12819325111)) (node (lf 131407277777063) (lf 8191237149027105013768) (lf 131407277777063) (lf 131407277777063)) (node (lf 3506553) (lf 1071984265803972646) (lf 3506553) (lf 3506553))) (node (node (lf 10773132748219717271556) (lf 10469900316) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 120410282221763) (lf 917576) (lf 120410282221763) (lf 120410282221763)) (node (lf 1007699) (lf 7231916387398939181068) (lf 1007699) (lf 1007699)) (node (lf 11274616839) (lf 972891882277961802) (lf 11274616839) (lf 11274616839))))) (node (node (node (node (lf 1597575) (lf 918833289358835764) (lf 1597575) (lf 1597575)) (node (lf 1035923583082487942) (lf 98967321215016) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 100344827939109294114897932) (lf 13690994764) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7986798647) (lf 720657306387398676) (lf 7986798647) (lf 7986798647))) (node (node (lf 647215) (lf 128652189450336) (lf 647215) (lf 647215)) (node (lf 7449485359) (lf 819749698234925100) (lf 7449485359) (lf 7449485359)) (node (lf 1744981) (lf 15704457322) (lf 1744981) (lf 1744981)) (node (lf 3211559) (lf 936853181466918934) (lf 3211559) (lf 3211559))) (node (node (lf 117110136316053) (lf 83569326751768) (lf 117110136316053) (lf 117110136316053)) (node (lf 104465887019174) (lf 8043699249423435006004) (lf 104465887019174) (lf 104465887019174)) (node (lf 105784551419033653416149022) (lf 6051252706886319079432) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3539285) (lf 972891879459389472) (lf 3539285) (lf 3539285))) (node (node (lf 87971467575444) (lf 819740901605031964) (lf 87971467575444) (lf 87971467575444)) (node (lf 14161600707) (lf 102262635036730) (lf 14161600707) (lf 14161600707)) (node (lf 61030076604459) (lf 6051198665889813790732) (lf 61030076604459) (lf 61030076604459)) (node (lf 83571943997464) (lf 972886382974910512) (lf 83571943997464) (lf 83571943997464)))) (node (node (node (lf 1122439) (lf 963870384875814966) (lf 1122439) (lf 1122439)) (node (lf 97318121824421) (lf 92365419773992) (lf 97318121824421) (lf 97318121824421)) (node (lf 6375989323) (lf 119860995244116) (lf 6375989323) (lf 6375989323)) (node (lf 761917) (lf 1044923084412551188) (lf 761917) (lf 761917))) (node (node (lf 7600842271574581133446) (lf 983051) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040583343) (lf 918828888426643500) (lf 16040583343) (lf 16040583343)) (node (lf 12618104422856248672326) (lf 936853184352747582) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3375413) (lf 127557308121110) (lf 3375413) (lf 3375413))) (node (node (lf 18143619768341) (lf 981868289704280088) (lf 18143619768341) (lf 18143619768341)) (node (lf 1405189058061565976) (lf 119858847760436) (lf 1405189058061565976) (lf 1405189058061565976)) (node (lf 1585320401323032608) (lf 972867688592605192) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3490145) (lf 972886382169604132) (lf 3490145) (lf 3490145))) (node (node (lf 12819112095) (lf 918820093407363100) (lf 12819112095) (lf 12819112095)) (node (lf 98530627489893313900199942) (lf 126456320278586) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584194637) (lf 882782497342144524) (lf 7584194637) (lf 7584194637)) (node (lf 85770967253020) (lf 972891881472655422) (lf 85770967253020) (lf 85770967253020)))) (node (node (node (lf 92369178402950) (lf 954865384644313146) (lf 92369178402950) (lf 92369178402950)) (node (lf 58827831877675) (lf 116559507521576) (lf 58827831877675) (lf 58827831877675)) (node (lf 1712209) (lf 1035945568885276758) (lf 1712209) (lf 1712209)) (node (lf 3195149) (lf 1044943975133790228) (lf 3195149) (lf 3195149))) (node (node (lf 10805715081) (lf 92369177608216) (lf 10805715081) (lf 10805715081)) (node (lf 11879686289) (lf 981879284820557868) (lf 11879686289) (lf 11879686289)) (node (lf 14564376788) (lf 7231754255613330292744) (lf 14564376788) (lf 14564376788)) (node (lf 3277119) (lf 972885281986871322) (lf 3277119) (lf 3277119))) (node (node (lf 118757994471560) (lf 756690504137375772) (lf 118757994471560) (lf 118757994471560)) (node (lf 102816283967642) (lf 1053942375476953142) (lf 102816283967642) (lf 102816283967642)) (node (lf 15168209060) (lf 7674638242969750470664) (lf 15168209060) (lf 15168209060)) (node (lf 3408241) (lf 7674728331454972461094) (lf 3408241) (lf 3408241))) (node (node (lf 10805813393) (lf 8634058096983858167836) (lf 10805813393) (lf 10805813393)) (node (lf 44535120437257) (lf 117655797940296) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407344681134) (lf 972865489837752332) (lf 131407344681134) (lf 131407344681134)) (node (lf 837761898727817256) (lf 7674755370644922777670) (lf 837761898727817256) (lf 837761898727817256)))) (node (node (node (lf 112710479126669) (lf 981896878281670732) (lf 112710479126669) (lf 112710479126669)) (node (lf 90673421238059478307651620) (lf 810742495758942252) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14027423888) (lf 128657491050586) (lf 14027423888) (lf 14027423888)) (node (lf 3326231) (lf 999887084514967574) (lf 3326231) (lf 3326231))) (node (node (lf 945853788618653843) (lf 810731503327019032) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 4094074917) (lf 819754094670823476) (lf 4094074917) (lf 4094074917)) (node (lf 120410617757850) (lf 882780298318888968) (lf 120410617757850) (lf 120410617757850)) (node (lf 3195211) (lf 8781442900588476366880) (lf 3195211) (lf 3195211))) (node (node (lf 8043618172539944263818) (lf 8633850931400998748188) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12819292319) (lf 963870383869182006) (lf 12819292319) (lf 12819292319)) (node (lf 131407143526567) (lf 1044943974328483848) (lf 131407143526567) (lf 131407143526567)) (node (lf 3391869) (lf 972874287944171562) (lf 3391869) (lf 3391869))) (node (node (lf 12148121765) (lf 774711499716657192) (lf 12148121765) (lf 12148121765)) (node (lf 129206509461699) (lf 8634031101774372962380) (lf 129206509461699) (lf 129206509461699)) (node (lf 111830139851395718072385586) (lf 8781442889593360089100) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 810742500255236140) (lf 999917878088810570) (lf 810742500255236140) (lf 810742500255236140)))))) (node (node (node (node (node (lf 286725) (lf 954857688062918700) (lf 1044957173300052048) (lf 286725)) (node (lf 56628540203047) (lf 8633850937998068514856) (lf 56628540203047) (lf 56628540203047)) (node (lf 8634058124478226456714) (lf 963882477960216652) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1859763) (lf 972886380558991372) (lf 1859763) (lf 1859763))) (node (node (lf 918828891648401546) (lf 116557293224020) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 95119232770189) (lf 8633886968994110799916) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107619411) (lf 128650914381920) (lf 6107619411) (lf 6107619411)) (node (lf 3326235) (lf 118758396182550) (lf 3326235) (lf 3326235))) (node (node (lf 46732801187861) (lf 819738701508034584) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148162724) (lf 837768493180338228) (lf 12148162724) (lf 12148162724)) (node (lf 6241869853) (lf 999873890375352328) (lf 6241869853) (lf 6241869853)) (node (lf 3440973) (lf 7305793446681575456800) (lf 3440973) (lf 3440973))) (node (node (lf 18143888236557) (lf 810733699665920028) (lf 18143888236557) (lf 18143888236557)) (node (lf 1450145) (lf 100063075106870) (lf 1450145) (lf 1450145)) (node (lf 135805189808295) (lf 8191291192222633558024) (lf 135805189808295) (lf 135805189808295)) (node (lf 3539325) (lf 972891880130478122) (lf 3539325) (lf 3539325)))) (node (node (node (lf 872488965) (lf 98963563118603) (lf 872488965) (lf 872488965)) (node (lf 26940786663461) (lf 7896026211044618059816) (lf 26940786663461) (lf 26940786663461)) (node (lf 114362968260804) (lf 1053954471044661324) (lf 114362968260804) (lf 114362968260804)) (node (lf 135805122822326) (lf 118757188091924) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 1433745) (lf 15436144742) (lf 1433745) (lf 1433745)) (node (lf 7449468967) (lf 8486340038001930223660) (lf 7449468967) (lf 7449468967)) (node (lf 12544308438262509764628) (lf 666609718516678668) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 3408169) (lf 936856480001851414) (lf 3408169) (lf 3408169))) (node (node (lf 954862087519248530) (lf 918817894384107544) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 3691421737) (lf 112162266251316) (lf 3691421737) (lf 3691421737)) (node (lf 122610177982670) (lf 7674566185375712411656) (lf 122610177982670) (lf 122610177982670)) (node (lf 3440987) (lf 127557845647392) (lf 3440987) (lf 3440987))) (node (node (lf 2214846491) (lf 8486340029205837201436) (lf 2214846491) (lf 2214846491)) (node (lf 1613893) (lf 112162668904506) (lf 1613893) (lf 1613893)) (node (lf 131407411962027) (lf 7231790286609372577804) (lf 131407411962027) (lf 131407411962027)) (node (lf 83571944194072) (lf 8781587024572645507120) (lf 83571944194072) (lf 83571944194072)))) (node (node (node (lf 40134926016521) (lf 1035927979182309430) (lf 40134926016521) (lf 40134926016521)) (node (lf 128104447402121) (lf 11274879016) (lf 128104447402121) (lf 128104447402121)) (node (lf 14027448523) (lf 1035944470044786772) (lf 14027448523) (lf 14027448523)) (node (lf 3252619) (lf 972870987932844052) (lf 3252619) (lf 3252619))) (node (node (lf 5435957261) (lf 6715317487938654404632) (lf 5435957261) (lf 5435957261)) (node (lf 62125695672361) (lf 954857685445673004) (lf 62125695672361) (lf 62125695672361)) (node (lf 135804653084887) (lf 999913474740699216) (lf 135804653084887) (lf 135804653084887)) (node (lf 3178809) (lf 127558247759894) (lf 3178809) (lf 3178809))) (node (node (lf 2214797333) (lf 10201333784) (lf 2214797333) (lf 2214797333)) (node (lf 94905178124558541550665770) (lf 1053941276368257076) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1859779) (lf 7305658325498614562824) (lf 1859779) (lf 1859779)) (node (lf 3359083) (lf 127557845680164) (lf 3359083) (lf 3359083))) (node (node (lf 999903581619609754) (lf 8634031075386093895708) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 127007486173379) (lf 981896874993221704) (lf 127007486173379) (lf 127007486173379)) (node (lf 62129856897103) (lf 1071933684510277644) (lf 62129856897103) (lf 62129856897103)) (node (lf 85771236016156) (lf 972886384317087812) (lf 85771236016156) (lf 85771236016156)))) (node (node (node (lf 1155211) (lf 12483387450) (lf 1155211) (lf 1155211)) (node (lf 129205167055019) (lf 119858042454056) (lf 129205167055019) (lf 129205167055019)) (node (lf 62128917192781) (lf 1053959968602800214) (lf 62128917192781) (lf 62128917192781)) (node (lf 3211535) (lf 8781587009179482718228) (lf 3211535) (lf 3211535))) (node (node (lf 14027202705) (lf 7527046284777389129752) (lf 14027202705) (lf 14027202705)) (node (lf 3959857203) (lf 11543511084) (lf 3959857203) (lf 3959857203)) (node (lf 1794139) (lf 1044912088490803208) (lf 1794139) (lf 1794139)) (node (lf 3227973) (lf 8781587012478017601562) (lf 3227973) (lf 3227973))) (node (node (lf 85232590831888008332066826) (lf 756690505747988508) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4094074909) (lf 8043699250522946633782) (lf 4094074909) (lf 4094074909)) (node (lf 13208400242012121219142) (lf 7674701293364533772296) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3359091) (lf 1044946175365038118) (lf 3359091) (lf 3359091))) (node (node (lf 2886000675) (lf 85769423945756) (lf 2886000675) (lf 2886000675)) (node (lf 58829979623499) (lf 8053850184) (lf 58829979623499) (lf 58829979623499)) (node (lf 1657386792527724592) (lf 972867688861040652) (lf 1657386792527724592) (lf 1657386792527724592)) (node (lf 963862688294420520) (lf 1044949476047454278) (lf 963862688294420520) (lf 963862688294420520))))) (node (node (node (node (lf 548875) (lf 94567329103916) (lf 130857454731374) (lf 548875)) (node (lf 88859811120685952419553286) (lf 6715425583125804515368) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535388921925) (lf 8486484170782192386124) (lf 44535388921925) (lf 44535388921925)) (node (lf 958549) (lf 8191291194421656813580) (lf 958549) (lf 958549))) (node (node (lf 253969) (lf 117656804786262) (lf 253969) (lf 253969)) (node (lf 96768634470540) (lf 6863008545114027376684) (lf 96768634470540) (lf 96768634470540)) (node (lf 14295916691) (lf 983136) (lf 14295916691) (lf 14295916691)) (node (lf 3211553) (lf 118758664650774) (lf 3211553) (lf 3211553))) (node (node (lf 99516071190675) (lf 8633913979596758794264) (lf 99516071190675) (lf 99516071190675)) (node (lf 1499191) (lf 837768494790950964) (lf 1499191) (lf 1499191)) (node (lf 6241820749) (lf 6051225685288554807304) (lf 6241820749) (lf 6241820749)) (node (lf 3244369) (lf 8781532972581023940640) (lf 3244369) (lf 3244369))) (node (node (lf 85837127663781805736280084) (lf 8486313007608072929308) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 5033746499) (lf 1053942376416755766) (lf 5033746499) (lf 5033746499)) (node (lf 9076843046387410583718) (lf 127557845450760) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 702645114081869848) (lf 127557845729322) (lf 702645114081869848) (lf 702645114081869848)))) (node (node (node (lf 1409392645) (lf 12080701492) (lf 1409392645) (lf 1409392645)) (node (lf 26940786663433) (lf 100066832859176) (lf 26940786663433) (lf 26940786663433)) (node (lf 114362968211596) (lf 13691191372) (lf 114362968211596) (lf 114362968211596)) (node (lf 1007675) (lf 972862191839690772) (lf 1007675) (lf 1007675))) (node (node (lf 1695883) (lf 15704580202) (lf 1695883) (lf 1695883)) (node (lf 12819243183) (lf 102266124582956) (lf 12819243183) (lf 12819243183)) (node (lf 118761551708356) (lf 118756651999244) (lf 118761551708356) (lf 118761551708356)) (node (lf 3391789) (lf 118760543928342) (lf 3391789) (lf 3391789))) (node (node (lf 47832447000599) (lf 8043735262827291246616) (lf 47832447000599) (lf 47832447000599)) (node (lf 8120623145) (lf 116560312827956) (lf 8120623145) (lf 8120623145)) (node (lf 122609909481630) (lf 6125057697579801018376) (lf 122609909481630) (lf 122609909481630)) (node (lf 3277151) (lf 7305658340891777351716) (lf 3277151) (lf 3277151))) (node (node (lf 2080595991) (lf 102265050841116) (lf 2080595991) (lf 2080595991)) (node (lf 117111747289283) (lf 116560715481146) (lf 117111747289283) (lf 117111747289283)) (node (lf 130857656139946) (lf 972858892767887372) (lf 130857656139946) (lf 130857656139946)) (node (lf 83572212826136) (lf 7305793463174249873470) (lf 83572212826136) (lf 83572212826136)))) (node (node (node (lf 79791760605864921497911300) (lf 100064887242806) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128104984289417) (lf 8633995053186144632872) (lf 128104984289417) (lf 128104984289417)) (node (lf 13893198023) (lf 128657088397396) (lf 13893198023) (lf 13893198023)) (node (lf 3514795) (lf 7674638249566820237332) (lf 3514795) (lf 3514795))) (node (node (lf 3288604689) (lf 6641584554839210524696) (lf 3288604689) (lf 3288604689)) (node (lf 91882494582086001678942224) (lf 116559775957036) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9076798002144061571270) (lf 1071971068778758224) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3309881) (lf 8191075029336124031002) (lf 3309881) (lf 3309881))) (node (node (lf 88520954912905) (lf 128653061865496) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015911276715) (lf 12080513076) (lf 105015911276715) (lf 105015911276715)) (node (lf 15638225093) (lf 1044926382142177288) (lf 15638225093) (lf 15638225093)) (node (lf 3506539) (lf 7674638259462424887334) (lf 3506539) (lf 3506539))) (node (node (lf 10625473221738958618640) (lf 963856088607408156) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1035941177349128326) (lf 112158239719496) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13503521126143398363182) (lf 972862191302819852) (lf 13503521126143398363182) (lf 13503521126143398363182)) (node (lf 774711503944515624) (lf 972891881875308612) (lf 774711503944515624) (lf 774711503944515624)))) (node (node (node (lf 1155085) (lf 119856096297032) (lf 1155085) (lf 1155085)) (node (lf 1053944579064422538) (lf 1053934679298490408) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 101553901283135817486237712) (lf 14362280022) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3326223) (lf 720660604922314774) (lf 3326223) (lf 3326223))) (node (node (lf 1812111379) (lf 774702706307989528) (lf 1812111379) (lf 1812111379)) (node (lf 12148170899) (lf 128654404042796) (lf 12148170899) (lf 12148170899)) (node (lf 104576584816600607743361050) (lf 7305577260705321746440) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3260743) (lf 1044925284241145888) (lf 3260743) (lf 3260743))) (node (node (lf 102814874558611) (lf 6641602571436743295004) (lf 102814874558611) (lf 102814874558611)) (node (lf 1432179320012849182) (lf 918834387595395126) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 128108608643239) (lf 7453367386077380771848) (lf 128108608643239) (lf 128108608643239)) (node (lf 3424633) (lf 999917875672891430) (lf 3424633) (lf 3424633))) (node (node (lf 29140078338053) (lf 1053928082765594652) (lf 29140078338053) (lf 29140078338053)) (node (lf 113813212455107) (lf 128650914381896) (lf 113813212455107) (lf 113813212455107)) (node (lf 974947) (lf 7453250294686092181516) (lf 974947) (lf 974947)) (node (lf 92366493253643) (lf 1044957172628963398) (lf 92366493253643) (lf 92366493253643))))) (node (node (node (node (lf 77978150488493595035746308) (lf 819754097556504628) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875314855) (lf 7896017203845363302440) (lf 127005875314855) (lf 127005875314855)) (node (lf 100344827939109294114947140) (lf 1053954470105055308) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8121147479) (lf 127557845483532) (lf 8121147479) (lf 8121147479))) (node (node (lf 385031) (lf 119856096346202) (lf 385031) (lf 385031)) (node (lf 3288719403) (lf 819749696624312364) (lf 3288719403) (lf 3288719403)) (node (lf 14698569923) (lf 15436021862) (lf 14698569923) (lf 14698569923)) (node (lf 3195173) (lf 936845484885409814) (lf 3195173) (lf 3195173))) (node (node (lf 117110136283283) (lf 954846689523990552) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638307581975) (lf 98963563282484) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332690034775) (lf 8191047997842755108872) (lf 53332690034775) (lf 53332690034775)) (node (lf 3424597) (lf 1044943975939096608) (lf 3424597) (lf 3424597))) (node (node (lf 86322065875085) (lf 7527091322972686172188) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161584323) (lf 918836583665827898) (lf 14161584323) (lf 14161584323)) (node (lf 15638249640) (lf 666609712141336588) (lf 15638249640) (lf 15638249640)) (node (lf 810731505138958360) (lf 7674728336952530599984) (lf 810731505138958360) (lf 810731505138958360)))) (node (node (node (lf 188423) (lf 100064618414134) (lf 188423) (lf 188423)) (node (lf 2751766537) (lf 102265856147496) (lf 2751766537) (lf 2751766537)) (node (lf 6376005711) (lf 981901273442500692) (lf 6376005711) (lf 6376005711)) (node (lf 958557) (lf 7453205263087864905748) (lf 958557) (lf 958557))) (node (node (lf 1433759) (lf 1106032) (lf 1433759) (lf 1433759)) (node (lf 16040452267) (lf 11543314476) (lf 16040452267) (lf 16040452267)) (node (lf 118761551593620) (lf 936839990213214246) (lf 118761551593620) (lf 118761551593620)) (node (lf 3244337) (lf 936859778536783894) (lf 3244337) (lf 3244337))) (node (node (lf 84023517546408279848181766) (lf 8634040080386325397528) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 8120606745) (lf 981883681256456244) (lf 8120606745) (lf 8120606745)) (node (lf 1585320401457348688) (lf 7305649318299359805448) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3408225) (lf 8781397866791225835556) (lf 3408225) (lf 3408225))) (node (node (lf 6375596055) (lf 7822338307344378200092) (lf 6375596055) (lf 6375596055)) (node (lf 116561924366530) (lf 119859250413626) (lf 116561924366530) (lf 116561924366530)) (node (lf 7584194667) (lf 738667307118805004) (lf 7584194667) (lf 7584194667)) (node (lf 810733704162213916) (lf 972886383914434622) (lf 810733704162213916) (lf 810733704162213916)))) (node (node (node (lf 756688309946753158) (lf 12214951990) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1044931881915957384) (lf 954855486422417448) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 16040714439) (lf 981902372954128470) (lf 16040714439) (lf 16040714439)) (node (lf 3293449) (lf 7674728321559367811092) (lf 3293449) (lf 3293449))) (node (node (lf 10805715085) (lf 756688306724732952) (lf 10805715085) (lf 10805715085)) (node (lf 11879702697) (lf 117659287601196) (lf 11879702697) (lf 11879702697)) (node (lf 1108007568621101254) (lf 630578716099051528) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 3522875) (lf 972870988335497242) (lf 3522875) (lf 3522875))) (node (node (lf 87971199090824) (lf 6346436651858344083484) (lf 87971199090824) (lf 87971199090824)) (node (lf 104466155454634) (lf 918834384642572342) (lf 104466155454634) (lf 104466155454634)) (node (lf 15571108036) (lf 1044928581165465608) (lf 15571108036) (lf 15571108036)) (node (lf 3309935) (lf 972881984257245222) (lf 3309935) (lf 3309935))) (node (node (lf 10805829785) (lf 117658213859356) (lf 10805829785) (lf 10805829785)) (node (lf 44535120453701) (lf 116555749425224) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407344877774) (lf 7305631306099873546252) (lf 131407344877774) (lf 131407344877774)) (node (lf 810740301231980584) (lf 127557845942340) (lf 810740301231980584) (lf 810740301231980584)))) (node (node (node (lf 81000833945388945089052676) (lf 9329115208) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055131661) (lf 11275272232) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912791199888) (lf 14630518874) (lf 114912791199888) (lf 114912791199888)) (node (lf 3227927) (lf 891800691847462934) (lf 3227927) (lf 3227927))) (node (node (lf 14161191059) (lf 810731500642664472) (lf 14161191059) (lf 14161191059)) (node (lf 837769598330101906) (lf 6863008549512073887796) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 122060489244874) (lf 738665108095549448) (lf 122060489244874) (lf 122060489244874)) (node (lf 3457353) (lf 7231916398394055458848) (lf 3457353) (lf 3457353))) (node (node (lf 120409073868947) (lf 7822194192156302082076) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819325103) (lf 954863184077553718) (lf 12819325103) (lf 12819325103)) (node (lf 135805324288199) (lf 1044942874816839688) (lf 135805324288199) (lf 135805324288199)) (node (lf 3187075) (lf 7231916403891613597738) (lf 3187075) (lf 3187075))) (node (node (lf 99517413531813) (lf 10469965852) (lf 99517413531813) (lf 99517413531813)) (node (lf 129206375243971) (lf 983112) (lf 129206375243971) (lf 129206375243971)) (node (lf 1007667) (lf 7305703363693911605260) (lf 1007667) (lf 1007667)) (node (lf 11275395112) (lf 8191291228506517274698) (lf 11275395112) (lf 11275395112))))) (node (node (node (node (lf 1204363) (lf 954862086109429812) (lf 1204363) (lf 1204363)) (node (lf 1035927981128999046) (lf 6863008542915004121128) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 114912724082885) (lf 8634112166567665778764) (lf 114912724082885) (lf 114912724082885)) (node (lf 7986667575) (lf 765693303332192276) (lf 7986667575) (lf 7986667575))) (node (node (lf 81605370723245044590002182) (lf 9329115232) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3154468903) (lf 100067101294636) (lf 3154468903) (lf 3154468903)) (node (lf 46734814781461) (lf 983152) (lf 46734814781461) (lf 46734814781461)) (node (lf 3227943) (lf 118760006991894) (lf 3227943) (lf 3227943))) (node (node (lf 117110136348821) (lf 83570400493592) (lf 117110136348821) (lf 117110136348821)) (node (lf 1107989974220161190) (lf 918833286473154612) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 12913153249393488019486) (lf 6125039683181291503624) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3359063) (lf 8191291205416773091360) (lf 3359063) (lf 3359063))) (node (node (lf 87971467575436) (lf 819740902141902876) (lf 87971467575436) (lf 87971467575436)) (node (lf 15235342531) (lf 12482838586) (lf 15235342531) (lf 15235342531)) (node (lf 109412288176133265261609034) (lf 6124985642184786214924) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 83572212432920) (lf 8781541988576371720240) (lf 83572212432920) (lf 83572212432920)))) (node (node (node (lf 1368199) (lf 963870385144250422) (lf 1368199) (lf 1368199)) (node (lf 92919941079177) (lf 1035920280117641256) (lf 92919941079177) (lf 92919941079177)) (node (lf 7449731147) (lf 1053958868151566420) (lf 7449731147) (lf 7449731147)) (node (lf 14020074998952721350716) (lf 8781370836397368541204) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 1187857) (lf 1138808) (lf 1187857) (lf 1187857)) (node (lf 8781505959783715651750) (lf 8633995055385167888428) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12618104422856248672278) (lf 936857582399258694) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3391797) (lf 1071971067906097174) (lf 3391797) (lf 3391797))) (node (node (lf 1677910037) (lf 119856968712216) (lf 1677910037) (lf 1677910037)) (node (lf 1405189058061467672) (lf 98963563479092) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 1859683) (lf 8781388844198808289288) (lf 1859683) (lf 1859683)) (node (lf 3514795) (lf 7674755351953225105444) (lf 3514795) (lf 3514795))) (node (node (lf 14966595743) (lf 918820093944234012) (lf 14966595743) (lf 14966595743)) (node (lf 98531217785703672605851654) (lf 128655343566906) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584194605) (lf 891789696731103244) (lf 7584194605) (lf 7584194605)) (node (lf 85771235688476) (lf 1044949475510583358) (lf 85771235688476) (lf 85771235688476)))) (node (node (node (lf 106507) (lf 1053944576715079738) (lf 106507) (lf 106507)) (node (lf 90068884478223274941366282) (lf 963862685677174824) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 53331750412361) (lf 14362083414) (lf 53331750412361) (lf 53331750412361)) (node (lf 3244301) (lf 8781541973183208931348) (lf 3244301) (lf 3244301))) (node (node (lf 11879456905) (lf 6641602569237720039448) (lf 11879456905) (lf 11879456905)) (node (lf 11879653521) (lf 119858310889516) (lf 11879653521) (lf 11879653521)) (node (lf 119311374647448) (lf 7305541231908302716936) (lf 119311374647448) (lf 119311374647448)) (node (lf 3309887) (lf 8191237158922709663770) (lf 3309887) (lf 3309887))) (node (node (lf 972865490711117960) (lf 7527028272577902870556) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 4094124085) (lf 100063074910262) (lf 4094124085) (lf 4094124085)) (node (lf 15570862244) (lf 972874285662470152) (lf 15570862244) (lf 15570862244)) (node (lf 3441009) (lf 972885282792177702) (lf 3441009) (lf 3441009))) (node (node (lf 10805780625) (lf 981870488727535644) (lf 10805780625) (lf 10805780625)) (node (lf 1477224663142154308) (lf 14362001480) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 131407076245678) (lf 8781370831999322030092) (lf 131407076245678) (lf 131407076245678)) (node (lf 92368037019688) (lf 972888583474593862) (lf 92368037019688) (lf 92368037019688)))) (node (node (node (lf 112711552868493) (lf 112159514951756) (lf 112711552868493) (lf 112711552868493)) (node (lf 90673421238057828838834188) (lf 7527082324569524437036) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1728595) (lf 14630649946) (lf 1728595) (lf 1728595)) (node (lf 3490073) (lf 127554086502422) (lf 3490073) (lf 3490073))) (node (node (lf 1220629) (lf 810731503863889944) (lf 1220629) (lf 1220629)) (node (lf 4094074901) (lf 819754095744565300) (lf 4094074901) (lf 4094074901)) (node (lf 999919527894007962) (lf 891787497707847688) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3244363) (lf 7231979448788838760480) (lf 3244363) (lf 3244363))) (node (node (lf 8043618171440365453450) (lf 774704905331245084) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 860289795624386718) (lf 117659958689846) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 127008828350631) (lf 7674755336560062316552) (lf 127008828350631) (lf 127008828350631)) (node (lf 3416479) (lf 7674728333653995716650) (lf 3416479) (lf 3416479))) (node (node (lf 98967590600869) (lf 7527046293573482151976) (lf 98967590600869) (lf 98967590600869)) (node (lf 129207314800843) (lf 954875278705459276) (lf 129207314800843) (lf 129207314800843)) (node (lf 2023651) (lf 7674728317161321299980) (lf 2023651) (lf 2023651)) (node (lf 819749699241558060) (lf 127557845991498) (lf 819749699241558060) (lf 819749699241558060)))))) (node (node (node (node (node (lf 548869) (lf 963864887317676076) (lf 1071984268622544976) (lf 548869)) (node (lf 88858040197222780681601030) (lf 774711502401011752) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8634058123378647646346) (lf 963882478497087564) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1728691) (lf 8781541968785162420236) (lf 1728691) (lf 1728691))) (node (node (lf 7527046286980976582794) (lf 116557561659476) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 97318390243469) (lf 810742498443296812) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430150867) (lf 15704342624) (lf 14430150867) (lf 14430150867)) (node (lf 3375389) (lf 127554489204758) (lf 3375389) (lf 3375389))) (node (node (lf 46732801122309) (lf 8633895965198249279512) (lf 46732801122309) (lf 46732801122309)) (node (lf 12148162708) (lf 8486340042399976734772) (lf 12148162708) (lf 12148162708)) (node (lf 6510321749) (lf 127552475807752) (lf 6510321749) (lf 6510321749)) (node (lf 3457357) (lf 7674728328156437577760) (lf 3457357) (lf 3457357))) (node (node (lf 15944730714125) (lf 7527082315773431414812) (lf 15944730714125) (lf 15944730714125)) (node (lf 12752126112) (lf 12214599734) (lf 12752126112) (lf 12752126112)) (node (lf 9076870068535266394310) (lf 1044949471886704648) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3383707) (lf 1044949474168406058) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1409359877) (lf 98965107179572) (lf 1409359877) (lf 1409359877)) (node (lf 2751782949) (lf 819747497601056808) (lf 2751782949) (lf 2751782949)) (node (lf 936861435992506508) (lf 128656551526476) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 206716307161204) (lf 1071938082556788756) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1695889) (lf 15436177510) (lf 1695889) (lf 1695889)) (node (lf 7449600047) (lf 8633913990591875072044) (lf 7449600047) (lf 7449600047)) (node (lf 119311307530437) (lf 666609718919331852) (lf 119311307530437) (lf 119311307530437)) (node (lf 3162411) (lf 118760409694230) (lf 3162411) (lf 3162411))) (node (node (lf 954862087519273109) (lf 918817894920978456) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 3691421721) (lf 954862083492184116) (lf 3691421721) (lf 3691421721)) (node (lf 1004422578034032798) (lf 972865489569316872) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3473755) (lf 1071975469308297248) (lf 3473755) (lf 3473755))) (node (node (lf 2214846487) (lf 8633913981795782049820) (lf 2214846487) (lf 2214846487)) (node (lf 46734143692867) (lf 954865382027067450) (lf 46734143692867) (lf 46734143692867)) (node (lf 131407411765419) (lf 7305577262904345001996) (lf 131407411765419) (lf 131407411765419)) (node (lf 1053925885017407512) (lf 999917876343980080) (lf 1053925885017407512) (lf 1053925885017407512)))) (node (node (node (lf 40134926082057) (lf 1053942377691824182) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318121808009) (lf 7822338313941447966760) (lf 97318121808009) (lf 97318121808009)) (node (lf 14027448519) (lf 126458065109076) (lf 14027448519) (lf 14027448519)) (node (lf 3318163) (lf 7010555462912068419604) (lf 3318163) (lf 3318163))) (node (node (lf 2214731785) (lf 702645109585575960) (lf 2214731785) (lf 2214731785)) (node (lf 62125695672337) (lf 8634031084182186917932) (lf 62125695672337) (lf 62125695672337)) (node (lf 135804250415303) (lf 127557308424272) (lf 135804250415303) (lf 135804250415303)) (node (lf 3211577) (lf 6272613645666841002010) (lf 3211577) (lf 3211577))) (node (node (lf 1677893641) (lf 126454038577176) (lf 1677893641) (lf 1677893641)) (node (lf 94905178124558541550665754) (lf 1053941276905127988) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15772475619) (lf 7453232278088559411208) (lf 15772475619) (lf 15772475619)) (node (lf 3391851) (lf 1071975469576732708) (lf 3391851) (lf 3391851))) (node (node (lf 1318945) (lf 954848890426392604) (lf 1318945) (lf 1318945)) (node (lf 127008023044291) (lf 112156629106760) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129856897071) (lf 6272586616372495335436) (lf 62129856897071) (lf 62129856897071)) (node (lf 85771236081692) (lf 1044943978355015748) (lf 85771236081692) (lf 85771236081692)))) (node (node (node (lf 1269899) (lf 112159514787912) (lf 1269899) (lf 1269899)) (node (lf 837765199746654346) (lf 92366493712424) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 62128917192777) (lf 128657222615126) (lf 62128917192777) (lf 62128917192777)) (node (lf 3244303) (lf 999917874464931860) (lf 3244303) (lf 3244303))) (node (node (lf 7674638256168252833928) (lf 7822194189957278826520) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3959873587) (lf 126455380754476) (lf 3959873587) (lf 3959873587)) (node (lf 52232909840411) (lf 666607513118081032) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162439) (lf 999917874867585050) (lf 3162439) (lf 3162439))) (node (node (lf 85232590957989897410068490) (lf 8633832917002489233436) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4094009373) (lf 918834385984782390) (lf 4094009373) (lf 4094009373)) (node (lf 13208400242012121219110) (lf 972881982243979272) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3252619) (lf 972891879862042662) (lf 3252619) (lf 3252619))) (node (node (lf 1351717) (lf 85769960816668) (lf 1351717) (lf 1351717)) (node (lf 99739700883462732043010058) (lf 786504) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 958563) (lf 7674593209172499939340) (lf 958563) (lf 958563)) (node (lf 1035920282600914984) (lf 999917877820375110) (lf 1035920282600914984) (lf 1035920282600914984))))) (node (node (node (node (lf 286739) (lf 11543830572) (lf 1071984269562069086) (lf 286739)) (node (lf 88859811120685952352403462) (lf 6862999535715749363752) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388921869) (lf 981896876469731404) (lf 44535388921869) (lf 44535388921869)) (node (lf 958517) (lf 1044949472155140108) (lf 958517) (lf 958517))) (node (node (lf 385041) (lf 14362402902) (lf 385041) (lf 385041)) (node (lf 95119165653132) (lf 819749695013699628) (lf 95119165653132) (lf 95119165653132)) (node (lf 14698602707) (lf 128658296356966) (lf 14698602707) (lf 14698602707)) (node (lf 3244321) (lf 855780690384781334) (lf 3244321) (lf 3244321))) (node (node (lf 117108257235091) (lf 837753101628162072) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228309031) (lf 102266661453876) (lf 4228309031) (lf 4228309031)) (node (lf 6241820701) (lf 6125012661583527231496) (lf 6241820701) (lf 6241820701)) (node (lf 3342673) (lf 7674737335355692335136) (lf 3342673) (lf 3342673))) (node (node (lf 85837127663780156267462668) (lf 810733702350274588) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 6644359235) (lf 128655075131446) (lf 6644359235) (lf 6644359235)) (node (lf 9076870068535266164902) (lf 1071975467697684488) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 756688309341978648) (lf 1071975469979385898) (lf 756688309341978648) (lf 756688309341978648)))) (node (node (node (lf 2483134469) (lf 12080021515) (lf 2483134469) (lf 2483134469)) (node (lf 2751782921) (lf 8633913988392851816488) (lf 2751782921) (lf 2751782921)) (node (lf 1695823) (lf 963886876006727764) (lf 1695823) (lf 1695823)) (node (lf 1007725) (lf 6272613642368306118676) (lf 1007725) (lf 1007725))) (node (node (lf 1302663) (lf 9060679792) (lf 1302663) (lf 1302663)) (node (lf 16040468655) (lf 1053936877918814252) (lf 16040468655) (lf 16040468655)) (node (lf 118761551708308) (lf 118756652048396) (lf 118761551708308) (lf 118761551708308)) (node (lf 3457325) (lf 999907975236206614) (lf 3457325) (lf 3457325))) (node (node (lf 84022336846697872777953286) (lf 8634031073187070640152) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8120623129) (lf 963869283820683316) (lf 8120623129) (lf 8120623129)) (node (lf 1004422578034032798) (lf 6272631650169745866760) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3318163) (lf 7453232293481722200100) (lf 3318163) (lf 3318163))) (node (node (lf 4228112411) (lf 1053928081825792028) (lf 4228112411) (lf 4228112411)) (node (lf 13758931139) (lf 117660227125306) (lf 13758931139) (lf 13758931139)) (node (lf 130857655943338) (lf 8191020978444014092300) (lf 130857655943338) (lf 130857655943338)) (node (lf 10201653272) (lf 7674728344649111994430) (lf 10201653272) (lf 10201653272)))) (node (node (node (lf 79791760605869319544422404) (lf 12214255623) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 792726454291169416) (lf 918826690477129768) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14966972619) (lf 116556286525524) (lf 14966972619) (lf 14966972619)) (node (lf 3178761) (lf 972874286467776532) (lf 3178761) (lf 3178761))) (node (node (lf 5436088337) (lf 6715371531134182948888) (lf 5436088337) (lf 5436088337)) (node (lf 11216124826914795126800) (lf 963864884700430380) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 999917878962176198) (lf 122060287205470) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3359035) (lf 972867689800564762) (lf 3359035) (lf 3359035))) (node (node (lf 119307817394325) (lf 83570937692184) (lf 119307817394325) (lf 119307817394325)) (node (lf 105015911276699) (lf 12080578612) (lf 105015911276699) (lf 105015911276699)) (node (lf 15638225061) (lf 8781397851398063046664) (lf 15638225061) (lf 15638225061)) (node (lf 3162479) (lf 972874287675736102) (lf 3162479) (lf 3162479))) (node (node (lf 10625756950164884619280) (lf 8634040082585348653084) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1035945575395639430) (lf 13690830920) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13503516619794991923246) (lf 6272613637970259607564) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 810740295393411079) (lf 8191291225207982391364) (lf 810740295393411079) (lf 810740295393411079)))) (node (node (node (lf 42334217674757) (lf 128652189450312) (lf 42334217674757) (lf 42334217674757)) (node (lf 1417261) (lf 128654135607336) (lf 1417261) (lf 1417261)) (node (lf 101553901350691461298454544) (lf 1035947767908532314) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3227925) (lf 765699900402040854) (lf 3227925) (lf 3227925))) (node (node (lf 1812127763) (lf 774702706844860440) (lf 1812127763) (lf 1812127763)) (node (lf 12550856883) (lf 94566053969964) (lf 12550856883) (lf 12550856883)) (node (lf 122610245066907) (lf 7674512142180183867400) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293511) (lf 1044926383752790048) (lf 3293511) (lf 3293511))) (node (node (lf 120407060603027) (lf 6715389547731715719196) (lf 120407060603027) (lf 120407060603027)) (node (lf 1432179319744348190) (lf 112162400469046) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 135805726957799) (lf 7674728314962298044424) (lf 135805726957799) (lf 135805726957799)) (node (lf 3449251) (lf 127557845696550) (lf 3449251) (lf 3449251))) (node (node (lf 88253503491431971867082756) (lf 128653330300956) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 120410416455883) (lf 15704342600) (lf 120410416455883) (lf 120410416455883)) (node (lf 974931) (lf 972870987395973132) (lf 974931) (lf 974931)) (node (lf 92368037412904) (lf 8781650087062056714310) (lf 92368037412904) (lf 92368037412904))))) (node (node (node (node (lf 1138823) (lf 837768496066019380) (lf 1138823) (lf 1138823)) (node (lf 127005875364007) (lf 810740298346299432) (lf 127005875364007) (lf 127005875364007)) (node (lf 100344827939109294114947084) (lf 112157703012428) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8121147447) (lf 1071975467966119948) (lf 8121147447) (lf 8121147447))) (node (node (lf 385055) (lf 119856096542810) (lf 385055) (lf 385055)) (node (lf 3288719399) (lf 8633895976193365557292) (lf 3288719399) (lf 3288719399)) (node (lf 14698569875) (lf 128650914431082) (lf 14698569875) (lf 14698569875)) (node (lf 3260709) (lf 118759067353110) (lf 3260709) (lf 3260709))) (node (node (lf 99516339658901) (lf 963853888912949272) (lf 99516339658901) (lf 99516339658901)) (node (lf 105015642841255) (lf 12080185396) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332690001999) (lf 1044919785072312328) (lf 53332690001999) (lf 53332690001999)) (node (lf 3473749) (lf 8781541979780278698016) (lf 3473749) (lf 3473749))) (node (node (lf 88521223348365) (lf 819740900531290140) (lf 88521223348365) (lf 88521223348365)) (node (lf 15235326147) (lf 1053944574500208698) (lf 15235326147) (lf 15235326147)) (node (lf 1925227) (lf 5682263784414951669772) (lf 1925227) (lf 1925227)) (node (lf 819738704125280280) (lf 972885283463266352) (lf 819738704125280280) (lf 819738704125280280)))) (node (node (node (lf 319495) (lf 954863185621057590) (lf 319495) (lf 319495)) (node (lf 3288670217) (lf 918826688061177896) (lf 3288670217) (lf 3288670217)) (node (lf 7449747535) (lf 981901274516242516) (lf 7449747535) (lf 7449747535)) (node (lf 893021) (lf 7674566191972782178324) (lf 893021) (lf 893021))) (node (node (lf 1695903) (lf 983047) (lf 1695903) (lf 1695903)) (node (lf 12819226791) (lf 7822338316140471222316) (lf 12819226791) (lf 12819226791)) (node (lf 1761367) (lf 792727000757698602) (lf 1761367) (lf 1761367)) (node (lf 3260721) (lf 118761215098902) (lf 3260721) (lf 3260721))) (node (node (lf 84023517546408279781031942) (lf 963853891194765336) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8120508441) (lf 981883682330198068) (lf 8120508441) (lf 8120508441)) (node (lf 1585320401457348640) (lf 7453223270889304653832) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3440993) (lf 972870989006585892) (lf 3440993) (lf 3440993))) (node (node (lf 6375858207) (lf 8043699236229295472668) (lf 6375858207) (lf 6375858207)) (node (lf 1630279) (lf 102262635233338) (lf 1630279) (lf 1630279)) (node (lf 7315742797) (lf 765688905285681164) (lf 7315742797) (lf 7315742797)) (node (lf 819740903148535836) (lf 1044943977952362558) (lf 819740903148535836) (lf 819740903148535836)))) (node (node (node (lf 83572548509830) (lf 102263641669690) (lf 83572548509830) (lf 83572548509830)) (node (lf 1044931881915941000) (lf 954855487496159272) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 16040845519) (lf 981902374027870294) (lf 16040845519) (lf 16040845519)) (node (lf 3326217) (lf 8781532965983954173972) (lf 3326217) (lf 3326217))) (node (node (lf 11879456909) (lf 756688307798474776) (lf 11879456909) (lf 11879456909)) (node (lf 11879686313) (lf 8486484153190006341676) (lf 11879686313) (lf 11879686313)) (node (lf 1108007568553951430) (lf 5682227753418909384712) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3162431) (lf 7674638252865355120666) (lf 3162431) (lf 3162431))) (node (node (lf 118757994471572) (lf 6641584557038233780252) (lf 118757994471572) (lf 118757994471572)) (node (lf 104466155454618) (lf 963870381587365942) (lf 104466155454618) (lf 104466155454618)) (node (lf 15571108004) (lf 7231916385199915925512) (lf 15571108004) (lf 15571108004)) (node (lf 3342703) (lf 1044939578295173158) (lf 3342703) (lf 3342703))) (node (node (lf 88521223381137) (lf 981870487116922908) (lf 88521223381137) (lf 88521223381137)) (node (lf 40136939708425) (lf 116556286296136) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407344877742) (lf 7453205258689818394636) (lf 131407344877742) (lf 131407344877742)) (node (lf 819747500218302504) (lf 1071975471724216388) (lf 819747500218302504) (lf 819747500218302504)))) (node (node (node (lf 81000834017446539126980612) (lf 1105992) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 24741897609229) (lf 6715425585324827770924) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912791199888) (lf 126458467762266) (lf 114912791199888) (lf 114912791199888)) (node (lf 3277079) (lf 936836688792256534) (lf 3277079) (lf 3277079))) (node (node (lf 12013756563) (lf 7527082313574408159256) (lf 12013756563) (lf 12013756563)) (node (lf 1482805) (lf 7822239241346715402292) (lf 1482805) (lf 1482805)) (node (lf 122060489244826) (lf 747672307484508168) (lf 122060489244826) (lf 122060489244826)) (node (lf 3490121) (lf 7305703374689027883040) (lf 3490121) (lf 3490121))) (node (node (lf 6862900449933387776138) (lf 774704904257503260) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819325087) (lf 116560447045686) (lf 12819325087) (lf 12819325087)) (node (lf 135805324288167) (lf 972886380290555912) (lf 135805324288167) (lf 135805324288167)) (node (lf 3219847) (lf 7305703380186586021930) (lf 3219847) (lf 3219847))) (node (node (lf 11611218085) (lf 6641602578033813061672) (lf 11611218085) (lf 11611218085)) (node (lf 129207314784459) (lf 8043735291414593568844) (lf 129207314784459) (lf 129207314784459)) (node (lf 811091) (lf 7674638245168773726220) (lf 811091) (lf 811091)) (node (lf 11274616843) (lf 1044949476315889738) (lf 11274616843) (lf 11274616843))))) (node (node (node (node (lf 1597579) (lf 981883684142137396) (lf 1597579) (lf 1597579)) (node (lf 8486322024707362447494) (lf 819747495990444072) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 114912724082829) (lf 1035940072535146572) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577781975) (lf 792714901499068436) (lf 16577781975) (lf 16577781975))) (node (node (lf 1187979) (lf 1106016) (lf 1187979) (lf 1187979)) (node (lf 4228243499) (lf 7527109346167288709164) (lf 4228243499) (lf 4228243499)) (node (lf 12544308438262509879364) (lf 74775045259272) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 3260711) (lf 127556100014102) (lf 3260711) (lf 3260711))) (node (node (lf 810733705035423890) (lf 83570937364504) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 135252682399922) (lf 8633995059783214399540) (lf 135252682399922) (lf 135252682399922)) (node (lf 12913148743045081579550) (lf 7010483398720960593928) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3424599) (lf 1044949473497317408) (lf 3424599) (lf 3424599))) (node (node (lf 86321998758028) (lf 100066027552796) (lf 86321998758028) (lf 86321998758028)) (node (lf 14161633475) (lf 7822338323837052616762) (lf 14161633475) (lf 14161633475)) (node (lf 109412288176133265261609002) (lf 6272559594774731063308) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 954846693215076376) (lf 972891880533131312) (lf 954846693215076376) (lf 954846693215076376)))) (node (node (node (lf 1630343) (lf 981884783385329718) (lf 1630343) (lf 1630343)) (node (lf 128104447402149) (lf 1053934678895558696) (lf 128104447402149) (lf 128104447402149)) (node (lf 6375989319) (lf 116555749523540) (lf 6375989319) (lf 6375989319)) (node (lf 3187075) (lf 972867689397911572) (lf 3187075) (lf 3187075))) (node (node (lf 1140957193) (lf 6198808653873847435288) (lf 1140957193) (lf 1140957193)) (node (lf 1450033) (lf 918828889500385324) (lf 1450033) (lf 1450033)) (node (lf 122610110882003) (lf 118760544362566) (lf 122610110882003) (lf 122610110882003)) (node (lf 3424565) (lf 122060286967830) (lf 3424565) (lf 3424565))) (node (node (lf 18143619768329) (lf 1053925882802733080) (lf 18143619768329) (lf 18143619768329)) (node (lf 1405189057927249944) (lf 98964100350004) (lf 1405189057927249944) (lf 1405189057927249944)) (node (lf 7181492323) (lf 6272640657369000624136) (lf 7181492323) (lf 7181492323)) (node (lf 3359079) (lf 972888581192892452) (lf 3359079) (lf 3359079))) (node (node (lf 12819095707) (lf 112160655638556) (lf 12819095707) (lf 12819095707)) (node (lf 98531217821735768226848774) (lf 12483166266) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7315497005) (lf 909804095509020684) (lf 7315497005) (lf 7315497005)) (node (lf 954848891969896476) (lf 8781587032269226901566) (lf 954848891969896476) (lf 954848891969896476)))) (node (node (node (lf 221195) (lf 102263910432826) (lf 221195) (lf 221195)) (node (lf 102816082665643) (lf 963862687287787560) (lf 102816082665643) (lf 102816082665643)) (node (lf 62128917192783) (lf 1035945569556414550) (lf 62128917192783) (lf 62128917192783)) (node (lf 3260685) (lf 7674755343157132083220) (lf 3260685) (lf 3260685))) (node (node (lf 14026940553) (lf 6715389545532692463640) (lf 14026940553) (lf 14026940553)) (node (lf 797232803100295312) (lf 1053936877919010860) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 119311374647448) (lf 7453115184498247565320) (lf 119311374647448) (lf 119311374647448)) (node (lf 3350935) (lf 972886381498515482) (lf 3350935) (lf 3350935))) (node (node (lf 1269787) (lf 7822176177757792567324) (lf 1269787) (lf 1269787)) (node (lf 4094124077) (lf 100063611781174) (lf 4094124077) (lf 4094124077)) (node (lf 1892455) (lf 1044931879700398088) (lf 1892455) (lf 1892455)) (node (lf 3457393) (lf 7674737338654227218470) (lf 3457393) (lf 3457393))) (node (node (lf 725166411895472272) (lf 119857237147676) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 1477224663142154248) (lf 119854284357704) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 62129856716849) (lf 6125057699778824273932) (lf 62129856716849) (lf 62129856716849)) (node (lf 92368305455144) (lf 8191264204709729747014) (lf 92368305455144) (lf 92368305455144)))) (node (node (node (lf 112711552966797) (lf 112159515148364) (lf 112711552966797) (lf 112711552966797)) (node (lf 90673421238059478307602444) (lf 7822230229749414133804) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5839167571) (lf 14630715482) (lf 5839167571) (lf 5839167571)) (node (lf 3195163) (lf 1071944679626637334) (lf 3195163) (lf 3195163))) (node (node (lf 29139004497941) (lf 98966247473176) (lf 29139004497941) (lf 29139004497941)) (node (lf 33538661720085) (lf 819754096281436212) (lf 33538661720085) (lf 33538661720085)) (node (lf 6510321755) (lf 909801896485765128) (lf 6510321755) (lf 6510321755)) (node (lf 3342667) (lf 7305766425083811184672) (lf 3342667) (lf 3342667))) (node (node (lf 8043618172539877081226) (lf 774704905868115996) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819243169) (lf 981884780768084022) (lf 12819243169) (lf 12819243169)) (node (lf 135805726941383) (lf 972888579313844232) (lf 135805726941383) (lf 135805726941383)) (node (lf 3441021) (lf 7674737340853250474026) (lf 3441021) (lf 3441021))) (node (node (lf 1368103) (lf 7822194198753371848744) (lf 1368103) (lf 1368103)) (node (lf 129207314768067) (lf 954875279242330188) (lf 129207314768067) (lf 129207314768067)) (node (lf 2023635) (lf 972885281047347212) (lf 2023635) (lf 2023635)) (node (lf 837764098019508268) (lf 999917878491463760) (lf 837764098019508268) (lf 837764098019508268)))))))
set_option maxRecDepth 524288 in
private def p34045 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdc21e9c03f07a544ce1169132a2df43b436c516d8a5614b48b5c48f09f51b7639786dca267032489946a186261a8237fc6df0dfd04ee075813b025d45a603381c122c1016601d8058a2cf115c8a8466981b6436a04ec669013945960729163888e02ea8b0c0e50d33112405d46758d3201da333c24d00b1198e019809d0066198c33387750ece193c33a804922c204ba236c5df08d94586111830d0431457e030910aa2bb1b9c32746478066018c3239144a23f00f488f515ba246073a89ec38d227943a6874809ca17f0a7485f515981ca45528abc6e90df71ddc37d515580d20aa405d440580d610128a9c22f0066027433187750c9e01340029134a1d7027487581308dd7027433186670eea1d9c32786eb0096001c1dd440980d610228a8c03d055602ea8a6c1af00be45328a7c3150d414536077914b862a442a8a4c5c317dd45162188033071a45128a3c033228b0f641de5141a28202728a1c70b08d945063338651009919b6336809ca27f00cc09f8130a27b166c1f5513b8ca21c3289cc2710595449609f9124a26f198c04e5135a1820822899c1430d4144ae895809ca26300cc1148029009144be32886b4a25b04fc063822d052e1a82865c1a306dd1a8601990f70e5e1a84103800f000a432a87bc0330caa19e487b50e9a1d20832895c6690db71d4c36d50cd813a43340e750d7a1da1a02320c015013a435c32046e58ece1b92378c6df0de11a6634c809c8ccb199404e510fa21e0732894c6510cb9449e077812e89d713fc242851509d541c601e90708da31df436851258066031c0d381cd025e448e876868ea24300ec06e8058a23f15e41e8408180ca035c1438080a23b07640cd511b8c7a1dac3be877a8c9b193438c507185560862391c77d0e451db63b7876c8cd719ac04e47138efa1c4a353c6a720e20b2a88cc1bf06f9015e01d8056a22f112c05d511588ae14aa889c7750d4d44460f28563041d1a763b3869ca21f1a3c328c7670ca1443609f81cca21700d404e90eb026d442635882d08d9f1e1c3675107816e0df232dc7770cb540ae2fd863d20561d9287fc061006e079487f825d0d361aa63bb86a8a1d343a434e50e1806e43fa34cc6630eea1962324c0650101191e378809d0c9219b231fc6990d4218fc323864f0dde4382882c66701394386870804ca20702741de866722031d9c37550ff83ca082202bc13900ad43f61c684b9078143ee0a190baa1f303bc8734645806a032411b8143013a198c333863f0c8a193c33a90f78092000c09750e5a1ca027287ac0730596196c3bb86b2a1e701ac878c445017543be875809ca1cf439c04e50ed8ece19d2875c67521d31d9c33350e78cd2418c09750e58cd6438e16786b98c8e1ae2870c007077919c63ba8670a1bf00d401480c7027e42ee024809d2176193a863d0c70d3143760d6812ea1b700ec02b50d98eea1a6202ac03b00a919fe3bb867e8dcf1dd437350d78eee199286ac0cd21a1434e34c87750d1543460e690cf813a433685d868a82f7019c0bd46778cee1d4c34f50cb825e0124864c671218f1dd432750c58c8e1a823a3c77d0e8d430e06781cca1831a8404e86470cd542fe0f28206a17b027435890bb8eea198a85cc0a506f942de01e82b70431016e01d805a8ebf00f415b821a8c97192c3af50b588b61092859c1f9060905fe033817ea107119c841464d8c9a1dca858c05302b542be03d842ca15b184c3135095a12a1b3a35ec77d0d7942ae08b90a8897718641dc84baa1530ba418350a7822e42961758306a14714d4389877d0e69428608c819aa13f121c26c905b823212ba35fc63d20b61afa84ec2eb2137046c18347158ede1c5284cc0f70c1119f6326867ca12f1c44390c7870e4142563c387688e3b1e1c38e509384d20d62848c76f0d7d423e15a8268a11b076c03d819c897b187409684bca1170acc1335089856209a2843c3b3084942161fb8424a107189c29a847b8eda1dbc39b447188e2029c23d50818c1a11fc24f507f80420ed283ec35706b641ee03482b304d141e601d80dd048e015283bc03b0496016a26ac39909a941d6035844d07321022839c69920e31dd4358506f8146029c295506d8eea1b5a835c0a7016e077a834c03f079a187c1e550678076036c0a68056a0cb1bb4831c7530ced41861e6856b0aea182282fc2eb0609417605680b30045416e3b7877ea0b300fc22683caa0af115c05d50558bfa180c2685053837a149a828c021072a0e5c09283030c11413e06d803b02a6015a826c14f09c5412e2248478a09300ec06e824700b1411e01d824b00b1411615785dc89ab01ac2268400899f13542ff84cea087112423c80a30a5541060de81dea07f1344267861f207940d60358393206940f62238529807e0e441e645258a5202dc292503b888e11e281cc03b01be016281bc1bd089214aa81ac41d088a1002819c447079540c62488493004540be281862b07ca16dc816c4e90c7a1c84815c7870ef11abe31e86af0ec21e02814c2150641409e30385ff037e0c7a812c5832035408e07a80f90335408607c8178a03f122c2468022a03b40742dc8a6d03f22d1280ed01d150e07e4503501d83ee07ec50c501b8562088280cc4ff0c56145424284e8a02f118480850158b76142420a46278c16189a809c46308ce3062808c3b907b9) (ReplayFast.packedGroup 6 0xa42923c41f08e149163b2864b0bc9490e210924187260ed291fc6050ab548f638c877ea4771224257523985d60d6a91bc489096548d60fd8308a4670ecc25952318c46135a917c2e9243d48b60fc830aa4571d943a585a0a453180c2aa83950769489e24384aea44b05c4911c3f709f548861d9855aa43f188c18f521d83f6417a90dc5430b5548661fb84f4a42f1cd429a52158c461364268521382e213da908d20509021c96392920f8e2a1282906c5450045482e3a28778a413128424f80fd074a068421681c708b614ea903c48909e9481628091f0a4071b3c343520184c616b28ffc5430aad47f688d8626a3f7098c1aa51f98e0e1c9a8fbc2eb06a947d6172834aa3e7018c02e91f28e931db43a451f388ca105a8f8c48109d944661598351223147be01b86ef22024314882800b041147b6031843d0e791ba684680bb00ca067232dc65b0dd137de06580bf019237da8f5c3bd22bb45740264df185360a9c6f851e988a606e426484ef0a4d479e0de80e30d31479601a84b90eea419409b51e3805a00d406091e1027619663388658a3c3062403951df85320daa8eec5470b55476e14c912aa3b300ac1eb83bd23af457402551d59f360f5c7cb51d38a42123c27a51d189de40828e7c311025d473607b82eb02ed46e606e91b8a39706cc18a812ea39303c40dc819102ed01de0628031082601da8e3c17702f603e427a4fdf85be02e423a4fdb9fbe10d421f8fda9fbf3fd42198fdea38b0c548be51c3873a0e6c3045127862a449c33b82068e5b1094042451d8e5a14728e0c22f217d46fe87e83b4a37b111c1e6436f8d3e1b6c1b751bb890e12b28dcc24d00b146de24084e8a18f078489890c7040d46d622a83cca3670ba418251b184920b7a8d7c5430aa946b636e836e8d2f1b2c34b51ab89fe190a8d4c343035e058a8d3c3770175197e32f8072a34b0ab40e191608cbb070c32e51a38242049c0798304a34317742ed919f8a8e16c28cec0dd21b5466e34581cca0af115c8bf466f87220f2a32ec2bb20ad042603981090cde19728ccc5470b19465e18990dd232b19dc106513b830a0732235d13b08d5464e224852ca26f44dc85f5191862643728c7c2e5068946362098074a317111c23951898d9e1de28c3c39109860f2a8c2c3910769460e39e866d0c9e1bc402680070775460625c8136a2871cf48a1517f857617728b2c4b70a4d45361c883d2a28f1154294513f8bbe0b4289ec389077944de34f86cb067144d685f867721b944b60698058a223069432fc65f0d220732353c06104e21a9a87fc14700911a9e0f186a6a1fb0e5c1ca8608a1eb012486490dca1d3036c0a68054a1bf1dfc39d8534a02b030c017827920294186384877e864704fc86e431b863618041914663807a198a353c2950d4d405602e90f48ceb017433a4787806e44d23c2c03721d11e0e01f90608c8f10e4323463f807218fa3c0c1a721bd1df6031913c8ef70a8c8a64777807244423bac43b21f904ee0d3813a8ccf00fc333476f807e45923b3c1a7227d1d860d3912c8eaf10cc8a34755853a43fa026c033009901260198048809f00cc027404b8066012a028c03300a1168631485a08b3f18a42cf459d8c521672274c62b09d1058e02f8162840f00dc103407780ba01da12ec06104b9059602f816482cf017c0b343bd80720ef2039c05d00e50fa603183e8877700e41dd43c180720f021dfc039077d082e01b820a841f00dc1074209806e0822106c037041904de01a8136826300d40984133806a04ca09ac035026904be01a812e87cf018c1f3407580ba01d23a9c46520290c0630783008947183425144a58c1a1292250c60d09410fae03183ea868b18b41a244ed8c5613b21a5c62d06950d263168348868f18b41a3449f8c1a127a38fc76f0e3d1d3e3be877a8e071df438146ad8efa1ab200ac76700291b263b386c88cdf1d9c337473d8eea44da37cc7750e9d1b863ba86f88dab1b8436a46c38dc21b0a344c6e10d111cee39e873a8e531cf439447198e7a1c62384c73d0e111bde39e86f68e971d843a547438ec21d0a383c7610e0d1bd63b086f48bf71e1c2fd47458f0e1d1239fc7870e7d1b7e36f87568e631b7c398470f8dbe1c3a397c72f0ea91b3639786cc8e5b1d4c39646cb8ea61b2a348c7530d211a563bb86948c7b1e1431e477f8f0618f23bdc77b0c791de63bc863c8ecb1e0431e46438efe18f22fdc7650bf500563218014a21f031c019910ea2fb0d0c0d7829f06d542fe01b90bea1bb03bc01a90dca23f111c88f44eb8c5613aa847c069211d42260349088a11701a48455033807e40ca8bdc0e320951006035840081130194044408580ca0212812c03d2049086601e8218880701ac201440780d6101a110c03d0441087601e821c843700f410d421f807a087a136c06904d909a6034826884cf01a4133426b80d209aa1e6c03f0799020e0328082810f0194043502180ce40820bcc06702f105de033817682fb019c0be43cf807e0f3a1e8c03f07a10f2e01f83caa0b30e6482c517981be411a80dc03d203545de06990daa2eb15141d1510fa21e01228b9c54b00451b5e32787750dae0dba71ac5430b61375e6eb8185030636a26ebcdd7030e38d28b8c299019a0b2a353c6a704b9448e0d7912722460732893c1af006e0c54893512ba256)) (q (ReplayFast.packedGroup 6 0xc8273bc03b1cee34040a08d249cef05240a18e76a5a300fc01e92cf8a821632399c71d0e654b2e05980a108f14b2632986ed07b20eec003804aa58f169c2d48586a3bf06a48ef52b7852e1e1a350c1430d414ace31f8208a56307848cfc2a504111bf600d801f203e12c2372c6e50df9462682e83cca1a315e494a506188423b661c984009dab06a486844ef89de05fa763c4e702cd3a360d680ef026d3a2e0d980eb027a473a717c3a10c111aae050809f0d530e4c01145c9853a083a164c1b3026d0b0e1f791d284bb00e42b180630b36079412e878704121d5435182c70dbe172212ec2c304ba1aac35486df0cca0b242e442c3858a0b0c71785c88e4f1d2c3934e6f8b7e1052736c4871c3b188c3044dc18c46123c27a924b09ad36ee0dd9272912f0d9c44b4db7810a0672459c3f70855228e92085549143150c13085ac912f16fc03888878eca1c1c20d48818c46133242ac3f10851213628490610ea5211e2e1853f0b39211603f828c908301ac034919e907b06343d192b7109a1fc419288288f8f0194034828e8f47019403481fb051d1b56032806703b2066223bc74f0be612820c6c18d10c90b9e28a87a2831b063436a82e7068a4b0444b880d00ca019c23b87c7033e046408e87ad064e20a223bc16108ed0d16056809f00d6019495842e7831a20341af889d0daa0b9c31688870c1a141c41e88b30b7a210445588b3113a02b404f847900d20d142338874908301ac03485b10a7a151c815861b114520f6035806708fa120427d8896868b0b9c12d834506223a2a41cc3690689205623185e0902301ac03384f88f731ee46e0840d1b751ee620784111d491e8e0968e7b029234123cfc46521bd1e3693a85368dab21340c6c18d11410d2e2d785b10a8e17720c6c81100ca019c0c6834b0daa1e34956818d0f951e661f290188f1b1e64197878c8f330194033819f023a0cbc19487948dab0d2c3e586890daa141c197879e8dab1a2495592c7038e4b2438c873b0a6e144c035806500ce0cbc0cf84f901fa128424087a28d13019403392ac86970d7c305862d25661ee41a588390a0e1dfc38c873b00ca019c34481c703391a2628385370a26141c035806500ce067c27c80fd258621021a5c06500ce06740cf81d9023a1e6419a8814831b20441af860b0c5a142c36a834b256620e431e877925821a24390884102c213ac41e88450a160604054809f00ce1e640ef81c9031a04f4736484580ca01a403384d91b9a3b5413a82771db23b3c1c2904902b50d2e40886d50a16182c054809f00ca01a43ec884506962202422c32f065a0ca442288210f4e1fa408d922c908b142c30580a9013e0194034834a8fb301ac0348e348dab1b54408434b86be18b42dc918906951b5628592c90e32126c0c0806b003a01a40338e350daa0bdc0828125094211f419484fb108d1b5636a832d10a91b5603580691c6a142c1af860b0c5a1b543ec86170c4e1dac404874e8fb3182c3ec92b30b261d3c422876b21591b5628592c90e320d7c305862d259618f436a8db70fb2205491681f901fa0c142528605074a15626dbc0690a16182c054809f00ca3b1c1a5c2e703020d7c12d834506960c446db8e8d030a061c7378e1d029e077a763c06b00d238d441087e91d8e07e4966c60506094b2e03580691c6a2022964c35f0c1618b43b9877f2566185c3134ec780d601a42d887e9104207e42ab4e2f8e5e19aa714c63d0d12063a6e7c0691d8e373c0c281871c5d373e763806500d2367c0c18dce908f01a403387b910722104423881502c2041412d8e28a58f1e7c1978838a58b0f9427452c389021282960c06b00ce4afa38dc6c30e354afe24484faa57b009402445698ad2182295dc7650c96178223bc8b3113a02b404f806500ce21fc23b846500e2372a763c06500d2019c6e38ec7031238a2905d20b0b3d0d16316835f0689202695d88a90b7a202295dc5b50b72202a95cc1f5051d4ade95b881506661f6295bc329065a1f5295ac6cd0ca94ace03580690b7238d442352b188f210a2957c06b00ce45aa956c1d903394aae032806703394aa632684a0a54f0194033819ea54b02b404f8478a41f483c32152a3a47a127a950c1871bb54a7e158821aa53b4324097529b855608ec10d5299890e12b426884d308a614a21a2c5b904b61de43678344a52f018414a866aa52b08fc10d515788720e341e0915707d54a4e1ca848707694a4621e838d0ac60f02947c0ef21d54a36031843b0e794a2e0df835102ed4a2607081bb01754a1e07081bd01754a1622a83d0a5030aa414082669ea30084937901f0241357e9408d5f045e3d42941c0db00a94a0611582371a9949fe2479212a4fb49cc05d806706b549ee207840d1b49475e8eb83baa4f300fc267527781c603546d5515d88660f648ae83bea253160c1104073a25201ca93ac73b0efd49ce03482b3017549c607580ef1b2d43ae01a90ea82c706b40b190d7026149be2a4926d8c421822935c0a7014a176a934c2db00fa0a32933c29503c609c412e52658986114c1e8524b889a492a877c1a721de04d2931c3512115498606b8084a4bf0dcc1778354a4bb01fc0d0525b88ae411292ccb0f06c62ab292bc3111d09495623f84a0a4a7045c183525181e205da927c6030aa9493624484aca4970e641e6524980fe) (ReplayFast.packedGroup 6 0x141c6055419817209a2a0bc3331415505608088fea8274bf46ce45658ee21d0c2b245fb85c6186c2fd541186522dca9c3c171270e13dc303907b06ad503e3108320a547183495153758c1a4dd43bf540da4be0dcca0445f98bf20c02a05c62309a14dd638c9374a81342249bb540786522ddaa02c329171d38be1cf8e2ea8070ca454854018b7216dc53e53ff85c60c029fec2ef06e60d5a9fdc62126ed4fe62ff84f684fb1abc13e49b5a7f24fec4da850913854fee285851117f14fe628685070a1e26e29fbc1f705154fd624b817509ed4fce1948994a7e348f425253ef85de49ba9f6c399089a100a9f5c60706ad4fa62228478a7cf029413653e586c226129f1c113004548ae4238749215917b630586292456190c2f693e18eda189a9efc329066628a29eec61716f94f6e47f832f16014f662048445085914de08780fa88f714dc23d8626a42f1c8c90b53d78042048a9eac33711fd4f4e8568b42a7a30ccc52d53c780364f1a9e7c2d705214f362488022a79715542ad81f70b294f260b4819ca78f02cc20452098ed61dcc389873b241117de23c80e3033917a615a826c8bcf17dc2f385e90b421c9c27645f78ef248ac39085f6a78b0e841c985548bf317e425053c381c611e29e0c71505fa12829dfc46724e94ef616b81f705214eee15186a09197041408188caa773008c17992058926182284bc481240a425c24f53b782aa138a9dacc7f192a2fd463683b90a2a3f9a9d9c493246147d61ae91f4a7630b6c14853af8b86311a9d6c3b90ac94eae3b693a98c4e185459953a78c16183459549a386ba0d944d150ef806a43ba9d2c281070d48ae314922aa747263c1b08b0aa7430cb4479539f86520cd419988cea73b01640aa539b856209b2462c0f1024922160828837910a0ca441b48bf917e0cb44625203a406063a9ccc2b50bb54e5e30b8b00961318b43148b08a60718a45a4425d852a097244bc511112d013e1eb804ea593032c96446a1845e1a8289fc0d1227d4576065915ca533136494c51e5836a4792893c2a3224d44ce14b91328c8f032c3234fc788b63f1a87fc02721fd46369818fe89d8f06c476340c5818a46328c5c0e523154a261569288a72b06f4296416381de058a8d8c0e52361478601691e0a39f06cc8e751f38b7647ca3bec4390ef91dde15087768eeb00e43ba5393847a07f299fc1c1267d4ca60e0932880eb00b403a48478b6a211a894c2b922514e462839254827700d409d466781ba199a277c1c109dd4e3e2b6933aa3a307048e8508f8b4a423a9c6c2b104cd3df67bf8f7d07ae35429c1d38301094e2e2b192b28bef17dc276538982e213e29c3c171270b13dc303835aa7070294134538188ae4dfe15a80baa30f114c8c3537d88ca14d29bdc60f0c5a0d743b2537982e24d329bbc2ef06394dd60819254a6e70aac10f46eb8dd6000400691d6a6e30c4c9af536f8c0a16329b6c0c92565013e1c4802b045e0c4c027864f0dce43641de809b04194dae864804aa6d3181c190536785d60d5a9b2c23b20e14d8e1389170a6c3114415a85a70bb14ace67692b2809f050c027535f83c2089c103535d88ae4a860e1852a8b9307942e44ecb86ca0d9c544418383064a847654cf19c36340c09e8cf0a6b7186430a8c949f8f0f647e35149a2922fa29acc6210a82161a9abc35b050241f2980cd8d26023fa29aac623064101ce012807289df03e427753538cee04d29a8c1e10546081a9a7c0d301054d3624484f6a69707049285349a1fa008a9a3c39120654d1648588ff0652254a9a1c571236901ce05f807300914d060a480c700914cfe22784f10a55175e2a583f50b5517562ea80b90bad4cf6131828aa677090c155821aa673435c0b353378d2a1a6a712ccf10286389299ac6b90595467e2b1919ea6274c4c1eb83d91d494cce1ea8d84a6631404997c481093d4cb623e84d6a5fb078497e5275a4ea14ea995c4e50a4d4ca62788178a64f069c06690ea8cbf030432f4dcd893218220c1c18903063732992c03f099e02cc057923b0a554c8e0da9321897204c27e3cfc707b63f9298fc1b30b1d01d60c480c100e94c762aa931b8c0612ca98cc4e309c24c5e24384b2a62b348469283d51a454c4e01d8cfb26230f54680530f862a1d82986c61f09ad4c2e01f86030bfa135a326c64d0c4d4bce97983dca613181c30084d6a60f0ea4326849ea60b032411682970e7a43ac327800300914c0e1eb8fd4a6030f6480052ff83ca1e1a870c29d21c1431e11490c6a533188c94c46b38d2a1aca97ec225256d4b0e6be841119c13c1e28092c29e0b3c141ec8f06a5f71dac38984a4a5f31bb48809063220a002409852f78a82155a97ac6030bfa134a979c6f70ee54bc62ca92ef8a82156a8a7c6fb0d35163e151914e8b17163c2fe858aa5db069c6ca52eb8ce204ba974c48724654b9e1fb85aaa5cb0c5415190eea5c701fc216528f835a4a3a421d2e3108533b6009800523d533ae01f8ceb07b20f6c7294ceb807e00ec67683d519d54b6e01d92daa5c7119c42452e187b236423d2c7a508ce1ea28ecc38923b14b7e01f848709a54b7601d8d8aa5b7386c96d814519cf050467352db9c3600ec674ccf3027a33a270dc149028e050c70d52d9841e19dc09b47338e6612f296bc3e5082d4b560fd923fa47e0c12969c03d05d2))) (q (q (ReplayFast.packedGroup 6 0x51a60ec81a128d202129ecd48927b2522c27084aca917181c245907d032a423aa44c11903b212cc0d0860300f648842aa904702a92c7e2df8b1ea90f142427f8b1aa8ff0d5c1ac806928a951c6033806906b151bea2a802302da41f2a34c0d302a951561798022a86b41d426b4c798c5618a463c4b658a1213fc5b253d9a63212d2847d3d9085540be2158b7d81b211e2423c2a904d1105e1aa908f0c1101be037848925824de40b8851309f6113ca0c852d096e427c7f984b3022641f41778847082e2df44a9441785fa0f8c96093fb00460fcc8178629082e18ec1b18af1156a2a749ffc6172105105ea2b8509082d4fee19488508f3f14243cf508790960c9c3d5502f86520cd44834ff3876639be1c9840298270ca4a1a4847928a0cd4646406f80de0bf6a2a85b90b6a2bc2037d3fb00de0bf41d9943318fe183c574862b07660e943b28707193630b45798bf507ca12f62308e6e85fb01bc17e943318fe2ba4315860f0eca1d2c64d84bd185a0f9464e8c6d108e427c64a8953281a2df61938b92897b18ac3bc87210c861c7c28a9019090a13ac3c683e502be071c9fe819b16de046425e892885fb01bc5be8c7f05fa2ba61b18af285fb13fc315842b00ca183c31e877f0d861ceca3f8515117231b49f1947125d248845c980fd03ce4ffa037cb7d15d2421c1d9847100de0d8c5788add158611941f28ff309560bf472f406f876650cc1d286290c1e06043b2877f0dea1c1c39d902f15ba304c63e8be317be49d420d8535248a0f840d5806f058a0cd4887502f8c1e18a43b2870707660e94817946f07ca213420a846117e5421e5749087286651a41b18af115ba2b0c23283e528da2b5484f9485866a23c2a36c515242e4062a34c6290c1e190c3b69469215a31dca069466a8d318a4817946f07ca51a420bc60f0eca1c1c17b946d08ca49d420b81c700da068408c9483866a4d12a37cc09213e515e19a8928a05f18a430787790e4214542758485205e057c19493fd16dd421e5be842b210e0d8c40794712055421e5be842b28ae421c57486290c1e0bdc321876d00f651bc0598478a8df01949f194712442155485691fd0c2e51baa2bc4ff113251c4a334ae98c1e517463d8aed09fe0d8c321877f0eda1cec57483b328ad2ba663d84ff28ba183c57683630efe1cec321876d16fa2ba4a2bcc271932119427f90ad0a6a323c28a86270a82319ca16945095d322b4215947128092afe57485b70b7216d455f50f9806a43e25efc46508c22f7aa1ed43d28ad5206a4085b70b722b02a40caeb0b7e3092a3fd08708b614d2a3ec5b90b6a2a62a3dc33511c951e62308ff4a8430464a1054778c4208542a085930b114fee3078c8715ca31d431483630b724fec1d283b32866306c5f3876507ca1c1c737846319154fee6468c8715ca16e41b1862918ea2df43078c8b28ee50cc60d876507ca1d2c4238c8306520ccc5c393fb14d551de44f842b28e2517aa3ac37326ed4f8e301854527c612caa39c44b08f151c603293fd032a51ae80f84b2a8d34ff492f815f04b2179a570c5b50b722b82a32c26905520e1aa30c2f30c11514e2c68589289b11541e54b7d80d62df4227933f0a56506605a81c321252df617b8b7ca61b2df49c38acd18462df462185b906c618a430783e318a230ec62984ff0eca1de43a58721108e40646238c330a82187ca0383e305de182423e945296fb2df49bc8af3283240aa5becc2328c251942dc836326f218a430783e328d61d9431e87790e961b0c3908b7d203251a25bed37920ea0f8ca368847289a101c1cf8393096604645be832726892df65be930d171151361d9944d0ab615540f3946f05c60c0419480fd25d231b2a37cb890b2607f2a36cb91193a31ac197909f12a151ae27f946998fe519e1948b80a8cb4de4a0c546396fe140c5b35461a6f25064646945f86522e1aa1ac3351209506692f943528321012a26c603289950d69e393fd24be05b413480a5017210241cf8479286950fe177943ea8130dcc92f8623281151763158c7aa8b7120490453c18c564f02a2cc46500e2105aa2bcc970b7a2baaa2ad45719315036310940c9847326c194944b171d2ba6a2a8c230b7e2ba2a2bc5bd15d951562dd85bd1579514e276815f27f9514630b8b8ea89f0dcc18d544d876612cc9e38605074241f420480f1016e1114a1a8178a897497c1b990890635512628584ff13b5511e1b1897aa88b1214274544386c625faa20c11909c150fea048354a87b16e4579543b93ba31cc28289e693bb13fc28589dca8732c742818b34a86f2cec27f8b40a86b01ac0118393085a065425949899312262c2828b34931313fc2858988a86750cc27f8509182550ce60d850318e950c62308534a85f046498e542d85de39b28fec60b23f950ae3098c20a853187c3045427967e142c4c849bda84e26f428489e6a84f14442858c18a847508c60d94258a2227a2a11c5090a1626fa5b8cb71163a14444c54b718a12142c4c349c396e213fc5b949c1938213fc28289c2938330d428589c0a83b143ca0e542183b20682983d42118f6326c6138c8f17de120498390aca84314042838c70a83f03f4180541d8a02141c4eb53c189024a8a382d3c10e0a105254ac32915292a4e1948a92a7f70dcc10a93faa0570ca454e42f985f240aaa0dc5010a1a) (ReplayFast.packedGroup 6 0x66c0cf80d501092fde609850909fe2fda609cbf90a0630d25e1c5ef25452b362a0926c92572f0c2848bd08f3318a4a2e44cd899a16dc2dc8aba899b30542df8ade89471514a3743ef875e156a173c5bd23f9005e1f793fd211a0b9c1a284a324fe123c161852309f60fcc00b8375017650b425ad3fb1171128e1a284a307de4ff4173806f096a164c3cc84cd074a0ebc00b8383033603f44958c79169d24ae49686270ed61c4ca4a933118e913361a284b5211a421c037855b182641f412486070c0251545669093070e02d405c81d9125614ac271907509992b361ba837701760fb4a1b47998f32314a25ad0870aaa0ebc83e801728aa0e0425a47998b262b3459644a3868a0fbc84382e703fa156c2ab83af0b2a187c251860720f9128ea3093d887df0b9c037806702e205a40b6879907de15541d7905d28de102429580a124f211e427184a30851107e0fe855687df05c4173806f0f320fbc20f83a52422164ca049043165a2d3c986876b0e264cc459d4acd925a183c313876b28220bf461d8acd0c5613fc1b1874ea4230fbc03382e70f32107c1d7816d28312c56233836314770b149224937866628ea13dc2c504f5107e0b880670ab607f41248c13070e51bc0c98b15126d0fbe033806f06e60e0420f83a5075e154c908859307de07fc9978b49169e24b49e98771169a2d0c3a185c30a7e159a997c37302e2410ea2d932f18f331e47f98c7f0902410a997c92d0c4e1dac3898329170e2e04283932e87df0fbc127545ba80e314aa0cc5950c3e4f62986d3970c4d484620f83af00ce0b9c2ca861f0f3205b49ec51f1866642be1948a2ca08750f457492a2883f0d3c1ba82e70f3205a40b8815f00ce01bca0c8593182651bc24886090c2242bc821943707c6107c8f88383034203f41f1837302e2057c98692110652189c5c38b810a0e516a908cff3242231faa1bd0af08560e8c03d9162a15f42bc21283ed01751e660b6816902e2019c2a2905d0f3251baa0cc1fd0ab547c65968b4f286e4f4c3b58b3b0e4647c2843c60520f93fce283850118e5005e1ac80171fe523ce63984811881128e0338195032605541f7c03b28dd0b9e173817100de4e1ca0c85130a5a0fbc2298457210e13ec1d2847d0bfe180c303835b211216449fe88f301fa128ca49948f2751128e6298c8d0a0e128c38987350a6a2fd42338c9ca9270ca45bb84a30e321dcc8568b88a91f1da45a18b1716661c7425d541981525062843c44907de1092479c06f05ce05c40cd819f11e6490c27d860707060d5a479c2e702e2067c03d819b254e0e0c495835907e63fca2f6c44f0a59108e23f92a285cf01bc2f684db05ce0ebca4b84230032524a211c3af292e108c03380a9015602b43744423875e51ba173c06f0bda136c1d792a7210e52649538b41261614949bc82e70706523c47942e79cce0684791842322ee05147ff82e708ce23d2a4cc373291e513a00bc067002e51faa4bc1d907060644091801928fd525628384a4a12f140484b54938076056c09154918076056a843d44b0bda0ebc84353c7a0023c942989008a10f01bc26d9379254e51bc7f980a101664f1c23c908708524b6c0c9838306b1523e01e908928cb51541aa53d98046417401e803f0162176c2c85087a8de421c1948796987313fc61c53b58a0e13fc61d537983b2055a93ec3cb0b152d1601d8158962b038c85745ed80de136c2f68b15004215142aa855b168a07f4091823f289e23ce2928b412616399c7b68ebf027a0c4c4794c2389fe485a609c0a126f124de49593d9085923c61b9946524bd17b62928b45162a00842a2855b0aaa07f411f944f049609242c9806f0246007c60984db11e2074c0ed8383125641d42f693b4925710ac212819308f202e484945ed8a8a15542ad81fd0b261754124823f0036007c29283e3261a308c1f6850701760af412c833512a216d42f683630652237a478d44f0baa006c0d0819b070e33c403d815f02d2523c1ba927d07da109422d892b11e224b630b8613171124ae49d89371262140490b48f18c4e1dac391894d0c5224ac28382fd11e20d8c8fe492b925613ac4964c13968a2c542a285550ab607f411f944f18263232a47c01b003e05a41a78353070e0af40ed819301760fb4215537981664f1c23c84249fe709a4058946e968b01bc26d81d9162a15142aa855b03fa092c0ad4b15a11e019403d8b15084a11e4059946e962b423c03293c728dd12d601d803d04a901be5a284b500de12249bc817109f6113c7f9406f80de12d41d883b3080e2d3c58a909f28124f6a58acb4f08e214945a0948726162c54588853527561cda588c46508ce2c4290bc4eb0a2a485aa45c53f0b86167aa20c61723f90b9e5978b3711f60b9c57e53ff895a510425944b580de12d424492c126f205c4259851309f6047483e82ef285a4ffc5a054798b1a161c10985daa7ff2d3458b8b4f164a2c0428493fea85b41f41f9882d28a92d16175811d060d2c565908b37168a2c541f29478a6172cec28a8b32896b01bc25a8487213e12cc08e8b4f27b60bbca16930b27c7019c83e53d987da11e2985c4870966044c2a293e320ba02bc3ccc52b261512d603784b5023a4f645a78b4127521dac3918b4916762c943cc8b32896b12d4a4584e0a91b06ec0cd548ba7b251a2a44c0d705bd)) (q (ReplayFast.packedGroup 6 0xc40624e259c4a051c09e8d02a9b72d841978920a9a306fc0bf532fa9a24cbaa6cc4070a8a0e4c2ad4aa386c60d7455154d786be0d7454554d398a6534c64654d588763f6aa69cc9b17ea30b454a8c7ea9a30ccc19a88daa31f0d748c754cf856609b2a66c39f0801532e08e84b32993181c18354c7a976529c9e653d581464f529d3c60f274d53169aa875f243d17b62f684faa987114c1e654c19e4a36347d48ec10ec23dbaa55d4ab15e552fe25c928ea97b0fcc21254bb85d238727cacd5b1f2a0f5c7cc54b7892e05bca5b94b9982213eaa5bc4f509ee100c0b7905ca96b02eca59c52302d613daa54c023294252a2a58c621295f527c30454ad872246229dac3912941494e9da9252968f2c3412d8b46a957326c12d8bc0a953044418354a78c464812966d2cd0aad52962ab86050a8a0c24a51c1110045107e2a1841ea9430bb4011471d8e3a12ea56ecae515ba145456a549f85e2008aa4ec44908e5526e68384b91af5526615c821aa92f3e347e083431dd14c1601b9304a9270d744434dbb9b760c6a0e8c52503a214b2a47c5070a12300254ac5b7152907460b581d10335520644f88990a2a223aa37c62309260bc43045461a03e008c08984aea8bb01fc214545b822e0c2aa1bd23109b550d64968626927324f428a89388dd700e4375542d82d613eaa0dc0f301ea182223bc60d08ed5066580832d14351976230865ca82f01e40ce5411892e13daa04c5bb23f9501e1158f6ca70b184c63052d188ce2f7c5e2465d87523f3200dc54304c616b42d8806b243a3a9400d8171270a0d6432e94091171006e00d82630a8616c42d684511d4a501c300806b00fe21141fa828f28aa4114968855308f210b2a04cea524be05c49c283590cba4fec416401b84c6150c2d885ad08a23a9403584010036469c1ac816901760b4c1468193070d469e1ba91a6a80f01ac1ad835502d205c41ba80bb003610041c088449d4b01e416d828c8b13187c2c44ea19d4a33ec1ec8ea0a80b185463554038c2e2e42a00c17109f501ce13c8072a7c70e441e74c57890211fc62b53d98c5231329d6c5c327594f56053852e986312042428c3096ff14045bf44a3894650d29e9c5071659447608c911ca783187c30493878a92008a388c71109414e0e1d684b2a65f4f5450d530da82e2a2a983c32916c14afe5c78329169149fe5a68329172142be8578a1aa4f32e441978950a4db12442a494288ed31244937471d8e3a1da2929cc750a02310a61acc35191542d6179907ca147119493a4c3798fa13ac635461b8a0e13fc61b45678a7e186c2e182030acd1c9e22785268b3b1c9c2ce509782e24afa849c3e5082942368e183d2a0eb134426984530a55410e231841491e3048c0cd48ad85720862037c0a70a59005e00b806f02e241d23acc7590a691cce3998534899b0f8c85a44a3889e1012037d04318f6423482184cd05d64f8c0378c87189a22b45f784ff11e2128c6139307205614548498c66a11b326c821c4cd05d642cc821908d14ca0cdc929893ca11b31fc821c4cd05d642cc821909711e229ac19b9253128923c617590b321464f8c4788a730fea119c251908d0b2a49b431386110c2a18248188a60a4db0bac9f187f5094613fc3b9873b0a6a1454530861f28de4846248860891e30bac19b832d060e494c485907d032223c2851c2eb2145425e266904305d642cc0379211183629ac5f38c4307ca0ea484b815f27fa0cb45c35211957e01bc54984cd20860bac859921124da2a5452d833724a624ca936ca53066e494c494521185d642cc851ca45066e494c490504385d642cc0378c8d17ea2bcc629943d14ea13fc2408c9d08ce0b142f2875b0e26410a849c61f20621822846c2eb20fa05b49f184a30aaa0ebc01150878e2a410e82184a0a0eb0bac83e504381fa0c1a815c3a908c2428c99847598e761d8a39fc73f0eb130d62e18c82802f30d400b8b4e98f314242838b18802f31e403784cd02e2005c61a93a7270e144c9fe902b0c762d34580861721062c5a815d303157e2cb4283874f0ed64c3263ccb41186b005c03784cd18f232345748c150c1e2afc6298507193a30b42328c3498f313340b893870a264ff400b8c7920860d8c815504382e24ff43078abf00de501c28390430c52190c3c68715038e066c07e84a10bde47f2821c17127fa501263cc4cd02e24ff4a2f4c358e9e1cd40b892750a6a071c289819d27064e1260ac629193511de28385350e6a1c4c23b4c11889e100a5fbc6150c9a42025f0c3a921012c7e314874e95db15042ac4a93a8362fda266c4cd002e01bca258aed163e2ceca438a85164a2c5c2408c3515252c7e2668c1495db2c745898afb167e2c9c59a83a90c2e193499844cda896005c2664a9589020f94549c3a908c2127c20a87058e0e1c5a266c06f28b6506c2668a9506c62bcc1b18a9306c618e42408b1f156a2bb41d4846107ca1c1258fc36328052a563cc860f152a52043bf8719163e2f8460883a908c2129493a888701fa071c03681a0963f30b45fa83a927812a5654a8329152f2c7c2df85b7152d2c7e5b485b915212a561948b8106524f045b783a916c11336037945b099a2c7c1b18a9515c52c7e64687992836183c3bf871906522d9c5ac8b7f07524cc2542d401163e2a1261ac3e5169130560378b2c9827) (q (ReplayFast.packedGroup 6 0xf942038fcaab7b18b48fe55bb88c61792adcc3b309595456a8a8022a50f115c943538987ee4e22adbc457089e47726f2c1c11bc906c60d681a5036239ea359c0330d65349606480cd01a23492359c035007233f20f7c0c9052a078c014827104660b2c35981eeab6b0a6480a55b3ab1a08ccac7453789120bbc0ba8536ab63121cad7c62309a51b961c583e90dca0eaa90ac48724294b1624292c4ab5b098c1ac83550c0a03dc99485b0ab57115cace55a981e203d427b55a7854608329c5c4412715569622383d0ab47085412851998c1a143c3a74e398bb646642ee4e2d9b5a38b40c28e38ab43166c437558d80525632acfc0290095567615d85daab3705040a48d02aa5708b4a95559981de04c2acbc1bf06a2471a72dce6307b2396aacac44f1db1564e2b9821aab2309d414a82caab1f44bc165558d84660122ac5c02500952d5e30b861516ad39be2228e6eab1307040bb4ce7828a071c70d8ce6ab0f0ec40115585886e110470150bd853642f489f55839b42366c3538d9eab03008417a90fca2b7069c8ad557f834e05048add15b025d55f606f8054aaf71114215557985620862abbc44d07320f4aabac24100b11e1e00680130f0d55ce1c98c10aae3110c21b8534aaab1504aaa556f85ae0a2aab6d177049d55ae15c821eaad313dc27d844f0726469ca3f5565aaca527c9aa547ba8f629f23c6c50b0f19559ea508023021a0c1aab2c549078e1632ab1c2e92989558608e90a8aabf180c27b84fb07423042aaec6070c021342aadd01f095955660ea955786f60e1a266c4cd24554bce9798626aaab164c2ab555383f246caaa8c3ff09e9553e0ec8386aa970d843a741d18232427c0e841c98c5a07241b092748e0b14343a9870521014db614b936c94db552c536954d8b762932aa5c5b50b6e293a878c26504be005a071c1b900ce038c8785549837205da236c0d108d945060199140aa8715e4294549d83fa429484551c18626470234cc0df0076070c34c548180d20ac405d518188720e341dd4659836a460203ac0750cb204eaa3ac0df29394e662d39398a7f3150c2d6521783ee156a44cc03b27c11bce38986f290c7032402644b5917212d44168335007a00ec9fd831b0f5e0e0c0aa44b5911e22e425a86d3105a0cd41948615113e02cc057852d007e00f401d87af10a251d419088630c0e1934aa1811927f221dc3e484f70a16520444c81611dc234541ec9216aa83142c841553f8a8e480296ec4671ced2136193884a896b00ec25a81591c4a1eba38ec5bb109912d6a9f882d016602bc29686d3007a12d496e8f6d1d7e1c7418987af10a20464190947527f21f24303954110c63b9c0b08898896b12d43d78335117112d6a4080b3015e14b424484f7007a006408c817728ea12d2a9fc03b0032049409193eb83b2056a84ac17127d51c760a18ebe8da71b4ca9f9095105a22e4447889910ee4fec2428621114a1c7485653f9815e00ec00c954706e605dc9f0c1d902320552369d3f902be20b445c86d32a8e4fea369c61106d24fec1b98863068e4f8436953f9816654fc057852d27f1551e01e831aaa8b141c28587bea6fb14249be44eb82c213aa1a3c2e506ba0d1a84ad53f290220b445c85ff007a0ca44288621063622941b4837310c60b941ae9094aa87227c01d84dd11124e4407e810502aa07643e450958a2613dc0af90ad212a0d1aaa0c03b02b2056c8e484f69fa30f5c7e8553f917220b431193faa5a7188c969553d8a1e1292a9dc03d0c0a17f4190553988fe4aa69548626aa6f4c6c2ad55358b06526289fc29b227d44ce1899132a9ab144ca6a541d80fe10aa4e0d41d138154ce2d385e8a3c303048f051f38a1247ca865c2a721954b9601b92e4a1cf00d487351db8352476aa98c2811c694be601a92f8aa5f0c3c9a8552d87b600ac025552b8d3e194c964c049000a08228ebc13f25920f6483187670022000c8eb528f80be4a3aa94c2db05a602eaa93d07f02412f862868be0aa4b07d482f5287855e4a1a64bd525192e16ec61255258b6a16dc61455238522548614782d304d94ec603c93b0aa3f02d405b85daaa3b537c16f551b80ca01ac215551980ce01ac27d518da31a3632a8bc4d329861342a8ad49f294d50be1d9942eaa2717fc30080faaa230ecc2aa550fa8aa008c085816d2a1b124c07d550b81a60212a1cd487287154262a2950787621552a82c6a909f5540e1c885549bdf028c0eb8deeaa0315742ab8545076953fe30285fd063d53f62c08608978f13d427d91d3038202ea495c92b0a0e14345e354fb8c421632a57c621203e52ba246c489091a05faa7cc1b902fd53de0d094f5833a03c409154f385e205faa78d2af296e008aa77c02302da51fa9c2c491074548463119210a6b74d6c9c24b35964e4cc459a526f85d249baa76c3b918d953ae3168629177951b627f946ca9d318ac3168bb4a9cf0ec424584b2a40b187c90254e580ce01a41ad548fa91e31042848bfea91f141c2868c189ef716fc230850924e93cdea478c430a1a306a6f7c17f03391aa603586a89bcb070c1ab42798a0e296a13bc2791ef637e413b8f3884f3379413882791bdd37966f282751e6d538ea4f8e1ca9c345ac8c984f8a82315141d78554a4fb05bca084e1d891e38722c4c58924f9537e15482af0b5953761548266818b) (ReplayFast.packedGroup 6 0x69c030803301ca36ac05e83d923ae12e4acf8daf0c9e194439e961b054241dc6d15631834e0a74350562f852a09c4ad953b3856e03dc9d98609294e187c11053b380420adc2bd8221236a415c9d9562b8ce258ac186962d9b2a050c09a562ba03658a62b98db0a133070c2d384fb0a5d132e01f84ca89df1a846ce44cb86a213bc22981c324e658a46d4905909e24f9c265817f0b524262b14c35108a6070c93980bd056600d403184310cda1bfc6d691871b4a49ec1c583e92c4f165c1365371896e0a94b138db122f24dc46cd56278d3e418c1898134ac4b003c10456238076037405d5603861a580c6ca56218a62073ab0fc3412c3b06040bb46db8352018414f809d1daa1b6c0c0917d06d6365c1a08176ac37018414f9104a2b30a5c14e8da122b2367ab0cd3291b2d106601e80490056008c87e8da487cf00e42188063019e0f9c1ea851d1b4a36b46d791b91b424adc97691050e7a1a7434586b10832585c23382d1046258262a98d9a87cf033c01c843100c646e46d092b707ce4bb4882541388ae176a1f3d10123020f9cb0a8dae87cf4bb41f35077a0ae36ca1f3d2b708620e3488083bd0abe460425b80cf0072018c39e86650d161ac437d94131b3641dc8239617014a028c053960f0a4e3674272822b07ce119416854138072018c21882bf071a44041de855f038e08c485e8db320ae0e1a20cc43100c641dc6cd94131b4e106402d5413a4ca157c2bc94128833088c12284191b3a36cca9792fd1b46157c82b451d80c636c48dc8da1256e57ec6cc80cf086600e40d5873d0a394ade149829705363674b048db28a3b57ec6cc85310356018c6d891b91b42033c21980390d16585c02d9077044609146cd8d9d03c20a5c95b809d07721472b0bc139039d11beafd80391b4203441198029009a193c2378d9d052e56546d9845708a236bc6d4870b251911beafd8da101a208cc014804d0cae1c3c32a86b90c9e1b9c237855f059a36cc22b84511b5e36a48c0961589723652166cda10466034414d95fd0bbe4a7c166961384e2367a237c42f01a245146d484511b66177c139c27308dd58462bc8db0ac1f08f410d4699887e1a646d7560d848a36c2b05c00f040d58262b982450435036e06d8058ac0f0dfc6d1560581960132afdc3d92bf3334c827d04f1b591066afc95fb19a509ce1ec84410eae45141df82731b52146420c8daeac07050486e52ff80c24bfab00c06100c6367c6d4844524e557fe8bc8db0844b08941168db11b36334c83991791b5541ce11582a50ac63654189913f20e60832acac0d1054a08b48a1c3d9271539be20e8e6e8d3310e42198da91b5601ac34c4751883a36920d7c1b7035e36bc2788d968e8b36bc385c1b51b291be636f85cc8b9744cc6ca45a1a0ae368c0d7933f1b2d106621985a10ea21be4880870b077a11b41c4840b083236922d0c29b0bbe10cc2e64419ab2a13c46cb81ad1b2909ce006829b0bbe034421980390cda450c38786df08de09cc2e5438f8466366a139c509071a0e241c7800d01a210cc01c8ca5194e16dc20c87010e0e1d143b285a104e64392afecda11b6257ee14d80d104460f649c58d9d0bbe10cc11f8d9b0052013432786550df21ae4166826f04e2367c84485970b9557e614d85df04460344122824b1b3a366c2b192b10d3a1ad416854158ac60e2422083c08ad315bc2b4512780f20682886d10d1ae20f647e6510d87aa0f5c6c14bb38c522eca851c12121513b2626384c10c1139ce69381431cf129fe063910c92671c9449948e7a93e487a081c8e714fe25d4081896c94ff03fc0808a7e91cf239c460810511b92ece315862d176538b60a481431ce510467168e5f082236aa716c413081a36a2715c13f0269386e07590e69baf08bc0284dcf83c2449a465c35b037e0d52392c8cb282a264a274c4810e4a13a26e4c52b2be202ea6e3c0f702ed33a63168b9c99cf386c6738ce89aeb0f641ea8d74902f121ca1447ff823a4a9a3fdc7ff102e0d7c3fd48958bb651da410c1f92aa9207e28490a2901718b4314885c8f8b119429d419980ca019c0cc87c51016373a40dc25b00d60194034806700e237b46e383e502c221723dac81f0f6a206c41083e51129060e0c18e2c912b01ac03280671bae225476481891b912256035806500ce375c715487d8766546a43dc89510fa13fc43d48958a06142444a47ff86ba0d8c3ff459d87ca16dc2ce84e8abef18043028586a573217c032806925720632455c5b50fb222aa20dc071083557d6032806905194dbe300936eabe7027c02c4d4f85de539269fcd3f0b36353aaf8c06b00ce13e40569239815201ac033916c90bf01a403392389017202c454825b10bd57be24784fcabdb050469155eb80420bd2af4c10f09b2056298dc3b326364882af3c021092a562627d958909e927264e4850713cd57964ef850b18e9578e011817528fd5786147944981ae020a638d44913c6141463855df86ce142c3a755dd8b2241642d555db8a6206ac0e755d9857616b2aebc4f120a5575689690490519574e0b893fcaba3098c92f46e38dce1b8aae7c9c902062642ae6c1d902b924e649c8944a17b034485e55cb8a8e16b220bc35323a2105a16cc2d9052157262319244ab8f164485b83170c1157162619058ab87506c01155c189f64d2c27a55bf8b2e))))) (q (q (q (ReplayFast.packedGroup 6 0x89c1898532831f1adc6d581b91b3210cc06791d719a6028c6d89047031e366a0dcc6b71b5610cc0228d9d209e06e40de81bb19a6365c6d78da3019612e43bd5139887e369c221843b1b6636a41cc9342a1970a048d850c9a1920142836c1bb2c890116022906d1b32413cb2c506d808a05046ca4045a196011489a46b7816e028c23c4045808a0dae06680c9011757e46cc4045acbe19c402286b50ca2595c669836b0116369a1b5d04f057e4c841c3408ba1961adc04580b50441011615f86b721960114b2e836b1b4e59346cd82570af2406c6cf829522710daeb2e965f0ce2432c9908da32c9a334cb2f906d0346366cb1f836aa643068c0df81c31b2a49c49908daeacbf193cb2b8cd32cbb58348655657a19636c4121823f1b42366c064958c8117160c6d9808b1b291ade86586b72c9b08fc6d846b7a196366c35b9134a6c7090c6d846b78d6e334c014830d008a068c06480490c9e41b433890dd06d6368a86ec1bb037e3664b268d9486d7032414c95b306d609bc138965c8d6f432c10a830d0346413c120823d1b32366c6ca808b1b661adc33c90dd026a365c25b81bf250a368c0c78da68d6f432c0458db31b42366c10a830d008a1b7435c96571b461adc8ef93632cbb367c1a0938cacaf02dc8bf565187a2369a865d6512195590e2bc821aa197365466995752196590c6d656558286334ab27c1411b31432e6cc81bb1b4606e46cb80b50432595c1868db321ba432c33c5643ac86595c6d9564399a604fcb2196550052593c6cd5655827e0114b2a80c703465974024800925395976aba8033008a068c063965521ea42ec6cb82a7037e368ab2dc05519a5011611180a3008a04e402a9659aaea334a022c2230146016402256538446594605180588d0f11046d94045816a334c6d88045252a1a1a022cd951b6215cc6d985791b4e11046699653008a36bc0de96511b3101166d384b91b66157c0d1830d026a19ec37886d707820114006801121ce0a9c1bd8da2acaf02d4b14821aac8b05246cc56438882110c21e8da71b5e57146d446d789720efa045c08b03763664b21813f2c1a334a045d60d1b46088c66986d700be0004004808b1b2e06e46cc813f009241de3278671239d1b5e669814319a6368c15386d71b3206e40de8d971b5e110c83b80291b3608ecb2280c91b4141de0de8daf08860a9c1118035034602dc05190bb019641da36bccd31b460a9c0d180c71b62090c11f8da11b36563418886d6ac8758340e18daf088606fc6cb805f24e2068c05b80b519a6031cb2b94bf2c86369ab2bc29b226959561869653816a0862b28ccd30d0e593e6d88cd3018e02d486892951b4e157c2b98db3088247642a98da4ac9b0c8c6cb564b85020b7ab24d4a70795591e0e39365070d5916077805f03460c44873564380be4a3c33184b7005659063378da487a711541e955db854236cc14a8da12c520a7aabac1431b29432e36e90caa2cf4a6c343c2351b3511be06591668717088c22d8245048608fc2b98cd31b4237dc6cd80290716369c1ec84332c0a193c32991130dce19c437086910d0e11bc22b8d991b5e459e0a495da8d0f368415c85d90b2e499c6cf901b26c20c346d4838d23020fac2728d95096e334c0a184b921ba36bc6cb81c10a4d0e2e014857308b6115429486871b4a165c1ed96050c9e444c37092671b3e4d846d4841108620e2c1f451359b62090c6d04687857211542ec4533a09e36640a0803b0d0e157c2b18db31b620f9c6d4913501ba368414b853326bd44d6228806b057602ec0df8d97226a4d846cf468783c2082c299d6410d3d0dbe6d0836d81ba55d20c7c36f1b56063c1118231224236820c7c039209e36640d381410866033c9018d9d062259048b3867921da1b74366868f2c360ce40e781cd05f614cc0c7805f013a0a641538da11b660904b149498831f063c34386cf23ea0db28b3d04f1b32069c01c8135025e12e400492711b5e027403381c105320a9c6d08db301ba459ab20d04f1b32033c0a081a720c61a4409a812f039a12e40749271030236bc9948da907ce36c2901c31103c2089c15182070d3e1a748319105001204ba1b7c311209e36640d396411b3a078411382a306de081a35bc0cd05320c440f38141034e09bc144917104b21ad435886b721da1b24836869121ba0ce41b581cf039a0bec8fa850b2405590606f8369209e55d41c3563f86223652b1ec37f063546568ca8134a52f130c9ca51ada35a19e23a8c3131b2911d62af963d1b560ac46cf82ab1b420ae46d98035052602e405292972c361cbc88085cf0b3636c46d485791b4e0f041c4875108e958f61588d9f00c20aac6d082b91b6600d414980d1086e1be62ef86f90cd94b660d98035062a002c882910b0d3a003c107400b8012002c96c563b856e58e68398d9cac6f0a4c15582ad1b3a368c0f283151d1b083c33b8e8cac6b36cc0528437088636acb19d04b1b5d58c63c18db0a0ef11e46d5422983c60a741148208853f0374669802901c236640728dab017a02940d3813f2c62367414f8431086636a46d3821b044255dc111830d096e01248648e2a853f02f406e8cd301c23664b188d9d027e069c0148061014e029483b8da704360884111830d00921e04327829f0ce2368c09a8317063212dc846507781c2366406e8cd3027e) (ReplayFast.packedGroup 6 0xa9c1b98da2812b005414980e9012a112c22a845708a236ac6d38daf1b52146c110830d0a3a365425c865920ca460228ec3d90a3a334a28dd6290029025600a82932c521762049c57b29f900561498d9d054a36cc00a85db1b3a0a746cf82a31b46024c1a88021003a0064a2a8015054a36cc02280951b5e543484c84970a5d02566ce829d1b3e0a946d985a71b52165c1518da301260d446cb8341052e368400e801500324a246cc91591b56026c04b80e9004214c42738ec70d0a1bfc39883eb0a360e3425b944d1b4d024e6ce82971b42011400e8293002a0a8c6d1801901760a746cf82db2115005600c8d9d22b236ac14b8da10546368c1528db3011e0a4c074804508ae36bc00a837d06fe0c346cc85312afe365200ac2a51b6611446d484551b4e0e3422b8daf00320a746cf82971b420a8c6d1809b012a024c0748021003a0d04a2a83511b2e139c76386810d0a1bfc1f5859726ae366c0f080150052334c8dc8db0a2b30a946d98045089645628a9c0e508f13a3615284b90ac63a3289cc437088210f46d58da71b5201ac3b751178366194401a85332c36367c32786e70012004439e82a3053236746d0836d19a6445c9b1929ea22f157c2c187571b4d43760d980350a6604fc88491170c9e19443738671025e002400890dd1b6654d46d384330eae586c2af929f1b3d445e299952d1b4a43f402583d91b4e36c46d6938f0af23b241e75109836600d42998001000e000c014812f1b3619ec876929b0de2157c3ab8da70b0636cc86ec437054e4412867c0370a6608bc18790bf0d3a586c865c1b31b29432615490ca90c708b4431506d8abe158c6ce8243253d1e0e15791168daf0934120858a8ccf110401c82a100c2199c0db84cb8996368a333c3d90a66110401c82a100c21cf432786d70cce158c6ce929b1b3600a48b3804c8ccf01841508441007214cc33686f107b2199a36bc0390a6619b437883d90abe199e36b8d94899714cc1bf8d990356433c23744c98556090c16f8433089e11ac6d491450dde1cbc2648d9f0542166c2e744c9889e36a48a286f10cae0f6429982811b3600a4264446b8abe11ac99d8d9c899308d4026446b88d6334c2af85330ac636cc82b8da3054636540d986a088d70114827824d1b3257cc1f38da9089e4544b118d9d055e158c6d9445d88ba08c46cd445da08e029494a822b1b3906ee06f904a80af015c1c883991b6206ec105c6671b420e646d480631b5610c46d692b7209e3664066926525da15c42bc8db31b3a177c01b873d045644220ddc42b28e9015ea6180572c22367202bc4530796365426484b72986157c8278d990076011402b8dab037614cc6d8856b0ae21e0c6d982a5251e4b641058d971b46088c033834f00b252c485c420ba986157c22983cb096e36540d3820b1b4614cc97f928f1b3e132c6cb41bb80ae36ac21b81ba84170c549a995a680af114c1e58057037708046d9418fa18a172202bd04f1b3236540d39370808b068c0228d9d0d6e36ac29981bb08d6334c8278d99031e36bc0e181c11b2a368c6cb927105460c5402f805721ce11748ad405788d6334c0518056831f11ac66980a300ae365435b8dab086a11ac669904f1b3214cc0c78da7008a367405b820b037e368c151831520da157c1e8924b096e36a403190ee841701146ce846b19a6432414b8da12092366c0f08d970d6e36ac8278d990a6210d40c78da7034602dc1899191044e19e433d90c50e62082c2af83d1249612dc6d484e70a3543266cb805f24e21adc6d584350a6601146ce81a30626439a235c1bb0d6e36ac299818f1b4e01146ce80b707b636b46d28db10a5219bc8c3855f0ae212dc6d78db31b2a44e4aba82a525b24a3c6d181bf1b2d08069a18db083771adc6d581bb086236a421a8daf031e369cae28dac83771adc6d58533037636641008da31b2a05040e18daf0a6206fc93880451b3a0c4c8ad42018d6e36ac299820108d6334c6ca906d808a367435b8dab0a6641b40d182a3062a594c3c2506d8d6e36ac299818f1b4e01146ce80b700c6017c0498da91b2e0e640df8d951b464b6425b83ca88d706ec6cc86b71b5614cc0228d9d08d6017c00080091b2e06fc6ca8da3027e4dac8e5446b9b6206ec6cc86b71b5614cc0c78da7008a367405b90c91b6615c42948da521ba0a8c14e8da31b3e070c83693611b5e54b4208853108d5437635b8dab0a6608040228d9d0346454a864c6b71b5614cc0c78da7008a367401b81a3016e55d415291050ca254b40258da500060e441e584b721d636520ddc6b71b5614cc0228d9d0346413c0dd8cd31b2a4eec6d145338196033c04542018abe0804669904f1b32063c6d386b71b5601146ce80b701460f341e8924b07220e6c25b8da9084e436c031927b027236549728da3037e070c6cb84fd1b5e139c5e242018abe063c6d380451b3a068c05b8201079a492c1c88da91b4a018c015822f228108060228d9d054608141008da320da432486e418f831e36520dcc22f2565063e35b8dab086601146ce81a303723664067818f097236bc0e181c11b46365c93882a3062a017c8738139027e334c05190da831f1adc6d581b91b32033c219818f1b4606fc6cb853302824a3a299c0451b3a0a5c6d0818f1b461adc6d581b91b3210cc06791d719a601146ce90491b36)) (q (ReplayFast.packedGroup 6 0x36a46d78dab0de20e3425c851d0775023e6ca808b1b3a0c4c6d08343011636743408da71b2a006400e8045011e368c1f5842f08661a6405d927719a61d846cc43eb9b420dac0238db31b2a06b402f86811b4e00540748045221612dc25c8daf08ae14b2047c34306d6011c6d9808b1b3a36540d6805f0d02369c01a8015008a1a0c332877b0e6244ac33f86fb096e12e46cf83411b5e023c13685970b4e36a41c6932b07d51a0e3408da71b2a006400e8045085e10cc05d8dab01be49dc669930f1b310d0e1b580471b66022c6ce8d95035a1a046d380e9008a0aec15a8da31b3e0c541a186830e62059c21f84e5222a36ba023c08b1b3a36540d6805f0d02369c00a856308821e0c34d8da106d6459c0238cd3062a4a3c6d1469b8f0602e43408da7011636742b18d95035a03a402282a9055a367c6d181e52c6e0d0c18a8e8d096e1ddc6d7869b0cfe4cac0b347838d02369c0458d9d0ac636543c183130b9d1e0e6ca808b1b3a0c4c023c6811b4e11046ca81ad002a017c01a866d0de219ac862808b1b3a158c07490e70f0a083c112801303c236841de8d9b008e42622e7c6811b4e36540748019003a011405e8533017636ac22484451b5e47946d4408b8116173c1b58da1055614ba2e7c15f0116173c6ca878305620adc6cf8da306221cc23c1c7831b66017c6ca81ad002a00d40af808b0b9e027483186811b4e03a4022822104360c3417886852216196407d8dab096e36bc24b84490a4d1e0e02f8d95035a005401a815f0116173c04e90630d02369c07482b904420c3432c8daf08ae02522e7c6811b4e006400e8045085e110421f8db31b5e0ae411080bb05e203ec24b849327a9022e0af86811b4e006400e80450b9e0adc96387831b42465410c830d05e203ec24b8493011610bc21f80bb27aa36ba045cd95035a017c00a80e921ce19140a0808aa32b1e0c6d0815f0b9e0adc9638d95035a017c3408da7006a0054b148db3232a5834220823f19a61cf46cd864f028656323c1c78326c641c23c1c05f1b2a06b400a815f0b9e0adc96380350d02369c3c18dab08660274831960309cd1e0e0af85cf056e4b1c02f86811b4e365400a8019003a011407291a50f0602ec6d79195085e52fc8dc837f19cd4b1e2af86811b4e36540748019003a011405e853306d644a405d8dab1b4246542248445048641c46d78da9061a47922e7c15f2a2636c42e7836b1b42090c83882f1063d173e6ca855f1b4636c42b98db32c7e00d43408da7088206b400a805f0cd61cbc3988d9f22560d042e7939aa257365402f81ad002a00d489547319b2a017c0d68015006a1cc28cad5132bee161c30180fa8d031a046ca91950db14a3e15682b31b42367c1b5822d25fd4656b089194a4f708bc6ce51c59b2a006400e8045238946560109195079947168d280e51b46454418a8d9ca32b1a041868d950172088436cc3131b391a0634084531b5e365421781b5088e36ac29980e9002a11346d4806321ce04e405390db2ca91a066ca8015004201141e583cd096e157c93d8dab0db2334c827868101be366402c90db034e088c1098139232a367236cc6d91b4200841e58493096e0f346ca80e9238a130c6d781b5026e418c0a1836b0abe365400a952b1b3a0f4c2c180f71b66365c221928ea38b00841e5849320d2471426846d9a4f636ac00c801d008a1b64072876f0f0658d293dc021079649ec944d1c51b5d49ee2998021079a157c1e58493096e365400a80e9036a10d4885805f0016365c6ce80f707a5218e1168863000a081a8e2c4c31b591b666ca80e900421b6415582ad055236746d18d9f07960f3425b855f059246d633b85c88db3365400a80e90042006400e80450176588c05e80e119a6366409f81a721ce017c6cb80f701f258c21b8c6d906e11a0e34186dd2389459e1b5856325fa366c83995ff1b55173e2cb85cea2c757ec9c58cd29d8f08bc66944e786fe3662047c42f01d2115422b84511b4e36bc6d484e71d8e0e34047515989ee1022894c019003a011405e85330176112c6d55099a092334a832c35704d91cc633586dd22f91a16b068cd30b474d8cafe43d38afa1614304408f87d60d04b13401585260f4c6d98015011e58a41104095808a196409b8daf096e14b2047c3d31b660054b1482f1061a0f4c6d98095002a023c149821b04464d8c6d082950532367c6d185a5063218246ca80f91b2e168c6698245047a47fa2d1c14321ea00a46cd92951b610f4e04a80150526170414d8da107a64774297d36304350f4e14d8da10542367c1538da307a6025400a82930a5e088410c8243258e4464a89452f812a0a846cf85a9053636841538da30b820f4c6d380150136025c047829301d20c3417883190c12365424b80f91b2e14bc2af85870b4646e466945a3828647640978da520c640d42a986531b56366c1ec959e8a5f086c94d82230482366c6698029028643d21e9c095002a14bc6d483d30d0a36ca1e9c0212252160c2d182f107a51a1600e8293003201142978da9089a02ec00a829b1b421a1416e82188d0b14bc6d4844d012a0a846cf85a900420bc4b2443d3a94e0f4a340c019003a037c8b1452f802a0f8c010852f1b66160c8da452f812a146e2e0921a812b005414980951b660a6c6d0851b26c6086228dc015012a36cc1508d9f2736) (ReplayFast.packedGroup 6 0x38c0098d95002a022c0d38d99209e458a049c6811b4e001c6ce8563001636bc04680e30026365400a8019003a089404581a71b32413c8f38cd32b2a36aa046c013000e36743408da71b2a0054049808d012a36cc2b192d91b460ab41598da11b3e0894b1d90e11b561a8c3789291282a36a481a8da4811b02e400980071b3a002c6d786811b4e3654074808d0a660dac6d58da1238a0abc15481371b66367c33c8563031d025600980071b3a365400a80e905760ad46d18d9f03660c548af40938026001c6ce800b1b5e011c6cb8d95002a03a42788da900c6024c04a8db30576368c0d9914a812b024c0238d97001636bc2788da909ca004c0038d9d0d02369c6ca80150ac64b648ab8da30b360acc6cf40938172004c0058daf1b2a03a4046853306d636ac6d091c5055e0aa409b8db31b3e19cc37d80948027001c6ce800b1b5e1a046d38045096e004c299836b01c636ac6d080b9238a0abc15485271b66367c2b185c9229e0252009c6811b4e365425b80071b3a002c6d780150032007400981a71b32413c3328cd31b66024c8f38dab2bf608bc9c5409381724e52009cd95000e36741898d95096e002c6d7801501d2024c0098db307d61994b2790e68027024c0038d9d001636bc0238d970d02369c6ca8035002a03a400c856302664414873878522021a7409c8225041e368400981e122d20ef46cd8dab07b241e46694133801636bc0238d970032007402280631b52113c27893d50175024e0058daf008e365c02280b90126018c2248da88127024c6d080a5000e36746ca8035002a03a488290e70d3a04e40998db3056a367c85f8223045a596a099c6811b4e00542b182250419024e0038d9d0d02369c6ca8035002a0abc1548db31b3e158c03090c10b91001e0058daf1b2a00d400a8045000e02e415882b705560ae46cf8da31b4236cc03081b306d619b437f809522ca024c6ca8007055636841b582b71b4606cc23a40f98272016c6694093801636bc00382b11b3e0ae46d98061002a0aac6d0836b1b2a00d415b8da3036619b437f8095017203a402280931b32459434c4095808e365c3408da709ca13c43be8da88127001c1588d9f00c200541558da106d6365401a82b71b4606cc33686ff057236cc05c800b1b5e011c6cb86811b4e024c25b866320a636a4272877c8127413c6698007055636841b58d95056e368c0d982b11b3e018415c8db3014a002c6d780471b2e1a046d3801501d2442c875830d0272087482095fd02de40dc6d54007801636bc0238d9701f203dc6ca801501d201140718007012a36cc04983eb08ae0884186910b0366368c9d9852c812b001c1a1800b1b5e038c3408da71b2a03a432c8cd307b202542af83bf0dda1bc483186570b46086418681430265168e3408da707b23654111812b8286014204ac65919a61a046d385a30435001e1a1800b1b5e011c6cb86811b4e365400a84b7000e04ac04a8db30cb2334c09f8d990cc636a432386850abe086a04acd95000e04ac096800b1b5e038c3408da7006a005407483eb08ae02748318094800f001c6698659808e365c07c802100320074b068219043652c42b68db0800f1a046d38d95096e0d0c0058daf01c600540748659000e069c0d98d990706368a332c4572729198e22795d68cb3002c6d780471b2e01140318da9089e11262788526800f00d4873866d0cc60c3437880070442157c3ab4343801636bc07180471b2e365400a80e9003200740228dab23ce11246cc80bb034e037c669813f068612dc29384f11b52018c33185cf805600a46d28d9b0aa636c21a1c00b1b5e011c6cb86811b4e365400a80e921d61bac03183d71b523694278903481c7006400e8045017a14cc05d84491b55002e0058d9d06860adc2e7830d0432038c1b5913481c7011c6cb83430b9e0c340058d9d056e088407c80f7012644646cf80611b66157c10c8d95036a1a046d384b9006a0054074801921d619b434286f11b561dd46d4814101c636622e7c00b1b3a0d0c15b8d95036a1a046d384b9008e365c07c80f7002a03a432c867b0de2173c885806100c600346cf8da907820d442af939b044216a418c86088b9f0dac2e786651b410d0e0058d9d1b4658fc1a1836b1b420aac2e786658abe14ba1a1cda30d02369c0748d952c7e196433d86f121da002c6ce81b50972011c6cb80f7006a0054885961b001a367c1e082b10abe088490f889080171d441a18da10d02369c3328db30ac61a6c6ca81b50972005407485cf0016442a34dc6811b4e365407482a9055a367c6d18315236a1962332c3431b4236540da86811b4e12e400a80e9055e44a41f5910b0cca0c54341d6071b310fae0238d97004201840318d9f07d636a2332c3431b420abc8948d95036a1a046d384b9002a03a434c43439b2a06d43408da709720054074836b0686334c8278d990d0636cc3328699828243aa332c06100c6367c6d486652a651a0e1b58d95036a1a046d384b9002a158c112808a8ccb011c6cb86811b4e3654074834106a2368c18a865922de477a1a1c36b06850fae22885a704da05d420443439b2a0054047c1b50d41022e8f787870781011e04780471b66022c6ce8d95035a005400e8045055e44a41a196230d42334a1a1c0471b6636540d6805f0d02369c01a8015085e114422b844b0cda))) (q (q (ReplayFast.packedGroup 6 0x36740f88d9b2192367c2cd875483e34ac499b81f0841b0e340068cd32c2a0f04376906320e20c34385962c83e309bc0f081f0837702e405980ad1b6200346698045044609241218d9b1b3a00a41068db325621a8c86c86f10c9e08946d59161088a06ea112c3d92c0908360068cd30052023422b8dab1b5e58548ae408f811e08946d3408f8abe023c6d5918b207a492c215408f801a334c1068d9d0a660a7c22984551b5e36cc152808f1b290a7e0068cd31b620a7c1248d9b005208346ce82230abe01142948da507b6581432790d92a5e368c156821e844b08346ce829f05aa08946d5800d19a636c41248d9b0052088c1ec846b2c0a36bc327865321b21a44a97846f0d050dbe2cd845b087a00ac1ed84110dc90a7e2af85951b61087e01f821f017508962af8045011a36cc2b18da7088e1dbc10fc01f079908362af8db104860aac94d929f051e0b7a105c29b220900360068db0837736a46d781378eea365202bc13702ed00368278d991b2a00d40d381bb1b5614cc0068223049a09141258da11b3a366c0a092b706264d7c34f869d218a418c34886b5025e0ef4168800908be19aa006c1bb1b5614cc8278d991b2a069c01a91211b424adc02b8db3001a369c2b893432496082c6d4805b1b5e4a34298868b2c2d00368278d991b2a05046ca904f1b3206ec6d5800d097236bc25b80571b660f9c6d48451008a14b2006d04f1b3236540dd8dab0a6644846d092b70866069c97c800d264e43bc008830d078201642af80a5043e1b62006d1211b424adc6ca81bb1b5610cc8278d99034e14cc97c80571b660f9c6d4845100c200346cf83c1056a169c2af85d880af44846d080571b4e06ec6d5829f1b3a08941064057837636ac21b91211b424adc299904f1b3236540d380350282015c6d78531077a1a4c34586b90e7a44fc03080090456367c8ad8d9d061a55e20ddc36f011a36cc6ca904f1b32037c0a081bb1b5e110c8bc8d9b034e00d401d804506d64adc81c82451b3a0c4c9af92030d3a368cb009104877b0dac0e7436fa37236821b6d119070d0a7e8278d9907ce36a41db829f22020db46d0836f1b4a0d0c2af845d04190dbe01d80070d510d0e21983d522790a7e14f904f1b320f9c6d4836f0d1e413c6cc8d95034e04e421980390a66001c14d9617220a0734298805f030258646d7429fac1a016a106cda72c72413c6cc85df053610cc01c85332c1a44fc35c8d95034e1fb4335418f9b4e367414b80390a6610bc8398db308a2115c6d48daf00c60e3428e870b220a4404b0a83ba826749946d640158292031c1868033000e01140998da105561b6c89c80151b6636ac2198431086a36b46d38da91b5e160c261957682cf08d46d88d9b0ae64a6a00ac0e505560114217913922a200546d94133857e04ca09bc34123bd04ce0e38369070d04a694d8d9b1b62090c94f8d9f053e365207cd62f1b3d03a62a1855a812b367c9458d9681270ae4ac9408d811a36846d8844b08b651cc93b80df1b32334c0498d9d012a3652071c553049d02561898760812702942b985dc8123172c669408d8896454a045c41d08e5011e1558d950286011c6d3821b0abe0114b148db32272476406384e6808f0aacb218db080270e3421e86e7077a158c6ce855f230212dc01c86e100c6004c6cf877d0b361394023933b1b41011e889804506d6499c39e8d9b036e4a546d780b90a4d004e1c6843d0dce0ef401c806320da36841b590cb0e79002e66980910132026c0098015008a002c1579160802b001c00f806b1b5236c421c8da70ae24622009c03d09dd002e6cc8cd31b4200546ce80131b46022c1868d9919a6002c04c842f008a14b42958047096e13949388d971c5619cc33c867f0dba1ae40b3917d0682367c133826f046e45c2045ccd3027e024404d96471b62366c2b995b32036584a023c42f267e36a421c8da70b061772009cd9919a600546ce842f00264cfc6d484391b4e160c8bf4013808a10bc29684b7001604fc048800724e2365c00983410ece0df483183170632194c11b8418802b024404c809b0d41004e04c842f0a5a4d7425b84e526721d9a005c2b9057636749878da2800f1a046d380471b2e001c21f84391b5e4cfc6d44007808e365c6ca801501d2006400e8045001636bc009808d011636cc1f584570176001c6d5927722d2037c6cc8da119a604fc9934007811a002c6d7808b1b660fac07180131b2a005407480071b32069c34c4007812602340458db307d6002c6d780e30026001c6ce86811b4e365401a80150032007482792872bf6334c6d09183012a1bbc37890c50cae218c0948050812b1a046d380071b3a57ec00e8019011636cc0058daf250e3684049904f19a64db42af8d95002a00d4009808d01c60fac8c191810b4236a2049c08b1b66001c6ce800b1b5e006400e822301263664827928719a608b46d04093811a022c6d983eb001636bc07180130d02369c6ca801501d2069c8eb80f921d5022e0058daf011a038c00980471b2e1a046d38d95002a03a400c801d008a024c6d091691b56022c11180951b32069c8eb8cd32c46037422780551b5204e403190ea812b02340058daf012636840098d95000e367407180150d02369c2b192d92c0d022e046800b1b5e00640238d97012636848b48dab0d02369c0038d9d0ac6) (ReplayFast.packedGroup 6 0x4fc94e804a808b022c02f8d9700120c346ca81b3002600346698007008a063c93b8d99027e04bc892867903021b7402b418f861a36540068cd3031e19c40a1812e831f0034669864f046e024a045c30d1b2a06cc00980bd001a334c019873d220a1a2c876808b026f36540d98013017a00346698033000e01146d5927701ca36646d0832323b6365cb0f8a7e811736540d9800d19a60c3404586451b41022e00980bd001a334c0198d9503664414876830d000e011407081291b32188410a813f064643746cb82ef2c3a3b52026c04d0e7a4414873864f0d3a000c007952d0096083c6d283d90abe14a46d3404d802603946d58d95017a00346698009025e154c8318da50ca654b200ac1ff0635004e00a8da7009a004c2298744802700546d3800d19a6004c6ce804d1b2a06cc6d18045007e49cc6cf808b0c9e023e86c91c0811704dc0458dab002a369c0068cd3011e004c6ce822d0126590209bc04d002a369c6ca81b52511024e01583db2c0902460d38d98802b00546d5808b809a4bb46cc8d95036a45ec6d7404d811e004c6ce800d012100561db808f0026367414b800d19a608b41b580452b2a063c1ec84331b664acc2af80151b3e01a415a80bb1b2a01343c480330e7a44148a091830c9e1a740028051025a081a026c1b30116368a00ac0131b3a0034669808f045a0a5c219836b07b24acc2af95951b6600546d1804d1b2a022e0da90571b5d01360098d9d03ca0184219800d19a60f640478297045a0dac019873d220a460c327869d00a2081c0968d94802b004c6ce81e500c210cc0068cd3011e0a5c116836b0066432c882869d040e0c546ca4013801a334c047836b01260a4c15c8db30562367c0098dab0116369c1ec80151b3636c42a98da5005608dc006804d19a5022e0098dab01260ac46cf82b91b6602e40068cd31b62550c2bc8da524960dbc6d4404d844a195435c913e802b00a411982712b1e0132009cdb101260ac46cf8061056e368c15c8db30526023c0068cd30026369c2bc924b1b5210f42cd8015047e08741868d950366191200acd9f06d600346698d9b04661a9a009c09305620ae400980151b524fe4737401581260ac46cf82b91b66166c009808f06d60afc09b85532b05004e04982b91b660adc6d182b11b3e0a4c047836b001a334c6d2802b07ae022c00a8da90026193c11b804c81170dac0068cd3044608fc0268d9b0caa09c499a4015811608740068cd31b4a0f5c0158093057236cc22082b11b3e018415b8da30526023c00a8d99046e0dac0068cd322821c2c0d790371b5d022e04982b91b66110415880b9011e0dac0068cd30abe15b410981b91b52022c6d2802b07120f5c09b91ea837336cc6cf82bf001a334c1f1859b0b6604dc51f83d71b4a154c6cd828904e2281209bc00d046e334a049c03d011e00346698045012636ac8798da90372369c11b81368373024c6d5803d008a111c05d801f1b6215e48de4137812636acb1980931b56023c0468db30e160a6c1c6843900c60dac0068cd300664414880813705360dac031800d19a600cc33686ff23da1ac414d82d10b8611c420583e8812736c4047800d19a6024c6d381b90abe15cc6d981bb046e0034669820d044906ee2ef8433001a334c1ec836b0c9e195c373870f04e506e610d80931b4e023c15f92951b36003466982330052089432a86b9059a0e2c6d94093811e00346698579026636bc21a80931b660a6c110830d0e16492c6d480630c8a3652049c579008a115410f408f9b4236c4049808f1b3a0aac2bc852e811f0034669822f037236ac6d08093007e003466980450376366c14f8d9f077a023c6d4806b01760abc1568db31b4610dc867408f8376366c14f8d9f1b42023c1de8229037236ac049803f1b620034669804507c610c48678da3055a02ec3f3856b0ae216cc6d9859b0fd10ef614e8061037236ac6d08093001a334c019842f08a6433c2658dae853f08a41de8da0837706e46d58da1012600fc047800d19a601140dd4229837236ac6d08093007e023c6d8800d19a6011411182490486366c6ce81bb8376193c86c82292562367c6d9845522a906ee0068cd30a6655d489841b99b4240ec049c1bb08f206ec6d3808f008a36ac0dc8da90126367c034915522a236746ca800d19a64514378865707b214cc14f86470546368c1bf92db1bad0a7e0d381b30d05024e12c81b91b52369c0068cd31b560f640dd8db1008a0a7c6ce8243271e024c8a885b32b4236ca14fc08f001a334c8a286ef218a08bc87041b99b5606ec022806b22a236746d3808f053e36cc0dc93991b3d06e6219800d19a60f64299829d03710ef6154964a853f003466982a5045e00346698533228507c60068ec68377023c6d381bb017207c416f800d19a60e146cc8381046a08bc6d18d9b1b3a0a049b280151b3d07c60478da7001a334c0f88dab0a660f6414f84511b524514378865700a20e14b22429f9b4e0034669808f03e236ac0dd8db3053e36a42278daf0cce367c1de82811b3600a411283850ca63664348846e877b02e416f429f885e369c047800d19a607c46d583d90a6633b431f8db3233e36746d883e3099211620f8c08f037610bc05c80b3015a36c40068cd3008a02348b084451b660b7c6d78da903e2083601580292c1236920f8c26f041a)) (q (ReplayFast.packedGroup 6 0x1c9a0e7c2ef29e506ee0dd8e7b028634a20ddc149028234120dcc33311f506be835852c831f17fc303831e82cf188418f4137a21a0f6c6bb413381ca412a095d59b1ce504a624395b881f31364913409b86ce16fc038851104f902662da948a812b079ca0f409382164972048c25b1f1902361af8b048117070c296405784c616c2028c3f70b61013632480a501b24214134404b9392143c2858c40808f3fcc61c8c40808b109421580d90c91005630285fd0639004e0fb9554801f0334105400d8baa177422885b080170fc48ee400788420212002c007061a00546ce8d95000a004c00593651b36576c6cf82dd2af1002e006800b000a003c0094007801a002c0028013000e003e6d080e7053602346d94007802a36740028d950026028404f800d19a6001c094804b1b46003c6cf95db0542366c6d993650476160418b8046801f012c6d180151b3a003c6ca800d19a6002c6cc813f002602f400380451b2e43d40148d9b04760a04a4e404b802603946d580151b3a003c6ca800d19a6002c6cc813f000a026c04b80bd054e44246d980490c9e445c9754045a516449c93140158016001400382a3053a368c6cf80151b2e068494540159b2a0c4c009800f001a334c0058d99027e02f42e790f4801f0034669927b000a0034669800f1b460a641538da102ce36ca005c005002603846d08297053236746d1800b001f003c025400b800a004c0708da1052a367c14d8db3052e367404b8d95001a334c0058da7002a193cb1584b7097219946d74015802649dc0068cd301c236840058da707b2365405e812a8017001414c8da3052a367c14d8db3052e367404b8d95002602f4053809f001a334c0038583204a0c5c18c908d028612dc20c962b0c9d00166ca8013017a0034669800501320054005808b24ed00560488da1001a334c11680151b39002e002800d0122004c073800b1b5236640268da71b2a334c0288d9d008a193c33890d920b2492c25b855f2c4a1d9a005cd95001a10f421d800a808b36640288d9d1b2a0034669813f0122004c0738da1000a01346d380bd009201140018da5207a4d1c2af84b72a56418c3b34051800a01346d38013014a015c0288d9a80af36540068cd3027e02446d08013017a03e402b8005009a369cb08901a802b02446d08005001a334c00a838e8123001404c8d95002602f40068cd301ca36ac045c08b09dd015e002804d1b4e0c3402b8d9d012210dc2188db31b520e6410040919b2a004c0068cd31b5649dc0728d990ec2368202bc30d009a369c04c8d95002602f40068cd300ae366c0458dab24ee03946cc8da1027e56343278671026a12dc88f8db0811701346d38435086e36bc6d985830265015e00980a5009a369c028d0d11b6101366ca8013001a10cc220843f1b5649dc005cdb3001636ba00ac013014a088c10d8db121a215cc3438da6801f004c052822304361884050809f001a334c00383170099001600980a1013e00346698007001e00146ce80150446012c18b8319009b08dc6d08047a692011c6d2404b8446004c021c0a5043100566ca800d19a6050c6ca804d01220134025864f0dce36540da8daf001e00146ce8043002a014418b831900ae369c0099277014a028404f800d19a6001c9a48da507b60d0c1c4855f0776086c25b95fd0cca36ca02bcd95036a36bc0d68d97026647a41e94051802601346ca81ad1b2e003c0028d9d008600546d080bd001a334c00380511b3e58bc6cd964d216d01460ed928a809b003c0028d9d0086365400980bd001a334c01990bb000600a48738d9b061a063a021c013000e018402f8d9f1b2e4a2c9318383224d00160068cd31b2a050c0f8800f1b2a004c05e800d19a600cc6528ca700863684002864f0ca6195402686910d72366416582d1034e29fc0e785bd0e7a142c1b3805f1c5100160f88013017a0034669804900960004002404da1b219c46ca8013001a334c00381db2382464404a404b802636540d38d9924ee06d46d780bd001a334ca9680511b4a57ec6d391871b5900160218da103e2365400980bd014e003466980330e7a441485d93050c9e1a7400284b700a208241dc855f2ca1010e6ca8013017a003466980e11b32069c35040159b2a004c0708d99034e03946d580bd014e003466980330e7a42ec3278003005601448758da507b212dc3378da6801f365400980bd014e003466980331b4606cc0078da101ca03846d58d99027e00546ce8315218e36c40268d9a802b36540068cd30026003c6d080e11b3204fc00a8da3017a4d946cd802900861e04024800920ed010e1119070801f00540258013017a003466980331b2a368c0d9808b220a1a74876873d0d16193c05380451b4a024c6ce83150b1e1e144318057026e157c021800f044a0b246d384b72299024e00a800d19a6024c0148d9b031f004c052964d0431024e6ca8da3036600346698033002602f404590fa808b0034669802b0089022e00a8da31b2a004c050800d19a6001c0318001001236a43548da50096011432786710286473a02bc315040d012e00980a5001a334c111822d04323672022c013017a00346698093009249dcb2240159b4600546ce808b008a369400380631b521aac009404581160024000830d1b2a06cc00980bd001a334c0228da101ca03846d58d9907b6) (q (ReplayFast.packedGroup 6 0xba407690ab0aa604e406f80bd0146412406d912d1ada571c8108077025e0a8414d8ed31bd23de47788f75030a4444062412f825e0544854412f9f560a547c74077847a0164021939305d20294b078621293a42246d2921a805b025c11e8059014a583c02d804326b2157c09c830d01be412406d912d04de00b46d68dab053236c403b8f2702a238f42a980eb1e1a163c0974077847a44b402d80db00b2037c021830d04de36c4052960f0ada18842af904900ee05447e183171b4a36ba03bc30d0aa601dc8f1813b1c02163e2c7867a80ef001472b8077068536c68018f211c2205448f18e649b5b00b411e805b008609bc186904901b644b46d6823d00b2027c01d80a52c1e010c9ac856d0c42571c18b80ed01be029c824912d0aa610b4a668daf86e633b26d6c29b054e37c47798f9123c60544723402d805a0a9c14d823d00b20294b07803b013e010c9ac856d0c42412474b8e8f0cbf0c5cae38d95203e136a016c23d00b609bc04b80db225a3b0c09c81511cfe3714713802d0312197a6d5cfab1bf63bec0a891e31ca136a66d48f9d05423dda6d4c29505363e0a6d3c1a703663c0202fc05f21f136960358609073e23ea6d1cfc90826381a6d0c1cf06aa05fa676c5ab19d9367e033902701da0ab22e6c4370536177c2e64d9d8c46134c97a86071b29366e7f085df1f35366630a93dc80c3018402e80631bd935be1c48d6e9b2f382c73091e31e35365690895149adf00e422091029adb1884694c2e9063d1ee603587b92acd33b69cd828c81db09cc30440c3818600b40764cd38a8215523dcc39f24dd0f9e3dc83e71b7e104c75a4ca7834e06c40da8ecc994b478c7254c4981de456a61cc0f502492fee2a1877508e51676281853f0b8616725efc05708a248025e3c1f72aaa150c9e54b0586c20d744c84aa18a12509254ac62d178129fe80d824e9393526c6c849bb83ea0c2a398c7311376142c60b49ab82ea268e24b80fa931709142bc8059014a086a03bc65b00ed25c60349380869f06fc1a78dc692670324019829b088242ea05fc0bf271524c628a8bdc8e9342b43a480988eef1ddc82a40438086016247ec3131d3d23ee01d95c29193398c75d8f6b1e86139c7de489186ba25c2431c36715411fa6a428a8a830f3e1c70782751f45042605a80a305bd03b6076818702111f9e304830701ea4d223e2c061052a44123c4c06100ba37aa379c64908510f7684086f307b91e1e17880fa8f0b16548ff478388ca1792343c48701f2136434386af072212b23c0cc490b6e2ff23bec5b50b6e2c82392c5b5169103fe3928933139603fc596477b804204923bbd4c325e91dd62e991dc83c7078c0f08f488edf41fc0924757817e4af2080c7572b9e040407f8b2a8eaf24c4464810511f91d4619a89448e8b2edc28589aa8e63142428889e48e4f031c98f471b9396142c621470fa3321cd430683a908c2104429d8189110d1c2e5fd85b517f91bfe30b8b6e8dd71b4c96f46e7a036088415c93f88dcb180426946e18e360c0236ed3a306ba0d944d446db9346262c4d1836116091b66232946c8d63119c2318c0a8d5f043c01146a385e2087a274c50109d11a861f995e68d3f030cac8469b8a064b12236c43708d9082630f82088d33114c94b4693817e562a343c4d92b611a1622893988d07089ca974681807a520233bc197053d19ce00f8f508cdf184ca0445e78c56179a335c48f178d199e17883208ccb142ca2c46638a0e40aa12ec44104b919662808a948caf41649a3842888ab16ac2d8845526fd1956305860f1671079627881e48c8f06b4acc4645850e522231fc1d5070d173e876869d2c16472a2e5c351014a534413380f1224d172615a85a704d116ce2ff9368826f443409b8fc484fb17f4302827c8b47141c5e191fc8b4314243e241bd825a3ada0d7c1bd035d163e3788342844b16ec11245878a824b3c2c382b92825160e306920e8ad71504910456582024aa2299c3670b7a190a298c1bf02f504de09b8fe08a5f0b5c9fb427b8b7a09ea294c1052a79149e30382ef02ee541221fc4672021081664a8c9d0b86326a024c3f3075e10aa008c0bf004a012432786710dce017401981b5087e4c8c25c90bb002204d410283c08a3b473c86b91a889df187c26944e7844e0c4c745867726a1132e5e383fd296913261b380710a221abc13f44758b7e577a239c5b10b560ad42ee446f8b2a1504a14446b85ca0d74180445f863e1d7c19042b7856e088222ec2e9298d11661b982ef243d1126247921888871424a18443d8866475a09fc13f034e443a21cc4ff0a2a437a026c54300a203a44598285009910862b9956a883300fc9da44118c1a4fc21f5cd6f081e35b21f3c7b91d450efe012802f006234ca1ded1c307950eee0889386871f18b4aa5438d887e12e41e0438b84b602621b7c0f527990dae0ee90b0864708441bc831a85a30ee42b290ac859b49bc01142c9a41a07ec2ad42ad81e205e214fc0d5010509f68e183ce84e7125c24a802284e34b445ef8c0e847716c4147845120c108b6133826b056a175a114d20d0ab1089623285e0843f0dcc18f420fa9420c22106c5590c0a0c22105c491078e134a104c549078e161a103c2e926a9051e010811e827b04f471181471a0104f609e814319dd080628a8c6a83e3138409541e58382) (ReplayFast.packedGroup 6 0x1ebc44f8615096e02bc01d8019096a0cb444c909d023605dc0aa90a9038e1edc285847b0a26145432d443388664762377c2cf0c4d1bb601d803d1a96340ca48822b0626357441d837f2a8d1bae01f93088dc700f42d994ba8dbf08bc7b6467b865a19ea35cc37f025519ee42583370f2d10de01e803b046e10da33ac3d71e1d173601d81d90b9919b61ed8cfc8cc308dc7a6440189ca100232fc11b0dd5196e9a6883e8b9b045c0aa458f807a0da418a831b0f2d15ee0fc824e88db1f943d987e30a1e4952220c03d007635041898cf8886f08ac6a44427807638b467d81411a410f9e188830f1d0d0f0647e8f56875716d42e185e0871b4b9c30192188713076ca0b434392fa0d9454342cf8c2a185c41d4295852a426c176811b29ce008a076c0ed1b0e3f447f242a19e9608bc6aa42998c0a18042c688ad2bed0a5608d90a9213a08f695c883c83cb181c25741b58b5616c409dc2b504cd031684d86070236031425940ed9f8e35d46bd40eb81d62e542328b9881d711842338ba2818b046c84e90a910ca426c17683b1004620cc430922d065a1f6a05ec3b32639026e2dd881480ef3c7c70791e31cc501d62d5952280bf10dc85e4043a6162d0201ccec51e5238648f18e6a806303e40a68386805b00ec11e80590086027c05280a72c1e00b44c5857d19a60e44a4f8d95079500b611e8059007600b404f8043014a583c2bd803105d2188402d90ab0c12407c2b990a911f641442aa40359faa3fa41ea9000806300ec11e804300b2027c052960f005a15ec82480df0ae6334c01881fd0c42036c8968387062e0a343428429237d00c61d894ae805b00b411e8059014a583c02d804326b215b406f80bd2092036c8968039006a017c04d803102a238147cd8f111fd601740d38d9b086e4394137827500ee3e02018c09b00be00e411e912d0086016c8248059014a583c9ac856d005a04e418680df017a036c0188dd51c0e37d400281a72b0a177c075813b21ce19e43c486b900ee09bc16740318136017c01c802d047a0164052960f0076016c04f804326b215b43108139061a02f406d805d006238cc78b80eb086e439c0d981b51dfe03b478940318136017c01c8035047a44b4021805b20920164052960f26b215b42a9802d02720c3405e81a700ea39747298e4b086e104c018867504de09d403b8e4280eb069c02e80eb00ea439c21b8da28137017c01c823d00b20294b07805b00864d642b6830d01be412406d912d1f32380c7f08f0f02a239648f1826f04ea01dc7bf405f847a0164052960f00b6027c0219359225a036c05e80df061a18842b6802d0aa600e404d80c50abe04e414a8dfd1bb238440028389034e1104075813b00be439c33d8dcb00c61bc470483c1071a12dc0f28e0c852b08f402c80a52c1e00ec02d809f00864d6489680db017a037c18686210ada00b42a980390136031409c805d052a38dc79080eb0882439c0da8da71e3a03b618b80ed1b2a4f5214ac05d047a016c09c8043061a016406f80bd2092069c14a8fa51c9a110470d429580ba08f402d80db02ae04e4021830d00b2037c05e809f225a00ec14a84411b6209bc13a80771f110a5687784b728d6136a062c035027205448018f1b1c1623eca0d8441034e017439e805f21de1a2c77184b9039a3ffc0c0932923a20e8a04dc433007200d4016823d00b20294b07805b0086157c09c80bd2092036c89681e7018a0a5414c83d506861bb4377910120c61a4435c872f0e1a0a840a88e171bb632b465785df08da069c0e682cf0f8a026a150c55f061a001409d85cd1bb90a6614a823d225a010c02d80db2092016405e80a52c1e157c0168039018a04e41868dff1c02374c0a885df053222c43f683332152209214ac23d225a010c02d80db2092016405e80a52c1e157c0168039018a10cc01d809f26b215b43108139061a0174097829502a20a6471880eb21ce06cc0da8efd1e160c5cae384bf01da4f5214cc433006a069c33690e70dbe03ac2e68e56852b10cc01a8fd71e12069c37c40c5818a05447d58ef91bf23e5c0d3805d07aa35ba062c139061a03140028dd11be6163c09d40c5886601740978ef51c92069c70d4039847a0164052960f00b6010c9ac855f01be412406d912d052a00e47388db91d2a3a5c0a88e1f0aa6062474880c50cb60d0a097c41300620f541c483430dc60eaa01cc295047a0164052960f00864d6401680392092036c1c3803b047a0164052960f013e010c9ac856d0c42197a01cc039047a0164052960f0ada010c31080df017a027c06d805b225a370c7618eb71cf2017422085df02ae23ec14c8317025e43f421383e71d4e0f545e542999ada3a740fe81a904de439214ad0491d2608f402c80a52c1e010c9ac856d225a0a5413780771b7a09d47444295805a08f402c80df017a036c02d912d1d5a3acc73a8dbd1d5605442ef8e2123c2438c330402d847a0164052960f00b6010c9ac856d061a412406d912d005a36a403b826f052a0a6414d8e071fd63c5c8f181511cb90a667cd8ef71bea054465242959d660a6c749412f847a010c02c80a52c1e188406d805b062e36940ab4077807608f40218059014a583c310809f27260ba4076805b2156028c9c680770c1240841ab402d807608f402c80a52c1e016c04f804326b215b4310802d2726)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x528a050c3eb19b500fe1eb8f5a807b14fc9d6403b9a0e052473e401982361ebc05880b322a6028445c8019007a00ec0a58335065e00fc1bf831b1026210c08e813c807f00ec09592db095600fa0a5c0b10032028445c814b06fe4b6c08e83351031052e45c803d06361932050c0b1023600ec27180a1070a04aa050c11b09c602c40599153007a1e6c3d28f671d6e163c1c08fba807f109c01f803b1cee07941ea83db2bd90066058811b016600643d588af029621cc44f915325b9006608d84370032062c3cd81f90236006405092d303161e5c30b878b0f520c1437585132a82227a0c5c01901424b4c058811b0166052c8a9864d065e1b920a5c3850161006600c811b023e052c0c580190236047c19a811b016200f437792db2c7a204a050c0a10969062e08d87ae8297209c08d87ab016200f496d837f06362132050c437245a0284aa98436817f050c0a08d2a8143046c05087ae815f0a9405f40a183e20b3c08d8019024210dc05080b105ae192415f832f0f6e1ff442480af08da16f41b3832f0076052c0a48c9f19aa062c8fe446d886e00ec197883b0162212416b87fd0b7a0d9c305803f028605046918ca109721e3444f40af8236028405781de829716f407e88350c4e11b43b9867d029511b601f86270ee2192c2f2845b07b207942558eac83e3046c00c81f1024110de08d84370fde1e3c32d843702361e3c058803d00761cbc969831b09c21ae208dc437007622e4237889f0b9a1f9430a86270ed61c4c08d81d902aa03f408c93910fc5046e45c846f086e17343f286150c4e1dac389865f01fa046c236465f917211bc21b85cd00761c3426d81588b9b11bc45c86ed01620b5c12486d30b9a1be432f876b113e182c3dd811b823612d23ddc01911062014aa287bf024a16f482f838f10b5173623785cc8da702c4376824905ae11bc45c86d30b9b173425a46d3913e197c3b587130eda1b4c07e86f9861612d2369c5070c161f149c8888d100e14cc3e0465f8c4e1854447446f8cbe222445c86ed113e10dc36985cd0df2189c3b585070c1602c423787dd0f760b5c12488711002417c2de838f10ad11be45c86ed113e1b4c37c86270ed61c4c28380b108de092418580fd094a0e9491f446f913e1b4c21b846f08ce1faa237c8b90dda1be431387730e761dac3898507016200ec29d8535038e144c0aa86eb01fa0c14250824908fa11ba37cd2d30df11b4e32f80b10076006436981250de30e140aa46d38cbe1b4c44f88b9007607640aa80fd0f9217bc37847c99172141c3e2860b01620afc21b84a10e2e192c3fa82d7116a203c2de85e5241e119c1b188188f8b17ac2f992a88f6711fc2c146ed91721bb4058803b0f430e140ad478983f64b32376c6ed086e1fd401e803b03f2094a386c70d0fb91bb63c480b109b61bb41c095468de3222443b86f111691bb63d086ed27f61b4c44f88191026185c37888228ddb00ec07e815503b21bb23d0c83710391cbe21b872e8f13197c25a472f8f121fba058d2cb016119b60fd82908cb70cbc3eb444186fa0e1a0f2c03f00764c4c750866d1d5502c60588437007a00ec220865b03ca197c243872f0f12095412787938aa612ca3c4c7d1066a1e3a397d0a9245a1f5c197878e83cb196c22080b1086e1cbc27084b503ca0c1a397c70d0fba48b425a470d807605540e388990c16227c25a830b060e0314303862d245a1ecc1b081fb0f9a3dec91987e08cb711040588437007a00ec43987ef049e196c32f81f90969196e44f803b0f56196c09e4441888222e232dc467115d07c605780a1007612d408e811b03be07c43d544418162110432f88770cb61ebc19a882c8ddf0cbc19487928cb7197c05780a1023a077c969865b0dcb1e5c4218e768cb7197c19787ae8c9b0cbc41a4441816202bc050803b096a047408d81df09c204ac3d740b1886e00fc01e803b1172110407e80b1113e136c326813726020e942a9824f0fc6525438984b523661dac377464d90d221ac30a864c816322e42208437007a00ec32d80b10af61f72058c8b90882196c01f803b016204dc9808553060a181c37240b19172110432d803d040e1be444488b90882196c05880af007a081c826838706fa417c44f80fd086e00fc01d870d0c4e1bc43b5861f0e2652541d280ed03f21652386c1f90fd51bc6283803f21064aa4289932c8cb7227c07e84370032049409186d303b20e1c3fa8877007a00ec12a824f03ce196c30985931149196e313876b0d7a1c4c32d881d106e11ac1b9885a8cb700fc28384a108fa135c28990831169110643b84370fea196c01d815503b200f412a824f0aa611040fc86f08df3185c42846f1905a222408287c88ddb20b419488850f6d196e21b803f007a00ec2718e250f1e1e6c12a824f0aa604da220c03f007633ac72c8e5507ae33ba21bc89f0cb621cc05980a1007a11e44578467086e0e0418d884b0dda08bc18784408ddb00f474183111ea510de21b803d00763d3433dc22f1ab5196e19b865b0f5e19ec25b84db0c2a227c5a280fd1112193632693908cf71ebc32d803d007619ec26d832d02b61bb441d8237045e551c1bf8f4e8cf70cb433d88508dc716542aa467b866600f4103882c8cb7196c37887a10cf60ccca9d86e30f251bc632f84b5065a046c854883a8cbf136432f93248cb7) (ReplayFast.packedGroup 6 0xd7c1ae8a76951b2a341b18af496cf31e4593850d16392d8e5b18b670a1a2dca5b1c5090a0e2d8a675c60709a533a62c78304932b2654285851116cd2576285850912b929e60ea815a932f0d9c1b08a78932b26542848996971f18a45c74cdf8c5227ba5bcc6150c2e2de2669c16d0d720e0c0cd4cc5a4925402660ca7b131932ee05c821881ab03541464cb1823a1fba413c513104d32be0118be71366577c55a4cad8a825442652c1f928b528361d8882481f31abc07c48cd941a0ca419788cc97d7163c558c825060d28365068335119d2616a8f837c92d325a41b38a0692e725cc5f585b9156125ce2da85bd155d21a628788688f831f044b9836313092a3e9988b3686870d0c5478367131d32862f9849e993f143c28389e8901f0d944074bcb86ce0d8c4c14ba386c20d7c4aa4b9987621732458c2e9116123f694f88fc8f03506c090477d8efa2d22385c70b0b761e025cac541259e0e44a294b4582961cac9084b138b6a4072446c493111922be1d888ae960f18545ee4a8f85ee0d8c1a148238216208a541d50302952636541835f06ce2c1c00b898c94f70d8c1ae8365154a005c4bc4a6f86ce1042507c629193126ae1b1835d0686005c55449a3a662127c2868c0e9317151441249718c0a117a49bc62914dd23f610d82ab0515239e3098ae69173299c2838a56916b0ebc40348b1882e2b32457c541106d22b69359472914b044c25948a18a8651ba44fc5ef0c264a8c62341859c263b9c0c28f22836324e40d8489984365264450488f86f60c6a446c6232a2d2226041828c910b209485448778c0a21da441c3b3249e56e243bc5fd08bd11760a5854508b921ce2ae825d875e052a0d8cee71fce3fec7b68fa71f16402c0d8825c90e3056406d815690d71d7c18f40bdaa121abc05e412989b204a23bbc5450eed21a61b281050b052196391944490c32d0c19a894690b7121c26b485783a605ac6db4851891e52ca426c2670b5d210e421836306ba27e2425c939066a010a424c5070a1a292a421ca0f06be27da037c0a300dd20fe244860890772c942848b40906f105c3c54835818e4762419d27514d520b629681c109f5209e1f1920682fb03c40be421f85de087a264c5bf0991209608a814a904705bc4d1481f8c420ba4814481d8226052a40cc113003120562dd881e902703f4235480f88fe0414370c6e10941201e27e87b687774294175952506de201c3cd83bb0a8e04540868800900f0dbca14480589221e6a400c2eb20fa42943fec0f102411fd623288968fdf105c25747ed87fe16aa3f5c07f03391f9e16b956d279d1f962e885d301751f8e08c94688fc30cbc547434986d20d223eec2dd05aa02ea3edc7db065e0cb446847db92020cdc50f432b86562d7a209c4870f351036ad4811e81430284961840d0826337a0a4c149033d1f5e6c681431d811f4628491fc8f9b094c8ce82508f9306fca4647c186ca0d9c53d4019803251aa3dfc01912e11eee00c8d9c8f7300646cf47b7803236523d7c0190f711eae00c93b8852b006414a468780321a1a3d4c0190fcd1abe00c86ae88ab006422a45278032149a265c019099508a600c8228841f006410742c980320b221b7c01906dd1e9600c93868f3700649e043bb80320eea3cbc0192ac90b3600c82cc8f1f0064879478d8032239a3c5c01929611cbe00c95e28e570064906470d8032372237cc0192b0d1bbe00c955a8ddb0064a3246eb803254a2374c0192ad11b9600c95668da70064a7846b9803253ba354c0192a1d19ae00c866a8cfb0064a52467380321aa232fc01929c5196e00c94a888bb006422e464d8032469a2e6c01928c1163e00c94a08a3f00646dd44fd8032527a278c01928a912d600c867288db0064939443b80321ba2213c019206102ee00c80ba882f006480f4273a7da13f20f8d1c709f106de49b8b12818b0d749f24023803233a43158be30c522fbc06281b710f207c401183ff09e251fa011c0190912150c13995ad1c6a486c27d8265082e115c0ba80230bba15fc1d883a284e700640b8909707fe51fa0f8c62b17c618a45f7887919d24fd416741b7803203143148bef0c562f8c43c8ce9036e0fdc236804d075e09cc0f841b78c522fbc2a18be7018a2fcc5e7847108ca32ec0db862b17c633a466184db098a123c658860906220bbc5b041b7818a11c45f38bf3179e119465d8cc5036e2f9c5e784650c522fbc5ec862b17c633a431885f30bd62fd466184db08760ffc95480fd084e126e17989aa887712dc66285430c5638d466095ef06a610ec764851f197a1cac880918088db4254a004427803221e401143eb88ae45b2062c0c5162e11b45fa40c597ea2fcc674862d07d6109c5ec8373018a536a213c1c30a2633a41758be70c522fbc3158be30c6217cc843873726fa150c5e783f725ce014422b835122d90fae00c8ce90c522fbc3158be310f20fac5ec920727ea0ffc01143eb99d221e43158be30c522fbc21382eb17ce2fd45f9849b0a860fac5e78471086e119466184db1d9250dc5b090b3065a2912237c335124111b6674832906e62d8221bc01904e5109e00c827324250fae1fb80512b2e13e2167c01904e6554401141f1a44605d401141e58c12062e00c9172829700640114149a9f2068209ec62b2059046e1d684ac81670d440bd40b18032)) (q (ReplayFast.packedGroup 6 0x468a559c0e103be02d416f470f877e417c8d986291bd2136c0258be325e2335c0c6826b0dca0ebc0448277156625fc5658ae315822aac1b0870e99af417c107866d051633569f3808297c7136c3d046979b4a083c1d7818d0dc90efe0fd943d0d2e200426f8be30aa60efa5f1cddd0256254a34bc1fb287a154c2ca862909b6012c34b81fb0aa6056407e8303021a1b1409b8bdb13622f5c5598b9b88fe0d9c2c146c58aea0ef68e1905d07791a5e26d81fb08e2056c0ee93c30c9255ea338c23723a90efe26f85950a820efc7128952877f137c07e8121283615d409b8bdb13622f5c6f88b9a854307ec8d880b922a5023e0478dd883c308bc7b183d91ed5023e11782a11ee6166c7b2402f845e3dca012c025011e0e4c69f83bf03c2089c19f86c70d8a1a5433881f3005e33521dfcd371a7a166c697408f99b6350c1df808f03c2089c0f98697067d023e69a8d3907aa34ca012ccd707262f8c66c833f004a00a43628db51bc2023c6ef4cd799ba3364012802919ad350e6a18d48930b0aec4c24d459e5a0f647984be3846a08bc79a8f2b0b363cba498cbe312622f9a6a1cd4307aa35126bfc33f256a001266ec22f007f00fc1ed83d91eb100fe01f8f5e99b7336c67083d519b9354e6a98d8f0b3635fa6f1cd5707aa35626a3d14917e534fe69f8d469bab0f6c1eb8eaa99b30cfc365865326821d5c6ea4cd78056378a66accd519b2464466b4e1b9efa3e5434f8ce09bb336046aa859b1b2537566ec83d91ba938660608ce09bef119c3ac40059bee1d5c87f80049c2703947ef4e1187b2401a704c4ab075a36b2703c417095a12bc1d688248bbf40347d485df200108061008c8a8a9318142a48ab09c0342a48518621283504b60968a5e84b7096c61e4dff84b62b2a6fec461185131f62e189ea8403080463e4dfb8172441a6fac1c3011602e41be47598eb217926f9d5ab2b8d15f62be83208bb30abc2ec4df188fe37aa6f6c2951896143c60a85829bd7143c31683610b0537a6a1e820f192d377683593c29bb707ec6ebd1a30615072623381c89b571cac27e8e6c9adf21f41d988a493af1424281851113ad0b2643e82c898df12246d5839309f52f86282850313712596525851112c927864f0850518dd298e4b2850514c52d9617786a109f92b4630a91fc958f16d46b74abd90fa4c6c910810f0e552abe2c9855494ab2d94a3149e3957a2b1c5688be1155d0fbe52a85070a1e278a184c4650b7608942d0937d0bca55c414d81ab21a90b261d98018841f1e8c0fd820f021a0b241d78ce8841f07ec184820f0c0a0fba6d9c0fd021a36cc252420f83f61e8c1074af5a39a2bd26e4c1fb1b91374e23387710c960eaa0ebc1d7224d374626c91ba9b97028c0414dc9860a18141768dc584ba156a6dfd2c110f536f689691b9052136ee43e8db9882e56e26d9c3a5059136c63d1923529ce163a6d7d411029536b62c783069b571224a5c934c98ab16e42db88e4939b27342828c549b530ebca5e4da78a82205a6d2d2f10ab9368e2308b208fff532c3ff83b10cb532c698d8cb12441367e85b957923ed3676971867328b9366e00981f718c5365623383aa9b23096c3a44d758b86089233ec7a30cf935be2db8b6a9a470aac1104d218ab654dc658c5451039318e1458291203655b24c5d22110fa262c98d49b798c626da3bbc5410eed10f6063843c97971ffc65841bf86be2f2a059c1bf0165340e01094b699f70d34a674cef89164e0a656c04729a5315e2839208987b18a4905423b847616b221cc62b08711e5e311879697531394adf41c98a160722374d5190dd1149e17885269747141c8fe44cb891e132a28ec0ef0a391cbea38872e8bf7183c2fd46658b7e1992576c7d9082d0b263d182c88ddb51c4376403d8c3200f2556c593195926b61e389a189c6134a4bac1f9234648b2431c97506c2218a4bac9a106be25d24d3c9a706c22ab24d3c9ad06be26024bdc97b06ce0d7c4d3497b954e0d844bd49cf8b262bb24e2c9c524aa273a16cc07d05b12dfe7ec8fed07ae364252ec61f0c0a29742c74b519f9a3e5c2ef8fd68953182487e84a907692c2ea0289c723f92aa6a018a0f23f929761e3859094ab30f428589c49403321c2838c4c8777217c1dd49e9abca13fc28289e892f3217c17588170a9225e24e1cf8d226e3dba486c9c30a0e2dfa2b2c62d0bd617cc31489a71752159448649ff865a28024afc95f06ce27fa4fccba312b20d9c4fc49ab802e26ac4d4cb0b06be2a1a4beca5513520d7c4be4a5586c20d9c5544a498c5a18a45a84a4783b2055242bc0a310ad21264248a550a12291a500d3df15f9260e62b849e921324241978982932f0a1c930490994520cdc4844983865a235a4b0c961149229743328a0092db265c4b6835f13052656194899498c713fc4dc4c3f820a49524f2c5b52a99266e285898f93360ca44c749c793ca271c2858c3e93cb141c28789e49347315c4d14a4d980a16dc6314a0582e6281427c86071bc928160b984fa92cf259c5028071149928be3168629145d2de63098b78914b180c452872a954b0ca45a149a5932a0ca45b84979904a42924abc95712f20d84552495786ce0d7c4d2495592ae0d941b1895493ef05d485a495792ae0d9c4fb4aad86ce2ab263cc34f037e2bd69288306951b535c92c4a77951a) (ReplayFast.packedGroup 6 0x150498083bd0b0a15fc2aa839120ba16222a8c6530122136c854810d0d2e1a942a893e326022fba34bd0a9021a03f404882e90ca6136c2cc86210a821a9456683bd08fa1ee4980907d135e2f4c4b98deb172d194e26d815909b616642ca815b0aa6024404b8833026e2fba2ccc4db03f61e8466b455185522fba19dc9ed189650f45758c150a1e29ba04bc303021a1b12048c09709be02442a881419bae088c17b802d049607d43348f251d82200413581410675154604b805b0123025c4ba809085533f546c6918d07b6569480041b1876a11c41c893008123025c6eb8097012206c40fd85990aa2194c6cc84df05523e3434b8250855355e4134907b1ede3b0415482bd1f820c54a6046978d2e4c0482c8ffd0b360e44a26900c8d2f39bc4568ffd0d27166c80646538362025c26f86511c0209ac2ea93e31f1a40346a3859b260239bc7fe45998122166404b84df03621f6c7ea8d8d231a0f6c8008471282240ca2ccc1b1012e137c85482e90242008407a8acd0b31194685487fd27f916662ea83cf201a46346a341b1812e25d40d843618ed61c4c3b684a510c6190a128c973121d06c604b8dd7036209440488553012e376c400826b0b2a150426f8e011bba41ac0d782bd0432176c1b083071c4a181c30082ed0fb624242c8954916a2416427b8d5312720f6c7ff43618f0215d41b042bd814a0af20d8c2510122154c04b8ddb100209ac2ca854109be38040958387216e31e44c28dfb1bea22fc0d8830703061804044859120b201120d8c1210f02008407a95a90aea45640d844759bf61adc85c847884a302442a980971bb620042ca854101020a841284361826e1f6a128cab304a10af605a81de84a3137c7008629025622fc2168d99136a31548fe836706c2238204bc097057a0b2c8d9905f061605342208059104211d41c382b704a111d6165830b2366417c0a6844100b2088c0a881390d250b2e09c82f7209200b426d8f6f1f5208ac16581f508ea0e1c7e09067061e429413589c288eb3dbc83d865113850b2e0168f6f20923ea411580db00b20e1c05180a701be567429685df278e299a15ec097012218a415e91b320be0c2c07e814d0882016441092b90dca2de432489b501064ef491f9435157e0e943b582cb23f90af604880970c52412401685530a9e092c823917903f644b406d8595013e029405183870e1e1b942168d9906fa00844da8abf0c4e0bac852907d23fa1dac36280fd055a1c0c389843707460f8c15e832d12be25a492a8960857b182c3148b8716de2a7423a899e835b34cc09c814f23923ba47608d8d1e8a06b411a82bd1f5207bc8998f8d2af23dba15ec37f20e23f046e78f6e812f025c18580fd20be46cc048860b0c5234cc2cc882125721b945bc94350ed61dc4389864b0c9226d432986770cda48fc55f83a5057a47f2329c629057e0b5c55f874f12ae25f42e185e28c930ebc91f4599812234cc04b830b01fa417c8d98629077e26d433b8be30cda48fc55f83a51b3247f431392fb10c50efe82f91b30d2d0b2e38982bd894a218a04bc13905ee07e40fd84db057a056c0ea81dd0c92363404b85991f820e147d48237077e0b2c3298f6f0d960c3c19c45999c2a0dfc83d90b71f523e346af869f225e0efa04bc09103f607743248e1503f204e431490a9021a1a9404b8d6d0636175494d929f201a177c92f8f8d0b3226c64be8b0a812f0dfc83d8fa91f1a09d404b46a588e24a946d742bd89b607ec0fc80910aa6165469981d503ba19243528be310660e0c2168abf1b32189c3b589b10ae215d42bc82bd10be0bac8e186e4857b09ac0c682bd0dca0f1405d49b183f6182c09b8cae921f182c3138caf0ed520ce0ee864908e255ec9e146a59a6607e42ca83831ad91a563058629162627e44194239814208e4352871309423002328c3131d810b2e85b95791b3e086457a80b90572525c9e185df1461078e064829705961ad4328869d2591025e064823705ee0c3419c86c90d9a3b0435a90f7012e0b2a048c09103c64b32349c2f705aa0904136833b9d823dbc18989c28123078c19d84df0f1207e4400805b04d61f5c4778091121d0cee0fc81e309b60cec06d80592092027c05380df070e1b94ace85df28222fc46448c2908c2400219dc4db1bd207e40f18789027218a417b815b038e077432483850eae357c34a821d0436526418680b9067608149e183d10d96385c6c793010ca61a4a3abc04b14e229644b58a43141229a43068367277d1a562a084db0f1242241c191f70aaa35b410c82b90432063405c86e527860e442ef930117e10efe6c687571c290cfe140884683c734bc18581e3234507ce8358ddd1361078e1df8d2f23664ae418582f70dca164c0f184db03e60534127822120360ae41028fab1e8e3e3c0f78d8e83e70c14303905f23660e1c63c8df5247e13dc1d78cac83c7088c16a824d04860b5c13482f702720cfc363869509b608142ea8f471b1e078c01481f29a67136c0ad4d2f83f20efa4d8c3cb026d0efe1df89b119b346cc5ebd05f0616419c5cdc0590883029405180dd088126c61df805b1bd244b42ca862901b601648249179005a154c0fd8387014a028c26d804b085a1c3c1be90a501fa2bcc66c8bdb13622e6c5eb4cd9993a404c7cf8f67045629d2387c2e9281d0efe1df830b0e1e))) (q (q (ReplayFast.packedGroup 6 0xc2c26f91b320be0634506812f060a181c21e809085574c4467e412f83f20b2c048812f09be165415493e311060ec42388beb26024b0442f8550835b217c41e412f83f2024416584df035a154c1d883b3025e2fac05692c110be0f2c9808550835b15042aa82cb09be0aac0488097060604540d685770d8a04dc0f98a448aef150492685790aee04dc304841710be21f42a842ab89be024432882ab0ca70ec45f542ab8122137c328854905561552328c09f01560b7a155c2cb0122137c04080970ca249347098303022a157c15586c5026e1a7c29289310dbe2912155d36505560b7c04f88b08ca34934256848b211d183601f822b19ba35647ca83d51aad137e04881fb060a417c14a952309be0a2c67d826d0b5b0af41c344df860a18149109448896317546a3900c8553493415482ac887b0b2c256443588c2119c49240c3818608ac33d40c39c82379c7a680c31da104be2389347115a04ba20ec7df0f3a0cdc43a42cb8122083e14a84e0835b024414a84712a361384377412f875a0d14afb8ab0812f53242584091835a025c097830b060a1814048860123664ae447d820f072603a2107c20f025e0c14302809120be06d2107c097025e0c2c0d683050c0a18043c093cf041e4d3a156c931052f149480440af852e050c7568ec3015e370a14bc1431d0906b60d68975012d06b604b812f23664ae4182858f01220a5c1278d3303ba07540d686e6852f025c097830505da417c04882d729ba099607486731c6906b63f2821323ba05361fd80ba825f07e404bc09700b6025c097814d027244b406d9049005a016406f806f09b6017680493c71c2a3ea48008f6f1e4a06ac21a805d052e00dc165412f812e1654097814da3660c2c82f814c825f024434b855f0fb2025c09c912d01b64124016805922f2154c37280a300de136c0108157059e0ab40978a451262501c7d3412f835a099420e812f052e10f41ea8edf232e3ab221ecedb232e3a9a20ecf9f1d6e3b8c14b919684cb0994115812f9bf23e5c0978f9a84cb08ac7cf41ad9ec23d741ea8f66812f06b404b8dd6835b025c8d982f70616417c0d68097060a0bb404885950fb203a4339921b0eea174469981dd03aa02ea04bc09709be0994852812101e20e0c9b3426589be10f404b82eb10be02440ee81d5214a04340a7818b235e1ea4339841d2436099405d85d10436513c31244df9a66025c26f86511b3e4294090812b01e2194c9b344c98046256c51c89fb146e1834264400d801a16b234fcd711b0635dc0978ce28d2f41642b8921a887b025c852843d0ca204846cf80f126ce0e0c26f812b0ca70e040f988da887b16542a7809705d6217c04886e50d2e099469981dd03aa02ec2e883fb0b5506165e6832d16a903966b993331af1025e04b80e509b602440c28789087a10768d785431c6a4fe482c88a308a20fdc20e8423a0a64c04498900881c30384a8e4185812e136c0488159021a1e248d78673027738d409d921a81cb025c04884db1a6604ac3c48543235e03941c38c79211638d49fc90592486228c2288051083a022c0c240e5812e02448d783a50a864a04a6f8e3505be416445180e500a24c044e08023123a238c4638917122a16f41b38422845b16b42d7806b0315025e32984db03f602442a18595070a025c11685ad087b0af4133422d8ae615bc0f987811c4a236a04bc65309b6154c0fd80910fb216541c286e502b20c0c04b8697271a08b40f9847108791a5e71a93f9073e15a2329c0911a66194c2ca85430aa638040fd84df01220e1c095908b216e11d471a81f320b204dc46846539a66024494084df0b2a150c15085531c6a4fe470090590ade04dc3c08cf1053910f609b8a44886334ec7a083d91e750a76468891f065a24020c2c9392602061446340c1818253547ed843120090306060822f1ed63d8c7b88eef1d0e12e421e40c19a9a35546958ce51a0e272414e80c1062643ba1f7c3ef1a95187639586088aa321bc433885910061ef440d886c87df3d741ed8f6685970304866420384062f220f9c1f3045608bc6ae41f39a9608dc7a7414182820c4c1878e9c8283495c7aa40bfa50a0e8a048c1f3012202fc26f8140817f07cc02d809181224b340f982cb012302441f781f3017e092c12691b320be0c2c95c80fd0dca335c324861c817f07cc05f8cd8829b05345cd40bf83e616542a0912d09b602441f79049005a036c02c917903f6154c38780a5014e110434b842d0bb6429404b80fd0b2232643088b51017e182c313876b0eda1c4c4f189c50a661f149ec40bf98960ea4612403b817e00ea01fc03f1a8507ce2a881f31bad15d65ab953883e707cc2a891b325721b9418580fd20be02441f786490aea18764bd86528aeb0b5c66b455183f207ce0f985511bad07ce048855109b607cc0fd8cd107de20044bd87d7129624d456889490b7a23aa0f9c09103f60fbc2a884db0b2a153c7008697100225ec0f98e251296252449a892f127e241c47585650c3a16f45d141f38b2a153c700855302421e04010857503e604dc150859988ea0e1a2a8c0910b320fbc2a8809120be25ec8d9830b01fa0efc329cabf29d615fc4f68c65189611fc6f6457fa8a247f22a8c4db0122194c2a88159060604343528697260215fc13ec27d27c6155234bca3f0b0b2d6c1968bec8aff) (ReplayFast.packedGroup 6 0x2fd41968b60825b12dc04b82ab062206cc8d68134818729144fc94eb157e26d404887570d2a15fa002c07303620c1c302830b0452429417686070c020a240fd832b0b1e0f1c2198553270a022409c855f08e229742e480050c1a0554aa480c317e62f3c2328be681870bdc061812d045e1982002c9b508e227e400280231482287c5218a370b765102002c091007e3df4870869d21b21ad432780051c350a2603984e309a60f1c6ed832b029506c60d885950f120cac11481b105120aec181810d0b2a08746af872b00e6109c3c4808908e229141188ec90c1216546af813908e201cc1188091098a00467b58d871c1e3aec7f28011200909462ca847101da46bc1288a428577165496642898b2a26d423884e32a4e1b6410e80231bb646bc6af8801041d06c61148073087604341448303036201a404f885f11120632144d05f05761b9403480650512063215dc3050c0a181c82f810d00e6187c1e3854f070e571c25c82bb0cda372c1be454fa09a134a25cd08b04ca02c221dc0730c3e08a42a08780845308a49168229052a42cc181824f087611d615b85ad044110ee11490b30606164c12b443183860322114c229061607ec2184433878e0a62218c30705da0cac218830700e6121c2098299083212ca209c30b00e6121c3c9422988260bac1148433031908a620983030c02045403988250876165423a8391045111d62ca8115090e134c25582288877180424383c709a60a6425592f088270c140fd8412886701a404f888888270454039832b082610c62ca82cdaa12052a165c4e30f750ab61569309060d0ab682684ce80bf018c02f42039ffa1a4c7c640a19a9a028410142a98172029c16f42a19f760f6c7d8429d872241a213acf1f07b23c52118d301230a1b6204bc231012e0f5c1ed8fb284633ebc6b083d91f59083e5218a3d146e29044fc866e8407080c5aa420d8a8e06f20f7c541037b48140d8c8050295065e76c8472825b356c67082751aa1032e1ed83d91f2502c630f8df309ad0246048846108ce293a048ca6708c6292a039c0b1019601cc048812d0342055c8bb412d83b219a2065c0730122045c833805b21b6029405182dd070e07e4064d1b320be0df2039c0730163083c26d4073812202c403983af068a196a039c073016202443ba8bcb20fe19cc914847103620324065812b0d3d032e8548091032213ec15640c9812202c45e5807301961dd40d881f90fb60322065c0b101222f2c3ba8073236606c406487db10421f346918256819311c40654073816201cc2a983af068a33a2039c0910eea02c42388bcb0aa60ed48d9830b072203f409682230b260324039892b123e24542ba891680e7060421882971b063adc014813f1e3619dc1c28e0b00e606f2064c223016202445e583b5072246cc185847103020bdc0958677070a4ef4127822120360a4c13b80c90fc2065a064c431037a032480a82a919c504b6058809117960ed41c887750aa646cc23881ef053a10c414b8d831d6e3f8411a812d1092233c46b88d511a6185c25c908283df0244058855306162f2c1da839120fe19cc3ba91b320be1534238812b0cee0e1433681b504d609dc50582cb086208c40decd5d1f3e0f647cd40c99b0607bc7c240b1819202c4aa985550287150443b40b1819202443ba92d50656196c0588021282207e435286d90fb6032e0cb891e8163156410685450161032604887750192032c85482e92aa604442ca86c5026e1884694838302562482065c09101924b54195865b0a8a156c0fc85950abe06f421294bd20b2149409b89311ffe362c75f8fd31fce032c0a18432837b024496a832b0cb615142ad81f90b2a0084064843d026e41641cd86c5078a0c0c712857710ae14b427a419797b62d7c36581bc819302449f5809108e21e841a286b7032e46cc854955303f6044432d82a10b2a0b3436f855f0e1e085c21b818f002e14941c194d1025610ec49c842f1f4e362c7f38fd3019247620cbc09108e21e841a286b725aa48fc32d81f90a9e0a842ca86df002e11d42fb838708560e8c0cb94c88f4311c482c844708561e7603d84788eeb045cae646df87ea175c215807b0fc917de35b847100420fcc92383ed02fe17da36ccfd520020f6c6c646cb97e22f342328be4825b23640968a2a8d3f4004329c91d1226119448d40979ac60f546b2409181220a5404b90db013e105c2708653095919ee2318467183504be13385b081c303b443c4097812e024409780e123660c2c95c8a0c8aef149414b843592723ffa154c3d91c090a5e21a894108c6248a097c09101c20c14303829681c307e404bc09701c204ba14bc20f0959038618580910fb2283407440afa0b24a1490d409781220aa404b81fb0656194a04bc09701220a54107924d0fae24e414b40978aa6024414a82a9025e07ec19585430b2a2bb434b8beb07460fd41ff83e3011210842ca86970abe2bb42a184e108e2025c09b869f0aee0c0c095856901c207cc0574421aaf210849fc4577923a244c48d89170db2246225ac46516b10aa6097809105521f641d8888485530244097857705d242a40978091052a083c1548547108212d441b457785d216545768acc89bf0fe405d443d8fb6290c165c7db0596247a1e5c31305573a846ea82aa8657217c0c642cb8fb60caa097c091025e)) (q (ReplayFast.packedGroup 6 0x39620c855a81c3187c4d6408f88ce14e2040c3f51c690096420820c800b01cc01280052ac6554c0124005804a0ba40028073068a07ba01dc0690bbe080c45440258076009400283450102492c070808f060e181420c86e313760112070d24b088e40f4817408f811e492c2128391079a07ec05386f2811f492c1a28073060a10648d186e5078640bc2124081800a0d1401d8073078e36b401d802500e60f1c674861f0606109c30e8609021a138c3bb403b810200ec0478595000a03840728306824311ec076cc35190d038601280810076023c076821d0b2a00146d781fb021a138c21e93011bba045409580e0822b0aa48a940ed810200ec0478595000a0c14072c2ed1b5d030e7f88e111b25023e0128081000a42cc03986070c02268437281f90c91020642f823c807701cc01280051042023c040803b060d020600280251042023c039861f0c0e181417682eb053226842a9814b270a1a841fa83ed0186454c04040c380e6187c06195c70c7e0e1c29582ac818701cc4c2951f070e445415640818532154c040842c8143185c5d1408f80e6187c1828607077e268201dc61f06060dbc3cd810d134100960028073004a023c1a2803b0b2a02841838419262d028608a8dae811f00940028073052a4ae47038e09098e4c6408a898b02960c0c8e1403b878e023a012c025035a0a5400280250142262c10e843d0b2a01cc24380c31bba00ec704903f025604cc070403b9bba165401d80e1010255ec8a940e19abe236a061d3011c1203b2050c073131604b49744025800a07e44c5400580e6001401280a12ac601cc23880052152009406182e90c46470c0708207021a0f4c0a584c110f215e411840e185d215f43c040c385d2188c8e18487022a46241e9940e81430ba40398623238642a440f91892986007408a84930142502a012c00501860094ab18072804b01cc002862305d242a42388769004a0a5408691bf0296038400282e900e61da48d990a901860094103810d0296027c03287af20ba07fc917837318f20de41bd8623052a46fc4da813901fa079c1868471096e0bdc2b68acd03f61f6470e847d05be154429583830556329c09a867921da1b3434783390242061498a823901ca0334b104185846e032a090cf95046e349498a8cdb2276344a012c02505d2369a061d55300090096090801d059500465ae84b516a90016008800503f20092050c4e31d920e74372406183aa0552012d2b9060a106491f400580c2001400882d501820284030800500220b5c16e808705aa4ae415f80730492090c82f830b060a109c07e860105da099c1328abf09ae144ca75923f074a00944da80c30d962fc43ac8be4804b4ae403983050c02268418584d72826417c9a58abf0dca153c4da847105ee53ac09c80fd0186009419d40c38c160d84a1a40a180c2001400882d5014203060fc822104a50286039848705ba0b5495c824906160c1450686010c0a03a42c7938509460fe405d852310b5023e2a4858f102d01864108011800a030c0c2859500220c2c8528307107a1814176806108321552030d2810102079c9b98595057e07ec15486e30ce638d42ec80610992023c2c240618b2a11c401781e1011e361c6c08d7b19ca364c6a6840f0ac63072017c59508e202447078f871fee061c8034011800a06149b9859501860afc23880730576079c18180810022492c030810d01821944154872b02963b2482283910462486c26480a11a8e00ba060c0732312007c8e183c30dd6131c53c40618242376c01082a907990046040830303ce4dcc2ca82bf036204340fd865105521cac2138609208a184410986732436211c008820f0991004603081390b2a11c4980814f098a03042ca847101220042109c59508e246bc0768251041f351c0178d92836311c42719527026e10f20c2c0c3000a01cc30f8185060e181c17686f10511061600280730a82061418181fb0ca206f20c2c073060a417c0618185078e0ed42c792d50319061600280730186187c182860720e2468ca24905f0a82506c4da82bf08e216442e0923f076a19cc00f81b105b6548c3f284d70a26148c1078bf3148a06142dd85e30eb61d8c389873b1b664df45e8420f841e084c1148227202630a42308c88845308d41178d44844f34e41138d4884270cb45c08b6f170e198c5bb420f94e629ac52985bb1bed06c615782a929ba46820c3c59b12cd030e0618595030e4294183883d05da0b320c3c0c30b2a001408a87890ca21cac2ca87890ca2541c0a540c3800a030c18382ed082636c432882cc818701cc4bc80c3025b0c0c6d340c380e6030c1e3823d1049030e039861f090e134c255923e800b08a400280c3245a07e495c8073060a093c3038601056e11d41c386e5247e0e442a740c3800a08a491681f900e6187c1828257049e181c10985790a9e0e1c21884d6800b08a44da847105ee06c418590a5060e181417680050b2a087441e8d5f03f6052c04489f9025a04e40618091041e0e448d78186818726d4061420f83f61654852847105ee02440768673036a061e1358a2f1b0e061c6bf8a0313fa19bc503412d8b2a26d423884e30462030e011820e800b06c418382ed0c02181c852830b045211c403982f7051204e40fd832b0b1e0f1c2198553000a42dc10c8421070e0a4c0e380c3025a) (q (ReplayFast.packedGroup 6 0x130ca1a8627139e17ac30b845d074a267c3fa8a9c89872a84305876b0986133466f874e899b26041b189928993511c5a444c38ed6130c263c76d0c1610ca261c60b0e9e12f65c7832926050fe69818b710a6629f21bdc60b0e9e18a461340f9a7e6261a018c36706ca29f2008c03123fe164c00880f901d241fc2a191ff0b26036c106c67308e503e607483a5000a24b44da860b286a1dac3b6871301f208341a1874f07f20f349988329166d08364da80f90c160dec8fe843313964cc44ef40f98be6127c1064031802247fc2c980f900611176a2f8b4086a31c0c8218cae81f3036c2a1847307c603a41d2860b286a1dac38180f90e6211746158c8b195e12f457840f981d20ec43ec8005134a03e4a1a876b01d20e9400283510e06182c657904328ae2c921a8c5bb0b7a51ea018c0e9076200442a191ff0b261f640cb80b9001a406c261835100620934af4814a806300c412743518a861f646fd83510f561abca89814a8987001423ad48327b505062dd8140886718cc2998365151505062de8ac2802303a48ff85930fb20014312801102821dbc83f84db086611d40ac824d237e10dc132834d06a618fc0704475a3fe164c07486250022050426d907f000a1dbc261847521b5130e0028e25268910ceac083b48283150c3ec83b1091220fc219809b016a04b204dcdc701c100468ff85930c4a150c07483a5032e02e4006901b098641fc16684db061650d41a6876b0ee21c4c32581410ce6486c2e0801113462dd2008c37b0bc20044358846701364cc45fc44c38b2618942a187d907620c2c219c4f1086512e684594dd070d12d60118ca3197e0f6466144a387ee4b9c02b847308ae02dc0f84493810611d6110822c886310c45e2437b8c6e0fe42de933106f5117661585bf15e111061fb92e708e6088422586f2887b311461783b917a910ee650874e88672bb430442258ea608941f1851a8863303460186b1202110a62b884d52435109e03c87e50459108666a9522883b10745f98c8b088630aa20ec41d26fa026c5f3441d979e420c60d44199c3a15143694413a7f2486c13380b91db1103e2a395dc87f30fe45fe85bf15910fe62de85bb156d0f6e2338a3a87a70f8c71a43cd953216fc5b543cb92ba25921dfc6030b550eee5698071180d0e7627f896285d30ba456085bb15dd0df61be88ed0b7623921bec5bf0b7a24921bdc62f0c722b5c56c866f15710d8660b8c0f20323012065cf950196378a19dc97f0a162b8a19cc43707e613ec27a942d032a464c214432ba9da2fd2166c2cd0ab50c86ae08403182202dc92884f6861704b405c8196860f0844096430587ca179a176c1ff02950bae233846313710ba62df85bd18510a5e14b8652859b43f46e642cb8a620c6a0ffc43703fd08b6116806903161fb40a542c3899a0eaa15dc45708e50abe1f98044855b327c38d42a18c5631fa14ad31505273c141ed867484d302d413488ca85130b0c1fb847284e7492c8a385aa84a73aa468283d71d5d09469a68ed8847b4fa421542398a8604b2072c18b01ca01a411641499826052404280a302fd08d661b8c8a845f141c646422b9f723efc1ec8d6a8453083c2838c351401089e6258dff1755088605280a70bb903962ea818b0b4a02ac072421daa16054c0d04213826e092c01a420f98a24ebc626420d8c5630ea103c62b1701080e1e5803e83ff0ffc1d141f99ad23ef41ec8fb683eb578414541efa69e29fa0f0c4c304e506c680986ca835b160c62341919f76359c1ec8fb4830f142c60541858542359a08bc021022d05a6423908904a904b6133800c822f0ffcac44111847e0c6a086c613114d03962a5822d20ba1772070c5ed09ed036e1fe91d280e705a403940c990a2137c33540c1870a0672039c37726cd00ee1f683a2805f323463f851518d900160028073005e46cc1748623005a0c82017c005005e00ec02d912d03b2045c0d0403b994a4ae432d8021000a01cc8bb866921b6029405182dd070e03241be819d03ea005c1dd81710b96062c006402f800a01cc01d805b225a0a540609049005a036c02c81fb070e027c05280a708821b9417590a50042151440281510b2a45fc6d788a3243609a42ca802f01c22912017c595005e03867b7822b1f5103065eb80048077001403992b9216607e491684270c02181447d803b02a20394269403b8f020ec42ad4005818246cc0fd8005018242a408880732ac242ac8d9955308ba02ac05687d90bb6027c05684790fb201ac328862305d2138c01d85530b2a107409b857906410306002807301821ffc0fd92d50f46109ca2d830519d20e4430089a081830cac002865b004201cc3ff80c1214e0bac85988050219030619580050cb6008403984270ffe03040e981d909c603841c2810d03f242cc916824f0c921804aae8ceb03221b9c22993ed22d90436271843d0b2a1a946d7823081830cac002865b004201cc21380c1070e166408681a10f92066c1be94d1014a36a4042410d8ffe045c27180e102560adc0f9857b11b5030619580050cb600840398427021a36bc060811728b6265c0d040c180421a9400287ff00e6138c0708231087a0b54060410d86560014039810d06160c1c91693650b2a297415786450341043619580050cb6151403984270ffe045c27180e10b2a0924859860119d6) (ReplayFast.packedGroup 6 0x17c07483b10fb213f48ff848901a22b3407c812d09120ec43ec84fd0296044c0b780fa84770da406d412d907e08ec16b8243025908ee11293cf269e0a7c1278319070d0896183812d86360de409640f981d2017c1d887d9002213f42448acd0f09036e3b587710da21bd406d8347175e2e745dd8ba5202e2ee206dcb1716862ccc59290171681017e074805f002255542a191ff01b603e411282d70486513c185422580be150c00880db2aaa03a407c81970172003412c80b7014e09cc23883a5000a08ec9e7933d24860ed490d8395222a50dc440935b0c4e135413283692a9e4f5c86d8e25044909963b586d1231e15445df423b81d2017caaa801101b6150c07c8197014e06042388223074a0014185808506e6553c271820d09aa0cd414b8f9f1f76382cada8f40841b42b443040f98fb203a483f95550a8603e49e79243045a0aec16740f9aba6156206dc05f002203e4aaa854301d2036c9e78083014e065a06dc0e920fe150c0cb830b016e036a07cc0e900be41fcaaa80f909264f3a07cc0e900be41fc00891ff01f20914132822d056a0566a27826681f3017c00880e90a86555410684db000a1dbc4da827302b211c425a935b1c4a03e41be91fc841b09cc83f848f2462148410641f386662d9a081d29f0635036e0bc93fc81a30dcc397405f81d2150c3ec91ff0022001483f805f1b7a165406881f301b608ec14183850205089614b8434820710a483f87d9044a136c271815506de19cca1b921b2b6e4a840814225a0fe056c09181a081b7036c1c284db02b6048c47881a102d6109a0f9d3b101d21f64148924324361f940aec1d32aad034600891ff000a017c2ca862101d236f43b780d1070a4edc0ae932e81cf11c467382971b2e3ada068c0e9000a1dbc00884710522020c14f924301460ed48df921b072a0e44293911519ce055491894370aee248202fc0e920fe150c8ff80110b2a188406894df05520b7c073805f1db20dcc9bb85732435039e0dc94dd0d5616c2068c01123fe001406880e901ce017c1b9954f265d039e068801123fe00142ca80e920fe4cbc8ff854303720894aa740d181d241fc2a191ff002200143b780890f0a188423880e7037203441c094dd27f2040e2b9831a81cf41fc2a1805f05de4ff4304902702f103462a180e901a2136c2718e1d2ab2149a068d1ff0a8606e42cb82b300b6039c15e826727f209dc2b9810303e6393c7308e3f1c8a034435340e78fb2555c1c380e721161f949fc42b3a3fe150c0dc82b303ba01640ac42b3870e0896845826483731884177837327fa4ddc304857309e616aa0d2c1b911ad04be2df85bb15e102364f589f3136627544df846307724bca02fc5430b2a104c2e885d31db204ba008c0050022023402f80a1044a14c4580405f8022023422e822516c614e426483330a62004c29782d72036366c12781d9070e11c41599119171e163c2ea826d033647f42ba815105f653647758f331e7e3d1c79c8f411d9e069401b805e8a630ccc1128a2c899300141128b0088bb08940468011000a03a42a1801b074a2c0422e801305ae4f3c631924303b20e1c6fd847288bb0ccc51384c91442287451185bb0c5a0d742d14225811a0044002832d0652089450d80a18a5e0b5c0508d9a844b00141948b67044a0044046832d065e185c0c086270ee21dcc325873b08ba004c297825916922d343a48b4288bb132450b8a130f9e1f4c18440a183b20db4850408d802200142c2808d0142005c53b8a49152e2c0419a85490302117452a8509091214c4481445d8c161d943bf864b0e7611722a4c7e31209028630580110b0a005c002808d14ee29245b18a970efe1cec3b2864b01420cd40c0845d972211745b78853109e0c22050ca7714922a5c57d8af7272e2e8a046c0110b0a0014050861706520cbc00b8181169a117404694870a12122429888f6814316140028011002e0ca4542832f0c2e06045b380a1011b2c2454291fd0c4e02342a4876b0ee21dcc381864b0e7647cc41583088b0b001407483a5044a2c041998b910b0a163e4969555145916162c28626844b001419480e90c2e0e943138b4d164a089422e4585970e08945b745318232416c10e8a46879b14c41e64539958e14e45c5457f8f8e15f669083b10af717340a584ab19a515d69d881712abe156c63783b5072a1ba22a7c54f06ba0d8c5518a7b154e35d454f454f969202342a48d75131913563b58713166a1354112854e8ae30ec42e6814b095605b46094559aaaa150c074907f025a02e42ac456d874a273a2acc67317f515463b587130aa208945d09331173d15465d89331174d036e42893b101b6132c37582610515153e5478b288a9329f41af8b02814326a4050408d811a2a02112c7710c961dac3818224899b133454385bf164114e62da85bb16d113264ff84c88a6316f42dd8a9089bf0d941b1896e89ab2c649988b1a802300448f88011000a5062269c5bb0b7a2aea266c5bb0b7a29f2264ca2906522862261c62d1469004600893cf0a5e004c16b81ee87f32ca47838b3681432d245948b3d15fa18a405040f981f20d941b188c081f323741b388c280632d241b284c88023004455f800500621cc41a18aa88063004455f8005098600c437f8626806303e43b5876d157e182c01883f9132a0dea261c0050c16))))) (q (q (q (ReplayFast.packedGroup 6 0xd745d68bb517722e9432c8b9c84ef2cb45928b411676196458b423b96920d745de41e1969a0d745df412d8efa0ccc536401581ce004407d811305ae369483f82ef06e6574c00a85410c42487c166401585ae23f42ca80150aad044e07d805f0022044c310812d035b164c10a89cf04762e52096c0e700be00140968017151904b602f80e7002e3cdc55f81e08227039c02f8abf01f60afc002860b002e2a3479b94eb0359039e07d8011022604b416d808301ce0a3c034854105be156a073c12d022615042ad80fb05b6020c009805904de004418680050ede1bc4271838501cd095ea0d8124825b004408980fb00be503400281bf157e0afc30594eb025a508c3b291fd0c96095c11d86510d0e4cba12bc615280a30243c18c5c825b004402f8113281a53ac00281bf157e03ec15f89b523fa185409681e1047718842c9821528ee0b5496783c90bb50786a75800504ad04b630589b1181257245ee411381f6017c008811305ae0b6c16985950106155c14785fd04da01a4351872a8227017c55f811300220014a11944b29d60782089c0050022017c07d8113057e2afca11823b037e53ac09691fd242a184c2898c8317d237dc649423b857e508c55f860b06e650fc30886270ed61dc4325823b06f647f465795bb141d08ee3b8864b28462afc1a187c1098e0bac2f241f38a5a100c903411381f6044c16b823a822726d40028113037e03ec15f805f0c1653ac55f81ada3fa1d94309942b0c96320c3c18c92822703ec02f8011108e497a07dc05f0022044c2a080fb035a0a2c2ad95f503e615fc1d8939b09fa503a0f9c621076a0e541c893ef273617a42c841ad8022044c0d68da50022044c0d680fb03e6001499781190daa22ba0f9c11325de044c02f8abf01f600442a08005074a005c13594eb035a0acc0ed81d9010a138c13b81f3048a210c19b833311b907ce0f9884885671884aab83870566021493583b5072a0e44ae342b3a0fe18840d0819d09520ed4033817f0ce610dc18b839109ea56ac2c840fb8022044c2a0805f01f60a2c2ad95f505660b7e1d8883685670ed4210839527dd03ee0088113035a369408982b305be0ec4008805f0a825034a758005037e2afc310955905f613f441f817b0d5e052c20b80fa85f74b0443d82b523fa185444942df802206b4002932e8567004408981ad000a017ca0681bf157e53ac4da8257848a0e946d241bf92da06fc1b28890848b182c3bf91fd0e3217bc24f93d1165906b62c995a282b306f40a58607078e135a089c05f002200140d6824502260a2c2bf829100d24e6c69083a502b216541279177213e0464aa781d926b6066c1b4862702be036a0acd39b0aae533c00a411380be091400881ad002e2afc002860b29d605643f1820d0ed61dc432582b30e9e36fc12b855b0c06151425993ff022636aa12bc7e30762095ca8590db03b620740d04257876213f412b854d0b9a39b4270424580be004416f828b0842091414842df8022017ca2582df000a2afca75942303c10b7e02f8abf002206b400292992896508c09642bd96e20ccc1e542b5890e1364311907485074f8c98041ad80be00440d68283051633141488595046a553c1c391770326093c9fe939a850706b402f800505062afc00b860b26b653ac313876b0ee2192c1598f370e9d0ace00b82b48507004402f81ad002e056414184e305661ddc2ad42b58a9e26aa159c1592a02004402f81ad002e0a0c271800520fe048c2a6826b05660ad4a8590db03b6068215ac623049e0c5c8df42b3870e304c0ed81d31b42436c70e824f2aba0844290870c8507188caac954f03b20a0c10e8155049e042c18b8419237e53442ad819d00ca1caa10ec15104390a0e0ec83230c464fac1b5877702ae542c2ad84a9076a067400f80c9039d099619a8a10835b017c00881ad05160a449a7823b049e4e6c122c373053e0e1a11dc5952a0108d61b994ce835b06b44da805f0022001455f944b025b53ac9ad812d037e47f20d6c05f002211640d68421051506b6002801100be26d422c8abf046a06b4a8042358aca0786305812d041a06fc88d41ad82b2004402f8abf000a11644da81e1176608d41d2855b0c0a53fc9aa8383048a04b40aa81bf01fa47f42f78613035908d65d98abf136a04b40df889f23f904b64d3812c83c300440ac805f08b2123c0f0855b0c0a1514a7f9355048a0e0c190815483c3123caac907f02ee08d40f094372ae645aa11ad4ad2b5d056600881418b2a03e2096c8e723f903e643b8556811b4e6ca67831c80bf03a402f83b10fb200442a1883701f200442a180e923fe1e140cb808d01720b5c12181590019023600880f90a86017c07483b10fb213f473683a5000a4d6c313808d025a4cf4576814b1732044c27080fb2a9e057c11d412d8a8603a40cb80b9001a099c3ec8570811b00442a1805f01d20ec43ec84fd1cda4d6c3c286270ee61cec3b8864b0ed603e40cb80a7074a00143058083279e0234a74812d07c6486c2e09423151a10743a78141040104b6a74935b0c4e1dac391860b28462a343a78141025e0d82046d35b0c4e1dcc39d87710c961dac39193fd02be02341f1921b0b82508c11a841d0282178433d8930811b4d6c31387710dea1dac391876d0c16508c11a808d086605041a891fd0c5610c207cc0110a86) (ReplayFast.packedGroup 6 0x14ec2e082bf038e0e1c1bc837307d22a34321441d842a150431085930cce2a0ca7d400f801e107425d823905f912ee25d8459151912ee307846708aa2b9c191845904ce2eec31682e52576491493a85c1057e071c9fc83871072323a22ac4670c2642b48fe87710ee6192c39d85e10bca14ec2e082bf038e0e1c1bc837307d11076195800f025e183c233841d2576081411cc32308b208e220ec4590b3104be54a82a1182a0bbc2a18e1c80570dcc845400f88ce107409c800f26b6420c313876b0ee21dcc37a864b0e7614ec0e381ab08aa16f417e812f15aa2b9c56e85430772404422083df030200ac88744558c1e17842f285c1057e0e1c1bc837307d22a343a743e9a9d60cf613393f8801f107409c830d067a1b1c36486fb001e0cae2de8af2801f183c2338af306c6159422a8513192a31b4195858f0a32145c64d800f18a60f7405784db074e0ea41f48c2d07ee3f72007c8b71176159424492072aee48642388c2d197a205495d800f2489115629a90df0e6e17cc38f8c95097631b220ec41d0b7a1fa4579441d8c1e119c22a8335041a1dac3b88773083a192c39d85e50a760afc0e3838706e6244222ac4e108aa2ba430c8c15192a0cac0578cbe8c33254c636937518a5159601782a121bd1156270860f08ce36e42388289198649341d293e31fc2159422a85992ba618e222ad0df104e1c7217cc619141e326429f82f8887331dc21c8c60889b113422a465b8c1e3dea04dc607013519661d784fc8caf1254a5e919309e90b3e1ff82bb059d194e242813c8ca30424aac45af952a574460a44b987ee12e42d7464f94d2141c52c4649952a574c15046399d96510a30ec5f518da314c18589f48c1b2b2c082897e8c07087c92f83730c42040a2fbc33112a517b659f8331128517a6198894f162a23ba2f3c2a71da9178e1ae841080fb01f405d423d847a11c20e4c7a71136217443781c90f85177ea2189908bb72cac2358baa8bb306c42388e608baf14940178e668ba73b8476e83d71a29173e11a828c8b970c6c1c3939b03260a322e4c2bb240d0a26292802f08e206c42708ffe845f08bc62941af89c20b3403781af21b604aa072c28901ca15d22d6c1b1200113be1e384ee85130a24072d22302de03922d2c3f52839166e595835d175516662cc8a8906be2c322ccc36306ba2aaa2c7c58f1b2910d645984350f3a421217cc47f05f21eca215d0590cae10aa2c7c73f007916165828bc0836306c46448dfd17e10b2e16587868aeb48649738051244601bc0e087be8ae30cac64a4565980e0ee460f418793ae061a2acc48901c1154690c83f70575153e646850918590e7647c8337142d0d8641d8335128a14244944347873a0ccc4c4418786c20d1c0c342798a720ccc13c8a6a8a932ccc587862d15a114e69e98b4083af075c9ce453189b621c2293c18f29fe1e2a265c1d9284204648968154886329cc1998b4c84ef18b413b40dfa25a016406f842c851f0ccc14743518c460d4483a849102950ce692e83730862042c19c40db81b6189a00fc4cb003e1b4a287c78d09fa1d7c9aa41a5834a0cdc19a8a188a1b4e94ae544f387ea131c04044d58f620cd441843398672052a264cb070c4d075e08c81d6881f21043f2840e817f0eb42eb83f5017d131e142842a896b1e64ae894e8892705bc0858c12891f01fca7a925c891b1f9400542bb857616aa22ec3f502950fae912860307d50b3e93e82ce8877046c2e6443581720fc4214884c886705b4085819a886306840ce810b29a110a61f8844b0849109e067912288431814a72854b0d710fae1fb92e7271205c450283ea883b18b41ae874e86131dcc39d87710c961dac38191f3061110661b289988827098c8fd8bdf24d219321ceca630a160e72206c02102f1102e3158a6488070ccc47a43cb963a0ccc52543c9a15e0ccca0c438f871e0d941b18980871f264c1b38a8a86fb001458b437b8ea22d021b5c7f9066620c2064d39f119a0cdc9d0401f803e032208bc489022d0d864eb89b686a300844464315a13e4ffa175c31505d50d1e27f8be083f707ec33e411b8916046a0b3c2f102cd0d0e2dd879e8643102c5d4431993560d0a185c50f101d0b3e40882ce85f702e45fd42eb8546173a059c5cb01650b4630a82d085bf273c97842cd881a48ea159c8412b6e1baa154c987071e2c0a147c36506ba256213bc333146909164f9838f177d08ee6f2852c83e7122442b817101c1073eaf58e2e835b41bc918417fa58222bc92641418a1a0ea402f412f825e2b0a089cc51210231aa07dc6150c26222a00ac7d901d2228400a40e7a49a48dc35784e080bf182c02f876b0c4e17ac5e1405f8e2610ea018c3430062096404c8cc0802b0ec46d5401181ce03ec02f8011002a044c16b82db0afe369402c83b127c2548403284fd0b9a13846d381408227039c00a80fb00be0044002860b157e005ca75811305ba0b540bf87e3035a2a34106876b28661d3a0d6c621035905fe68192c109120214a10817f09c22e649ff417fa58203246d5411382261f8c93081090ca2005c060848d039e05fc566802108be173431184e082270aa442b811307623692089c6d303e5005607380fb00be001408982d705b6369402c83a5002a548c92183b5072a08ec523932e847753ac79b819509f604b4122823b04ee)) (q (ReplayFast.packedGroup 6 0xac0c380d1801e00f401581a50b2a034420f812881a302f41f4402b81a2188410a85930a8200aa068c00f007a5014313876b0da2044406884db192604a40578115002211c4109855320023fa423083b9180904a66498319169a182c6358c5105fa141c17c41158a8601441fb84410aea096415d84f92ba617fc303815f060e0c740f08349177d0346a02811501a2283c18c8c2b157e1f42068c5430b920ffc06882248223003c01e94050c4e1dcc39d876b0e261af42928201088604a461581110c36136c29a845b028a3f9cabb8177a7c610920a2c43d07aa260a088cb4d07662af40f380bd003203f4088846b06e62efa094d4050c4e1dcc39d820108861dac38984e1025236e430d847b12a20cd40a283f882532c8419a8924823714fc61e4115891236e41d984e1062a0abc07340bf854e47b2025c5430096164ca88404b825202fa01ecc9d001f003c01e83331682003c01e804b0666088c08a822304f10456997850b030e165441d942f1325012e01e800f0666119c3058a8b0b7a0b142f2875d0eda4ea431384590bd62a341ed4047957a004201ecc8d007a18dc31d800f08ce141c08a804b291e011c5658b2b2ba60b140f585e50eb61ab413d8259044e150c0284115801e119c01e8509022a122408d863702ee0b142f2875b0d5a1af40f9942709762c8a0f9c2c50c6e18ec0f5827b04fe0964036925f284226f43a283b3102612ca0bbc33b09762b0208dc11b124e0cc4591411589fe088c4ee8b390662132c49d403d991a00f40078115065605dc2cc8ecb2ba6177a0bbd3a715e60f6c0978649169e07ac30e4115801e00f419582a1274e2bcc1ed8363169d00f6646800f007a0454343800f044600f408a8651091215640f98acd115e0bc417793ff02ed07ce23382230b2a07f417484711992331c11485991d9607cc2ef422987b62bca0fec22303fa2af208ac4670446037c0fe812f002a50f4a25826b058216645448b47058a0f6c65b81151971037e24484e1249a56e40bf805b08e21654141403d801e088c01e8651056a003c2338223007a1944150802f0a4a037c31084cb043e05ec2cc82290c1e19546598b0d02c22642114c4670a6a437c39a85bd0e4625fc5698adb09d62aaa06fc595200a11c4ad283b301be2dfa01ec467001e00f4007812f04520ab41748b4f0583183c2f442ad8a82088c11cc1fd244108a623382230b2a046c1748471198e17a45a7411b84460cf201ec4e1044600bc29282891ffe0ecc08d81152afa40cc3388d8a801f003c01e8a6a830f15040fe80e5a442004201ec00f047208a401e841d01ca0c8c22c826724a6370429085dd27f22b946418bb91b222802072c00f045200f420e929906f500f60078229083a08e40c39253055a320cae982d10c4e1dc43a18c5d1e6e00f4643854301ca0c1c2d94187883a08a411c818709120b1c160942327fe124c37c42c187660b0405f80e705de09a41f98656858f13846dc924d002211c41d885530b9a40040d78296830f10741148239001e0b1c1b087e3030d0d8616883b3017e189c20b877127fe1d0c4e689e1007a31c2163c4e11b7211c4a1c83350aed0b0624483b309664ffc35086ae8473003c535800f04522d04160841d058e2b842de823915bd0b1e20e8ae506c611646418bb90c2656f2160cb41083a0b4419a82c109a62b842de8adf11d22b3c313876b0e2602fc26d8ac508fe4aa461f80fd26f225da05fc5430766105c00c80bf0d5d0b0620e8ae506c60b0426d82c685a318543098c5a858f4d6c62e8c8323fa0ee43148cbf015e321a160c41d05820b1c2f8862d0c52251462e8c8317720b4464385370b8208b2163d35b23f90b0630582c10e9e18ac63a42c18ed64d6c3134229991a003e00782290a120b042838a5b03fa00441d98da48583193c19e8a50845308a4007838b001e08a41b082c708724cbc22c84c30d0e0b02163c00f04520d84163845507d10b1e20582c108b2210a160c60b08ce49143a792bb277e437c8fe932f14361fdc3f98a0b14b60b0416387352ae206ac2f781390e7a21a48cd445582524cba1b0c229001e0d841c5c5bd26190d86007822907160d8421c8a5b14c22fdc56883a5126e130c22a814114a511561f5804c8873210cae9895486c3003c114836107d307f4008438b8816286c5058a6106c62b421b0c00f067b0ecc0fe8da48453003c53a408f9b720ecc270841700324ffc357804528220f8c1fa83f30b26276c91589d880572e542aa400f883a003c27f850b00562d3c5458b431676264c29c883b215a574c244876b161e03943a3838b169100ae2848507083a115419a808f0056311c4a38129184100ae85687710056192c6ca408f8a12142c31b86350c76119c9ad86270ee2192c2f0802b0b2e170c63e822908720fa4610402b8c6e119c3b8864b0bca0afc2f085c10ee61cec284850b00560cf40e3808f0a2612e4a1181d906c112e61c68383129a553c4f7433d8b820e1c1bc837309720cf461344b98b8212e4114894d13de122425dc3b3062900ae27f89e9127a31ecaa7802b27f1115628584ff045e153c63f89f509120ecc9ff8d6f0cbe12cc42894bd07e601240ca94e087d312241d993fe801f107400783e90b7a2a2a1f4cb4f07d2188c5a18455043e2a321f4c60b08ce4ea43b887730eda192c39d85e10bca) (q (ReplayFast.packedGroup 6 0xc6c94f80d4805700e401588af0ddd00ae06f80390106013c2a0800f0abe149425a80150c0604e4186841702ba03f425581510d5e05f46d2855503ce01f404782bf05a600bc1c081c506361bac868842f07460f8c015402f820200bc02182011262182c147833301222794922402b88e20404292814d0056361478e8fcf106a3f8a015c4710a4a049c36e9405005603443138271149a21943b5412783e2174c14a825308d2119c624408f82021494301830d070e2b341708317011e00bc02182010c160a3c199830113ca1afa047c471024e36147b48f1d1f421d8475c407d8a8200ec03e82d322a6023a03ed557070e173c1bc807c80770f1401d415d8a82032ea738836809f165c00785410c42157c2928139002a09bc20b8837115e2b34a8482df0d2e13cc1d1847107f600640a8815d111e164402786eb0d0a00bc0218931066600fc06580910eaa078c6a8415d8ae60c5c286404f88e2157c0278127836210c433d81f0809f36147b48fcf1fc6013c75c4083801e00e42a080df03aa07740a781270592020c0bd815d0a4d05ee06f814f29cd053623881b11b0a3f3c7f183d717e9049e310840f0fca085c8ee814d106d00e600a80df0072049a0aec37f0b9d049e2ca95090d5e1fba01cc0150202003c29284b50c06037c13785952a1202f413e86af024e057401c802f008608049ad828f066627948fe403988e2165418685d5201e40147f68d4725c244b401c415daa12150c8d78899032e129c165905c824f5424357860303aa05ec20b87870295037e00a812701be06bc0c3891e824f1494046812709c240240ae856b00220a220aec5410aa620dc094c1470df9049e00a808d09c214942ca9008807b00f409440d581aa2222080c34728750236425802e802b003c046801503ee084c0084015801e023400986230a5e084c00a832308b24a64136854311422f1c13983b50ce6124415d84d6802b084c16b81f70a5e004c23881b10fce0844080815d2762007c00a84e306a1005600a857f04d904060fb87e70422087c08084e3024e398210fc52f03ee188c00a821f04d9084e297832308b209b42a188b5178d03fe31186668133096404c408d801e004c0fb80ff044e08941148c69185e317c5978011215a084c3b589d10e2602342944229844a089c0078013048a08a431d86370c6209945e383a51866168c62e4229848a0894113800f002608a4132cc5d26b631845ee8c671ba6189a114c1f70022004c5e383a5186631749ad8bdd2106189c289876b04521c4c9988c58848b08946364229886e4862112c22709b6003c00981f7044a004423881b1045230a46278c8919222fc432e83b927c63f82114c1f70022004c11484db03ee00440d88471002602bc2b88fe0844b089c00780ff044a091410989c6848b09141128227001e0994046c3a5178e0232132cbf718a1091664e822581fe089c122826b04ca003c00982250426327a132c6150c4e1dc437a800f00262f1c1d28659075e052c13292531046327a135c00f044e091430a86270ed61c4c3b886f504d6004c112847f093e0e94046426b80262f1c1d2908104cb310c5ec843f188d0916113822f044e003c0098245045308a464a424580262f1c1d28c5317ea32342b8846707b902360fb855b0bfa1814297821f011908a65fa8c8d0b1e326a113c0ff001e07dc55e80110362004c9de85af00da32745fa8c8d192a31b45a78c2d0a9e163c30785bb193657445e38bc1074a524a112cc43188e31342c78bd8842701fc16b81d90672553a07fc00f042603fc0fb801100260b5c29787e70512057410895d3086e0384136816f0a860b3c0a54213801e03fc0b9c07f277903fe00780ff02e6137409381f7002204042ec417381fe003c0fb93bd0022138414482cd00de020a07fc225001e137416b81f70a5e004c16c87e70422084c07f843716ca089c11a826d20ca0e1c0b981de81ff049c425852501fe399a109c12709ba04042eb8213086e089e2a18550844b13846dc4145828a295a0c7c383031d0856125855a82ef55dcad28176842708142ea8e6883d707ac18541298bda29a2011ca750bee2d3a007c023001e07c409441fd866e09920f9c40311a107c65228333162d023e55e83b30c8a10b2011c023001e2f9a011c08f0252003c011841d17e62fa458b8ab50c260cd41b185bd12422e8c94c8bd8811f04a4007808e83c3005c1c741b98c4e1dc432582c2811f182c011841d26b62fcc58b8ab50c4e16f41b1876b174647f4aef8bd909fe14240478bce830f11bc58b4129801e2fd208ac22f040a50f40884113a87a183c1028111993652ac08d8c94807b0e74199833511a900ae53383331679003e015800f191500ae015803d001e10c2015c02b007a003c20e8113022a07845a68c93177e0cd4309862d12a20c8c94c8c5102222e8a08ac2ef002e150c3db4113883a00ac01e860b001e324c4f990ad0a161dac22c8323048a044613382fd001b150c00640d1a3fa09dc2a4402b807a003c01581a50ca2034408884db0226061c08a812907d104565078114830f141c45c814586662ca2094c541280a189c97383f70aea1f9420f847d00de06e40f88c5100f6315a089d4050c4e1dcc39d876b0e261494100861b199e402429a81150d2e044a08ad40506320bf48fe41139fce0f540894111807a) (ReplayFast.packedGroup 6 0xfdc02683eb283a10d200ec26902f241f200ac44b0bb9003e0028015001e00741b588bc803b007c007802b00d214bc3ec806727fa00740328067255a1fec45e880910164abc4e0810d23f900ae007806727fa01a429787fb0fb2202c404802b274e045407d91fd2be20d14549402b8fb201a429788090ff6202c43e8dbf005603ec8fe402b8ff6044c414401d81524b0415a4015801e005400f80050039007e00787d9015a02ac44a4015800a003c00a801d803a007c19b83330f29007e3d68331105100763ea8791066a1fc200ac00f0fb201a4297806727fa1fec405801d002a048c08f887d2556071c26a8829101a21d444e865b10fd005600780690a5e005427192a70152027c032806703be060c3e54015803a019c9fe87d910fa4b046df8149114e20243fd880b0152027c0ef81990f6a183c3a781c90eb61dac1d5820d0361003e002801f007a003c02a8015005e050c01585570f2e00b43118a47100e0dbc1e392310b0e01dc01282b3062e553a00fc03d005e003c02a8015298a181c015909f02861554311855700720e44918803b11460bbc1d281d900ee0aec02e91d322d61bac2e585cf06f201e400f405d8baa11c4918851303ce06b402c815501fa0174030807d036e03b4061407d9902322463988f30b3a3212030c3cb18310176549805d00c214d439a87390d7a1c4c32584a50bb60514107870b0bc10186230846517e501765498cad285607c4841843080ab00f4017802b001e005402e854100c24bc4311880709220f1c9c2923100ee113c02a86eb07fe02c4aa74077aab2070414380c080c3017401e802b005e003c00a85531b7a154c1d2909f0c46291c22c80fd00c24a4c1da8011078e04bc0d8948f09ae144c03b8c19176e32246208b3f0b76178a03bd3a70a6a1cd438984a5189e166c1a18bfe80c30ebc92483810a4d017600a859480ab12449c284d7089e14aa01ec02b00ba18842a0803d09b601540ec806125ee15545ca802d02b5018602a805d0056003c00a8061225a01dc890837303b2150414885cf0342411c2a9869702160bb46f74077aa9e0b6c02c4061805600f426d93eb00ab00f426d805d0c4200ac007801500c211c402a807700b608c4095808280ef005402d800f005600f402e862100c2015423884db03020c3403b838102560a5c78d8f9f1d6e360c11b9125000604fa03bc015001e00ac01e805d0c42018403b805509b6060403e816b02ce23c203ec38708e20c34375812b063610bc14b85790ae63c6c7dd8eb71b06400c35980c7224a0a9c0048ed480ab00ac007801500ba18842a0803d00c211c426d81db00aa01f42aa907f024608c4712808383e6247a03ec05d0a82188401581d3007a00540ed800f00c2180c03b8383070a063c18d80e1042e15cc2e5819301760ff46764077a65e0a22030c07f29ee01fc0ed8383063e0bc432c823d1b3900f602e8541005600f408c80ca807b01740158015007a13840bf808d0a4a10ec23882891ffe069414b846703f90176015800f002a017426d806103b24fac896805901ba06840ce8ea50442553c2e7810b045a02ca03ad4110126052a030c4db0b2a016c03084710462061c2d6406180fe53dc1c183850206211202ec5952a1217340a584e1021e07640eb404f8a260d0a01dc3af0cb2013a015c061007601740158015001e01dc2a0862300ea369403e912d005a0164824828d01fe0c6c11a814b02b20f1c0ff906e80fb150404d8491078e1dec1d1923102aa113c0ea81dd0dd62224340851e80eb1dbc83f84590c460ed43398491078e48c403a85530f2e08242c38217005a115ca9881552ab207743864075a0fe19cc2a092f703ea36f40aa81d503ba0a7c3df807480ef00ac030854100ba188c271820b100d018601d805d0c4600ac007801500ee03fc030831b0b2a25c42d99501114600e40928555072248c415d823500fa57540aa406180ba005401d802b01060184371408388e2016c1da84910a8a0e441c9859509c648c411882bb096101862a2850e8077017401580150106023c041809108b2020c2a0809b09220f1c3bd86a1007606b4918805900c214aa04dc54109fa06f2048c5410cb206f2047c4e30a8251bc0de814b0c0e13ba041c5952822143a02ec05d0a821884015801509b6008c12b801510e101f61bf80d480ef4a7c10d80a505a6222202ec02f0056005402e877b0a610176017802b002a165426d83cf027203e443888c5187201dc3af807d21d244b481c8059209201bc02e407d8706056a03bc5950636086c94d802d016a02e41c380e12786108a027c14b10d6199a017c01500474cbc011402b802a00ac343802f0a82121c3c5814729cd00e627e845e805f1654a84850e8057005406f802b091200bc2a08acd0f160b841778b65115e045ca73809b1b4a53ac07e955903ce0afc02782bd007204b403b86dd280a034203bc60b0bca49143ae828f2755013ea758585137a06c464b80430c86491484883011695010e3078b4e80730af430594eb0072024419993a90efa1dac3a782a90dba119436d4039857a182ca7581b7099203ac3b580c50d7a1d3c180877c805f00ac244800f01be0054137830d0b2a542405e80e70d5e0e9427e814b0f0e126c22f815f0c2200bc9ce815505b644b41c3836901b611c42ca81b100ee3aea017c383070a)))) (q (q (ReplayFast.packedGroup 6 0x427c00780770169037e08e909f01bd03e684f800f01f203ec0fb80b481f70a44145819306d903e684f82d7016903ce376840d06b103c6035845c81df1c945a640ed992e0054a1e40eb890a1cca073d1fd001e3662070ce830ac63aaa017c00f005e2dea06fc03900450376194800511fd02c6a7280b081b7003c1e440cf8a22033a065c50301950356007847481a314048db404981e60122005c5d10015033e2df841a819716dc84940c983ee005400840c78c1e0d8c2de877e818b0eec4e940c1801e49e205fc509061102f62a2855a816b001401140b3933a0c944b540b18c9a0d52052c327065e00145a74039801e00e204dc005013502865b784651721026e007809b27b62bfa04dc09b001e0cd45c9409b801e242a049c1e70ad9023e12f837506b102360078b73000a2c9c1948c40810720b4292407589ca1022024c303024900ce0078005045e14e41948b770a0e2e1a00ac0150066154ca0e92e3088a4f0c03f8033010649743f580f10296012400a8553283a1fac971844522a6211423c80b3070d00ce0419249070a49743f580f10e56371200ac083002a01fc0fd941100ea00cc65895230d720e0c247408380d6027c0568082806750440a5803324ba03c43f5403380660e14422403380ea05cc94181d303b650440a581fb002a0a0401980b90562357c0418409086e05bc07080ff019229d2041c47928b900ce13683830d71005603f85430fb23724041951100ea00cca7b838503b6074c422826101760fc442a80152435020e3ec808324ba1fac078808d04ba03a2046c7d90aa616940a54083870a076c0e99249108a154c130941d0f1e4b8a019c7d90a8601fca08951100ea53dc1c281db03a62114019848d0d02162203ac1d900e9018e12c83d309d900ce42087e4805f0ccc57c4009864a0cb4598400394be0ca450a400180120934046800103b2019409982d70d12000c0178033098a12fc0aa810b00c6164c92d4063852a003c002921b0a9a005c17a86088067291c08c84da805f3c4469383d91e3500260ec806502660004344800304ea34ac7928241209205441c08eef1dda39f471d84e71e05000e001809280030b540468001049a090400186890012115c92d8e390fba187c2ff942d0a490026000824d026600241209049027206047a28f6f005e09341c08fc0805f40040d480a480130b5c000824d0d12412410e887305aa0b5c0468065049a412400186d7001200140ec8133048200cc811816f01ee05b40a8884d07020c6c292909f098a182429e88c9005e00d61f383c0805f4e9c5d9890d14ee00d4a3e86430eda50d4102802e806b2e2c2338b82806741240ec803302a2066a019c1d902ae00d4085905d072e155a004c2dd03b20934344904905ae026c3ee4003a092093416a82dd05ae0282000c38100ca04cc09c81810446020c217845308ae002401980c700c606a40e6910f0d1e1a2c0008003005243b439e82a7239e02d475e4063801200cc041845708a607640328133011a04e40c0822b0322055408c84db096e02f40d38e9b07b23a62004c08308ae114c21781d905aa0194099808d05ae04e40c0815502b61acc08c84db096e00246c48d7d1aca030403182a7032a386476a40098d66033c04781a721861a3c34590ed026204d4004873d01620c4411540b1854a0a9c6a0824303f1023e67f8d0919f2018c2f3408383b20b5416e80650266023409c818105ae088c0e8870d0152068c0e0809302b61acc26d84b70162023c05e80c1019e430c345808319fe02fc67c40838d1e43b409a808306223442060cd651a02344c28e81631aa20d0413340bd8446443c063800300520734347868b21da1d9c05a8e9b017e3ad205ac3d91d020924758408f8456023c88780c70006073434780b521da0f648e78eb2816b3af40418ee4811f3624684808f1a3102c60ec82d505ba1c34099808d05ae07040608085084a066c08580a924b6547c3d281b5075e1ae2050c45303b21c34054809b838203040cd8085021621ca049c08d03b20b5c16e84530fba07040ad80c1230e1cb2046c1d902720b5c16e822300d6113c3ee81c3038203040039247011a01040ad80930486019402095c5052600fc1558727012d024e0ec806b089e1f740e0819b0216030416b82dd000e0242046c06b089e1f740e080c105ae0b74003808d049a41242ae408d83020764035844f0fba068c0e181c10182491c04681390446024c04d80a119f233dc67980a58d06434c86140a18142342c6888d0f21860bac34740a18106430c68f8dcf1a39026e6a48d651a02373c689409383b201ac22787dd05ae06040d181c303820b740608007248e066c085808d0272024c69c82491b0d024e0c0809304920242049cd311a5a33d468684271a3502463958554811b04e412082430119023e04190c2811b361c04690c31a55023634790ed1ad2341c68b80ef239d020e346867f0d1e43b4077864702ca12dc040c4e50a4901f63068a8880f3076c05d4077802614bc9de82d703ee02840f740678b26228a032c00f06fa4c1c5fa406190fa0ecc08c801880bb070c23640558a860146131808109e2104a026c06b07fe1abc91b403d875a0e8c1e393fe807719341ab403985ae366a017cb8d1536005c2dc8b5306be096a015c0130a86014497383f70946098400a945c803f) (ReplayFast.packedGroup 6 0x2f617282e30179026608080f08127040404940118022026207fc01101fd002600880088167004405940ed802203b2062c011018901f6008807c82b3004464a40438022010a0abc0110ae10446008811082ab00440d8415180220ba20a6c011152905260088204828f00444554145802252aa0a0c011186104de0088c14826b004445e412f802222da090c01118d1047e0088b6c823b004461441178022306208ac01113cd043600889f081e7004459540f1802229d2077c0111595039e0088aee81cb004457140e38022322206dc011193903560088c2c819b00445e040c9802231b2061c011191903060088b92817f004462940bd80222d4a058c011153502be00889f481430044569409d802228aa04bc0111339024e0088a588123004464b408d8022326a033c01115e5018630786430e2a424420880930bf1017e0088b4e80a7038c12a404d87860fb49c24049875e02f2023d27d01b9010624480dc807f18940e7403988920372008c00f002100de91b80dc806b13d406e4031a69a0372016c5610bf500ae20b811c804f04dc03240218856111c5be401f876621f445280fb026a0fd4239401d8d2e02ba008c0db000a007c25e8027002200cc95f802101de47f430b801c80430ca400e85b5172100768fe85ef125a2ddc9518541074a2aba008c005003e4afc00880db155a24b41d98005003a0ca45a681b91685007600f801101b62ab4496801d0766001401384bd28fa47f401080c1170a01844cd4021925a06e40104027821a004c064852f04b200ac0138b4d06ca263a015cb4906521062013c74900432a945c4401d808e00e2008c01f01b6001400881f70042005c1c7800501b6007c008801d004207dc00b89a508e22afc25e8065002207dc013802a8043001406d801f003a0194238801103ee0084a758abf004e0524015d1fd01ce24b4a0180d516de164c26c84632001009e0528617065247f447f87e3134900860528a77037e0ca43f188fe803b007c06d801103ee2afc002806500660074a758a8d23fa185c020401d8066001400f80db002207dc55f801701aa00840158053048e092c0168387245241ec01a8027016200742aa80910a8227dc018401d802e461483f91bf0ce6007427a91d3023e189201ad229002e00cc55f80050c0218141a78555230a1ba42c680318f3224b4018402b800a007c00880db03ee005c015802102aa0352018c38f23f900ae462804920f900861c2800501b6004406a8341014a04041c18021049600b40a980351ede3f040158ec08043007c1c180db002207dc0328471000a2afc0108231047e154c1f78185061e0102010c01f0706019400280db002207dc00b80d503aa0d042388abf014a040426d80210b2608fc2a994350ed61d1c01b93ed0d32130427a879901e600c408a4037807e025c10182ab00570a8c0d982eb06e1008600f838328e2019400280db002207dc00b80d503ba07540e38471006648a412a81690dda0d5407980210a8a4f14300809123a613d48c280bb0a2651e415c892d0242030a013d4e50319007e3ec80db000a02940328145003e185c19488ff1682119c313876b0ee21dcc3b687130c961cec013804b0066420c29d851303562cb4415803715162f1c01583a52662037201bc53b0c1616f42f285e1053603342e09571013a0e3434880dd039a0d9c08b4027800a007c30b806506522d0431387710c960514233854301b60294008847103ee13342f085c12436009c4518067049608fc2a98b43249600fc0978037165a2a2c5928ba306ce02fa013c005003e185c03283291682189c3b8864b028a119c06d801103ee13342f085c12436179423887730e761bd405288ff0fb2040420b8149210614ec0d5804d00be0e941d8855325e60f8435783b701e2009c72d405f862a0e3a026c6270eda182c8fe8117199203742a9804c803f001406d80650142007c00881f7079a01065bb8b6f16022a741b18140803f02840a280db00ca007c00981f7178e00ac16b86e7286a0e9406e824f0ed61dc402087130dea4cc404683e0803f02840198145000a150c06d8b7716022a741b185bd00be0e9400f8aaf040e24b417340a18fb2036c00280a100960352050c0db000a11c42a180e503ee05241e680a516022a745c38b6f01aa051c05087e30112267c0388e0b195613640734149934a1f8c06a414789be0d8c3f188de828b001493f40db800a036a0a1c101215e29d209fc1d327910426238860f199604245a04135876620640a54099802614bc04c8c9482670414388413187520192070c0e11d7904be65a8ccd0ac632f2096c215235d049e052802e824b02a4056852c823f4dbc2c584570475047625994e70af5045e31591aa822b00cc9d3874e811b119c0464113891645d2086c1e1151903c60788932821703c4320409d81e20272031c5050d9e1c840b0806323e904060028100821301945888da28207042431f4101801e040419283331725040611180db169d037606e8c7e808f07dc02340dd800a2cec007946681370e641d08590805f026c06e89528013003c5a98b0d064a28ca001c02f0012000a017c00f005e289207fcb23132201c454440fb87e210a42d540f98b6a2c7a078c005105e003c45d832910a5037e0788424814b029409c809a816b133c14e84d080ff03e406f819f00fe)) (q (ReplayFast.packedGroup 6 0x55495d407b88e205540cc8e02809f05743bf873b0b4205743bf870901fa010425983a502aa221c20a818907c60454027803480f31aec39080e280434164212802108e101ce00d80ae809b183c31e86c3001e00ea00fd05f00be0134007826305160b5c00f404d80be003c026406f819202fc0369390809b183c00d80af06ca0574060804d01b6023407c87410b6a056400b856704b255bc0784039800200e406d403d8c1e190c848830103ce059201cc00f02ba00e4012860f05ee0e3c03385bd0c864244080806f00b602fc057812f0182030c171830103ce07b40f4803d02b205bc93a84110b064aec23b81ab0396067c24185c70b8a042a01cc06f004a019c0618629011a17cc317862b05ee0e3c0ae805b017e02bc0b784a108ee1c5c28987070072035409880ce80df009402d82f700db048405f406b85c60302034c365015d0176058809680b7016c26c812680b7489c052802f1ba20ec4087905d09b237441d88487016a48e40a5405982920442026c101007b5554078403b86020404171809c805311f4020851509fe04f200bc159002e0232003c1ad022d00060038000802f052408d4007800a006c00b85430052001c11c40298036009e05287e3005d007e08f80c0800f2ab400f40018002030c0b6815f004a00149d380330036005c003862b00ba06bc03380db017e031c1b184810e520294276802f07c607640c585b124c60e1c15f816f24890096002805e800f05c402c4001a7fa006c00b805d0002029c0038db7004a009c09384330d52062c1d7804c804f006c00b800b00ba1894037818b029607941ca80fa804b006c02e860509e20ebc07d400783b2049a000d3fd0036005c02d805900ba0604014819d033603f400083e3248e001c051807b01ae034c0ca81a502a210041cc802706ae0d6c2d38025034e13a40dd802f0fc6429c9d3814101de03cc1b1813c804b0d0425b802502b20adc052815501c2058c6538d131dae44cc76840278036017400b805b005206740009247000e034c02c807b08020e64051819507c6066c07e9309034e13a40dd802f0fc602fa003c007010a00ec17980de8003006c02e801700b600a40cd819d00b2009c0ca80a300e60ddc6f2808508421ae41798473007a048c0818001070d009e00d801700b60174014819b033a016403480d901ae034c035806d082e0dbc07a8197072a0e6c26d802680db006c00b805b06960d3402e806d00df10cc093406d83ca062c23985ab0ade16046af825501e101ae00d805d002e016c014819d00d2035c1c340698036017400b805b005202ec32681c480bb1f6400b405980b201ac04f80a9015602b4386818e80b3006c00b805b00b206140c7818d08ae0efa02dd0f106b60d6430295d880b3006c00b8023005206740cd86b909e2052c1ad804702e610cc02e806f031a00bc06985a928361314095402983a601e2011c1790306063200dc01b02e20374047838900460494014844f031a05e4015c173029500a606e8171011e0e240118125017600ec326813f0c0e18141798359050a0634339855a804705ec0be870c803700540aa8015003602340148023010201fc00d80150a26023406a80bf026203448fc80ca8047006c0468015004601fc015800f00b2004c2388155034e03541f28ff50326064402d80b90432026a02dc451032501660118015003605640a485d500b214bc0db4059803617540a48159002a01a40db81f70af900ae011860129ca17fc03f816b005612ac9ff4023802a006c011860129ca17f4300808d02aa016490b85550b2a06f40da80d5026202fa02cc15508e202341d2907f036a187c0a485d50ce63fe4014c3e501a9008e00a847100da0564009801b0046497c9fe837305de353c566816d245200a42a9833f168a0ef4aa784db00b6009a014c2ef002a05542388541243a017c00d808d01da4bbc254816901a9008e00a815508e201b40ac80130036023490e80ed0302008c09c81d9086606cc1d2867303724ec402c80d507ca06c479e8ff51e3235f40d580290466443a0d9c15508e2004c04680d5017e0f940988fcb036632ec0c941b9a37e46142a9829880db005400d855f0292175403681b788e205540db406d8036157c0a4808d0a7e00540d280ed0a5e4ef412c806d02aa167c3a680d50e124b5a0dbc55f0b2a401a0dac0d507ca032c380872101c6030c05f8705019106ce1f283211f96064c228809a8363032c38487630bca036a0b4c3e504b2057c1a990fd0322397c1f2816905fe3cf206ec171031e011c06e806b073e052a0c7c171031d02de05b80a7015a113208fc32501e102c60588071023d06be03385bd01b5048602f8105015d038e0719019024106b644b80e48353010425741a78186145406441a589fe140c08b41a3808200d2032c3df00c906861f08064833f0e9c0324199877201920cbc4e509310656272852a83271394202419189ca101a06ec4f701b9063e27c80dc831b13ec06e418787ee03720c2c3fd01b9060e1ff80dc82ff0fcc06e417d8a4203720bdc52301b905d60ba80dc82e305c406e4179892a03720b9c49701b9012e3ec804a82270ec4089412d8a8604b201ec48b007901563ec805482df119c032416b973212b20b4c5030609059e2388155199103fe30780ff1951059607483a508210576061850b015d) (q (ReplayFast.packedGroup 6 0x30427f816f184603ac0af8161005e4474057400180020332002c001001e0034002800300162a34008800700be02f41d9815d0006002417e814d0c1e18f4361803701fa0c040f3856a800f00440ae8001000a002c5468003029a003c006815108e2055404480ff0c7a035406d86c300be050c05e8007074a00dc04a89ce800f008c00340118006010402d93ff0766000c013800b801a004c04c400980160042000c0170002000c1a2805b07660b246dd802109c2044c3574001800600340008009002e0d1400c8015026e0234002805f02ba003c02d83e3003633bc0bf80fd155a15ac0f3804d007616d403c401b801a002400b83450032006c001805b20ba105cadc9233021e138200dc003068a13c402d8075047600c40ba814a8033151c0284017800a017c000806900360024006854700ae0f8c0018001000a017c307815d00b6036c00e80c900320014004805f001e000c02d860f00361f64006854700ae54fc06d801d01820b8c06183e3019200a406a8183002e13c42b48166803b16ec06a401b800a002402f800f011a04dc048801b002b0014004801500bd006e307800102ba1de4390800300b6032406180db01aa01ac00b81a70d35005e000815d0c1e18f43618003009e005a004c00102ba0014001838f003617fc00e8151003e009404681370efe1c2406180db01aa019c057866500e20f8c1f2818d009e057c0044025803a055400f801d00020034044847101aa036c04c8593235e0e94061802380ce02bc0388cab0fe9001e0038114803f0014021401d8006003c006800500be0304556811e8037003404c80030a82164ca848135082e13c43044019834e194a006c00d024d00561b28072801b003400c8091002a05242ea80030002057404c808d0c520014084800f00ee0e3c03f80da8033005400681490baa000c02d800101320ecc43e8abd059207dc0bb810f029601140bf81a70102055c7f740158132001400a800300b60ecc43e8abd03ee006408c86af001e00fc0224015800600340a485d5013200140488109001e01dc54687e302ba0442008c05b0082061c0418010801b049c04c800300960032008c18703450036007815508e2000c02d8011079e005404c8159000a003415f82d705ba05443f18087071e03fc0ae801f033201ec00d8cbd2489006e073811d00e20432006c00300b60554238809900220f3c3ec801502b2006c05c801d03b201dc044800d2036007c0cc807b1ebe01741898eaa803f000c02d80c8803b0e1c6fd80b90006016c3128543001a0d3420b86088037000c02d80110fb2006c00e838722fe022c9fc91190062100490d401d8132000c02d8011079e00540ee81d5029e054c05d801d006e1b9c029401b8006016c00883cf0fb2005400d81dd03aa02ec00e86af0351007620082fa80370264001805b00220f3c00a838702b6022c8bf800327f204b490d911904a10056001805b09c211c40aa81571fc10046001854b0022044c001805b016e0f42008c003000a016c1c98011001e18940e7800109c204a2008c09907262f1c1c9800309160c5400a805b07ea060c04081a72aee056404481551fc60044706401587ea11c2008c199018900261b38e288007009400880cd00120d940398002801300540ae860f0046002431e86c3001e01ac001801505ee01b400bc30103ce007a001c009000600540ae860f05ee008c1c780e5007248f400d40098006019c05f85f50be618cc00a815d05ee01b400f81e70dc1000e00b8093002e004417b800904de007400b82f70072000a00ec00f08fe005c1378015004600d443480b2802f09bc00b8039005a079c015813723fe136c2c9801d02ae32fa015c015015e00ac00a815d01b6031c38c80bf020a4e44061402b84de00ac00b402d817e0054057801704de00e41b1801502ba183c06d8105005a031c2998719212217e2016c5f506021b0438c802d0185005e0668011802a0574307802306ba18b431e86c305ca0d0417b8011017e01b404c830103ce00f40a29555002d00b600a82f700dd004604c862d0c1e00540ae802306ba036c3b2874b05ca0bdc008808d017e048401e401b802a0bdc077807d2722028200ac02d0036033404c802d00360534019860f00460d749bd874b0066036c011801503ee004404680e900fe490428d402d8132011c01680be808f021406d402d8186183c019800105ee2a3401680490b26150401180a5005e05343bf873b0e3214d4289806101fa1b540078555074a4cc484080470192052c17a926c8093008c02c402d80920b94019860f01b6008c17b8001151a05343bf873b0dee088c0c080c302de02fc01e80a5020e00b429a853b03ce06ac88780e9074a0682016c0330c1e008c17b8001151a053431e86c3009211ac08380a5001e1dfc39d87190446060429d85350356443c28980c1005a46bc09d83a50ce64cc4023402d8c1e008c3bf86f70ef2036c2c992bb00ca06840ac849d0059012600080cc806b17d401a80f103d602ba01ac14d005700e4064402381b616ec06a80490b6a02342a1814700aa061c90d85b1004600ac0a5817301ee00d430484570106187c23940558b6a02340248055019a02fc2da808d0092051c6e4805f002a18dc24080af00c604ca042c16f018501262de806680570ebc26380488047008c015818c80ff) (ReplayFast.packedGroup 0 0x1805b01920004001805b000a069c00780c301b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34045 : (runProg 6 (evenMask 217) (s34045,get4 s34045 0) p34045).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 43] [57] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 23] [57] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 39] [57] 0 0 (by decide))
  have Z6583 := (m.poolC false [30, 39] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6655 := (m.poolC false [36, 39] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6687 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h44 h52 h63 h64 h66 h75 h81 h94 h96 h100 h114 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u128 (R u126 (R u96 Z3294 96) 126) 128)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u120 := (R u128 (R u126 (R u96 Z3305 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have good : Claims4 f s34045 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4206 u100 100),(R (R Z7844 u44 44) u52 52),(R u1 Z4 1)⟩,⟨Z924,Z5064,Z924,Z924⟩,⟨Z1919,(R (R Z5716 u63 63) u127 127),Z1919,Z1919⟩,⟨(R u121 Z2957 121),Z7015,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z294 u66 66),Z4576,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1103,(R Z5201 u112 112),Z1103,Z1103⟩,⟨(R u57 Z2089 57),(R (R Z5845 u112 112) u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3445,(R Z7208 u75 75),Z3445,Z3445⟩⟩,⟨⟨Z453,(R Z4801 u100 100),Z453,Z453⟩,⟨Z1313,(R (R Z5326 u63 63) u127 127),Z1313,Z1313⟩,⟨(R u62 Z2354 62),(R Z6759 u75 75),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3671,Z7456,Z3671,Z3671⟩⟩,⟨⟨Z652,(R (R Z4936 u63 63) u127 127),Z652,Z652⟩,⟨(R u128 (R u96 Z1641 96) 128),(R (R Z5487 u63 63) u127 127),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2657,(R Z6872 u52 52),Z2657,Z2657⟩,⟨Z3877,(R Z7669 u44 44),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4300,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z969 u81 81),Z5091,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z1957,(R (R Z5746 u63 63) u127 127),Z1957,Z1957⟩,⟨(R u121 Z3059 121),(R Z7046 u75 75),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4672 u63 63) u112 112) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1145 7),Z5225,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2159 u44 44),Z5971,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3505,(R Z7265 u75 75),Z3505,Z3505⟩⟩,⟨⟨(R Z488 u66 66),(R (R (R Z4848 u63 63) u100 100) u127 127),(R Z488 u66 66),(R Z488 u66 66)⟩,⟨(R (R Z1391 u75 75) u92 92),(R Z5370 u120 120),(R (R Z1391 u75 75) u92 92),(R (R Z1391 u75 75) u92 92)⟩,⟨Z2438,Z6785,Z2438,Z2438⟩,⟨Z3733,Z7482,Z3733,Z3733⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4969,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u65 Z1704 65),Z5534,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2744,Z6890,Z2744,Z2744⟩,⟨Z4014,Z7724,Z4014,Z4014⟩⟩⟩,⟨⟨⟨Z141,Z4340,Z141,Z141⟩,⟨Z1002,(R (R Z5135 u100 100) u120 120),Z1002,Z1002⟩,⟨(R u7 Z1996 7),(R (R Z5772 u112 112) u124 124),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3319,Z7102,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z336 7),Z4734,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1186,(R Z5266 u124 124),Z1186,Z1186⟩,⟨Z2217,Z6655,Z2217,Z2217⟩,⟨Z3569,(R (R (R Z7288 u44 44) u52 52) u75 75),Z3569,Z3569⟩⟩,⟨⟨(R u28 Z552 28),(R (R Z4886 u112 112) u120 120),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1447,(R (R (R Z5402 u63 63) u112 112) u127 127),Z1447,Z1447⟩,⟨(R u121 (R u114 Z2535 114) 121),Z6809,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3786,(R Z7557 u44 44),Z3786,Z3786⟩⟩,⟨⟨(R u71 Z746 71),Z5013,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1791,(R (R (R Z5586 u63 63) u124 124) u127 127),Z1791,Z1791⟩,⟨Z2825,(R Z6912 u75 75),Z2825,Z2825⟩,⟨Z4086,(R (R Z7792 u44 44) u52 52),Z4086,Z4086⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4414 u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1053,(R (R Z5164 u63 63) u127 127),Z1053,Z1053⟩,⟨Z2041,(R (R Z5810 u63 63) u127 127),Z2041,Z2041⟩,⟨Z3378,(R Z7163 u44 44),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z368 71),Z4770,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1235,(R (R Z5295 u112 112) u120 120),Z1235,Z1235⟩,⟨(R (R (R Z2293 u100 100) u112 112) u124 124),Z6726,(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R (R Z2293 u100 100) u112 112) u124 124)⟩,⟨Z3620,Z7380,Z3620,Z3620⟩⟩,⟨⟨Z609,Z4912,Z609,Z609⟩,⟨(R u62 Z1510 62),(R (R (R Z5453 u63 63) u100 100) u127 127),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2625,Z6848,Z2625,Z2625⟩,⟨Z3830,(R Z7614 u44 44),Z3830,Z3830⟩⟩,⟨⟨(R u1 Z814 1),(R Z5037 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R Z5685 u100 100) u124 124),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R (R Z2899 u52 52) u64 64),Z6947,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩,⟨Z4146,(R Z7823 u44 44),Z4146,Z4146⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4240,(R (R Z7849 u44 44) u52 52),(R u1 Z12 1)⟩,⟨Z940,(R Z5071 u124 124),Z940,Z940⟩,⟨Z1923,(R (R Z5724 u63 63) u127 127),Z1923,Z1923⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7022,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z4586 u63 63) u127 127),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R Z1123 u94 94),(R Z5206 u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2115 121),(R (R (R Z5850 u112 112) u120 120) u124 124),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3458,(R Z7231 u75 75),Z3458,Z3458⟩⟩,⟨⟨Z461,(R Z4810 u120 120),Z461,Z461⟩,⟨(R (R Z1339 u94 94) u122 122),Z5336,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u62 Z2362 62),(R Z6763 u75 75),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3677,(R Z7464 u44 44),Z3677,Z3677⟩⟩,⟨⟨Z663,Z4944,Z663,Z663⟩,⟨(R u1 Z1663 1),(R (R Z5502 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2661,Z6877,Z2661,Z2661⟩,⟨(R Z3927 u100 100),Z7681,(R Z3927 u100 100),(R Z3927 u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4308 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z973,(R Z5099 u120 120),Z973,Z973⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z5750 u120 120) u124 124),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7056,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4712 u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1158 71),(R Z5232 u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2171,Z6081,Z2171,Z2171⟩,⟨Z3519,(R Z7269 u75 75),Z3519,Z3519⟩⟩,⟨⟨Z499,(R (R Z4858 u63 63) u127 127),Z499,Z499⟩,⟨(R u28 Z1398 28),(R Z5379 u120 120),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R (R Z2450 u112 112) u127 127),Z6790,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,⟨Z3739,(R Z7486 u52 52),Z3739,Z3739⟩⟩,⟨⟨(R u7 Z713 7),(R Z4976 u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1723,Z5547,Z1723,Z1723⟩,⟨Z2764,Z6895,Z2764,Z2764⟩,⟨(R Z4038 u120 120),(R (R Z7728 u44 44) u52 52),(R Z4038 u120 120),(R Z4038 u120 120)⟩⟩⟩,⟨⟨⟨Z162,(R Z4358 u120 120),Z162,Z162⟩,⟨Z1009,Z5139,Z1009,Z1009⟩,⟨(R u71 Z2012 71),(R Z5783 u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3328,Z7120,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z340 7),(R Z4749 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1201,(R Z5274 u120 120),Z1201,Z1201⟩,⟨Z2226,(R Z6683 u52 52),Z2226,Z2226⟩,⟨Z3583,Z7301,Z3583,Z3583⟩⟩,⟨⟨(R u28 Z563 28),(R Z4898 u120 120),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1471,(R (R Z5414 u63 63) u127 127),Z1471,Z1471⟩,⟨(R u121 Z2547 121),Z6813,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3805,(R Z7574 u44 44),Z3805,Z3805⟩⟩,⟨⟨Z771,(R Z5019 u124 124),Z771,Z771⟩,⟨Z1808,(R Z5658 u100 100),Z1808,Z1808⟩,⟨Z2848,Z6926,Z2848,Z2848⟩,⟨(R (R Z4118 u63 63) u127 127),Z7802,(R (R Z4118 u63 63) u127 127),(R (R Z4118 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4474 u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1072 u81 81),(R (R Z5176 u112 112) u124 124),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2049,(R (R Z5814 u120 120) u124 124),Z2049,Z2049⟩,⟨Z3386,(R Z7169 u44 44),Z3386,Z3386⟩⟩,⟨⟨Z387,(R Z4777 u112 112),Z387,Z387⟩,⟨(R u121 Z1265 121),(R Z5307 u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2316,Z6733,Z2316,Z2316⟩,⟨Z3644,(R (R Z7393 u44 44) u52 52),Z3644,Z3644⟩⟩,⟨⟨Z628,(R Z4918 u120 120),Z628,Z628⟩,⟨Z1553,Z5460,Z1553,Z1553⟩,⟨Z2640,(R Z6854 u52 52),Z2640,Z2640⟩,⟨Z3858,Z7624,Z3858,Z3858⟩⟩,⟨⟨Z869,(R (R (R Z5041 u63 63) u112 112) u127 127),Z869,Z869⟩,⟨Z1894,(R (R (R Z5701 u63 63) u100 100) u127 127),Z1894,Z1894⟩,⟨(R u57 Z2936 57),Z6971,(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z4176,(R (R Z7828 u44 44) u52 52),Z4176,Z4176⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4252 u63 63) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z948,(R Z5076 u100 100),Z948,Z948⟩,⟨Z1931,(R Z5730 u124 124),Z1931,Z1931⟩,⟨Z3018,Z7030,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4619 u63 63) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5211,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u121 Z2123 121),(R (R Z5866 u120 120) u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3472,(R Z7240 u75 75),Z3472,Z3472⟩⟩,⟨⟨Z472,(R (R Z4825 u63 63) u127 127),Z472,Z472⟩,⟨(R u28 Z1347 28),(R Z5352 u100 100),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u62 Z2368 62),Z6770,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3707,(R Z7470 u44 44),Z3707,Z3707⟩⟩,⟨⟨Z679,(R Z4950 u124 124),Z679,Z679⟩,⟨(R u65 Z1689 65),(R (R (R Z5507 u63 63) u120 120) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2665,(R Z6881 u52 52),Z2665,Z2665⟩,⟨Z3980,(R Z7701 u44 44),Z3980,Z3980⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4312 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u28 Z981 28),(R Z5112 u120 120),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u7 Z1981 7),(R Z5759 u124 124),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z3182 62),Z7074,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4723 u120 120) u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1167 71),(R (R Z5255 u100 100) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2186 u122 122),(R Z6215 u75 75),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3545,(R (R Z7276 u52 52) u75 75),Z3545,Z3545⟩⟩,⟨⟨Z515,(R Z4866 u124 124),Z515,Z515⟩,⟨(R u28 Z1408 28),(R Z5388 u124 124),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2463,Z6797,Z2463,Z2463⟩,⟨Z3757,Z7496,Z3757,Z3757⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5000 u100 100) u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u114 Z1746 114),(R Z5559 u112 112),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z6899 u52 52),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨(R (R Z4048 u63 63) u127 127),(R Z7772 u44 44),(R (R Z4048 u63 63) u127 127),(R (R Z4048 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨Z166,(R (R Z4366 u63 63) u127 127),Z166,Z166⟩,⟨(R Z1018 u92 92),(R Z5146 u124 124),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u71 Z2019 71),(R (R (R Z5787 u63 63) u120 120) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3353,Z7127,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z344 7),(R Z4756 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1207 u32 32),Z5281,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2238 u75 75),(R (R Z6695 u44 44) u52 52),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3591,Z7327,Z3591,Z3591⟩⟩,⟨⟨Z587,(R (R (R Z4902 u63 63) u120 120) u127 127),Z587,Z587⟩,⟨Z1487,Z5427,Z1487,Z1487⟩,⟨(R u114 Z2596 114),Z6824,(R u114 Z2596 114),(R u114 Z2596 114)⟩,⟨Z3821,(R Z7586 u52 52),Z3821,Z3821⟩⟩,⟨⟨Z785,(R Z5026 u120 120),Z785,Z785⟩,⟨(R Z1816 u100 100),(R (R Z5665 u100 100) u112 112),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2863,Z6935,Z2863,Z2863⟩,⟨Z4126,(R Z7810 u52 52),Z4126,Z4126⟩⟩⟩,⟨⟨⟨Z267,(R (R Z4502 u100 100) u120 120),Z267,Z267⟩,⟨Z1077,(R (R Z5190 u120 120) u124 124),Z1077,Z1077⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),(R Z5819 u112 112),(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,⟨Z3422,(R Z7191 u75 75),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4783 u63 63) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1277 121),(R (R (R Z5311 u63 63) u120 120) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2336,(R Z6744 u44 44),Z2336,Z2336⟩,⟨Z3651,Z7423,Z3651,Z3651⟩⟩,⟨⟨Z635,Z4923,Z635,Z635⟩,⟨(R Z1579 u63 63),Z5465,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2645,(R Z6859 u44 44),Z2645,Z2645⟩,⟨Z3862,(R Z7630 u52 52),Z3862,Z3862⟩⟩,⟨⟨(R Z887 u50 50),(R (R Z5054 u120 120) u124 124),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1900,(R (R (R Z5705 u100 100) u120 120) u124 124),Z1900,Z1900⟩,⟨(R u57 Z2942 57),Z6983,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨(R Z4184 u124 124),(R Z7832 u52 52),(R Z4184 u124 124),(R Z4184 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4266 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z964 u81 81),(R Z5085 u120 120),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z1949,(R (R Z5736 u112 112) u124 124),Z1949,Z1949⟩,⟨(R u57 Z3032 57),(R Z7034 u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4646 u63 63) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1137 7),(R Z5219 u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2131,(R (R (R Z5870 u63 63) u120 120) u127 127),Z2131,Z2131⟩,⟨Z3498,(R Z7258 u75 75),Z3498,Z3498⟩⟩,⟨⟨Z479,(R Z4841 u100 100),Z479,Z479⟩,⟨Z1385,Z5363,Z1385,Z1385⟩,⟨Z2408,Z6778,Z2408,Z2408⟩,⟨Z3713,Z7474,Z3713,Z3713⟩⟩,⟨⟨(R Z699 u94 94),Z4962,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1698 65),(R (R Z5529 u100 100) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2723,Z6886,Z2723,Z2723⟩,⟨Z3992,Z7713,Z3992,Z3992⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4332,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z993 u52 52),(R Z5128 u100 100),(R Z993 u52 52),(R Z993 u52 52)⟩,⟨(R u7 Z1990 7),(R Z5766 u124 124),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z3192 62),(R Z7078 u44 44),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4730 u63 63) u124 124) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1174 71),Z5260,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2207,Z6473,Z2207,Z2207⟩,⟨Z3550,(R Z7284 u75 75),Z3550,Z3550⟩⟩,⟨⟨Z546,(R (R Z4875 u63 63) u127 127),Z546,Z546⟩,⟨(R (R u28 Z1415 28) u32 32),(R Z5395 u124 124),(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨(R (R Z2479 u44 44) u64 64),Z6801,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3761,(R Z7518 u44 44),Z3761,Z3761⟩⟩,⟨⟨(R u71 Z733 71),(R Z5005 u112 112),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1773,(R (R (R Z5571 u63 63) u112 112) u127 127),Z1773,Z1773⟩,⟨(R u62 Z2781 62),(R Z6906 u75 75),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z4064,Z7781,Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),(R Z4376 u100 100),(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,⟨Z1023,(R Z5155 u124 124),Z1023,Z1023⟩,⟨Z2024,(R (R Z5795 u63 63) u127 127),Z2024,Z2024⟩,⟨Z3372,Z7153,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z364 71),(R Z4766 u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1220,(R Z5289 u120 120),Z1220,Z1220⟩,⟨Z2272,Z6718,Z2272,Z2272⟩,⟨Z3609,(R Z7349 u44 44),Z3609,Z3609⟩⟩,⟨⟨(R (R Z596 u75 75) u92 92),Z4907,(R (R Z596 u75 75) u92 92),(R (R Z596 u75 75) u92 92)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5447 u100 100) u112 112),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R u114 Z2610 114) u122 122),Z6832,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,⟨Z3826,Z7605,Z3826,Z3826⟩⟩,⟨⟨(R u96 Z796 96),Z5031,(R u96 Z796 96),(R u96 Z796 96)⟩,⟨Z1825,(R (R (R Z5671 u63 63) u100 100) u127 127),Z1825,Z1825⟩,⟨(R Z2874 u120 120),Z6941,(R Z2874 u120 120),(R Z2874 u120 120)⟩,⟨Z4132,(R Z7815 u52 52),Z4132,Z4132⟩⟩⟩,⟨⟨⟨Z287,(R (R (R Z4512 u63 63) u100 100) u127 127),Z287,Z287⟩,⟨Z1088,Z5194,Z1088,Z1088⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),(R Z5833 u124 124),(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨Z3428,(R (R Z7198 u44 44) u75 75),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z431 65),(R Z4792 u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z1291 28),Z5318,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6755 u75 75),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3661,(R Z7440 u44 44),Z3661,Z3661⟩⟩,⟨⟨Z647,Z4932,Z647,Z647⟩,⟨(R u96 Z1584 96),Z5476,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2649,Z6866,Z2649,Z2649⟩,⟨Z3873,Z7638,Z3873,Z3873⟩⟩,⟨⟨(R u114 Z905 114),Z5059,(R u114 Z905 114),(R u114 Z905 114)⟩,⟨Z1908,(R Z5710 u112 112),Z1908,Z1908⟩,⟨(R u57 Z2947 57),(R Z6988 u44 44),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R Z4188 u63 63) u127 127),Z7836,(R (R Z4188 u63 63) u127 127),(R (R Z4188 u63 63) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4208 u100 100),(R Z7845 u44 44),(R u1 Z5 1)⟩,⟨Z926,Z5068,Z926,Z926⟩,⟨Z1920,Z5717,Z1920,Z1920⟩,⟨(R u121 Z2961 121),Z7017,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z295 u66 66),(R Z4578 u120 120),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1105,Z5203,Z1105,Z1105⟩,⟨(R u57 Z2093 57),(R (R (R Z5846 u63 63) u112 112) u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3447,(R Z7222 u75 75),Z3447,Z3447⟩⟩,⟨⟨Z456,Z4802,Z456,Z456⟩,⟨Z1322,Z5329,Z1322,Z1322⟩,⟨(R u62 Z2356 62),(R (R Z6760 u44 44) u75 75),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3672,(R Z7459 u52 52),Z3672,Z3672⟩⟩,⟨⟨Z653,Z4938,Z653,Z653⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z5490 u112 112),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2658,(R Z6874 u44 44),Z2658,Z2658⟩,⟨Z3878,Z7672,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R Z4302 u120 120),(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z970,Z5092,Z970,Z970⟩,⟨Z1963,(R Z5747 u120 120),Z1963,Z1963⟩,⟨(R u121 Z3060 121),(R Z7048 u75 75),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4704 u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1146 7),(R Z5228 u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2160 u44 44),(R Z6015 u44 44),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z3506,(R Z7266 u75 75),Z3506,Z3506⟩⟩,⟨⟨(R Z490 u66 66),(R Z4852 u112 112),(R Z490 u66 66),(R Z490 u66 66)⟩,⟨(R (R Z1392 u75 75) u92 92),(R Z5371 u124 124),(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,⟨Z2440,Z6786,Z2440,Z2440⟩,⟨Z3735,(R Z7483 u44 44),Z3735,Z3735⟩⟩,⟨⟨Z705,(R Z4972 u112 112),Z705,Z705⟩,⟨Z1706,(R Z5539 u120 120),Z1706,Z1706⟩,⟨Z2757,Z6892,Z2757,Z2757⟩,⟨Z4020,(R Z7725 u52 52),Z4020,Z4020⟩⟩⟩,⟨⟨⟨Z156,(R Z4342 u112 112),Z156,Z156⟩,⟨Z1003,(R (R Z5136 u100 100) u124 124),Z1003,Z1003⟩,⟨(R u7 Z1997 7),(R (R (R Z5773 u63 63) u112 112) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3321,Z7111,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z337 7),Z4735,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1194,(R (R Z5267 u63 63) u127 127),Z1194,Z1194⟩,⟨Z2220,(R Z6675 u44 44),Z2220,Z2220⟩,⟨Z3570,(R (R Z7289 u44 44) u75 75),Z3570,Z3570⟩⟩,⟨⟨(R u28 Z554 28),(R (R Z4887 u112 112) u124 124),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1461,(R (R Z5411 u63 63) u127 127),Z1461,Z1461⟩,⟨(R u121 (R u114 Z2538 114) 121),Z6810,(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩,⟨Z3789,(R Z7559 u52 52),Z3789,Z3789⟩⟩,⟨⟨(R u71 Z751 71),(R Z5014 u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1802,(R Z5653 u100 100),Z1802,Z1802⟩,⟨Z2826,(R (R Z6913 u44 44) u75 75),Z2826,Z2826⟩,⟨Z4108,(R Z7793 u44 44),Z4108,Z4108⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4418 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1058,(R Z5165 u112 112),Z1058,Z1058⟩,⟨Z2042,(R Z5811 u120 120),Z2042,Z2042⟩,⟨Z3382,(R Z7165 u52 52),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z369 71),(R Z4772 u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1239 57),(R (R Z5296 u112 112) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2294 u100 100) u112 112) u124 124),(R Z6727 u44 44),(R (R (R Z2294 u100 100) u112 112) u124 124),(R (R (R Z2294 u100 100) u112 112) u124 124)⟩,⟨Z3632,(R Z7388 u44 44),Z3632,Z3632⟩⟩,⟨⟨Z620,Z4913,Z620,Z620⟩,⟨(R u62 Z1518 62),Z5454,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2632,Z6849,Z2632,Z2632⟩,⟨Z3831,(R Z7616 u52 52),Z3831,Z3831⟩⟩,⟨⟨(R u1 Z817 1),(R Z5038 u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1871,(R (R (R Z5686 u63 63) u100 100) u127 127),Z1871,Z1871⟩,⟨(R (R Z2900 u52 52) u64 64),Z6951,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩,⟨Z4150,Z7824,Z4150,Z4150⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4244 u120 120),(R Z7850 u44 44),(R u1 Z13 1)⟩,⟨Z941,(R (R Z5072 u63 63) u127 127),Z941,Z941⟩,⟨Z1924,(R Z5725 u112 112),Z1924,Z1924⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7027 u44 44),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z302 7),Z4604,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5207 u63 63) u127 127),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u121 Z2117 121),(R (R (R (R Z5851 u63 63) u112 112) u120 120) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3469,(R Z7233 u75 75),Z3469,Z3469⟩⟩,⟨⟨Z467,(R (R Z4812 u63 63) u127 127),Z467,Z467⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z5337 u120 120),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R u62 Z2364 62),Z6764,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3689,Z7465,Z3689,Z3689⟩⟩,⟨⟨Z667,(R Z4945 u112 112),Z667,Z667⟩,⟨(R u1 Z1666 1),(R Z5503 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2662,(R Z6878 u44 44),Z2662,Z2662⟩,⟨Z3974,(R Z7682 u44 44),Z3974,Z3974⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4309 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u28 Z975 28),(R Z5100 u124 124),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R (R Z5751 u63 63) u120 120) u127 127),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7062,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4716 u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1161 71),(R Z5233 u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2177,Z6083,Z2177,Z2177⟩,⟨Z3525,(R Z7273 u75 75),Z3525,Z3525⟩⟩,⟨⟨Z500,Z4859,Z500,Z500⟩,⟨(R u28 Z1402 28),(R Z5380 u124 124),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z6791 u52 52),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3753,Z7489,Z3753,Z3753⟩⟩,⟨⟨(R u7 Z714 7),(R Z4977 u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1735 u50 50),(R Z5549 u124 124),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R (R Z2766 u118 118) u125 125),Z6896,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨(R Z4042 u124 124),(R Z7729 u44 44),(R Z4042 u124 124),(R Z4042 u124 124)⟩⟩⟩,⟨⟨⟨Z163,(R Z4362 u124 124),Z163,Z163⟩,⟨Z1012,(R Z5141 u112 112),Z1012,Z1012⟩,⟨(R u71 Z2013 71),(R Z5784 u124 124),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3335,Z7121,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4750 u63 63) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1203 u32 32),(R Z5275 u124 124),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2232,Z6685,Z2232,Z2232⟩,⟨Z3585,(R Z7303 u44 44),Z3585,Z3585⟩⟩,⟨⟨(R Z568 u44 44),(R Z4899 u124 124),(R Z568 u44 44),(R Z568 u44 44)⟩,⟨Z1472,(R (R Z5415 u120 120) u124 124),Z1472,Z1472⟩,⟨(R u121 Z2550 121),(R Z6814 u44 44),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3806,(R Z7576 u52 52),Z3806,Z3806⟩⟩,⟨⟨Z773,(R (R Z5020 u63 63) u127 127),Z773,Z773⟩,⟨(R Z1813 u100 100),(R (R Z5660 u100 100) u120 120),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2849 u63 63),Z6927,(R Z2849 u63 63),(R Z2849 u63 63)⟩,⟨(R (R Z4120 u63 63) u127 127),Z7803,(R (R Z4120 u63 63) u127 127),(R (R Z4120 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4478 u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1074 u81 81),(R (R (R Z5177 u63 63) u112 112) u127 127),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2052,(R (R (R Z5815 u63 63) u120 120) u127 127),Z2052,Z2052⟩,⟨Z3388,(R Z7170 u52 52),Z3388,Z3388⟩⟩,⟨⟨(R u1 Z389 1),Z4780,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1268 121),(R Z5308 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2318,Z6740,Z2318,Z2318⟩,⟨Z3645,(R Z7407 u44 44),Z3645,Z3645⟩⟩,⟨⟨Z629,(R Z4919 u124 124),Z629,Z629⟩,⟨(R Z1574 u32 32),(R Z5461 u120 120),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2642,Z6855,Z2642,Z2642⟩,⟨Z3859,(R Z7625 u52 52),Z3859,Z3859⟩⟩,⟨⟨Z875,(R (R Z5050 u63 63) u127 127),Z875,Z875⟩,⟨Z1897,(R (R Z5702 u100 100) u120 120),Z1897,Z1897⟩,⟨(R u57 Z2938 57),Z6975,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨(R Z4178 u120 120),(R Z7829 u44 44),(R Z4178 u120 120),(R Z4178 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4254,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z950,Z5077,Z950,Z950⟩,⟨Z1937,(R (R Z5731 u63 63) u127 127),Z1937,Z1937⟩,⟨(R u57 Z3020 57),(R Z7031 u44 44),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4620 u63 63) u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1129,Z5214,Z1129,Z1129⟩,⟨(R u121 Z2125 121),(R (R (R Z5867 u63 63) u120 120) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3473,(R Z7241 u75 75),Z3473,Z3473⟩⟩,⟨⟨Z473,(R Z4838 u100 100),Z473,Z473⟩,⟨(R u28 Z1349 28),(R (R Z5356 u100 100) u112 112),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2401,Z6774,Z2401,Z2401⟩,⟨Z3708,Z7471,Z3708,Z3708⟩⟩,⟨⟨Z680,(R (R Z4951 u63 63) u127 127),Z680,Z680⟩,⟨(R u65 Z1692 65),(R (R (R Z5508 u63 63) u124 124) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u114 Z2696 114),(R Z6883 u52 52),(R u114 Z2696 114),(R u114 Z2696 114)⟩,⟨Z3986,Z7705,Z3986,Z3986⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4314,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z982,(R Z5113 u124 124),Z982,Z982⟩,⟨(R u7 Z1984 7),(R (R Z5760 u63 63) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 Z3183 62),Z7075,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4724 u120 120) u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1169 71),(R (R Z5256 u100 100) u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6281,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3546,(R Z7277 u75 75),Z3546,Z3546⟩⟩,⟨⟨Z517,(R (R Z4867 u63 63) u127 127),Z517,Z517⟩,⟨(R u28 Z1409 28),(R (R Z5389 u63 63) u127 127),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2469,Z6798,Z2469,Z2469⟩,⟨Z3758,(R Z7497 u44 44),Z3758,Z3758⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5001 u63 63) u100 100) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u114 Z1755 114),Z5562,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R Z2771 u125 125),Z6900,(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z4050,Z7777,Z4050,Z4050⟩⟩⟩,⟨⟨⟨Z184,(R (R Z4367 u63 63) u127 127),Z184,Z184⟩,⟨(R Z1020 u92 92),(R (R Z5147 u63 63) u127 127),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u71 Z2021 71),(R (R (R Z5788 u63 63) u124 124) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3355,Z7145,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z361 71),Z4759,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u96 Z1210 96),(R Z5283 u124 124),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z2239 u75 75),Z6713,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3593,Z7332,Z3593,Z3593⟩⟩,⟨⟨Z590,(R (R (R Z4903 u63 63) u124 124) u127 127),Z590,Z590⟩,⟨Z1490,(R Z5429 u124 124),Z1490,Z1490⟩,⟨(R u114 Z2602 114),(R Z6825 u44 44),(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3823,Z7600,Z3823,Z3823⟩⟩,⟨⟨(R u96 Z787 96),(R Z5027 u124 124),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1817,(R Z5668 u100 100),Z1817,Z1817⟩,⟨Z2864,Z6938,Z2864,Z2864⟩,⟨Z4127,(R Z7812 u44 44),Z4127,Z4127⟩⟩⟩,⟨⟨⟨Z268,(R (R Z4506 u100 100) u124 124),Z268,Z268⟩,⟨Z1078,(R (R (R Z5191 u63 63) u120 120) u127 127),Z1078,Z1078⟩,⟨(R (R Z2078 u100 100) u112 112),(R (R Z5821 u112 112) u124 124),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨Z3424,(R Z7194 u75 75),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z421 65),Z4784,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1280 121),(R (R (R Z5312 u63 63) u124 124) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2339,(R Z6749 u75 75),Z2339,Z2339⟩,⟨Z3653,Z7435,Z3653,Z3653⟩⟩,⟨⟨Z641,(R Z4925 u100 100),Z641,Z641⟩,⟨(R u96 Z1580 96),(R Z5466 u112 112),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2646,Z6860,Z2646,Z2646⟩,⟨Z3863,(R Z7632 u52 52),Z3863,Z3863⟩⟩,⟨⟨(R Z888 u50 50),(R (R (R Z5055 u63 63) u120 120) u127 127),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨Z1902,(R (R (R (R Z5706 u63 63) u100 100) u120 120) u127 127),Z1902,Z1902⟩,⟨(R u57 Z2943 57),Z6984,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨(R (R Z4185 u63 63) u127 127),(R Z7833 u44 44),(R (R Z4185 u63 63) u127 127),(R (R Z4185 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4272,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z966 u81 81),(R (R Z5087 u63 63) u127 127),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z1950,(R (R (R Z5737 u63 63) u112 112) u127 127),Z1950,Z1950⟩,⟨(R u57 Z3033 57),(R Z7038 u75 75),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4660 u112 112),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1139 7),(R Z5220 u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2136,(R (R (R Z5871 u63 63) u124 124) u127 127),Z2136,Z2136⟩,⟨Z3500,(R Z7260 u75 75),Z3500,Z3500⟩⟩,⟨⟨Z482,(R (R Z4842 u100 100) u112 112),Z482,Z482⟩,⟨(R (R Z1388 u75 75) u92 92),Z5365,(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,⟨Z2423,Z6779,Z2423,Z2423⟩,⟨Z3715,(R Z7479 u44 44),Z3715,Z3715⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z4963 u120 120),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u65 Z1700 65),(R (R Z5530 u100 100) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2735,Z6887,Z2735,Z2735⟩,⟨(R Z4002 u100 100),(R Z7714 u44 44),(R Z4002 u100 100),(R Z4002 u100 100)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4334,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z997,(R (R Z5131 u100 100) u112 112),Z997,Z997⟩,⟨(R u7 Z1992 7),(R (R Z5767 u63 63) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z3193 62),(R Z7080 u52 52),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4731 u63 63) u124 124) u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1175 71),(R Z5261 u112 112),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2210 u44 44),Z6583,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3563,(R (R Z7285 u52 52) u75 75),Z3563,Z3563⟩⟩,⟨⟨Z547,(R Z4881 u124 124),Z547,Z547⟩,⟨(R (R u28 Z1417 28) u32 32),(R (R Z5396 u63 63) u127 127),(R (R u28 Z1417 28) u32 32),(R (R u28 Z1417 28) u32 32)⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z6802 u44 44),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3762,(R Z7548 u44 44),Z3762,Z3762⟩⟩,⟨⟨(R u71 Z739 71),(R Z5009 u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1787,(R (R Z5580 u63 63) u127 127),Z1787,Z1787⟩,⟨(R u62 Z2786 62),(R Z6909 u75 75),(R u62 Z2786 62),(R u62 Z2786 62)⟩,⟨(R Z4074 u100 100),(R Z7787 u44 44),(R Z4074 u100 100),(R Z4074 u100 100)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),Z4382,(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,⟨Z1032,(R (R Z5156 u63 63) u127 127),Z1032,Z1032⟩,⟨Z2030,(R Z5797 u112 112),Z2030,Z2030⟩,⟨Z3373,(R Z7156 u52 52),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4767 u63 63) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u96 Z1222 96),(R Z5290 u124 124),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),Z6723,(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,⟨Z3610,(R Z7373 u44 44),Z3610,Z3610⟩⟩,⟨⟨(R (R Z597 u75 75) u92 92),(R Z4909 u100 100),(R (R Z597 u75 75) u92 92),(R (R Z597 u75 75) u92 92)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5450 u100 100),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R (R u114 Z2611 114) u118 118) u122 122),Z6834,(R (R (R u114 Z2611 114) u118 118) u122 122),(R (R (R u114 Z2611 114) u118 118) u122 122)⟩,⟨Z3827,Z7607,Z3827,Z3827⟩⟩,⟨⟨(R u96 Z798 96),Z5032,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1831,(R (R Z5678 u100 100) u124 124),Z1831,Z1831⟩,⟨(R (R Z2875 u120 120) u127 127),(R Z6942 u44 44),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩,⟨Z4134,Z7818,Z4134,Z4134⟩⟩⟩,⟨⟨⟨Z288,Z4524,Z288,Z288⟩,⟨Z1098,(R Z5196 u100 100),Z1098,Z1098⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R Z5834 u63 63) u127 127),(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,⟨Z3430,(R Z7199 u75 75),Z3430,Z3430⟩⟩,⟨⟨(R Z436 u75 75),(R Z4796 u120 120),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R u28 Z1299 28),(R Z5320 u112 112),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6756 u75 75),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3663,Z7443,Z3663,Z3663⟩⟩,⟨⟨Z649,Z4933,Z649,Z649⟩,⟨(R u96 Z1585 96),(R Z5479 u124 124),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2652,(R Z6867 u52 52),Z2652,Z2652⟩,⟨Z3874,(R Z7639 u44 44),Z3874,Z3874⟩⟩,⟨⟨(R u114 Z908 114),(R Z5061 u100 100),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1909,Z5713,Z1909,Z1909⟩,⟨(R u57 Z2948 57),Z6991,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z4192,(R Z7837 u44 44),Z4192,Z4192⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4214,(R Z7846 u52 52),(R u1 Z6 1)⟩,⟨Z935,Z5069,Z935,Z935⟩,⟨Z1921,(R Z5722 u120 120),Z1921,Z1921⟩,⟨(R u121 Z2962 121),(R Z7018 u44 44),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z296 u66 66),(R Z4582 u124 124),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1108,Z5204,Z1108,Z1108⟩,⟨(R u57 Z2095 57),(R (R Z5848 u112 112) u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3449,(R (R Z7223 u44 44) u75 75),Z3449,Z3449⟩⟩,⟨⟨Z459,(R Z4806 u112 112),Z459,Z459⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z5333 u112 112),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R u62 Z2358 62),(R Z6761 u75 75),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3674,Z7461,Z3674,Z3674⟩⟩,⟨⟨Z654,(R Z4940 u100 100),Z654,Z654⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R Z5491 u112 112) u120 120),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2659,Z6875,Z2659,Z2659⟩,⟨Z3879,(R Z7678 u44 44),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4303 u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z971,Z5093,Z971,Z971⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5748 u124 124),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R (R Z3069 u124 124) u127 127),(R (R Z7049 u44 44) u75 75),(R (R Z3069 u124 124) u127 127),(R (R Z3069 u124 124) u127 127)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4706 u63 63) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1148 7),Z5230,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2162 u44 44),Z6029,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3509,(R Z7267 u75 75),Z3509,Z3509⟩⟩,⟨⟨(R Z491 u66 66),(R Z4856 u120 120),(R Z491 u66 66),(R Z491 u66 66)⟩,⟨(R u28 Z1396 28),(R (R Z5372 u63 63) u127 127),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R (R Z2448 u112 112) u127 127),Z6788,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,⟨Z3737,(R (R Z7484 u44 44) u52 52),Z3737,Z3737⟩⟩,⟨⟨(R u7 Z707 7),Z4974,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1712,(R (R Z5541 u63 63) u127 127),Z1712,Z1712⟩,⟨Z2758,Z6893,Z2758,Z2758⟩,⟨(R Z4022 u112 112),Z7726,(R Z4022 u112 112),(R Z4022 u112 112)⟩⟩⟩,⟨⟨⟨Z160,Z4352,Z160,Z160⟩,⟨Z1006,(R (R (R Z5137 u63 63) u100 100) u127 127),Z1006,Z1006⟩,⟨(R u71 Z2007 71),(R Z5780 u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3322,(R Z7114 u44 44),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z338 7),Z4736,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1195,(R Z5270 u112 112),Z1195,Z1195⟩,⟨Z2221,Z6679,Z2221,Z2221⟩,⟨Z3581,(R (R Z7290 u52 52) u75 75),Z3581,Z3581⟩⟩,⟨⟨(R u28 Z558 28),(R (R (R Z4888 u63 63) u112 112) u127 127),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1469,(R Z5412 u120 120),Z1469,Z1469⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6811,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3801,(R (R Z7562 u44 44) u52 52),Z3801,Z3801⟩⟩,⟨⟨(R Z754 u75 75),Z5017,(R Z754 u75 75),(R Z754 u75 75)⟩,⟨Z1803,(R Z5655 u100 100),Z1803,Z1803⟩,⟨Z2831,(R Z6916 u75 75),Z2831,Z2831⟩,⟨(R Z4112 u120 120),(R Z7799 u44 44),(R Z4112 u120 120),(R Z4112 u120 120)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4420 u63 63) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1064,(R (R Z5171 u63 63) u127 127),Z1064,Z1064⟩,⟨Z2044,(R Z5812 u124 124),Z2044,Z2044⟩,⟨Z3384,Z7166,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z370 71),Z4773,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1242 57),(R (R (R Z5297 u63 63) u112 112) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2295,(R Z6729 u52 52),Z2295,Z2295⟩,⟨Z3635,Z7391,Z3635,Z3635⟩⟩,⟨⟨Z621,(R Z4914 u112 112),Z621,Z621⟩,⟨(R u62 Z1519 62),Z5456,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R Z2634 u52 52),Z6851,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3833,(R Z7621 u52 52),Z3833,Z3833⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5039 u112 112) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1879,(R (R (R Z5691 u100 100) u112 112) u124 124),Z1879,Z1879⟩,⟨(R (R Z2904 u52 52) u64 64),(R Z6955 u44 44),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩,⟨Z4154,(R Z7825 u52 52),Z4154,Z4154⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4248 u124 124),(R (R Z7851 u44 44) u52 52),(R u1 Z14 1)⟩,⟨Z942,Z5073,Z942,Z942⟩,⟨Z1925,Z5727,Z1925,Z1925⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7028,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4610 u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5208,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u121 Z2119 121),(R (R (R (R Z5852 u63 63) u112 112) u124 124) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3470,(R (R Z7234 u44 44) u75 75),Z3470,Z3470⟩⟩,⟨⟨Z469,Z4822,Z469,Z469⟩,⟨Z1341,(R Z5338 u124 124),Z1341,Z1341⟩,⟨(R u62 Z2365 62),Z6765,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3691,Z7467,Z3691,Z3691⟩⟩,⟨⟨Z675,Z4947,Z675,Z675⟩,⟨(R u1 Z1672 1),(R Z5504 u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2663,(R (R Z6879 u44 44) u52 52),Z2663,Z2663⟩,⟨Z3976,(R (R Z7683 u44 44) u52 52),Z3976,Z3976⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4310 u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z976,(R (R Z5101 u63 63) u127 127),Z976,Z976⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R (R Z5752 u63 63) u124 124) u127 127),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7064 u44 44),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4718 u63 63) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1163 71),(R (R Z5234 u63 63) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z6085 u44 44),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3528,(R (R Z7274 u44 44) u75 75),Z3528,Z3528⟩⟩,⟨⟨Z503,Z4860,Z503,Z503⟩,⟨(R u28 Z1403 28),(R (R Z5381 u63 63) u127 127),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R (R Z2452 u112 112) u127 127),Z6793,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,⟨Z3754,Z7494,Z3754,Z3754⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4978 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1743,(R (R Z5550 u63 63) u127 127),Z1743,Z1743⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z6897 u44 44),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨(R Z4044 u124 124),Z7769,(R Z4044 u124 124),(R Z4044 u124 124)⟩⟩⟩,⟨⟨⟨Z164,(R Z4364 u124 124),Z164,Z164⟩,⟨Z1015,Z5144,Z1015,Z1015⟩,⟨(R u71 Z2016 71),(R (R Z5785 u63 63) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3337,Z7123,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z342 7),Z4752,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1205,(R (R Z5276 u63 63) u127 127),Z1205,Z1205⟩,⟨Z2236,Z6687,Z2236,Z2236⟩,⟨Z3586,Z7304,Z3586,Z3586⟩⟩,⟨⟨Z583,(R (R Z4900 u63 63) u127 127),Z583,Z583⟩,⟨Z1484,(R (R (R Z5416 u63 63) u120 120) u127 127),Z1484,Z1484⟩,⟨(R u114 Z2589 114),(R Z6816 u52 52),(R u114 Z2589 114),(R u114 Z2589 114)⟩,⟨Z3808,Z7583,Z3808,Z3808⟩⟩,⟨⟨(R Z779 u32 32),(R Z5022 u112 112),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R Z1814 u100 100),(R (R Z5661 u100 100) u124 124),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2850 u63 63),(R Z6928 u44 44),(R Z2850 u63 63),(R Z2850 u63 63)⟩,⟨Z4122,(R Z7808 u44 44),Z4122,Z4122⟩⟩⟩,⟨⟨⟨Z247,(R Z4484 u100 100),Z247,Z247⟩,⟨(R Z1075 u81 81),(R Z5187 u120 120),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2053,(R (R (R Z5816 u63 63) u124 124) u127 127),Z2053,Z2053⟩,⟨Z3390,(R Z7173 u75 75),Z3390,Z3390⟩⟩,⟨⟨(R u1 Z392 1),(R Z4781 u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1271 121),(R (R Z5309 u63 63) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2320,Z6741,Z2320,Z2320⟩,⟨Z3647,(R Z7409 u52 52),Z3647,Z3647⟩⟩,⟨⟨Z631,Z4921,Z631,Z631⟩,⟨(R (R Z1576 u32 32) u63 63),(R Z5462 u124 124),(R (R Z1576 u32 32) u63 63),(R (R Z1576 u32 32) u63 63)⟩,⟨Z2643,Z6857,Z2643,Z2643⟩,⟨Z3860,(R Z7627 u44 44),Z3860,Z3860⟩⟩,⟨⟨Z881,(R Z5052 u124 124),Z881,Z881⟩,⟨Z1898,(R (R Z5703 u100 100) u124 124),Z1898,Z1898⟩,⟨(R u57 Z2939 57),Z6976,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4179 u120 120),(R Z7830 u52 52),(R Z4179 u120 120),(R Z4179 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4256,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z952,Z5079,Z952,Z952⟩,⟨Z1945,(R Z5734 u112 112),Z1945,Z1945⟩,⟨(R u57 Z3021 57),(R (R Z7032 u44 44) u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4624 u112 112),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1132 7),(R Z5215 u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2126 121),(R (R (R Z5868 u63 63) u124 124) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3489,(R Z7243 u75 75),Z3489,Z3489⟩⟩,⟨⟨Z476,(R Z4839 u100 100),Z476,Z476⟩,⟨Z1358,(R (R Z5360 u100 100) u120 120),Z1358,Z1358⟩,⟨Z2402,Z6776,Z2402,Z2402⟩,⟨Z3710,(R Z7472 u52 52),Z3710,Z3710⟩⟩,⟨⟨Z683,Z4955,Z683,Z683⟩,⟨(R u65 Z1694 65),(R Z5521 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2717 u100 100) u120 120) u124 124),(R Z6884 u75 75),(R (R (R Z2717 u100 100) u120 120) u124 124),(R (R (R Z2717 u100 100) u120 120) u124 124)⟩,⟨Z3988,Z7707,Z3988,Z3988⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4322 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u28 Z984 28),(R (R Z5114 u63 63) u127 127),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u7 Z1986 7),(R Z5761 u112 112),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 Z3189 62),Z7076,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4726 u63 63) u120 120) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z5257 u63 63) u100 100) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2188 u110 110) u122 122),Z6431,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3547,(R Z7278 u75 75),Z3547,Z3547⟩⟩,⟨⟨Z518,Z4872,Z518,Z518⟩,⟨(R u28 Z1410 28),(R Z5390 u112 112),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R (R Z2475 u44 44) u64 64),Z6799,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3759,Z7500,Z3759,Z3759⟩⟩,⟨⟨(R u7 Z723 7),Z5002,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1760 u66 66) u100 100),(R (R Z5565 u63 63) u127 127),(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,⟨(R u62 Z2774 62),(R Z6903 u75 75),(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z4060,(R Z7778 u44 44),Z4060,Z4060⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),(R (R Z4368 u63 63) u127 127),(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R Z1021 u92 92),(R Z5150 u112 112),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u71 Z2022 71),(R Z5789 u112 112),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3357,Z7147,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z362 71),(R Z4761 u112 112),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u96 Z1213 96),(R (R Z5284 u63 63) u127 127),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R Z2240 u75 75),(R Z6714 u75 75),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3596,(R Z7339 u44 44),Z3596,Z3596⟩⟩,⟨⟨(R (R Z593 u75 75) u92 92),Z4904,(R (R Z593 u75 75) u92 92),(R (R Z593 u75 75) u92 92)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5443 u100 100),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R (R u114 Z2607 114) u118 118) u122 122),(R Z6827 u52 52),(R (R (R u114 Z2607 114) u118 118) u122 122),(R (R (R u114 Z2607 114) u118 118) u122 122)⟩,⟨Z3824,(R Z7601 u44 44),Z3824,Z3824⟩⟩,⟨⟨(R u96 Z790 96),(R (R Z5028 u63 63) u127 127),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1819,(R (R Z5669 u100 100) u120 120),Z1819,Z1819⟩,⟨(R (R Z2872 u120 120) u127 127),Z6939,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩,⟨Z4128,(R (R Z7813 u44 44) u52 52),Z4128,Z4128⟩⟩⟩,⟨⟨⟨Z269,(R (R Z4508 u100 100) u124 124),Z269,Z269⟩,⟨Z1079,(R (R (R Z5192 u63 63) u124 124) u127 127),Z1079,Z1079⟩,⟨(R (R Z2079 u100 100) u120 120),(R (R (R Z5822 u63 63) u112 112) u127 127),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3425,(R Z7195 u75 75),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z422 65),(R Z4787 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1282 u81 81),Z5313,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6750 u75 75),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3656,Z7436,Z3656,Z3656⟩⟩,⟨⟨Z644,Z4927,Z644,Z644⟩,⟨(R u96 Z1581 96),(R Z5470 u120 120),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2647,(R Z6861 u52 52),Z2647,Z2647⟩,⟨Z3866,Z7635,Z3866,Z3866⟩⟩,⟨⟨Z901,(R (R (R Z5056 u63 63) u124 124) u127 127),Z901,Z901⟩,⟨Z1903,(R (R (R (R Z5707 u63 63) u100 100) u124 124) u127 127),Z1903,Z1903⟩,⟨(R u57 Z2944 57),Z6985,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨(R (R Z4186 u63 63) u127 127),Z7834,(R (R Z4186 u63 63) u127 127),(R (R Z4186 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4274,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z967 u81 81),Z5088,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z1951,Z5743,Z1951,Z1951⟩,⟨(R u57 Z3034 57),(R Z7041 u75 75),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4668 u112 112) u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1141 7),(R (R Z5221 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2145,(R (R (R (R Z5872 u63 63) u120 120) u124 124) u127 127),Z2145,Z2145⟩,⟨Z3501,(R (R Z7261 u44 44) u75 75),Z3501,Z3501⟩⟩,⟨⟨Z485,(R (R Z4846 u100 100) u120 120),Z485,Z485⟩,⟨(R Z1389 u92 92),(R Z5366 u112 112),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2426 u63 63),Z6780,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3716,Z7480,Z3716,Z3716⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z4964 u124 124),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u65 Z1701 65),(R (R (R Z5531 u63 63) u100 100) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2740,Z6888,Z2740,Z2740⟩,⟨(R Z4004 u100 100),Z7717,(R Z4004 u100 100),(R Z4004 u100 100)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4336,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z999,(R Z5133 u100 100),Z999,Z999⟩,⟨(R u7 Z1993 7),(R Z5770 u112 112),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u62 Z3194 62) u64 64),Z7081,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨Z334,(R (R (R Z4732 u63 63) u124 124) u127 127),Z334,Z334⟩,⟨Z1177,Z5264,Z1177,Z1177⟩,⟨(R Z2212 u44 44),Z6635,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3564,(R Z7286 u75 75),Z3564,Z3564⟩⟩,⟨⟨(R u28 Z549 28),(R (R Z4882 u63 63) u127 127),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R (R u28 Z1419 28) u32 32),(R (R Z5400 u112 112) u120 120),(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨Z2507,Z6805,Z2507,Z2507⟩,⟨Z3763,Z7552,Z3763,Z3763⟩⟩,⟨⟨(R u71 Z740 71),(R Z5010 u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1788,(R (R Z5583 u63 63) u127 127),Z1788,Z1788⟩,⟨(R u62 Z2787 62),(R Z6910 u75 75),(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨(R Z4076 u100 100),(R Z7789 u52 52),(R Z4076 u100 100),(R Z4076 u100 100)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4408,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1046,(R Z5158 u112 112),Z1046,Z1046⟩,⟨Z2035,(R (R (R Z5801 u63 63) u112 112) u127 127),Z2035,Z2035⟩,⟨Z3375,Z7157,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z366 71),Z4768,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u96 Z1225 96),(R (R Z5291 u63 63) u127 127),(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨(R (R Z2291 u112 112) u124 124),Z6724,(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨Z3611,Z7374,Z3611,Z3611⟩⟩,⟨⟨(R Z598 u92 92),Z4910,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u62 Z1507 62),(R (R Z5451 u100 100) u120 120),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),(R Z6835 u44 44),(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩,⟨Z3828,(R Z7608 u44 44),Z3828,Z3828⟩⟩,⟨⟨(R u96 Z801 96),(R Z5034 u124 124),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R (R Z1839 u44 44) u52 52),(R (R (R Z5679 u63 63) u100 100) u127 127),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6945,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨(R Z4142 u100 100),(R Z7819 u44 44),(R Z4142 u100 100),(R Z4142 u100 100)⟩⟩⟩,⟨⟨⟨Z289,(R Z4528 u112 112),Z289,Z289⟩,⟨Z1101,Z5197,Z1101,Z1101⟩,⟨Z2083,(R (R (R Z5836 u63 63) u120 120) u127 127),Z2083,Z2083⟩,⟨Z3437,(R (R Z7200 u52 52) u75 75),Z3437,Z3437⟩⟩,⟨⟨Z440,(R Z4797 u124 124),Z440,Z440⟩,⟨(R u28 Z1300 28),(R Z5324 u120 120),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R Z2347 u125 125),(R Z6757 u75 75),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3665,Z7453,Z3665,Z3665⟩⟩,⟨⟨Z650,(R Z4934 u120 120),Z650,Z650⟩,⟨(R Z1605 u127 127),(R (R Z5480 u63 63) u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2655,Z6869,Z2655,Z2655⟩,⟨Z3875,Z7662,Z3875,Z3875⟩⟩,⟨⟨(R (R Z911 u66 66) u81 81),Z5062,(R (R Z911 u66 66) u81 81),(R (R Z911 u66 66) u81 81)⟩,⟨Z1911,(R Z5714 u120 120),Z1911,Z1911⟩,⟨(R u121 Z2955 121),Z7011,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4194,(R (R Z7838 u44 44) u52 52),Z4194,Z4194⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4218,(R Z7848 u52 52),(R u1 Z7 1)⟩,⟨Z938,(R Z5070 u120 120),Z938,Z938⟩,⟨Z1922,(R Z5723 u124 124),Z1922,Z1922⟩,⟨(R u121 Z2963 121),Z7021,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z297,(R Z4584 u124 124),Z297,Z297⟩,⟨Z1114,(R Z5205 u120 120),Z1114,Z1114⟩,⟨(R u121 Z2112 121),(R (R (R Z5849 u63 63) u112 112) u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3451,(R (R Z7225 u52 52) u75 75),Z3451,Z3451⟩⟩,⟨⟨Z460,Z4809,Z460,Z460⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5335,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R u62 Z2360 62),(R (R Z6762 u52 52) u75 75),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3675,Z7463,Z3675,Z3675⟩⟩,⟨⟨Z657,Z4941,Z657,Z657⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),(R (R (R Z5493 u63 63) u112 112) u127 127),(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,⟨Z2660,(R Z6876 u52 52),Z2660,Z2660⟩,⟨Z3881,(R Z7680 u52 52),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4306 u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u28 Z972 28),(R Z5095 u112 112),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R Z1973 u118 118),(R (R Z5749 u63 63) u127 127),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R Z7052 u75 75),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4708 u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1149 7),Z5231,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2164,Z6031,Z2164,Z2164⟩,⟨Z3517,(R (R Z7268 u44 44) u75 75),Z3517,Z3517⟩⟩,⟨⟨(R Z492 u66 66),(R Z4857 u124 124),(R Z492 u66 66),(R Z492 u66 66)⟩,⟨(R u28 Z1397 28),(R Z5375 u112 112),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R Z2449 u112 112),(R Z6789 u44 44),(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3738,(R Z7485 u44 44),Z3738,Z3738⟩⟩,⟨⟨(R u7 Z710 7),Z4975,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1714,(R Z5544 u112 112),Z1714,Z1714⟩,⟨Z2761,Z6894,Z2761,Z2761⟩,⟨Z4036,(R Z7727 u44 44),Z4036,Z4036⟩⟩⟩,⟨⟨⟨Z161,Z4356,Z161,Z161⟩,⟨Z1008,Z5138,Z1008,Z1008⟩,⟨(R u71 Z2010 71),(R (R Z5782 u63 63) u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3326,Z7119,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z339 7),(R Z4739 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1198,Z5273,Z1198,Z1198⟩,⟨Z2223,(R Z6681 u52 52),Z2223,Z2223⟩,⟨Z3582,Z7295,Z3582,Z3582⟩⟩,⟨⟨(R u28 Z560 28),(R (R Z4897 u63 63) u127 127),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1470,(R Z5413 u124 124),Z1470,Z1470⟩,⟨(R u121 Z2544 121),Z6812,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3803,(R Z7563 u44 44),Z3803,Z3803⟩⟩,⟨⟨Z758,(R Z5018 u120 120),Z758,Z758⟩,⟨Z1805,(R (R Z5656 u100 100) u112 112),Z1805,Z1805⟩,⟨Z2832,Z6920,Z2832,Z2832⟩,⟨(R Z4116 u124 124),(R Z7801 u52 52),(R Z4116 u124 124),(R Z4116 u124 124)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4472 u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1070 u81 81),(R (R Z5175 u112 112) u120 120),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2047,(R (R Z5813 u63 63) u127 127),Z2047,Z2047⟩,⟨Z3385,(R Z7167 u44 44),Z3385,Z3385⟩⟩,⟨⟨Z386,Z4774,Z386,Z386⟩,⟨(R u57 Z1248 57),(R (R Z5306 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2310,(R Z6731 u75 75),Z2310,Z2310⟩,⟨Z3642,(R Z7392 u44 44),Z3642,Z3642⟩⟩,⟨⟨Z625,Z4917,Z625,Z625⟩,⟨(R u62 Z1520 62),(R Z5457 u112 112),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2635 u52 52),(R Z6852 u44 44),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3854,(R Z7623 u44 44),Z3854,Z3854⟩⟩,⟨⟨Z864,(R (R Z5040 u112 112) u124 124),Z864,Z864⟩,⟨Z1893,(R (R (R (R Z5692 u63 63) u100 100) u112 112) u127 127),Z1893,Z1893⟩,⟨(R u57 Z2935 57),Z6966,(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z4172,(R Z7827 u44 44),Z4172,Z4172⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4250 u63 63) u127 127),(R Z7852 u52 52),(R u1 Z15 1)⟩,⟨Z943,Z5074,Z943,Z943⟩,⟨Z1928,(R Z5729 u120 120),Z1928,Z1928⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7029 u52 52),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4618 u63 63) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5210 u100 100),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u121 Z2121 121),(R (R Z5865 u63 63) u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3471,(R Z7239 u75 75),Z3471,Z3471⟩⟩,⟨⟨Z470,(R Z4824 u124 124),Z470,Z470⟩,⟨(R u28 Z1346 28),(R (R Z5339 u63 63) u127 127),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u62 Z2367 62),Z6766,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3696,Z7469,Z3696,Z3696⟩⟩,⟨⟨Z677,(R Z4949 u120 120),Z677,Z677⟩,⟨(R u1 Z1675 1),(R (R Z5505 u63 63) u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2664,(R Z6880 u44 44),Z2664,Z2664⟩,⟨Z3978,(R Z7684 u44 44),Z3978,Z3978⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4311 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u28 Z978 28),Z5111,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1977,(R Z5758 u120 120),Z1977,Z1977⟩,⟨(R u62 Z3181 62),Z7070,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4722 u120 120) u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1165 71),(R Z5254 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z6087 u44 44),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3531,(R Z7275 u75 75),Z3531,Z3531⟩⟩,⟨⟨Z514,Z4864,Z514,Z514⟩,⟨(R u28 Z1404 28),(R Z5387 u120 120),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R Z2453 u127 127),Z6794,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3756,Z7495,Z3756,Z3756⟩⟩,⟨⟨(R u7 Z719 7),(R Z4998 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u114 Z1744 114),(R (R Z5558 u63 63) u127 127),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R (R Z2769 u118 118) u125 125),Z6898,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨(R (R Z4046 u63 63) u127 127),Z7771,(R (R Z4046 u63 63) u127 127),(R (R Z4046 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨Z165,(R (R Z4365 u63 63) u127 127),Z165,Z165⟩,⟨(R Z1017 u92 92),(R Z5145 u120 120),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u71 Z2018 71),(R (R Z5786 u120 120) u124 124),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3351,(R Z7124 u44 44),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z343 7),Z4753,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1206 u32 32),(R Z5278 u112 112),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R Z2237 u75 75),(R Z6691 u44 44),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3589,(R Z7316 u44 44),Z3589,Z3589⟩⟩,⟨⟨Z585,(R (R Z4901 u120 120) u124 124),Z585,Z585⟩,⟨Z1485,(R (R (R Z5417 u63 63) u124 124) u127 127),Z1485,Z1485⟩,⟨(R u114 Z2590 114),Z6817,(R u114 Z2590 114),(R u114 Z2590 114)⟩,⟨Z3818,(R Z7584 u44 44),Z3818,Z3818⟩⟩,⟨⟨(R Z783 u32 32),Z5025,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R Z1815 u100 100),(R (R (R Z5662 u63 63) u100 100) u127 127),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2851 u63 63),Z6934,(R Z2851 u63 63),(R Z2851 u63 63)⟩,⟨Z4125,Z7809,Z4125,Z4125⟩⟩⟩,⟨⟨⟨Z266,(R Z4500 u100 100),Z266,Z266⟩,⟨Z1076,(R (R Z5189 u63 63) u127 127),Z1076,Z1076⟩,⟨Z2055,(R Z5818 u112 112),Z2055,Z2055⟩,⟨Z3415,(R Z7190 u75 75),Z3415,Z3415⟩⟩,⟨⟨(R u1 Z398 1),(R Z4782 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1274 121),(R (R Z5310 u120 120) u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2334,Z6743,Z2334,Z2334⟩,⟨Z3649,(R Z7421 u52 52),Z3649,Z3649⟩⟩,⟨⟨Z632,Z4922,Z632,Z632⟩,⟨(R (R Z1578 u32 32) u63 63),(R (R Z5463 u63 63) u127 127),(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨Z2644,Z6858,Z2644,Z2644⟩,⟨Z3861,(R (R Z7628 u44 44) u52 52),Z3861,Z3861⟩⟩,⟨⟨Z885,(R (R Z5053 u63 63) u127 127),Z885,Z885⟩,⟨Z1899,(R (R (R Z5704 u63 63) u100 100) u127 127),Z1899,Z1899⟩,⟨(R u57 Z2940 57),(R Z6978 u44 44),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4182 u124 124),Z7831,(R Z4182 u124 124),(R Z4182 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4260,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z961,(R Z5081 u112 112),Z961,Z961⟩,⟨Z1948,(R (R Z5735 u112 112) u120 120),Z1948,Z1948⟩,⟨(R u57 Z3022 57),(R Z7033 u44 44),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4644 u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1135 7),Z5218,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2128 121),(R (R Z5869 u120 120) u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3493,(R (R Z7244 u44 44) u75 75),Z3493,Z3493⟩⟩,⟨⟨Z478,(R Z4840 u100 100),Z478,Z478⟩,⟨Z1378,(R (R (R Z5362 u63 63) u100 100) u127 127),Z1378,Z1378⟩,⟨Z2406,(R Z6777 u52 52),Z2406,Z2406⟩,⟨Z3712,Z7473,Z3712,Z3712⟩⟩,⟨⟨Z689,(R Z4959 u112 112),Z689,Z689⟩,⟨(R u65 Z1695 65),(R Z5528 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2719,Z6885,Z2719,Z2719⟩,⟨Z3990,(R Z7708 u44 44),Z3990,Z3990⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4330,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 Z987 28),(R Z5127 u100 100),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u7 Z1987 7),(R Z5765 u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 Z3191 62),Z7077,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4729 u63 63) u124 124) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1172 71),Z5258,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2189,Z6449,Z2189,Z2189⟩,⟨Z3548,(R (R Z7283 u44 44) u75 75),Z3548,Z3548⟩⟩,⟨⟨Z519,(R Z4874 u124 124),Z519,Z519⟩,⟨(R u28 Z1414 28),(R Z5394 u120 120),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R (R Z2477 u44 44) u64 64),Z6800,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3760,(R Z7508 u44 44),Z3760,Z3760⟩⟩,⟨⟨(R u7 Z725 7),Z5004,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1765,(R (R Z5570 u112 112) u124 124),Z1765,Z1765⟩,⟨(R u62 Z2780 62),(R Z6905 u75 75),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z4062,(R Z7780 u52 52),Z4062,Z4062⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),(R Z4374 u100 100),(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨(R Z1022 u92 92),(R Z5154 u120 120),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u71 Z2023 71),(R Z5793 u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3359,Z7151,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z363 71),(R Z4765 u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u96 Z1219 96),Z5287,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R Z2241 u75 75),Z6715,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3606,Z7348,Z3606,Z3606⟩⟩,⟨⟨(R (R Z595 u75 75) u92 92),Z4905,(R (R Z595 u75 75) u92 92),(R (R Z595 u75 75) u92 92)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5445 u100 100),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R (R u114 Z2608 114) u118 118) u122 122),Z6831,(R (R (R u114 Z2608 114) u118 118) u122 122),(R (R (R u114 Z2608 114) u118 118) u122 122)⟩,⟨Z3825,(R Z7603 u52 52),Z3825,Z3825⟩⟩,⟨⟨Z795,(R Z5029 u112 112),Z795,Z795⟩,⟨Z1822,(R (R Z5670 u100 100) u124 124),Z1822,Z1822⟩,⟨(R (R Z2873 u120 120) u127 127),Z6940,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩,⟨Z4130,(R Z7814 u44 44),Z4130,Z4130⟩⟩⟩,⟨⟨⟨Z270,(R (R (R Z4510 u63 63) u100 100) u127 127),Z270,Z270⟩,⟨Z1082,Z5193,Z1082,Z1082⟩,⟨(R (R Z2080 u112 112) u120 120),(R (R Z5831 u63 63) u127 127),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨Z3427,(R Z7197 u75 75),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z430 65),Z4788,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1288,Z5317,Z1288,Z1288⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6751 u75 75),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3658,Z7437,Z3658,Z3658⟩⟩,⟨⟨Z646,(R Z4930 u112 112),Z646,Z646⟩,⟨(R u96 Z1582 96),(R (R Z5472 u63 63) u127 127),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2648,(R Z6865 u44 44),Z2648,Z2648⟩,⟨Z3868,Z7636,Z3868,Z3868⟩⟩,⟨⟨(R u114 Z903 114),Z5057,(R u114 Z903 114),(R u114 Z903 114)⟩,⟨Z1905,Z5709,Z1905,Z1905⟩,⟨(R u57 Z2945 57),Z6987,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R (R Z4187 u63 63) u127 127),(R Z7835 u52 52),(R (R Z4187 u63 63) u127 127),(R (R Z4187 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4284,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z968,(R Z5090 u100 100),Z968,Z968⟩,⟨Z1954,(R Z5745 u124 124),Z1954,Z1954⟩,⟨(R u121 Z3058 121),(R Z7042 u75 75),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4670 u63 63) u112 112) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1143 7),Z5224,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2157 u44 44),(R Z5963 u75 75),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3503,(R (R Z7263 u52 52) u75 75),Z3503,Z3503⟩⟩,⟨⟨(R Z487 u66 66),(R (R Z4847 u100 100) u124 124),(R Z487 u66 66),(R Z487 u66 66)⟩,⟨(R (R Z1390 u75 75) u92 92),Z5369,(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,⟨(R Z2427 u63 63),Z6784,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3719,(R Z7481 u52 52),Z3719,Z3719⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z4965 u63 63) u127 127),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u65 Z1703 65),Z5532,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2741,Z6889,Z2741,Z2741⟩,⟨Z4012,(R Z7723 u44 44),Z4012,Z4012⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4338,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1000,(R Z5134 u100 100),Z1000,Z1000⟩,⟨(R u7 Z1995 7),(R (R Z5771 u112 112) u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3318,(R Z7091 u44 44),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z335 7),Z4733,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1182,(R Z5265 u120 120),Z1182,Z1182⟩,⟨Z2216,(R Z6639 u44 44),Z2216,Z2216⟩,⟨Z3566,(R (R Z7287 u44 44) u75 75),Z3566,Z3566⟩⟩,⟨⟨Z551,(R Z4885 u112 112),Z551,Z551⟩,⟨(R (R u28 Z1420 28) u32 32),(R (R Z5401 u112 112) u124 124),(R (R u28 Z1420 28) u32 32),(R (R u28 Z1420 28) u32 32)⟩,⟨(R u57 Z2518 57),Z6806,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3784,(R Z7553 u44 44),Z3784,Z3784⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5011 u63 63) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1790,(R (R (R Z5585 u63 63) u120 120) u127 127),Z1790,Z1790⟩,⟨(R u62 Z2792 62),(R Z6911 u75 75),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z4082,Z7790,Z4082,Z4082⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4412 u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1051,(R Z5163 u124 124),Z1051,Z1051⟩,⟨Z2038,(R Z5808 u120 120),Z2038,Z2038⟩,⟨Z3376,Z7158,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z367 71),Z4769,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1231 u120 120),(R Z5294 u112 112),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R (R Z2292 u100 100) u124 124),Z6725,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3613,(R Z7379 u44 44),Z3613,Z3613⟩⟩,⟨⟨Z599,Z4911,Z599,Z599⟩,⟨(R u62 Z1509 62),(R (R Z5452 u100 100) u124 124),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2613,(R Z6837 u52 52),Z2613,Z2613⟩,⟨Z3829,Z7613,Z3829,Z3829⟩⟩,⟨⟨(R Z806 u112 112),(R (R Z5035 u63 63) u127 127),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨(R (R Z1843 u44 44) u52 52),(R (R Z5684 u100 100) u120 120),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z2888,Z6946,Z2888,Z2888⟩,⟨(R Z4144 u100 100),Z7820,(R Z4144 u100 100),(R Z4144 u100 100)⟩⟩⟩,⟨⟨⟨Z293,(R Z4548 u124 124),Z293,Z293⟩,⟨Z1102,Z5198,Z1102,Z1102⟩,⟨(R u57 Z2086 57),(R (R (R Z5837 u63 63) u124 124) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3443,(R Z7201 u75 75),Z3443,Z3443⟩⟩,⟨⟨Z452,(R (R Z4798 u63 63) u127 127),Z452,Z452⟩,⟨Z1305,(R Z5325 u124 124),Z1305,Z1305⟩,⟨(R u62 Z2351 62),(R Z6758 u75 75),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3670,Z7454,Z3670,Z3670⟩⟩,⟨⟨Z651,(R Z4935 u124 124),Z651,Z651⟩,⟨(R u96 Z1640 96),(R Z5481 u112 112),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2656,(R Z6870 u44 44),Z2656,Z2656⟩,⟨Z3876,Z7668,Z3876,Z3876⟩⟩,⟨⟨Z917,Z5063,Z917,Z917⟩,⟨Z1914,(R Z5715 u124 124),Z1914,Z1914⟩,⟨(R u121 Z2956 121),(R Z7012 u44 44),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4200,(R Z7843 u44 44),Z4200,Z4200⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34045 ok34045)
