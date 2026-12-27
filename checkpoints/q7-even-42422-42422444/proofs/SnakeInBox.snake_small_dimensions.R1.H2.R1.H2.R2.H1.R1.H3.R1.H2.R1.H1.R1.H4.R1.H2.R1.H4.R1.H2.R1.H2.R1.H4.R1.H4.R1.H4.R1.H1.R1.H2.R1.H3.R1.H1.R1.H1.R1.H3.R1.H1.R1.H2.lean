import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s44572 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440941) (lf 90117) (lf 90117)) (node (lf 10773348923200854310916) (lf 94566456180780) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 127007486173379) (lf 15301640282) (lf 127007486173379) (lf 127007486173379)) (node (lf 61029808365639) (lf 1130534358689366042) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 112711552835717) (lf 3514795) (lf 112711552835717) (lf 112711552835717)) (node (lf 90673421238059478307602444) (lf 1080962874132086836) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 16040714439) (lf 1008922871206723668) (lf 16040714439) (lf 16040714439)) (node (lf 69826438291503) (lf 1130534361507938372) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 99516339626131) (lf 7114014727) (lf 99516339626131) (lf 99516339626131)) (node (lf 4094074931) (lf 112162400469046) (lf 4094074931) (lf 4094074931)) (node (lf 9076770979996205891734) (lf 126452293746778) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121147495) (lf 8191327230915257237530) (lf 8121147495) (lf 8121147495))) (node (node (lf 88521223397525) (lf 10469720092) (lf 88521223397525) (lf 88521223397525)) (node (lf 69823216672815) (lf 112156226453562) (lf 69823216672815) (lf 69823216672815)) (node (lf 69825364418591) (lf 138002265882632) (lf 69825364418591) (lf 69825364418591)) (lf 17249018081))) (node (node (node (lf 1597575) (lf 3440955) (lf 1597575) (lf 1597575)) (node (lf 125906229436549) (lf 8412634126500250615852) (lf 125906229436549) (lf 125906229436549)) (node (lf 99739700883462732043010058) (lf 15301853284) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1108012517094375590) (lf 1130514568150859812) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1187975) (lf 3375473) (lf 1187975) (lf 1187975)) (node (lf 8707709976289488437388) (lf 918833286070501428) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14430150867) (lf 1035944469642133588) (lf 14430150867) (lf 14430150867)) (node (lf 62129454063665) (lf 138004682096720) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10256777031044682629126) (lf 16107233392) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1098981675319459988) (lf 9150503894947532996662) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1777879) (lf 1117015860944126048) (lf 1777879) (lf 1777879)) (node (lf 2039929) (lf 8781505956480817807402) (lf 2039929) (lf 2039929))) (node (node (lf 2080595991) (lf 8486457122796149047324) (lf 2080595991) (lf 2080595991)) (node (lf 5570617411) (lf 126450683035706) (lf 5570617411) (lf 5570617411)) (node (lf 53332689952801) (lf 1130511268005314572) (lf 53332689952801) (lf 53332689952801)) (lf 3383707))) (node (node (node (lf 10000375941) (lf 3195211) (lf 10000375941) (lf 10000375941)) (node (lf 11812520100) (lf 963864886713696300) (lf 11812520100) (lf 11812520100)) (node (lf 42336231399437) (lf 8855392030659290234956) (lf 42336231399437) (lf 42336231399437)) (node (lf 109412288176133265261609002) (lf 855777395541000234) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 2214731785) (lf 3506553) (lf 2214731785) (lf 2214731785)) (node (lf 11745452199) (lf 8486466143189543338036) (lf 11745452199) (lf 11745452199)) (node (lf 102762974726248130400518164) (lf 8412724221582542372950) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 974899) (lf 909834881834975240) (lf 974899) (lf 974899))) (node (node (lf 118757994446996) (lf 1080989262411497483) (lf 118757994446996) (lf 118757994446996)) (node (lf 1107989974220161190) (lf 1035927976699183158) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 52232909840411) (lf 126452293779558) (lf 52232909840411) (lf 52232909840411)) (node (lf 1007725) (lf 1071961172301447230) (lf 1007725) (lf 1007725))) (node (node (lf 8191210140627843104918) (lf 8855446047466539712540) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 55531042086981) (lf 8456585274) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504023779) (lf 1130507970007253012) (lf 15504023779) (lf 15504023779)) (lf 3293455))) (node (node (node (lf 145136138895364) (lf 3408215) (lf 145136138895364) (lf 145136138895364)) (node (lf 11678351531) (lf 9150620983040286703660) (lf 11678351531) (lf 11678351531)) (node (lf 1062970472097415308) (lf 1035940071595622476) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 15906676941) (lf 138000521297968) (lf 15906676941) (lf 15906676941))) (node (node (lf 10134659219) (lf 3539327) (lf 10134659219) (lf 10134659219)) (node (lf 11879686289) (lf 1080962874132480052) (lf 11879686289) (lf 11879686289)) (node (lf 52232641372183) (lf 117656200757334) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056403) (lf 8781505944386189901844) (lf 2056403) (lf 2056403))) (node (node (lf 85232590957989897410068490) (lf 7527091322972686172188) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 94905178115550791936065562) (lf 1116992771199942710) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6241755165) (lf 138001997799494) (lf 6241755165) (lf 6241755165)) (lf 2007277)) (node (node (lf 3422904355) (lf 8412526040109193527340) (lf 3422904355) (lf 3422904355)) (node (lf 117111747289221) (lf 123159530176596) (lf 117111747289221) (lf 117111747289221)) (node (lf 107598678058756990325784612) (lf 137998776270870) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3522845)))) (node (node (node (node (lf 548871) (lf 3244337) (lf 548871) (lf 548871)) (node (lf 99517413499043) (lf 11543461932) (lf 99517413499043) (lf 99517413499043)) (node (lf 14564253893) (lf 16643981402) (lf 14564253893) (lf 14564253893)) (node (lf 61029808136231) (lf 1130500274231050272) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 918828891648401540) (lf 3457381) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 103915460059301) (lf 116560312827956) (lf 103915460059301) (lf 103915460059301)) (node (lf 12396644407632502292496) (lf 1080980466318393428) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 132507192058063) (lf 138001997692998) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12147990677) (lf 14227767303) (lf 12147990677) (lf 12147990677)) (node (lf 4094074901) (lf 123157516910646) (lf 4094074901) (lf 4094074901)) (node (lf 53332287348821) (lf 1117024657037197402) (lf 53332287348821) (lf 53332287348821)) (node (lf 8523800663) (lf 972867686445547556) (lf 8523800663) (lf 8523800663))) (node (node (lf 103914654638221) (lf 10469851164) (lf 103914654638221) (lf 103914654638221)) (node (lf 96114251522628260181950494) (lf 1117004865827602490) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 123710025162959) (lf 16845176840) (lf 123710025162959) (lf 123710025162959)) (lf 3187075))) (node (node (node (lf 873787397950718084) (lf 3244351) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10847144907794593103878) (lf 9150503889449974857772) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 113813212455107) (lf 15436071014) (lf 113813212455107) (lf 113813212455107)) (node (lf 66527500755045) (lf 1130496976098770982) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1302663) (lf 3482023) (lf 1302663) (lf 1302663)) (node (lf 4228259887) (lf 9150503893848021368884) (lf 4228259887) (lf 4228259887)) (node (lf 14430134419) (lf 1080980466318524500) (lf 14430134419) (lf 14430134419)) (node (lf 132507192107185) (lf 138003608305758) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12282159251) (lf 1032203) (lf 12282159251) (lf 12282159251)) (node (lf 4228309031) (lf 8486457137089800208438) (lf 4228309031) (lf 4228309031)) (node (lf 16711885013) (lf 1117015861346893920) (lf 16711885013) (lf 16711885013)) (node (lf 13872496543863466164312) (lf 8781505959779352690736) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 6375596055) (lf 8412679153700431380508) (lf 6375596055) (lf 6375596055)) (node (lf 13356277955) (lf 1026943867054456890) (lf 13356277955) (lf 13356277955)) (node (lf 12986944727638820388896) (lf 972854493581082636) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3260681))) (node (node (node (lf 13221666949) (lf 3457357) (lf 13221666949) (lf 13221666949)) (node (lf 1441958) (lf 1116987273641672748) (lf 1441958) (lf 1441958)) (node (lf 100344827939109294114947084) (lf 1008918473160212556) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315742821) (lf 1130514568553513002) (lf 7315742821) (lf 7315742821))) (node (node (lf 5436088337) (lf 3391869) (lf 5436088337) (lf 5436088337)) (node (lf 16040452263) (lf 1008905279020679220) (lf 16040452263) (lf 16040452263)) (node (lf 9002984002601856041108) (lf 9150593984532266614870) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 811091) (lf 999917870841004040) (lf 811091) (lf 811091))) (node (node (lf 14496825492) (lf 8412490002516081475612) (lf 14496825492) (lf 14496825492)) (node (lf 9076653868811560468630) (lf 8486511180285328752694) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608357357895706) (lf 1117024657037197418) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 893021) (lf 909834883848290372) (lf 893021) (lf 893021))) (node (node (lf 10625756950164884652048) (lf 1035913683316555804) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14295802051) (lf 116561923440716) (lf 14295802051) (lf 14295802051)) (node (lf 15504007331) (lf 1130525562193559572) (lf 15504007331) (lf 15504007331)) (lf 3211543))) (node (node (node (lf 352267) (lf 3391835) (lf 352267) (lf 352267)) (node (lf 26941055131685) (lf 94566456573996) (lf 26941055131685) (lf 26941055131685)) (node (lf 6376005711) (lf 1080976068272013388) (lf 6376005711) (lf 6376005711)) (node (lf 1957999) (lf 1130514569895690302) (lf 1957999) (lf 1957999))) (node (node (lf 10403111059) (lf 12080021511) (lf 10403111059) (lf 10403111059)) (node (lf 1080961229026328720) (lf 1080962875072053300) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 103367511405016791359471638) (lf 1026943867054456922) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1728691) (lf 7453367393773962166294) (lf 1728691) (lf 1728691))) (node (node (lf 10604470418) (lf 8264961085922410414108) (lf 10604470418) (lf 10604470418)) (node (lf 4094124061) (lf 1116992771602710582) (lf 4094124061) (lf 4094124061)) (node (lf 14832804045) (lf 138004682154094) (lf 14832804045) (lf 14832804045)) (lf 1941693)) (node (node (lf 12013838499) (lf 810742499382820908) (lf 12013838499) (lf 12013838499)) (node (lf 1630279) (lf 131955623329876) (lf 1630279) (lf 1630279)) (node (lf 1099008066820260036) (lf 1130491477735243802) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3277089)))) (node (node (node (node (lf 548899) (lf 3424565) (lf 548899) (lf 548899)) (node (lf 11611185285) (lf 11543593004) (lf 11611185285) (lf 11611185285)) (node (lf 14497136836) (lf 15033253984) (lf 14497136836) (lf 14497136836)) (node (lf 131407143526567) (lf 137999447359520) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 647185) (lf 3408231) (lf 647185) (lf 647185)) (node (lf 103915728511117) (lf 125356405981236) (lf 103915728511117) (lf 103915728511117)) (node (lf 12396716473473078755344) (lf 8486511196778003169364) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 131957436039342) (lf 1130525565817438282) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 14295670933) (lf 15033491552) (lf 14295670933) (lf 14295670933)) (node (lf 103915996995749) (lf 131953610063926) (lf 103915996995749) (lf 103915996995749)) (node (lf 123709622509781) (lf 8855464099248444571744) (lf 123709622509781) (lf 123709622509781)) (node (lf 7986667575) (lf 8191327237512327004198) (lf 7986667575) (lf 7986667575))) (node (node (lf 8117414157133615939724) (lf 7822338307344378200092) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819218590) (lf 1026937269984591930) (lf 12819218590) (lf 12819218590)) (node (lf 123160269340830) (lf 1130488178260787212) (lf 123160269340830) (lf 123160269340830)) (lf 3252619))) (node (node (node (lf 2483101701) (lf 3178821) (lf 2483101701) (lf 2483101701)) (node (lf 12282290339) (lf 8855392013067104190508) (lf 12282290339) (lf 12282290339)) (node (lf 13826097355) (lf 136355548954736) (lf 13826097355) (lf 13826097355)) (node (lf 61030211084331) (lf 1130512369261789222) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1695903) (lf 3473779) (lf 1695903) (lf 1695903)) (node (lf 7449468971) (lf 8265096207105371308084) (lf 7449468971) (lf 7449468971)) (node (lf 48933972369477) (lf 1080980467258097748) (lf 48933972369477) (lf 48933972369477)) (node (lf 132507124990128) (lf 882782497342062600) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 14429905047) (lf 117656804606038) (lf 14429905047) (lf 14429905047)) (node (lf 34638307581975) (lf 8265105215404137693238) (lf 34638307581975) (lf 34638307581975)) (node (lf 1843417) (lf 1080989262411546724) (lf 1843417) (lf 1843417)) (node (lf 1153058410315284696) (lf 8781532989073698357310) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 12819112095) (lf 1026906483659063324) (lf 12819112095) (lf 12819112095)) (node (lf 13624729795) (lf 1117018059967332410) (lf 13624729795) (lf 13624729795)) (node (lf 9445746397716005191840) (lf 1130534357749841932) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3244301))) (node (node (node (lf 319495) (lf 3244369) (lf 319495) (lf 319495)) (node (lf 58827026571307) (lf 1008900882987483180) (lf 58827026571307) (lf 58827026571307)) (node (lf 121509793849485) (lf 8486511192379956658252) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584194637) (lf 138000118644778) (lf 7584194637) (lf 7584194637))) (node (node (lf 11879587985) (lf 3506557) (lf 11879587985) (lf 11879587985)) (node (lf 1369121227842879504) (lf 9150593965840568942644) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 52232775721043) (lf 8855464093750886432854) (lf 52232775721043) (lf 52232775721043)) (node (lf 2056437) (lf 7969687071156861091852) (lf 2056437) (lf 2056437))) (node (node (lf 50029725442067) (lf 7527082315773431414812) (lf 50029725442067) (lf 50029725442067)) (node (lf 34638710399003) (lf 8855464076158700388406) (lf 34638710399003) (lf 34638710399003)) (node (lf 6241869909) (lf 16845283336) (lf 6241869909) (lf 6241869909)) (node (lf 2105595) (lf 8781650087062056714310) (lf 2105595) (lf 2105595))) (node (node (lf 10805813393) (lf 1116978477548781596) (lf 10805813393) (lf 10805813393)) (node (lf 125908377182403) (lf 125358016593996) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731139264581) (lf 1130493676490096662) (lf 57731139264581) (lf 57731139264581)) (lf 3162395))) (node (node (node (lf 80999653353768227677749252) (lf 3539291) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 33538124898341) (lf 100067638165556) (lf 33538124898341) (lf 33538124898341)) (node (lf 7449731147) (lf 1080976069211586636) (lf 7449731147) (lf 7449731147)) (node (lf 62129856929839) (lf 1130525565012131902) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14161240211) (lf 1080962874132037643) (lf 14161240211) (lf 14161240211)) (node (lf 3959873587) (lf 963870381587251254) (lf 3959873587) (lf 3959873587)) (node (lf 119311441649815) (lf 1117015860944044122) (lf 119311441649815) (lf 119311441649815)) (node (lf 958549) (lf 8191327228716233981974) (lf 958549) (lf 958549))) (node (node (lf 33537319477275) (lf 8855256896282189807644) (lf 33537319477275) (lf 33537319477275)) (node (lf 12685058221) (lf 737338) (lf 12685058221) (lf 12685058221)) (node (lf 53332690034775) (lf 137999044263944) (lf 53332690034775) (lf 53332690034775)) (lf 69826975227967)) (node (node (lf 15235080355) (lf 8412535047308448284716) (lf 15235080355) (lf 15235080355)) (node (lf 12027736550504854511622) (lf 123159664394326) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1099008066820014244) (lf 1130500273828397082) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3162407)))) (node (node (node (node (lf 1335429) (lf 3211577) (lf 1335429) (lf 1335429)) (node (lf 15369281669) (lf 7822338316140471222316) (lf 15369281669) (lf 15369281669)) (node (lf 50032947060803) (lf 126459138850916) (lf 50032947060803) (lf 50032947060803)) (node (lf 135805189808295) (lf 1130496975964553252) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 385055) (lf 3441003) (lf 385055) (lf 385055)) (node (lf 8707709976289488486564) (lf 136351522422836) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5704933395) (lf 1008922873220038740) (lf 5704933395) (lf 5704933395)) (node (lf 62129856946257) (lf 138003608223824) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 117110136283269) (lf 15435874311) (lf 117110136283269) (lf 117110136283269)) (node (lf 1098981675319574692) (lf 918834385582129206) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 15101272279) (lf 8855473106447699329120) (lf 15101272279) (lf 15101272279)) (node (lf 16577781975) (lf 7231979454286396899370) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214846491) (lf 918820093004709916) (lf 2214846491) (lf 2214846491)) (node (lf 4765294659) (lf 1008923970718318650) (lf 4765294659) (lf 4765294659)) (node (lf 1843297) (lf 1130496974353940492) (lf 1843297) (lf 1843297)) (lf 3350935))) (node (node (node (lf 4630618117) (lf 3227975) (lf 4630618117) (lf 4630618117)) (node (lf 15503646887) (lf 8412679162496524402732) (lf 15503646887) (lf 15503646887)) (node (lf 44535388921925) (lf 8265096220299510841420) (lf 44535388921925) (lf 44535388921925)) (node (lf 61030076801067) (lf 1130525563401519142) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1140957193) (lf 3408249) (lf 1140957193) (lf 1140957193)) (node (lf 11879702699) (lf 954862085505450036) (lf 11879702699) (lf 11879702699)) (node (lf 102762974726248130400632900) (lf 117654858448982) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 974965) (lf 972862187813158920) (lf 974965) (lf 974965))) (node (node (lf 7896026205551422750854) (lf 126452897726554) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015642742935) (lf 9150548930943806783542) (lf 105015642742935) (lf 105015642742935)) (node (lf 52233044189211) (lf 1080989263351119972) (lf 52233044189211) (lf 52233044189211)) (node (lf 1040507) (lf 8191264200311683235902) (lf 1040507) (lf 1040507))) (node (node (lf 14966579355) (lf 85770363420700) (lf 14966579355) (lf 14966579355)) (node (lf 8338874188302428700867) (lf 1117019159478976570) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859683) (lf 1130493676355878932) (lf 1859683) (lf 1859683)) (lf 3162383))) (node (node (node (lf 1630343) (lf 3424597) (lf 1630343) (lf 1630343)) (node (lf 90068884478223274941366282) (lf 9150611975841031946284) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 990904631520952460) (lf 8486529206778466173004) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7315497005) (lf 1130514568956166192) (lf 7315497005) (lf 7315497005))) (node (node (lf 3422724115) (lf 3408255) (lf 3422724115) (lf 3422724115)) (node (lf 1369155862660497424) (lf 9150611980239078457396) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 48934106488855) (lf 9150621006130030886998) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023651) (lf 8781505939988143390732) (lf 2023651) (lf 2023651))) (node (node (lf 85231410240267290920763402) (lf 8264952078723155656732) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638576050203) (lf 8855473083357955145782) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510321741) (lf 137999716098084) (lf 6510321741) (lf 6510321741)) (lf 2105589)) (node (node (lf 1335331) (lf 1116978477951549468) (lf 1335331) (lf 1335331)) (node (lf 15369674949) (lf 136353133035596) (lf 15369674949) (lf 15369674949)) (node (lf 57731139018789) (lf 1130507970141470742) (lf 57731139018789) (lf 57731139018789)) (lf 3326235))) (node (node (node (lf 112710479126669) (lf 3375457) (lf 112710479126669) (lf 112710479126669)) (node (lf 26941055082509) (lf 8412535051706494795828) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893198023) (lf 8412679184486756958292) (lf 13893198023) (lf 13893198023)) (node (lf 61030076833871) (lf 1130512371275055172) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 10182836931262867980292) (lf 100064014286859) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12148170899) (lf 100062672142390) (lf 12148170899) (lf 12148170899)) (node (lf 135804116066455) (lf 125352782102618) (lf 135804116066455) (lf 135804116066455)) (node (lf 2007253) (lf 7969849208440028119066) (lf 2007253) (lf 2007253))) (node (node (lf 85837127663781805736280084) (lf 85770363158556) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 34638576148527) (lf 868410) (lf 34638576148527) (lf 34638576148527)) (node (lf 69825498701911) (lf 138000118136840) (lf 69825498701911) (lf 69825498701911)) (lf 14093884496544902529086)) (node (node (lf 1351717) (lf 819749698637578284) (lf 1351717) (lf 1351717)) (node (lf 15503777987) (lf 131955757547606) (lf 15503777987) (lf 15503777987)) (node (lf 61029942616135) (lf 1130514567479771162) (lf 61029942616135) (lf 61029942616135)) (lf 3309863))))) (node (node (node (node (node (lf 155653) (lf 3457325) (lf 155653) (lf 155653)) (node (lf 11611185315) (lf 112161729380396) (lf 11611185315) (lf 11611185315)) (node (lf 127008023044291) (lf 15435874394) (lf 127008023044291) (lf 127008023044291)) (node (lf 61029808365607) (lf 1130493677161185312) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 112711552966797) (lf 3375461) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390292645) (lf 1116991671687921716) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040845519) (lf 1026937269984641108) (lf 16040845519) (lf 16040845519)) (node (lf 110621361578709332567638062) (lf 1130514570432561222) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 117108525670547) (lf 13690830855) (lf 117108525670547) (lf 117108525670547)) (node (lf 3557187621) (lf 116560447045686) (lf 3557187621) (lf 3557187621)) (node (lf 9076798002144061472918) (lf 131948912394330) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121147479) (lf 1071941381092343834) (lf 8121147479) (lf 8121147479))) (node (node (lf 88521223397517) (lf 123155772080156) (lf 88521223397517) (lf 88521223397517)) (node (lf 11732412989545260630046) (lf 1008918473160097850) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 105784551419033653416149022) (lf 16844980232) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 17248952545))) (node (node (node (lf 1335443) (lf 3473723) (lf 1335443) (lf 1335443)) (node (lf 8412526040113556504708) (lf 8486421102795223040044) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99740291179273090748661770) (lf 15435907174) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1108016365720617126) (lf 137999715794980) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1302673) (lf 3408241) (lf 1302673) (lf 1302673)) (node (lf 1433647) (lf 8265060178308352278580) (lf 1433647) (lf 1433647)) (node (lf 14295916739) (lf 8855473099850629562452) (lf 14295916739) (lf 14295916739)) (node (lf 13577312605488510992464) (lf 118755511042136) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10256777044238822162438) (lf 16643981319) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1499191) (lf 7896161326730020814902) (lf 1499191) (lf 1499191)) (node (lf 16711885015) (lf 123153758896224) (lf 16711885015) (lf 16711885015)) (node (lf 8121147497) (lf 882798992432857130) (lf 8121147497) (lf 8121147497))) (node (node (lf 4228112411) (lf 954848890023739420) (lf 4228112411) (lf 4228112411)) (node (lf 6644359235) (lf 7114276922) (lf 6644359235) (lf 6644359235)) (node (lf 53332287299617) (lf 1130512367516958732) (lf 53332287299617) (lf 53332287299617)) (lf 3178761))) (node (node (node (lf 11074117765) (lf 3244363) (lf 11074117765) (lf 11074117765)) (node (lf 11812520100) (lf 1035922479141044268) (lf 11812520100) (lf 11812520100)) (node (lf 59928551710733) (lf 9150539935839179931724) (lf 59928551710733) (lf 59928551710733)) (node (lf 109412288167125515646877738) (lf 1130507971483648042) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 3288473609) (lf 3187075) (lf 3288473609) (lf 3288473609)) (node (lf 12819226795) (lf 8855401024664405458996) (lf 12819226795) (lf 12819226795)) (node (lf 117112149942421) (lf 8486511197877514797142) (lf 117112149942421) (lf 117112149942421)) (node (lf 1007715) (lf 107757508788232) (lf 1007715) (lf 1007715))) (node (node (lf 118757994446996) (lf 126452293746699) (lf 118757994446996) (lf 118757994446996)) (node (lf 1107989974220161174) (lf 100062672404534) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 50033349713947) (lf 9150666050922397696102) (lf 50033349713947) (lf 50033349713947)) (node (lf 1007709) (lf 999903577860980798) (lf 1007709) (lf 1007709))) (node (node (lf 1318945) (lf 9150593952646429409308) (lf 1318945) (lf 1318945)) (node (lf 11953868503918561476612) (lf 1117024657037197370) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15369789635) (lf 1130512368053829652) (lf 15369789635) (lf 15369789635)) (lf 3326223))) (node (node (node (lf 145136608681990) (lf 3424599) (lf 145136608681990) (lf 145136608681990)) (node (lf 11544125602) (lf 1035922480751755308) (lf 11544125602) (lf 11544125602)) (node (lf 1695823) (lf 8855473095452583051340) (lf 1695823) (lf 1695823)) (node (lf 15906676909) (lf 1130534360165761072) (lf 15906676909) (lf 15906676909))) (node (node (lf 10403094675) (lf 11543085063) (lf 10403094675) (lf 10403094675)) (node (lf 16174686381) (lf 1116991671688314932) (lf 16174686381) (lf 16174686381)) (node (lf 65427317907479) (lf 9150666042126304673878) (lf 65427317907479) (lf 65427317907479)) (node (lf 2056371) (lf 7969687076654419230742) (lf 2056371) (lf 2056371))) (node (node (lf 86871888846994) (lf 7822239228152575868956) (lf 86871888846994) (lf 86871888846994)) (node (lf 1548349) (lf 100064014712886) (lf 1548349) (lf 1548349)) (node (lf 15101305045) (lf 138002266234954) (lf 15101305045) (lf 15101305045)) (lf 2007261)) (node (node (lf 6644129827) (lf 810742498040643628) (lf 6644129827) (lf 6644129827)) (node (lf 125907840311429) (lf 125358553464916) (lf 125907840311429) (lf 125907840311429)) (node (lf 107598678076771388835266596) (lf 1130525562327777302) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3178785)))) (node (node (node (node (lf 286731) (lf 3309873) (lf 286731) (lf 286731)) (node (lf 125905692565667) (lf 123156845821996) (lf 125905692565667) (lf 125905692565667)) (node (lf 14497136836) (lf 1032282) (lf 14497136836) (lf 14497136836)) (node (lf 108203214782563847118798918) (lf 1130507970812559392) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 918828892453732493) (lf 3506533) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 95119232770189) (lf 117659824472116) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396716465226540220432) (lf 1117009263874228308) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 132507192058031) (lf 1130534361642156102) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14295474325) (lf 14228185172) (lf 14295474325) (lf 14295474325)) (node (lf 3557072917) (lf 125356540198966) (lf 3557072917) (lf 3557072917)) (node (lf 66526426882133) (lf 131949851967578) (lf 66526426882133) (lf 66526426882133)) (node (lf 8523800631) (lf 855775195645329446) (lf 8523800631) (lf 8523800631))) (node (node (lf 6936696433977169445004) (lf 131951865233436) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 105015575691422) (lf 112158642372666) (lf 105015575691422) (lf 105015575691422)) (node (lf 123710025162911) (lf 138004682096648) (lf 123710025162911) (lf 123710025162911)) (lf 3195139))) (node (node (node (lf 1089541) (lf 3277119) (lf 1089541) (lf 1089541)) (node (lf 10847144912192639614982) (lf 918828890439909420) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 113263389532354) (lf 16107044970) (lf 113263389532354) (lf 113263389532354)) (node (lf 66528037642343) (lf 1130500274633703462) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1433735) (lf 3359091) (lf 1433735) (lf 1433735)) (node (lf 7449485359) (lf 918833288486420532) (lf 7449485359) (lf 7449485359)) (node (lf 963886882651390098) (lf 1117009263874359380) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 141303419363505) (lf 1130534363252768862) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14429642899) (lf 963886877550231636) (lf 14429642899) (lf 14429642899)) (node (lf 4228309015) (lf 8855392018564662329398) (lf 4228309015) (lf 4228309015)) (node (lf 1777877) (lf 8855473108646722584676) (lf 1777877) (lf 1777877)) (node (lf 141303956299993) (lf 8191327243009885143088) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 6375858207) (lf 963856089278496796) (lf 6375858207) (lf 6375858207)) (node (lf 13624713411) (lf 1117015860944044090) (lf 13624713411) (lf 13624713411)) (node (lf 123710025179297) (lf 999876090942701580) (lf 123710025179297) (lf 123710025179297)) (lf 3293449))) (node (node (node (lf 13221798021) (lf 3490125) (lf 13221798021) (lf 13221798021)) (node (lf 1441956) (lf 8412724198492798189612) (lf 1441956) (lf 1441956)) (node (lf 100344827939107644646129676) (lf 112157300310092) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315742797) (lf 138000118448170) (lf 7315742797) (lf 7315742797))) (node (node (lf 5436219409) (lf 3416479) (lf 5436219409) (lf 5436219409)) (node (lf 16040583343) (lf 98964502954036) (lf 16040583343) (lf 16040583343)) (node (lf 9003002017000365523092) (lf 1008923972731666518) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 811059) (lf 7231799293808627335180) (lf 811059) (lf 811059))) (node (node (lf 1269787) (lf 774704904928591900) (lf 1269787) (lf 1269787)) (node (lf 8120623157) (lf 8855446061760190873654) (lf 8120623157) (lf 8120623157)) (node (lf 104576584816600607743361050) (lf 131949851967594) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 892989) (lf 1071964470836527172) (lf 892989) (lf 892989))) (node (node (lf 1297089471455674384) (lf 8855473069064303984668) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 15369543875) (lf 117661435084876) (lf 15369543875) (lf 15369543875)) (node (lf 1035953273856082082) (lf 1130534358286712852) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3227927))) (node (node (node (lf 614411) (lf 3440987) (lf 614411) (lf 614411)) (node (lf 33538393350187) (lf 9150666019036560490540) (lf 33538393350187) (lf 33538393350187)) (node (lf 7449747535) (lf 1117004865827848268) (lf 7449747535) (lf 7449747535)) (node (lf 62129856929895) (lf 138001460625470) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 12013723795) (lf 12080701492) (lf 12013723795) (lf 12013723795)) (node (lf 1466419) (lf 1116991672091082804) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215052822) (lf 1035951066443415642) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9224480056518695862450) (lf 882787995705966614) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1286173) (lf 8412535038512355262492) (lf 1286173) (lf 1286173)) (node (lf 4094074925) (lf 13690830906) (lf 4094074925) (lf 4094074925)) (node (lf 14832803997) (lf 137998104625160) (lf 14832803997) (lf 14832803997)) (lf 1810621)) (node (node (lf 15235063971) (lf 100067101294636) (lf 15235063971) (lf 15235063971)) (node (lf 56630687883331) (lf 136353669906516) (lf 56630687883331) (lf 56630687883331)) (node (lf 1099008066820260004) (lf 1130493676758532122) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3178789)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473717) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15369347237) (lf 131952938975276) (lf 15369347237) (lf 15369347237)) (node (lf 1769670) (lf 131956428636256) (lf 1769670) (lf 1769670)) (node (lf 127008828350631) (lf 1130525562998865952) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 253963) (lf 3457383) (lf 253963) (lf 253963)) (node (lf 103915460010125) (lf 126455917625396) (lf 103915460010125) (lf 103915460010125)) (node (lf 1728595) (lf 1008922871877861460) (lf 1728595) (lf 1728595)) (node (lf 1080995317645164718) (lf 138002266128458) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 99516339626117) (lf 15301640199) (lf 99516339626117) (lf 99516339626117)) (node (lf 103915996995733) (lf 136351656640566) (lf 103915996995733) (lf 103915996995733)) (node (lf 14564384981) (lf 9150612004428334268512) (lf 14564384981) (lf 14564384981)) (node (lf 16712130791) (lf 972868785957175334) (lf 16712130791) (lf 16712130791))) (node (node (lf 8117414155484147122316) (lf 918820091930968092) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 105015575691422) (lf 1080980466318344250) (lf 105015575691422) (lf 105015575691422)) (node (lf 123160269275294) (lf 1130491476795719692) (lf 123160269275294) (lf 123160269275294)) (lf 3260675))) (node (node (node (lf 4630585349) (lf 3195205) (lf 4630585349) (lf 4630585349)) (node (lf 15503515811) (lf 9150539918246993887276) (lf 15503515811) (lf 15503515811)) (node (lf 13691871426) (lf 16107159664) (lf 13691871426) (lf 13691871426)) (node (lf 59930565173323) (lf 1130514568285077542) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 1695919) (lf 3506547) (lf 1695919) (lf 1695919)) (node (lf 4228243495) (lf 8486457135990288580660) (lf 4228243495) (lf 4228243495)) (node (lf 46734814781461) (lf 1117009264277127252) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153054011731837104) (lf 909804095508938760) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 100615985488019) (lf 1008923973335646294) (lf 100615985488019) (lf 100615985488019)) (node (lf 65425170161703) (lf 8412679167994082541622) (lf 65425170161703) (lf 65425170161703)) (node (lf 16711950553) (lf 1117018059967381604) (lf 16711950553) (lf 16711950553)) (node (lf 136905708437720) (lf 7453376422963449479230) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 14966595743) (lf 1035913683048022044) (lf 14966595743) (lf 14966595743)) (node (lf 14161600707) (lf 125352782102586) (lf 14161600707) (lf 14161600707)) (node (lf 1153045214564941984) (lf 1130485979774369812) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3260685))) (node (node (node (lf 581639) (lf 3342673) (lf 581639) (lf 581639)) (node (lf 58827831877675) (lf 8486529189186280128556) (lf 58827831877675) (lf 58827831877675)) (node (lf 130305886871693) (lf 1008918473831350348) (lf 130305886871693) (lf 130305886871693)) (node (lf 7584194605) (lf 1130534359763107882) (lf 7584194605) (lf 7584194605))) (node (node (lf 1204243) (lf 3539325) (lf 1204243) (lf 1204243)) (node (lf 1369155862660497452) (lf 1008905281033994292) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 48934106587207) (lf 1026938371241181270) (lf 48934106587207) (lf 48934106587207)) (node (lf 2007251) (lf 7231979437793722482700) (lf 2007251) (lf 2007251))) (node (node (lf 50031738724379) (lf 7822230220953321111580) (lf 50031738724379) (lf 50031738724379)) (node (lf 33539064422427) (lf 9150611981338590085174) (lf 33539064422427) (lf 33539064422427)) (node (lf 6241869901) (lf 137998105485324) (lf 6241869901) (lf 6241869901)) (node (lf 2056429) (lf 1071975465952804952) (lf 2056429) (lf 2056429))) (node (node (lf 15100813469) (lf 85770363551772) (lf 15100813469) (lf 15100813469)) (node (lf 14295867589) (lf 126457528238156) (lf 14295867589) (lf 14295867589)) (node (lf 57731139264549) (lf 1130494776001740822) (lf 57731139264549) (lf 57731139264549)) (lf 3195163))) (node (node (node (lf 81000833945388945089052676) (lf 3162463) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 24741897609229) (lf 7527091336166825705524) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989319) (lf 1117004866230616140) (lf 6375989319) (lf 6375989319)) (node (lf 69826572574823) (lf 138001460822078) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 7748434236364146507923) (lf 12214255623) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 92484965266054652776169490) (lf 100061598400566) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 122609976631495) (lf 123153758814298) (lf 122609976631495) (lf 122609976631495)) (node (lf 958517) (lf 7969732114849716273178) (lf 958517) (lf 958517))) (node (node (lf 51129505521691) (lf 10469457948) (lf 51129505521691) (lf 51129505521691)) (node (lf 12685058205) (lf 15033172026) (lf 12685058205) (lf 12685058205)) (node (lf 53332690034767) (lf 137999446966280) (lf 53332690034767) (lf 53332690034767)) (lf 69826975096895)) (node (node (lf 12013887651) (lf 819749697295401004) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821735768159698950) (lf 125358687682646) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892455) (lf 1130507970409906202) (lf 1892455) (lf 1892455)) (lf 3211559)))) (node (node (node (node (lf 1597573) (lf 3227961) (lf 1597573) (lf 1597573)) (node (lf 99517413499013) (lf 7896125292435443646508) (lf 99517413499013) (lf 99517413499013)) (node (lf 58829979623499) (lf 15301689444) (lf 58829979623499) (lf 58829979623499)) (node (lf 1108016365720846534) (lf 1130500274499485732) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 647199) (lf 3457387) (lf 647199) (lf 647199)) (node (lf 8707655931444491223180) (lf 12080627764) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107619411) (lf 1026937270387376212) (lf 6107619411) (lf 6107619411)) (node (lf 62129856913489) (lf 16442523728) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7822230220957683957892) (lf 15436144742) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1098981675319574676) (lf 8265060179407863906358) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 136904298930391) (lf 9150621011627589025888) (lf 136904298930391) (lf 136904298930391)) (node (lf 16577781943) (lf 7305766430581369323562) (lf 16577781943) (lf 16577781943))) (node (node (lf 2214846487) (lf 9150503880653881835548) (lf 2214846487) (lf 2214846487)) (node (lf 5033730115) (lf 1117010363385823290) (lf 5033730115) (lf 5033730115)) (node (lf 53332690051153) (lf 1130500272888872972) (lf 53332690051153) (lf 53332690051153)) (lf 3449251))) (node (node (node (lf 2483200005) (lf 3260743) (lf 2483200005) (lf 2483200005)) (node (lf 127005875364007) (lf 8486466138791496826924) (lf 127005875364007) (lf 127005875364007)) (node (lf 51132727140427) (lf 8412670172889455689804) (lf 51132727140427) (lf 51132727140427)) (node (lf 61030076604459) (lf 137999850209318) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 2214731789) (lf 3424633) (lf 2214731789) (lf 2214731789)) (node (lf 11879702695) (lf 963869282344288308) (lf 11879702695) (lf 11879702695)) (node (lf 102762974726248130400632852) (lf 1080981565830021206) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1007735) (lf 999903577189629960) (lf 1007735) (lf 1007735))) (node (node (lf 10805764245) (lf 9060728922) (lf 10805764245) (lf 10805764245)) (node (lf 135802505322647) (lf 963870384271835190) (lf 135802505322647) (lf 135802505322647)) (node (lf 51133398212635) (lf 1117018060370149476) (lf 51133398212635) (lf 51133398212635)) (node (lf 1007723) (lf 909831585313407038) (lf 1007723) (lf 1007723))) (node (node (lf 12819095703) (lf 8412724189696705167388) (lf 12819095703) (lf 12819095703)) (node (lf 1613893) (lf 126452293746746) (lf 1613893) (lf 1613893)) (node (lf 6913040483) (lf 1130494775867523092) (lf 6913040483) (lf 6913040483)) (lf 3211535))) (node (node (node (lf 1188959098322862084) (lf 3490133) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 90068884532267570048622602) (lf 1026915281496997932) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1062962225558880396) (lf 1026932872340865100) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175177957) (lf 138000521101360) (lf 16175177957) (lf 16175177957))) (node (node (lf 1812127763) (lf 3441023) (lf 1812127763) (lf 1812127763)) (node (lf 11879702701) (lf 1035926877456089140) (lf 11879702701) (lf 11879702701)) (node (lf 52232641470535) (lf 1035945570495938646) (lf 52232641470535) (lf 52232641470535)) (node (lf 2023635) (lf 8191327223218675843084) (lf 2023635) (lf 2023635))) (node (node (lf 85232590831888008332066826) (lf 8855247889082935050268) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 32439015923739) (lf 9150620988537844842550) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510321693) (lf 138000118751274) (lf 6510321693) (lf 6510321693)) (lf 2105581)) (node (node (lf 2617548835) (lf 6715425585324827770924) (lf 2617548835) (lf 2617548835)) (node (lf 14295801989) (lf 13691240524) (lf 14295801989) (lf 14295801989)) (node (lf 59930162274341) (lf 1130511268676403222) (lf 59930162274341) (lf 59930162274341)) (lf 3375389))) (node (node (node (lf 112711552868493) (lf 3408225) (lf 112711552868493) (lf 112711552868493)) (node (lf 90673421238059478307651620) (lf 9150404814656219037748) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14966972619) (lf 8486466160781729382484) (lf 14966972619) (lf 14966972619)) (node (lf 69826438324303) (lf 107760394567748) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10537312403) (lf 1105978) (lf 10537312403) (lf 10537312403)) (node (lf 12282388643) (lf 1080963973643714614) (lf 12282388643) (lf 12282388643)) (node (lf 9076798002144061571270) (lf 126450951569498) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007221) (lf 8191210137324945391642) (lf 2007221) (lf 2007221))) (node (node (lf 85837127663781805736280076) (lf 112160655638556) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 69823216705591) (lf 16107044922) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364451415) (lf 138000520839176) (lf 69825364451415) (lf 69825364451415)) (lf 14093884496544902398014)) (node (node (lf 55528357404707) (lf 11543199788) (lf 55528357404707) (lf 55528357404707)) (node (lf 14430101703) (lf 136353804124246) (lf 14430101703) (lf 14430101703)) (node (lf 61029942616103) (lf 137999044706330) (lf 61029942616103) (lf 61029942616103)) (lf 3162411))))) (node (node (node (node (node (lf 286725) (lf 3178801) (lf 286725) (lf 286725)) (node (lf 12148056227) (lf 116559775957036) (lf 12148056227) (lf 12148056227)) (node (lf 127008023109831) (lf 868442) (lf 127008023109831) (lf 127008023109831)) (node (lf 65428391780423) (lf 1130494776672829472) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 774704907479523460) (lf 3391845) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 103915728511147) (lf 98964502691892) (lf 103915728511147) (lf 103915728511147)) (node (lf 1071978770998051014) (lf 1035944469373599828) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 110621361578709332299202606) (lf 138001997496390) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 117110136283283) (lf 13691314252) (lf 117110136283283) (lf 117110136283283)) (node (lf 3557187605) (lf 117659958689846) (lf 3557187605) (lf 3557187605)) (node (lf 9076798001593970114710) (lf 136347495776346) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147447) (lf 7231979450987862016036) (lf 8121147447) (lf 8121147447))) (node (node (lf 86322065875085) (lf 125354795368476) (lf 86322065875085) (lf 86322065875085)) (node (lf 11732696719070832476190) (lf 1035940071326974010) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 105785658228184424664121374) (lf 138003205521416) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141303889133792))) (node (node (node (lf 1597587) (lf 3506491) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 918828889097732140) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385855918090) (lf 131956831289446) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 9076870067985174806694) (lf 1130525563267301412) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1433745) (lf 3441009) (lf 1433745) (lf 1433745)) (node (lf 3288719403) (lf 918833287144243252) (lf 3288719403) (lf 3288719403)) (node (lf 14295916691) (lf 9150621005030519259220) (lf 14295916691) (lf 14295916691)) (node (lf 13577312605488510992432) (lf 138003205652568) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10256777044239291965446) (lf 16644104312) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4228309043) (lf 8265096208204882935862) (lf 4228309043) (lf 4228309043)) (node (lf 15101272277) (lf 9150666047623862812768) (lf 15101272277) (lf 15101272277)) (node (lf 8121147481) (lf 8781650071668893925418) (lf 8121147481) (lf 8121147481))) (node (node (lf 6375596059) (lf 8855392004271011168284) (lf 6375596059) (lf 6375596059)) (node (lf 5570650179) (lf 131948912263226) (lf 5570650179) (lf 5570650179)) (node (lf 12986944728738600517712) (lf 1130514566540247052) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3211529))) (node (node (node (lf 13221601413) (lf 3260747) (lf 13221601413) (lf 13221601413)) (node (lf 11812520100) (lf 94565114265644) (lf 11812520100) (lf 11812520100)) (node (lf 59928820162629) (lf 8412679180088710447180) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941613) (lf 1130511270018580522) (lf 1941613) (lf 1941613))) (node (node (lf 5435957257) (lf 3219847) (lf 5435957257) (lf 5435957257)) (node (lf 16040452267) (lf 9150548929844295155764) (lf 16040452267) (lf 16040452267)) (node (lf 9003002018649834406084) (lf 1008923971389489238) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1007699) (lf 999907975236206600) (lf 1007699) (lf 1007699))) (node (node (lf 14496743572) (lf 6715389547731715719196) (lf 14496743572) (lf 14496743572)) (node (lf 1107986125593821334) (lf 100064014581814) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 104576584825608357357961290) (lf 1080990362862747750) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1007677) (lf 8781650082664010203198) (lf 1007677) (lf 1007677))) (node (node (lf 53328528777233) (lf 1026906484061798428) (lf 53328528777233) (lf 53328528777233)) (node (lf 11953940561512599404548) (lf 131949851967546) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15369789603) (lf 1130514567077117972) (lf 15369789603) (lf 15369789603)) (lf 3195157))) (node (node (node (lf 106507) (lf 3490135) (lf 106507) (lf 106507)) (node (lf 11678343330) (lf 1080958476085968940) (lf 11678343330) (lf 11678343330)) (node (lf 5436465227) (lf 9150621000632472748108) (lf 5436465227) (lf 5436465227)) (node (lf 15906480301) (lf 1130511271360757822) (lf 15906480301) (lf 15906480301))) (node (node (lf 12013707411) (lf 11543830572) (lf 12013707411) (lf 12013707411)) (node (lf 132503030833297) (lf 98964503085108) (lf 132503030833297) (lf 132503030833297)) (node (lf 103367511432038939215151174) (lf 1080981566769725526) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1859795) (lf 747680008495218710) (lf 1859795) (lf 1859795))) (node (node (lf 10604478619) (lf 7896026204447548293148) (lf 10604478619) (lf 10604478619)) (node (lf 4094124085) (lf 9150666024534118629430) (lf 4094124085) (lf 4094124085)) (node (lf 15101305037) (lf 16845283408) (lf 15101305037) (lf 15101305037)) (lf 2007229)) (node (node (lf 11208532131) (lf 8855247897879028072492) (lf 11208532131) (lf 11208532131)) (node (lf 125908377182341) (lf 126458065109076) (lf 125908377182341) (lf 125908377182341)) (node (lf 107598678076773038304034852) (lf 137998776467478) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3211553)))) (node (node (node (node (lf 286739) (lf 3326257) (lf 286739) (lf 286739)) (node (lf 125906229436579) (lf 125355869110316) (lf 125906229436579) (lf 125906229436579)) (node (lf 14497136836) (lf 125359358771296) (lf 14497136836) (lf 14497136836)) (node (lf 108203214782563847118798886) (lf 1130512368859136032) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 918828892453707908) (lf 3539301) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 103915728511141) (lf 12080332852) (lf 103915728511141) (lf 103915728511141)) (node (lf 101553901350691461298487312) (lf 116556688998484) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 131957436235982) (lf 138002265931850) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 12147925125) (lf 14227767307) (lf 12147925125) (lf 12147925125)) (node (lf 33538661720085) (lf 126456051843126) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526963769431) (lf 136347898544218) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986798679) (lf 8781505954281794551846) (lf 7986798679) (lf 7986798679))) (node (node (lf 8117288054694580748428) (lf 136349911810076) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12819284142) (lf 116554273030202) (lf 12819284142) (lf 12819284142)) (node (lf 123160269340878) (lf 1130484879725854732) (lf 123160269340878) (lf 123160269340878)) (lf 3219847))) (node (node (node (lf 872488965) (lf 3350935) (lf 872488965) (lf 872488965)) (node (lf 10847144912193109417990) (lf 8412670155297269645356) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 113263389532354) (lf 16643981418) (lf 113263389532354) (lf 113263389532354)) (node (lf 66528037642341) (lf 1130507971215212582) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1695879) (lf 3391859) (lf 1695879) (lf 1695879)) (node (lf 3154468903) (lf 7896161325630509187124) (lf 3154468903) (lf 3154468903)) (node (lf 1744981) (lf 116556689129556) (lf 1744981) (lf 1744981)) (node (lf 140753663541484) (lf 134706147213416) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 12282224791) (lf 1008922873824018516) (lf 12282224791) (lf 12282224791)) (node (lf 3691307031) (lf 954863185017077814) (lf 3691307031) (lf 3691307031)) (node (lf 16711885013) (lf 9150621013826612281444) (lf 16711885013) (lf 16711885013)) (node (lf 1153058410315284696) (lf 8191237178713918963774) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10805829787) (lf 8855401011470265925660) (lf 10805829787) (lf 10805829787)) (node (lf 14161584323) (lf 123153758814266) (lf 14161584323) (lf 14161584323)) (node (lf 1153045214564942040) (lf 1130525561656688652) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3178765))) (node (node (node (lf 73735) (lf 3178833) (lf 73735) (lf 73735)) (node (lf 1400875) (lf 1008900881645305900) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114897932) (lf 1117004865827717196) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315742765) (lf 1130522265135022122) (lf 7315742765) (lf 7315742765))) (node (node (lf 10805715085) (lf 3441021) (lf 10805715085) (lf 10805715085)) (node (lf 8781505959783715651750) (lf 8486511179185817124916) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9003002018649834291348) (lf 8486529212276024311894) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 679987) (lf 7453160222693544607756) (lf 679987) (lf 679987))) (node (node (lf 32437673631771) (lf 9150359765465805717532) (lf 32437673631771) (lf 32437673631771)) (node (lf 20938407988) (lf 8486529194683838267446) (lf 20938407988) (lf 20938407988)) (node (lf 1810525) (lf 136347898544234) (lf 1810525) (lf 1810525)) (node (lf 761917) (lf 972886378143219782) (lf 761917) (lf 761917))) (node (node (lf 10805829789) (lf 9150620974244193681436) (lf 10805829789) (lf 10805829789)) (node (lf 117111747289283) (lf 13690945612) (lf 117111747289283) (lf 117111747289283)) (node (lf 1876069) (lf 1130488178931875862) (lf 1876069) (lf 1876069)) (lf 3277079))) (node (node (node (lf 1155085) (lf 3473755) (lf 1155085) (lf 1155085)) (node (lf 26941055131661) (lf 1080958477025542188) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302214727) (lf 112158642618444) (lf 5302214727) (lf 5302214727)) (node (lf 69826572574827) (lf 1130522266477199422) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 14161207443) (lf 12080021515) (lf 14161207443) (lf 14161207443)) (node (lf 3691421747) (lf 12214288438) (lf 3691421747) (lf 3691421747)) (node (lf 122610110881991) (lf 123152416637018) (lf 122610110881991) (lf 122610110881991)) (node (lf 991349) (lf 891795196571336726) (lf 991349) (lf 991349))) (node (node (lf 18143888236565) (lf 8486322014807327686684) (lf 18143888236565) (lf 18143888236565)) (node (lf 4094074909) (lf 14227767354) (lf 4094074909) (lf 4094074909)) (node (lf 14832738461) (lf 137998641561608) (lf 14832738461) (lf 14832738461)) (lf 9445858999802391134396)) (node (node (lf 11476983971) (lf 7527091331768779194412) (lf 11476983971) (lf 11476983971)) (node (lf 12027664488512300269574) (lf 14228111444) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1099004218327990436) (lf 1130494776270176282) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3195173)))) (node (node (node (node (lf 1106053) (lf 3506485) (lf 1106053) (lf 1106053)) (node (lf 12148056197) (lf 136350985551916) (lf 12148056197) (lf 12148056197)) (node (lf 1769668) (lf 136354475212896) (lf 1769668) (lf 1769668)) (node (lf 135805726941351) (lf 1130534359092019232) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 385035) (lf 3359083) (lf 385035) (lf 385035)) (node (lf 130303739076749) (lf 12080463924) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839167571) (lf 8855446078252865290324) (lf 5839167571) (lf 5839167571)) (node (lf 131407076245678) (lf 1130534361910591562) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 117108525670533) (lf 15301927012) (lf 117108525670533) (lf 117108525670533)) (node (lf 99517816152213) (lf 12214845494) (lf 99517816152213) (lf 99517816152213)) (node (lf 136903762043093) (lf 1026943868799320160) (lf 136903762043093) (lf 136903762043093)) (node (lf 16712130775) (lf 999890383721447462) (lf 16712130775) (lf 16712130775))) (node (node (lf 8117414157133615890572) (lf 8265060165114212745244) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 105015575691422) (lf 1117009263874179130) (lf 105015575691422) (lf 105015575691422)) (node (lf 1008928926440472734) (lf 1130493675819008012) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3285391))) (node (node (node (lf 1409392645) (lf 3162439) (lf 1409392645) (lf 1409392645)) (node (lf 12282355879) (lf 954857687458938924) (lf 12282355879) (lf 12282355879)) (node (lf 13826089154) (lf 16644030584) (lf 13826089154) (lf 13826089154)) (node (lf 59930564976683) (lf 137999850012710) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 927837191354318982) (lf 3252619) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7449468967) (lf 8855392017465150701620) (lf 7449468967) (lf 7449468967)) (node (lf 51133264076869) (lf 1026938369496268886) (lf 51133264076869) (lf 51133264076869)) (node (lf 140753663541424) (lf 76971182751752) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 118209782145171) (lf 1008923970718318603) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015642841239) (lf 8486466144289054965814) (lf 105015642841239) (lf 105015642841239)) (node (lf 2040025) (lf 125352782151780) (lf 2040025) (lf 2040025)) (node (lf 140754200461528) (lf 8191246185913173721150) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 10671579287) (lf 85769021243420) (lf 10671579287) (lf 10671579287)) (node (lf 15235342531) (lf 126450951569466) (lf 15235342531) (lf 15235342531)) (node (lf 1153045214564909216) (lf 1130488178797658132) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3293453))) (node (node (node (lf 1237127) (lf 3375445) (lf 1237127) (lf 1237127)) (node (lf 58827831894059) (lf 1026915280154820652) (lf 58827831894059) (lf 58827831894059)) (node (lf 121509793800333) (lf 8855446073854818779212) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315693645) (lf 1130507971886301232) (lf 7315693645) (lf 7315693645))) (node (node (lf 1543675923) (lf 3359103) (lf 1543675923) (lf 1543675923)) (node (lf 11216124826914795126800) (lf 1026919678201331764) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 52232775721031) (lf 1035945569153761366) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007219) (lf 7305766414088694906892) (lf 2007219) (lf 2007219))) (node (node (lf 50031738740763) (lf 7896017197248293535772) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638576115755) (lf 1026920779055136822) (lf 34638576115755) (lf 34638576115755)) (node (lf 6241869853) (lf 137998776573974) (lf 6241869853) (lf 6241869853)) (node (lf 2056413) (lf 1071978764487688286) (lf 2056413) (lf 2056413))) (node (node (lf 15100813457) (lf 9150666010240467468316) (lf 15100813457) (lf 15100813457)) (node (lf 15369609413) (lf 13691076684) (lf 15369609413) (lf 15369609413)) (node (lf 59930162520133) (lf 1130496975025029142) (lf 59930162520133) (lf 59930162520133)) (lf 3244315))) (node (node (node (lf 81000834017446539126980612) (lf 3277151) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 33538124898317) (lf 7896026217641687826484) (lf 33538124898317) (lf 33538124898317)) (node (lf 7449731143) (lf 963886874530332756) (lf 7449731143) (lf 7449731143)) (node (lf 69826572574799) (lf 1071961172771455038) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1220629) (lf 12214919222) (lf 1220629) (lf 1220629)) (node (lf 12282405043) (lf 1008906378532044854) (lf 12282405043) (lf 12282405043)) (node (lf 118211661586583) (lf 125351439925338) (lf 118211661586583) (lf 118211661586583)) (node (lf 2040053) (lf 7969759136447480545306) (lf 2040053) (lf 2040053))) (node (node (lf 15944730714125) (lf 85767947239452) (lf 15944730714125) (lf 15944730714125)) (node (lf 12684992669) (lf 15301640250) (lf 12684992669) (lf 12684992669)) (node (lf 69825498701915) (lf 137999715434504) (lf 69825498701915) (lf 69825498701915)) (lf 69826438225983)) (node (node (lf 15235113123) (lf 8855256905078282829868) (lf 15235113123) (lf 15235113123)) (node (lf 13893165251) (lf 126458199326806) (lf 13893165251) (lf 13893165251)) (node (lf 61029942616163) (lf 1130511268944838682) (lf 61029942616163) (lf 61029942616163)) (lf 3227943)))) (node (node (node (node (lf 1204359) (lf 3359035) (lf 1204359) (lf 1204359)) (node (lf 125906229502117) (lf 918828888023990316) (lf 125906229502117) (lf 125906229502117)) (node (lf 58829979639883) (lf 131956697071716) (lf 58829979639883) (lf 58829979639883)) (node (lf 1108016365720846502) (lf 1130507971080994852) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 647215) (lf 3285391) (lf 647215) (lf 647215)) (node (lf 8707709976289488486540) (lf 7822338320538517733428) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5839151123) (lf 8855464092651374805076) (lf 5839151123) (lf 5839151123)) (node (lf 62129856913457) (lf 8255242320) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1237015) (lf 15435874315) (lf 1237015) (lf 1237015)) (node (lf 1098977826827436180) (lf 8412634131997808754742) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101272279) (lf 1035951068054077536) (lf 15101272279) (lf 15101272279)) (node (lf 16577650871) (lf 8191210146121038413866) (lf 16577650871) (lf 16577650871))) (node (node (lf 4228128799) (lf 8265096193911231774748) (lf 4228128799) (lf 4228128799)) (node (lf 5570601027) (lf 117656200593466) (lf 5570601027) (lf 5570601027)) (node (lf 53332690018385) (lf 855760903269236748) (lf 53332690018385) (lf 53332690018385)) (lf 3482023))) (node (node (node (lf 4630683653) (lf 3293511) (lf 4630683653) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 963864885371519020) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928820162635) (lf 8486457149184428113996) (lf 59928820162635) (lf 59928820162635)) (node (lf 58830516477995) (lf 1130534359494672422) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 3288473613) (lf 3449251) (lf 3288473613) (lf 3288473613)) (node (lf 12819243183) (lf 8265105214304626065460) (lf 12819243183) (lf 12819243183)) (node (lf 102762974708232082422267924) (lf 1117010363385856086) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 974947) (lf 104460584468488) (lf 974947) (lf 974947))) (node (node (lf 14563942551) (lf 1117015861950873696) (lf 14563942551) (lf 14563942551)) (node (lf 135801968320663) (lf 1008906378532306998) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232909905995) (lf 1080990361923174502) (lf 52232909905995) (lf 52232909905995)) (node (lf 1007707) (lf 999903577189777470) (lf 1007707) (lf 1007707))) (node (node (lf 14966579351) (lf 8486511165991677591580) (lf 14966579351) (lf 14966579351)) (node (lf 46734412128323) (lf 131948912394298) (lf 46734412128323) (lf 46734412128323)) (node (lf 7181475939) (lf 1130496974890811412) (lf 7181475939) (lf 7181475939)) (lf 3244303))) (node (node (node (lf 1188959098322862084) (lf 3539285) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 90068884532267569981440010) (lf 1035922479409578028) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1062970472097464460) (lf 8855464088253328293964) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16175177933) (lf 1130525564072607792) (lf 16175177933) (lf 16175177933))) (node (node (lf 3422773267) (lf 3473791) (lf 3422773267) (lf 3422773267)) (node (lf 132503030849709) (lf 8855473082258443518004) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232641470487) (lf 1080981565830152278) (lf 52232641470487) (lf 52232641470487)) (node (lf 2023603) (lf 1071933684510949388) (lf 2023603) (lf 2023603))) (node (node (lf 85232590957989897477251082) (lf 9150395794262824747036) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 94905178124558541550665770) (lf 1035927978309894198) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6241820749) (lf 138000521404464) (lf 6241820749) (lf 6241820749)) (lf 2105565)) (node (node (lf 2885984291) (lf 98967589650476) (lf 2885984291) (lf 2885984291)) (node (lf 15369543813) (lf 117661971955796) (lf 15369543813) (lf 15369543813)) (node (lf 107598678076773038304280644) (lf 1130512368188047382) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3440925))) (node (node (node (lf 95118293049477) (lf 3440993) (lf 95118293049477) (lf 95118293049477)) (node (lf 90673421238059478307651596) (lf 12080070708) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16040714443) (lf 8855401042256591503444) (lf 16040714443) (lf 16040714443)) (node (lf 69826438324271) (lf 138001863278660) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 12147925139) (lf 475147) (lf 12147925139) (lf 12147925139)) (node (lf 12282388627) (lf 1116992771199549494) (lf 12282388627) (lf 12282388627)) (node (lf 8191327264458147414166) (lf 1080990361923141722) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023543) (lf 8781505947684724785178) (lf 2023543) (lf 2023543))) (node (node (lf 85837127663780156267462668) (lf 116558702215196) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 69823216705583) (lf 16643981370) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825364451407) (lf 138001460477960) (lf 69825364451407) (lf 69825364451407)) (lf 14093884496544365527102)) (node (node (lf 55528894341157) (lf 963864884029112364) (lf 55528894341157) (lf 55528894341157)) (node (lf 15503843527) (lf 14362329174) (lf 15503843527) (lf 15503843527)) (node (lf 65427989127239) (lf 1130525562596212762) (lf 65427989127239) (lf 65427989127239)) (lf 3195179))))) (node (node (node (node (node (lf 548869) (lf 3211569) (lf 548869) (lf 548869)) (node (lf 15369281699) (lf 117659287601196) (lf 15369281699) (lf 15369281699)) (node (lf 8486466157489704943750) (lf 16107044954) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 65428391780391) (lf 1130496975696117792) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 918820095555379332) (lf 3424613) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 97318390292621) (lf 112162266251316) (lf 97318390292621) (lf 97318390292621)) (node (lf 62128917192781) (lf 116555346821204) (lf 62128917192781) (lf 62128917192781)) (node (lf 110621361574202983892762670) (lf 1130525565549002822) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 10537312389) (lf 13690830859) (lf 10537312389) (lf 10537312389)) (node (lf 4094074917) (lf 12214550582) (lf 4094074917) (lf 4094074917)) (node (lf 1777753) (lf 8456585306) (lf 1777753) (lf 1777753)) (node (lf 8523800679) (lf 8781505953182282924068) (lf 8523800679) (lf 8523800679))) (node (node (lf 88521223348365) (lf 126454307012636) (lf 88521223348365) (lf 88521223348365)) (node (lf 11732696719070564040734) (lf 112157300195386) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 105785658223678075989245982) (lf 138003608223752) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3162371))) (node (node (node (lf 1597603) (lf 3522875) (lf 1597603) (lf 1597603)) (node (lf 10846928735012479320070) (lf 8855355984270085161004) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 99740291233317385788735498) (lf 136354877866086) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129454243941) (lf 1130534359360454692) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1695889) (lf 3457393) (lf 1695889) (lf 1695889)) (node (lf 3288719399) (lf 8855355988668131672116) (lf 3288719399) (lf 3288719399)) (node (lf 14430134467) (lf 1035944470984310868) (lf 14430134467) (lf 14430134467)) (node (lf 13577312604388730732592) (lf 1130534362850115672) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 84023517546408279781031942) (lf 1106046) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3691405351) (lf 8412670160794827784246) (lf 3691405351) (lf 3691405351)) (node (lf 15101272277) (lf 1080987064327864416) (lf 15101272277) (lf 15101272277)) (node (lf 8121032793) (lf 1071950177185366058) (lf 8121032793) (lf 8121032793))) (node (node (lf 4228112407) (lf 9150539909450900865052) (lf 4228112407) (lf 4228112407)) (node (lf 6644392003) (lf 8456454202) (lf 6644392003) (lf 6644392003)) (node (lf 12986944728738600517664) (lf 137998105182220) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3227913))) (node (node (node (lf 11074183301) (lf 3391821) (lf 11074183301) (lf 11074183301)) (node (lf 1360036) (lf 1080958476085837868) (lf 1360036) (lf 1360036)) (node (lf 44535388872717) (lf 9150548943038434689100) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194667) (lf 1130512369530224682) (lf 7584194667) (lf 7584194667))) (node (node (lf 3288604689) (lf 3375485) (lf 3288604689) (lf 3288604689)) (node (lf 12819226791) (lf 963869284760207412) (lf 12819226791) (lf 12819226791)) (node (lf 9003002018649834406036) (lf 8855446079352376918102) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1007667) (lf 111056043720712) (lf 1007667) (lf 1007667))) (node (node (lf 14496825494) (lf 94568469331996) (lf 14496825494) (lf 14496825494)) (node (lf 1107989974220062870) (lf 8412724203990356328502) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 104576584825608357357961242) (lf 1117019159881777254) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 958525) (lf 1071961172301643838) (lf 958525) (lf 958525))) (node (node (lf 1297054836638056464) (lf 9150611967044938924060) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 13758931139) (lf 136347898544186) (lf 13758931139) (lf 13758931139)) (node (lf 15504007363) (lf 137998642053140) (lf 15504007363) (lf 15504007363)) (lf 3162391))) (node (node (node (lf 221195) (lf 3359067) (lf 221195) (lf 221195)) (node (lf 1417261) (lf 1116987273641803820) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 1035940072937799756) (lf 5436465223) (lf 5436465223)) (node (lf 1080994217999302828) (lf 1130512370872401982) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 14161191059) (lf 1116987273641295879) (lf 14161191059) (lf 14161191059)) (node (lf 16174686353) (lf 9150666023434607001652) (lf 16174686353) (lf 16174686353)) (node (lf 103367511432038939215151126) (lf 1117010363788755030) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1859763) (lf 855766399552307222) (lf 1859763) (lf 1859763))) (node (node (lf 10470252690) (lf 819740900128636956) (lf 10470252690) (lf 10470252690)) (node (lf 4094124077) (lf 1080963974583681078) (lf 4094124077) (lf 4094124077)) (node (lf 15101304989) (lf 138003608412254) (lf 15101304989) (lf 15101304989)) (lf 1941725)) (node (node (lf 11476967587) (lf 9150395803058917769260) (lf 11476967587) (lf 11476967587)) (node (lf 8412670172895966150788) (lf 14227947604) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 125909316706469) (lf 1130534358420930582) (lf 125909316706469) (lf 125909316706469)) (lf 3244321)))) (node (node (node (node (lf 548883) (lf 3277107) (lf 548883) (lf 548883)) (node (lf 12148121765) (lf 126455380754476) (lf 12148121765) (lf 12148121765)) (node (lf 1622212) (lf 126458870415456) (lf 1622212) (lf 1622212)) (node (lf 131407143526599) (lf 1130514567882424352) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 253969) (lf 3359079) (lf 253969) (lf 253969)) (node (lf 97318390243469) (lf 123157382692916) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396716473473078771728) (lf 8412724220483030745172) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 131957436235950) (lf 972888578441543754) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 14295408773) (lf 14362402902) (lf 14295408773) (lf 14295408773)) (node (lf 93091568025196665124454420) (lf 12214681654) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 66526963769429) (lf 1026943867457142880) (lf 66526963769429) (lf 66526963769429)) (node (lf 7986798647) (lf 8191246172719034187814) (lf 7986798647) (lf 7986798647))) (node (node (lf 8117414157133615939732) (lf 10470015004) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12819284126) (lf 1008922871206674490) (lf 12819284126) (lf 12819284126)) (node (lf 1008928926440472734) (lf 1130485979237498892) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3227907))) (node (node (node (lf 1409359877) (lf 3547567) (lf 1409359877) (lf 1409359877)) (node (lf 88859811120685952352403462) (lf 954857686116761644) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 113263389532354) (lf 1032298) (lf 113263389532354) (lf 113263389532354)) (node (lf 61030211084363) (lf 1130511269750145062) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 1433759) (lf 3424627) (lf 1433759) (lf 1433759)) (node (lf 4228243499) (lf 954862083089530932) (lf 4228243499) (lf 4228243499)) (node (lf 51133264076883) (lf 9150666041026793046100) (lf 51133264076883) (lf 51133264076883)) (node (lf 1153054011731837104) (lf 138004682096744) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 14429708439) (lf 1117009264881107028) (lf 14429708439) (lf 14429708439)) (node (lf 34638307680295) (lf 963870381855916086) (lf 34638307680295) (lf 34638307680295)) (node (lf 16711950553) (lf 1035953267077333092) (lf 16711950553) (lf 16711950553)) (node (lf 140754200477940) (lf 882809987549134910) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 10805829783) (lf 9150548916650155622428) (lf 10805829783) (lf 10805829783)) (node (lf 15235326147) (lf 1080989262411497530) (lf 15235326147) (lf 15235326147)) (node (lf 1013431976714764448) (lf 76974069186572) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3195149))) (node (node (node (lf 188423) (lf 3211601) (lf 188423) (lf 188423)) (node (lf 32438747504683) (lf 9150593961442522431532) (lf 32438747504683) (lf 32438747504683)) (node (lf 112713566560397) (lf 8412724216084984234060) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194661) (lf 1130525563669954602) (lf 7584194661) (lf 7584194661))) (node (node (lf 11879456909) (lf 3473789) (lf 11879456909) (lf 11879456909)) (node (lf 1450033) (lf 8855446060660679245876) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 1026938369899003990) (lf 1761367) (lf 1761367)) (node (lf 111830139851395718072385586) (lf 675616915288408076) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 32437539397651) (lf 98966515908636) (lf 32437539397651) (lf 32437539397651)) (node (lf 34638710399019) (lf 1026920777712959542) (lf 34638710399019) (lf 34638710399019)) (node (lf 6510321755) (lf 1117024657439916144) (lf 6510321755) (lf 6510321755)) (node (lf 14020074998952721350716) (lf 999907975907491910) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 15100813471) (lf 1035913684658733084) (lf 15100813471) (lf 15100813471)) (node (lf 125907840311491) (lf 123158993305676) (lf 125907840311491) (lf 125907840311491)) (node (lf 59930430972003) (lf 1130491477466808342) (lf 59930430972003) (lf 59930430972003)) (lf 3293463))) (node (node (node (lf 42334217805837) (lf 3490139) (lf 42334217805837) (lf 42334217805837)) (node (lf 59926672416811) (lf 1116987274044571692) (lf 59926672416811) (lf 59926672416811)) (node (lf 6375989323) (lf 9150666036628746534988) (lf 6375989323) (lf 6375989323)) (node (lf 62129856929871) (lf 999903578733396030) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 12013756563) (lf 1080962874132037639) (lf 12013756563) (lf 12013756563)) (node (lf 3959857203) (lf 918834384642457654) (lf 3959857203) (lf 3959857203)) (node (lf 122610110881943) (lf 1080987063388209242) (lf 122610110881943) (lf 122610110881943)) (node (lf 958565) (lf 909809593470238742) (lf 958565) (lf 958565))) (node (node (lf 18143888236557) (lf 819740901202378780) (lf 18143888236557) (lf 18143888236557)) (node (lf 4094009373) (lf 14362001466) (lf 4094009373) (lf 4094009373)) (node (lf 1826911) (lf 137998775795720) (lf 1826911) (lf 1826911)) (lf 69826975227999)) (node (node (lf 12013854883) (lf 7822239236948668891180) (lf 12013854883) (lf 12013854883)) (node (lf 12027736546106338197510) (lf 14362034262) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9003074083391570215076) (lf 1130496975293464602) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3227941)))) (node (node (node (node (lf 1204357) (lf 3522869) (lf 1204357) (lf 1204357)) (node (lf 15369412773) (lf 11543756844) (lf 15369412773) (lf 15369412773)) (node (lf 1663051) (lf 15033417824) (lf 1663051) (lf 1663051)) (node (lf 131407143297191) (lf 1130494776941264932) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 253959) (lf 3391851) (lf 253959) (lf 253959)) (node (lf 6936768500368374268044) (lf 131953475846196) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6107603027) (lf 9150593983432754987092) (lf 6107603027) (lf 6107603027)) (node (lf 1974385) (lf 118755510911056) (lf 1974385) (lf 1974385))) (node (node (lf 117110136348821) (lf 15301640203) (lf 117110136348821) (lf 117110136348821)) (node (lf 103915996881045) (lf 7822338321638029361206) (lf 103915996881045) (lf 103915996881045)) (node (lf 14564384981) (lf 1035951066711900256) (lf 14564384981) (lf 14564384981)) (node (lf 16712130743) (lf 8781650069469870669862) (lf 16712130743) (lf 16712130743))) (node (node (lf 1302559) (lf 8412634117704157593628) (lf 1302559) (lf 1302559)) (node (lf 1597507) (lf 117653784674362) (lf 1597507) (lf 1597507)) (node (lf 122609909481630) (lf 1130494775330652172) (lf 122609909481630) (lf 122609909481630)) (lf 3318163))) (node (node (node (lf 2483134469) (lf 3211591) (lf 2483134469) (lf 2483134469)) (node (lf 15503581351) (lf 8265105209906579554348) (lf 15503581351) (lf 15503581351)) (node (lf 1679437) (lf 954875277229064268) (lf 1679437) (lf 1679437)) (node (lf 61030076801099) (lf 1130522264866586662) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1187857) (lf 3375481) (lf 1187857) (lf 1187857)) (node (lf 7449600047) (lf 9150539922645040398388) (lf 7449600047) (lf 7449600047)) (node (lf 48933972254741) (lf 1035945568885227606) (lf 48933972254741) (lf 48933972254741)) (node (lf 140753663525040) (lf 999881586956746760) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 118209782210711) (lf 1035945568885194763) (lf 118209782210711) (lf 118209782210711)) (node (lf 100617327796375) (lf 8855401025763917086774) (lf 100617327796375) (lf 100617327796375)) (node (lf 52233044189259) (lf 9150666049822886068324) (lf 52233044189259) (lf 52233044189259)) (node (lf 2056315) (lf 8781541996272953114686) (lf 2056315) (lf 2056315))) (node (node (lf 12819095707) (lf 1116978477548650524) (lf 12819095707) (lf 12819095707)) (node (lf 14161633475) (lf 1080990361923141690) (lf 14161633475) (lf 14161633475)) (node (lf 1153045214430691488) (lf 1130491477332590612) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3326221))) (node (node (node (lf 1368199) (lf 3391829) (lf 1368199) (lf 1368199)) (node (lf 90067113590792198824411146) (lf 8855464070661142249516) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1062970472097464516) (lf 9150593979034708475980) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7315693613) (lf 1130512369932877872) (lf 7315693613) (lf 7315693613))) (node (node (lf 1812111379) (lf 3383707) (lf 1812111379) (lf 1812111379)) (node (lf 11216124826914795126800) (lf 8855464075059188760628) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 52232775720983) (lf 8855473100950141190230) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056439) (lf 8191210129628363997196) (lf 2056439) (lf 2056439))) (node (node (lf 50031738707987) (lf 810733700873879580) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638576115739) (lf 1035927976967716918) (lf 34638576115739) (lf 34638576115739)) (node (lf 6510321749) (lf 137999045009434) (lf 6510321749) (lf 6510321749)) (lf 2056381)) (node (node (lf 1008894837821505680) (lf 1080949680932519964) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 13758931077) (lf 131955086458956) (lf 13758931077) (lf 13758931077)) (node (lf 59930430971973) (lf 1130500273559961622) (lf 59930430971973) (lf 59930430971973)) (lf 3277083))) (node (node (node (lf 81000834017453136398098442) (lf 3318163) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 33538393350181) (lf 819754094268170292) (lf 33538393350181) (lf 33538393350181)) (node (lf 7449862223) (lf 8265105231896812109908) (lf 7449862223) (lf 7449862223)) (node (lf 69826438324327) (lf 1130534361105285182) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 46732801187861) (lf 12214255627) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148170915) (lf 1035927976698921014) (lf 12148170915) (lf 12148170915)) (node (lf 122609976533143) (lf 1117018059967332442) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007269) (lf 7969786158045244817434) (lf 2007269) (lf 2007269))) (node (node (lf 33537319477261) (lf 1008892084880883740) (lf 33537319477261) (lf 33537319477261)) (node (lf 1564735) (lf 15435874362) (lf 1564735) (lf 1564735)) (node (lf 53332690034719) (lf 137999849668616) (lf 53332690034719) (lf 53332690034719)) (lf 14093884496544902529118)) (node (node (lf 8338730055520019054755) (lf 9150404810258172526636) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14430036163) (lf 14362165334) (lf 14430036163) (lf 14430036163)) (node (lf 57731273482311) (lf 1130512368456482842) (lf 57731273482311) (lf 57731273482311)) (lf 3260711)))) (node (node (node (node (lf 1335431) (lf 3391803) (lf 1335431) (lf 1335431)) (node (lf 125905692565637) (lf 8265060173910305767468) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979607107) (lf 136354743648356) (lf 58829979607107) (lf 58829979607107)) (node (lf 1071983720075411622) (lf 1130512369127571492) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 81605370723245044590002182) (lf 3309935) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8707709974640019669132) (lf 7896125296833490157620) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6107586579) (lf 9150611997831264501844) (lf 6107586579) (lf 6107586579)) (node (lf 62129856716849) (lf 16845176912) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10256632915856606773254) (lf 1106026) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9002857884217955877012) (lf 8855355989767643299894) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16711885015) (lf 1080987063388291168) (lf 16711885015) (lf 16711885015)) (node (lf 1117028512710705334) (lf 855777394668585002) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 6375612447) (lf 8412670146501176623132) (lf 6375612447) (lf 6375612447)) (node (lf 5033746499) (lf 123151745499194) (lf 5033746499) (lf 5033746499)) (node (lf 53332690018337) (lf 1130507969470382092) (lf 53332690018337) (lf 53332690018337)) (lf 3514795))) (node (node (node (lf 4630814725) (lf 3342663) (lf 4630814725) (lf 4630814725)) (node (lf 11879637157) (lf 9150548925446248644652) (lf 11879637157) (lf 11879637157)) (node (lf 44535388921869) (lf 954875278302806092) (lf 44535388921869) (lf 44535388921869)) (node (lf 109412288176133265261609034) (lf 1130500274902138922) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 5435957261) (lf 3473785) (lf 5435957261) (lf 5435957261)) (node (lf 16040468655) (lf 8412679166894570913844) (lf 16040468655) (lf 16040468655)) (node (lf 102762974726246480931749908) (lf 117656200626262) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 974931) (lf 1071961172301299720) (lf 974931) (lf 974931))) (node (node (lf 10738647188) (lf 1080989262411497479) (lf 10738647188) (lf 10738647188)) (node (lf 855784546461073558) (lf 1026920777310224438) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 52232909905947) (lf 1117019159479009382) (lf 52232909905947) (lf 52232909905947)) (node (lf 1007675) (lf 104460584615998) (lf 1007675) (lf 1007675))) (node (node (lf 14966841503) (lf 1008892085552283676) (lf 14966841503) (lf 14966841503)) (node (lf 55531042021443) (lf 136347495776314) (lf 55531042021443) (lf 55531042021443)) (node (lf 7181492323) (lf 1130500273425743892) (lf 7181492323) (lf 7181492323)) (lf 3260687))) (node (node (node (lf 1188959098322862084) (lf 3359063) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 95669055742114) (lf 8855473077860397006892) (lf 95669055742114) (lf 95669055742114)) (node (lf 8707854107422429315212) (lf 9150611993433217990732) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175177901) (lf 134701986414640) (lf 16175177901) (lf 16175177901))) (node (node (lf 5570256915) (lf 3506559) (lf 5570256915) (lf 5570256915)) (node (lf 16174686383) (lf 9150620987438333214772) (lf 16174686383) (lf 16174686383)) (node (lf 65427317907527) (lf 1117010363385987158) (lf 65427317907527) (lf 65427317907527)) (node (lf 2056419) (lf 8191210134026410508308) (lf 2056419) (lf 2056419))) (node (node (lf 85232590957988797898440714) (lf 100066027552796) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 94905178124558541550665754) (lf 1080963973644107830) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241820701) (lf 138001460928574) (lf 6241820701) (lf 6241820701)) (lf 2105533)) (node (node (lf 2886000675) (lf 7527082324569524437036) (lf 2886000675) (lf 2886000675)) (node (lf 125908377247941) (lf 14227816532) (lf 125908377247941) (lf 125908377247941)) (node (lf 107598678076773038304280612) (lf 1130514567211335702) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3490077))) (node (node (node (lf 112710479093893) (lf 3490145) (lf 112710479093893) (lf 112710479093893)) (node (lf 90673421238057828838834188) (lf 1008905279020417076) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14966972615) (lf 9150548947436481200212) (lf 14966972615) (lf 14966972615)) (node (lf 69826438291535) (lf 1130525565414785092) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 14295408787) (lf 9060433978) (lf 14295408787) (lf 14295408787)) (node (lf 1482805) (lf 100064014319670) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571222) (lf 1117019159478976602) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8523817079) (lf 972862187813601306) (lf 8523817079) (lf 8523817079))) (node (node (lf 85837127663781805736230924) (lf 117658213859356) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 69823216705567) (lf 1032250) (lf 69823216705567) (lf 69823216705567)) (node (lf 69825364418639) (lf 138001997414408) (lf 69825364418639) (lf 69825364418639)) (lf 17249018097)) (node (node (lf 10773132750418740527108) (lf 1080958476085575724) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15503909063) (lf 15033172058) (lf 15503909063) (lf 15503909063)) (node (lf 57731273252903) (lf 137999044902938) (lf 57731273252903) (lf 57731273252903)) (lf 3244331))))))
set_option maxRecDepth 524288 in
private def p44572 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3fb47298fdb2012398c1368db104d2389c0218085011210dc15281b100d200244228e950a823aac7508f7d099e3fa427b8e8a9fd311941cf805307da20d43c4884d09161a847574f7d83623fec2cb4845886e3e9c2278e8b1d023a8402984670732163c755847b0b26165c2cc84cf1ef91f5e46188348b1f119c02981a5013e1ee43de87890f22213441c84890ae20fb2004ce6304da36c40c38dcb01ae0a9403480091d2a3e9c2278e8b1d42014c233858f1d5606940ad809f0fa61e5646287ba8b1f3e9c23d859302bf16ac20540099cc609b46d881871b96035c21b82a500d23a8423280091fd23aac2c788450f2a1f5c0af82531809163e0348421073e3a2c0e9858e8013056c3e987d70f1a1e543dd8845013e0024210500b9fb640244508e62a01306c4803c2bd07213fd67ed81b106460cb41ca82c71c793f6e04b8fed1ca638547f38ff5014606fc0dd81b71d56379c7008fd31fb23f6c06d804f00d23ffc04f824f04a22f040ac8ba30fa215d43c487e303913ffe06d804f1ffd401603482a5018e401a7face151fea05ac0b28e01072202947ec49fd93fa1f027facfed1ca60e347fa83391c7a0ab40ef83231c2a3f9c8028051044e071c3f888c30fc5401e0e3809f1fbe1f8a802cfdb1c293fd61c686e30dae3fd2801c2c707213d8e37186d700aa015c1a28f62a003036c04f8fff8f721eec3de87890f1a1e443f187d30f9607240ad857102413ff60db81689ff31e443d380629fab1f3444e87f69ad3047c02d8a378f8e288e46187a28f4323143e240979412025c50b438f871e0e32169c8d71155025e3d08a37012e288c506838d07220c8c19c80b305460af41618e3d1cc6394c02881df044e01a43f887f30fea1e243c68791100a1ff43de82590c920b4c7558fd3013e22860658ea085a738f436f86d70ade165c27b8e8b0c4a01445078fdd05a61c1c2ff88a08f4328dc04b8de70f423aac1c880b30586165c72984cf1ad2034c06d8fd48f43379c51b80970af61e842a08e0102d23fb40698e531ad3013c1c6839106460a8c16381271c7a28f63e781df13fb089c3cb87f88f4315ec2b78a37144628346b487370dc21b5c74a8fa71fda141472989fd147a16f4324863f112a1e844638ff91c0205a401284351ff702cc1c84ff98c9214e41a9874e946f1d543a886e10dae06fc0dd81b703623aac700857b0aea150474a8fa70a0a16cc51b4ff79f4e14127fac3911fe70b1c1a24ff191b2225e46588969fdf1fe404f87970f813fb61618260812f065c04b83909fcf065c0cc819b1fcd02660ef8226812f026404b808f058e0af41618e3d1cc6394c0ef838d1fd70c8c11387f10f1220141684fe9835206947f3cde71c023f9607481689fc70b4404f8fe1900a3f7e46187b89fbb032c16888050f121ee404f846508ce3f427edc0c91d413f660b5816d02de372c6d88fd7808202127e9c47308de3f467458fa71d293d8e05480ab07293a9e28e84fe9447288c3a886d70da21cba453c6a50f3b1e744534a49814a0e42523c6ff0ef2290e7b1872894473a9c3a987510dbe1b442f48a4914461ab45214a239d5e1b443a986df0bd21b5c3158a230812186a521ca65148e0f541e58fd1144d288e52e8a4307aa0f2c7e88a2294931b7c3688753149217a2753cea71fa53f560b48e009fa71d4c3a886df0dae1b442f4872d14930f541e58a67149228a47e8c43308363a527e7c7550dc21b441ec84c49f9b11fc2cb4ea79d4e1c9c757438f8dc61b5c1a2438d871e02bc1c64fcb85961a5405883908e631be41e985690989145637c85150e613f260f781f10dd53f1e294872c8f3f1e7c4604fc582620d1203cc07908c13f0e0a981789f831bfc7cb4fbf86e604247dec6fb05ea0c6a7ddc1e900513ee6385877a9f6f1be425085170ad6042c2634f978e721dea408c74f1f2e2042457c8af0d9d1f763ee8859917a21627dac6f50e261cba7d9c86f11022092433c8d710cd3ec637a872c90bf235c42f479b917a204224fc023004a172a1cec74f118e23343d0879b10ce223c44385450bba177c35f839d007e18340ed849e90630b0412f449f892e127c1e180131062230c3c348a18e721ddc35188d511ae22827d7c7291f5b16947d5c8bb117a21f27d4c6f70bd21d9c26245038762140a7d3c479076210d262ccc591f4e189c3168c649f4f31bc3148c6298b3317c62e862b18b11cd63c087349f4b1fc446188048b1f11fc0de84f70b1d3e8e41d8fa1913a1f327cfc1b30b253e7605680289f371bbc2f28f998e9e221c7cbc8bd119907a60f481eb0dd53e5623d84349f271ab435b82bf1f23120c05a4f8f8aca11727c6c6d90dca13fa7c5c7130e653e26232848c9f0f15942304f85814202a40eb4f838dea1cd27c0c0af03ad3dfe06882e89efb0fb42448f7b906a3de6461884c8a0711e421644fd8a061b6c27e4f779b0215046c345918df6085c2f8458d8b2202c42c64f75844208340144f738ada1db27b8c8d7118d3dbe45c8885919622127b6c74f100622a44674f6b8aca1db27b4c6e90db608e41a24f678e7a154c20d854a9ecb153c2a34f63916e3d8646b88d498fb31f464a850b198d31f6286850f18f93d7e4c5836916f53d761b78a129eb7128c25280288ce319bc338809e9eb307b4160823c9eaf153c39e857109361512394c6ed0e51) (q (ReplayFast.packedGroup 6 0x30ba84dc19b034237a284cd03505a9425e017805aa12b1b8c36b81b1068a0e52849ce330c123a0a848c8c50f5d423e6858bc504a6055416b4e898c1217ec744508d9bda37e43048fa71bed422e71885f91c753dc6367874f1ee222aa844d0850ef5421e3768fc1210b1d3c7b888d4a1073d8444150819d0a41dc74c507f8bbe0b4e36782d3110541f6339866b1a0d41ee3598d0aa0f3010c04247f380d201440ef905104b21fcc46287fca05740ac3fa507788fe40f283ac66d1a0141ce0cc816f013e01cc838c7b911861eb2837c045011141b65dd866d176941ae67e8bb702a6272a3c4c02d20ca017c11487a300221e2441a83eea0d3032c05e8da6a0cf11c423a8e828f2f419c82887f920ca1e5c6c0883d2099419e6f68e330c760e7c5da8cfb07de05543ccc83f013e1e643e150658fe21fe43c487970f4620f4811506380be001411447918f2241863de809ea03b4074155901f1bde391c7258d7908ea1a7c67e8bb702aa417e04f87b90f7a1e243c887a31072408e811805ea0bb027c1f787bd116a20e282dc1bb072141661458260a0af1fe443b883ca0ab01440298e30a0a70764132505183be08a2827c78d049141361cf83eea0970e7c27083f2a09318241f7504780460992822c051044e02640ec8e3f20870b0c13250419fea382281ec4f70b2d40162388475149339647d38e5691c718ec1cf8541084d1f467d38e868f1b1f445248fed058e00243c68d992066238a7fec0d301b63ff46f748e39c7e02f403282ab058e381c1c683910672065c0df81b71baa393c4718dee8f1b00243e88a49058e1d5c3aa80690562401481e838d07220c8c19c8197037e06dc0c8904104da411423b80bd04da1e346e790431b9941167098dfd208705bc4a3478d809e0ac4034809f0f7a1e443e5811f0f1a036c6fe478d809e047c092800d01b613843c68df71f4e37e2820cd931b1e36b46c880c7009e11dc81fc0db205140f61639032a077016c001811e85af0b5c04f5035918a201a802c0090fa20b1c6cd9005206706c41c85005856201a41638e09071a0e4405d8339032e06fc0db8dd71cba37c4471c47702de40023e8c8e300860b1c80680090ea61d443e89003032e06fc0dd81b703620e3419182390d5e40146eb90331bc9401681a8477203e013c8028e091be238fc6bd80db056203048145039a05a027a802c04f203e0aac81c902f2062099c34e80851ca205ac8025039809e37a46b980db018640a6814809ea06f22d43e550359cba3aa4819c69d206330cc6158677184940be0638fe2a05b1f2c815c8b50f7940a63df8fa19f42047a405c09f0d3e0b5e3e082d70f2e202a813d0251bfa06a46e65025834206946f15023800e0fba810c63b1bbd407e03380691bdd407606580c31b05238e16388e307213f6e0c38fd691c71d5c3a982c7201a0a6400480a3032e06fc0dd81b703623f6c03482b111c6386c6e88deb1c06389406384772002406e0b5816d010a01046dc48e380120b1c8068fdb056201a40d881bb037e065c4718e091bae397423b90191af540060279000a033013c01880c1202f016c80ac09f1fbf3f7c3d148e380120b1c8068fdb03ba06c40cb87570ea60a6413488e31fcf031c0658e1091c70ac40348fe7100a1e243dc87fb04b2238c50b867b013d3f9e15882d09fb706c40db81bb037e065c71f8def1baa393c70382ab00ce036c0278477018e027c3de87910f963f6c1c6478d856201a4238863b148a09643fe878d0f76027c0638de90a82384a3e8c0a3072100263ab875300121f4445082c71fce0a64806c1ed04c93f9e1c688a1201238547f387d11c4e0c8c19c8de7009e403408f87c70f121e8c6c580312027030402d50118be60fca807c1b70721403606980db1ffa3802450c7d100121d5c3a988a1032e3f9c70a90090532402e161839091432284731900703760e3a450c7d11c4e38f40ed80090eae1d4c1678299058609940118ffd1c02019c80588a11ffd402e1618265003e1f242318fd3016a06fc7554fff854e014404f87bd0f220e343fa8323044d288e191838c8fa3288c0cb87d100120a2c7298069051e398c15281bf1d563f4c0dd8de7009e06c470a80c7013e1ee43c488051fd7099c1684fdb8646047a511d0031c7a288c7ed8e1494471f44004828f1cc6362c061828b1ca638f40ef82a5071a38f402886e30dae0c8c1a282271fd6288c3f84fdd9fba3a827fdc1a1023d3fd60c181649fd7013409d8fe980b600bc6e54fdb871a1f44004828f1cc60a2c72981df00a2031c15282671fd51f466d880091492402470a80bb00ca1d5c3a987d11ca60a7c7ed81bf037606dc7558de71c0205bc0278fd31fce3ffc04f82ad047e38f27edc009200e29223e8cdb1001229248048e1501763f9c15e806504ce0a0c1328e270046009c01b8ffd1c0205bc03887ad0f121f441c880b1037e06ec21a8eab1bce3a5406d854102b529263ab8753053a0a8416180968f93028c524409783ce0992004cfed1ca6025c7ed90091cc609b46d880cd1fda394c7ed90091cc6025c1368db104d2389c0218085030638040b580971fda394c7ed90091cc609b46d882691c4e010c04281871b96022415281b100d2035c80580091bce013c0d08ff5023e1f243e5878d0f221f4c3de815b013e211474a8f7d88ca3a82004d00b012e) (ReplayFast.packedGroup 6 0x65c02681851b3e019404f912388de11a4239909d1cd1448672a83311bad386e0dd8340812f386c04b8e3ea23f0afc34a511da23a3802141c1e7050544761ac8e52a23710d472c5119905a20fa88bc28704c14456838809ea227027c2478f790f71444615f86aca1cf030405c8e0521ce365a887c0d701aa37b47f28dd2a21b38fc1ac8e5485070a0c131510b86b205626dcc04d0172442a6c6c02d005e36e46c690791b7d442e038805d215e1ec2884c0db023d441e2a7849b0ae2151a882c1b7200d440e0348256a2030a8414f90ff8572099287ec8d9103f232c40f5037809a03040cd81c7023e40dc3f350fb8d3e30aa87cc7cd113a20ec1f850f7916a43d641c83eea1e31b8c36b83408f6f20b43db5079819e0a3c83c50ed83da0b0413250d99fca02c40dc86912133378c3ba8de6a0b71d3c45c88cb119140be36b86e10a0a04f427d4fdf9fbe0172806c39f07d93f2e28c85b08f3f1e7c42d4cc591b221a64658868917722f445d48579be63f946ec480790ca220446f47f39196215a127c24f15b63f2c82d8fe521b239546ec804f100e382c0cd8cc5015e02c40dc8e710fe6390c132900d004e38b421a82a71cd201ac237902e8fe7031c03482a5213239dc34886950d2e17cc16b87f308e638b430b8e66a13311dc8784cc59fca43646ec88071c16066c0278e550eae1d540b4816500460094071819521da390c84c8cc51cee43c4231847121e710d473450f1854a01a48174cc59c1637643aa86d70ea21b848728483090239ac73885b31cce14142d084e1198943963a88753217d426672a8e43054a01a406380b3086a39a487282c91c5a1fcc0ef85f304b21a343fe86972131439672a8e43054a01a48728e76a1db3f946ec819b009e43ac132808301660a8c16284311cee39a403590e588e240ba403d0d91caa06b40b481651fea008c071816b1b3e370403280bd006a01c43d788c5100e439413282a3058a0b54874ce770d3e39aa872c7570ea60a7450850db84ca390a86ccfe51ec61b8c36b8342a0b73f2c6f98f6320b63f2c37186d7046a0d02865c69f1779416e7e58adb049e416c80690cb047228443ab86d10dae1d443a9829904261cbc6ff8c1b21e6308a865cdf31ec73d8c5bc505b96f23f2c6f986e30dae0d047b1500f80a2026411390531bdd3f2e56d90db218a37c256dc24f15b64364807824f15b60e341278adb21b21b8c36b839103760d1486c8391037e37f40dd8dcd032e40246f4823f1f9640346f58d71001237bc80f84770562406256dcb7915b637cc5088f6305b60b8c37186d720b6430e11c8340a0b71a3c8188e009ec743b45874adb9fca2b6c1718a1095b71b8c36b834316f21b4436f87510ea62c3c6158c2f06f637641968e2d047e1cbc2f58e73185a18b460d424f849e2de23e2c5f30afb0b6434b868c849f2b6c86c900f049e1f145b18adb21b21b8c36b90cb0eae1b4437186df0ea6430c11f8deb063243c2127c26715b63fb46f7824f203e3d8c86c87c50afa09a41398df11b2240240678de920b6373484d804f1ae20304018901900b6118c3d180b5118606fc3e38dfd0afe04923bdc7090af21dea2bec26715b63fb46f7824f203e43643e28deb20b643641c88dcd0dc61b5c0cb81bf036237f46f4857d21ca2d0a2bec04f0af615f409287cd113a1efc04f80c11ae12b6e56d87c521d237ca3e2cadb21ea1f1419190f71fca0cb46ec50e19cd211c473b47c59fca0c8c87b8dd9009e099c36886d70ea238b487c8e1d03ca08fc6be82630e5e395486f8e43018609b402d8d9f0f4a06144628dc10f8a0354870834b185943e67f2832321ee099c87c8169015e06b41308e4304e6367c0c2813ea1f31b8c3ab86d103f20c6419190f701c637041858a94a1ef43640db8394a1eb2b6c5118df2a1d7098c1308023015e05a256dc37721d643b456d4ae38066017a56dcadb0dc61b5c57186d10dc61b5c3a88753161e0d0411c8c230e5e37fc616862b0d6e30aa879c62918592b8e11f8341161d2b6e3ab86d10dc61b7c36b87510ea637ac18c8b0f068208e43978dff0bd643cc56a8adb0c522b8a879c1fd183543c657285eb03fa34d2877c3291bd943ae87590ed86f630ba875c37721d33f9437186d706862c3a873c1ad1fe943961a28fcb047e1e32871d0d907213f960da8fe4a1c306146e080f902d605940b380a3002e021286fc02d005e367c6e0818581c606140b350dd88e611bc234909d1bf1436e80790d985960af482750d785960e4286ac2f106f60d7a869c0cd1fb5235646b88d51f8143466f7863b1bf13dde7bb8d70a19f036c85250c5871a4314167904f0596433637186d72197416c1a250c98dbe1b5c863c6210d29431616790c39f96413a860c39f00253f2e1c682391f95429e239846f214d3f5e0518fd6a17f1adc34850bd8d1e1a5434b846305ad426e84d8dcd0332373a85dc1971c0e06640cd8def1fca37527d0cfa100a21efc3fb809f0cfe08ba3cac259013e1e543fe50b9a13a3a3285bce491f4e391a7ffc1df1ffd42d6161826503b23ffa859c051013208b43048e46a163047c6ea50af916a1e9a856c051212d42ae31d8e32a15311c423a90a79c663e9c71850a5809e027c8168126a147133c27085971c714286065809e903b235c40e509f865a2d5a84ecfa71d0940c661190310ce6))) (q (ReplayFast.packedGroup 6 0x451c71490eb04ca099c011802702ce10d40b58e3300d6450487381c7206e1fa4887889d1b761ecc0c280711b2d06de47b81ad03723f9405880af21da453c128913f036d09463aa86d70ea21b84034806b1c0e392485b8fa709c214142d98e4b0b4224d20dbd14f21da23dc0d681b9036e3f940cb804d04a2390c70380c1199623f404f4ccba1da381c05880af0eaa1b5c3a886e1056e394c34a86170b66392c2828e470b421384665837d173123f647b81ad21da381c060901311f909468aa901311ee06dc0cb804d04a2000c86f811f055e40e2128d155202623dc0cb804d04a2059c0698d689b6f0abc1528e5484a305ac8a788f70296093c0d681b9036e3f940cb80b1015e01343aa86d70ea21b8412891551b6e027c15782b104aa382c73b86950c2e16cc73585051cce16842708b989b6f404c47b81ad036e3f940cb804d0dc61b5c3dc87bd0f7e230c45a889d0fc61f2c08f812501aa36dc89981c90af20d0c5a24db79b2606146db5155835a454e0609151818a3842128c16b0296093c0cb804d017236e41289016a29f43b480988f7035a06e40db8197009a39c47098e4f018201a4157914f013e23f63dc87bd118622d43f187cb11f9453e0dc914d1d223e9c74384671d31404e47b81b9036e404c1958e70a29b02c4057846d08e23a1c755914b8c2e1a528a4c63b1d21404e04a81ad036e065c05880af009a404c8738e2d1c0a429c8a091471c5243ac13282670046009c0b3843502d638cc0359149118a1ebc0388d97222e38ac1548fe2a2931f940e35147812a450485381b71c5a439c0cb804d00d20abc80b5141805a00bc6cb81851b75404e05880af202644fe23b846908e63f4c811c6950c2e3a12809c1ad036e0134811883511861e8c89f80312282404c7055145856e394a8a0c32b11ed44fe47b81b7227e0cac70e513f836e23dc87690530646052c12780b1015e02a43a8875303ca08f411f9141227e18ec85f90d8a28743b43a887530d2e1abc30b8e471cae399c15780c305b1450605880af0dbe1b5c7d390e50c3544fe1958e68a27b1d44897c7530d6d408e19188f7036e0134811832b202144ae058804d1c423e9c21a8e1f072e13841f65011816202bc0548e691f4e10d47338027072e1384808823ca04743b447b814b049e06dc811863b20a70cac7215023864623dc0db804d2046414c2f9904b21b2185c1958e66a1b30cac73b5053816202bc054823d0d2a0794713502380d643b447b81ad036e065c05880af20a61a5403590ed009a17cc82586171cce38348118e46a0a739dc70a8e5320470abc80c48f7812a052c12781ad037206dc7f28197009a374c6e78dd91bc643b406091251baa01a4157809f0f721ef446188b50f4620e4811832320a6377c31d88f71bcd414e05880af015201347d384351bba009c1cb823d0be60fba811cfe50372378c89281b71bb202546e990ed1baa0abc0d68dcf0182065c0268069013e1efc44e882b0f7a22d441c87b911861e8c47b912f1bcd23de05880af009a1a5430b85f3204637723d4c5a1091d02560d681b9036e3f940cb80af009a02543d48dcf1bb2378c06082b3224a23dc895809f0f7a22d43fa88f9815e026411390531ba923de7f281b70f52376415981ad1b9e030404a86e30dae08941a4814b049e01346eb88f721b11ea60d688f90f5203047f38e088f5302540cb87a905663f5289cc0af0132089c8298e069fab013481d88770ff2089c00680051ad123e604a81b9032e02bc02687a905663f5447c903b10ee1fe404c8227226f414c727503b809a1eac3e7903a9fab1ea41598095035a065c057804d018202e46c98185222e36dc70380d501323f5408f48f98f520acc04a8197016202bc02688f9113a1efc3fb8227045a002c2f9809f0d2a44c623b8fd291f31ea415980951fca06dc37186d7044a0d240a5824f035a065c05880af009a44c4899913711f244e4171869116ce38543358671227740ac116513995fe43ac4fc82531c0d44de04a8fe5036e1b8c36b8225069206b40dc80b1015e1d5436f87510eea15ec2ba8e150d2a18842d983ff166144c604a8fe5036e1b8c36b822506922c1a3d4c0951fca06dc37186d7044a0d240d681b9032e013486f8e0b1ce2030402d87a30f4e1ea446188b5113a1f1c3f39133023e04945a280d30af244c289ace0f1f4e3832899c7e90f9a065c026811f024a034c2b8913182ce05ac0e4512f8eea0e1a896c09f070e1efc44e882aa24f381c1418e0291fb065c026811f038e034c8934095812a052c12781ad036e3f940268dcf1bb20304159912d2242436447e837b125143667f281b71bb206e46f19125032e02bc04f8fe30f72099c46190eb100a375416c82530d2e43645bf512d9fca44b46c7802d0372378c89281b71bb20acc0d68dcf0182065c02680af2256405a896cfe50372378c89281b71bb20acc0d68dcf0182065c02680af2256027c3dc88c30f46061484b8db2a25701a40328dd52253445c6c7512588de11cc6ef8fa71bb902560d681b7015e013419890df1c16030402d87a30f4a230c46287b90f8e1ebc8928095054e0ab472a8e4321d6445c13282671b3e008c038912782d6059a892c1b7035a382c06081b91ce2065c02691251b82035409084e11cce3e9c734806b08de027a892c1b7035a382c06081b91ce2) (q (ReplayFast.packedGroup 6 0x18ec5d182591a0e1094213835306b61dbc0b943338eea0d641c2432f86660cbc7b8438f871e382a47cc63b174519e600081af22a50e3e70783590c7615045d14001812e000404a8197015e01346e68dd31bc6019c1c791250cf2375447c8de7056a2bc43da80c3017244a46eb4af18bf6379247cc001012a373404b8de3016202bc33c8dd51ba60984892838f00ce065c02686950d2217cc3d587b5054e0b8c6eb47b59fde08a233cc001012e378c8928dd3071e02546e68067032e02c4057804d055a19e46f386950be608a43fc88770f82027c3d5c0c51bc119e60008dd3055a025c6f19125071e02546e680671aaa065c057804d0e6e19e46ef85410c76341c5d1876f0eea0d4c1ad8dd9212a373c060809f0f7623143e987fd10820964212842702e7196400783a5074e3dc40b9815a8cf30e3c058804d1f4e10d46ee83970c120fbc41e867190ee1fe4114422d872e43da04bc001037a374c1c780951b9a019c0df8dd9056606cc6e780c10dc61b5c1a48197016202bc0268097045217cc33886951bae379c3048ddd1f4e377c238809f0f721eec46188c50f5a1ff41168dd506b218ec12e4671871e02546e680671b9e03046ec8197009a3d8c8ac8de70cf2456a1c7c0af03b2077c1328dd4812f013400081bd037e376404a8dcd1ba606cc6e780c1012e019c15986e30dae0d240cb80b1015e1fe43f8887711861f04402838f22420b647b186970ce21a446f3438f837a00040d98dcf018202546e680671ba606fc6ec82b3032e01343fc88770f82027c3fa88b510521ffc3da80b1015e1b7c36b822d1baa077c1ac838504ba19ec6f386950c4237847d384651bbd08b604a81bd1b9a019c0d98dcf018202bc130911704ce06dc6c7409780ce0acc0cb80b1015e23e43fc87f510ee22d43e08829013e0e0c1ac8dd504ca009c21a8ddf08ca3782000c6e30dae047404b838f1c120ddc198834900021eac7f680b9201e0cc41598197015e01341168e5d1b5a445c8848a3d1c9d08b606d8331056602c4057804d15e20d64896822d044e17cc0ec869504ca394c3ba8b14a25b065c3fc87f510ee22d43e78829024e0e1c2bd8ff69fdb0cc415981971fa93e96238847522691eae04b838f1c120cc408e86e30dae0ddc1a480010566013406187ab1f4a403c7f68eaaa01f0cc48a780009fdb019c1598fed1c9e0d645798aff22aa2be27f6c197016202bc1328261004e099c21a8fe308e23a427d2c04d05660cc406187ab0002019c04a8197015e2bc47d2877508ee44b27d2cfdd223a099c13047ab816202bc34a86910be61a5c7d2822c80030acc04a80af15ea403c3fc88770f821eac04a8197009a37ec0628469013e000402f4af195e22bca704c0951c1237cc7f6838ea2b70ad402680c3013e1ee43de88c3116a20143fa82d904521a5c33585f32061456615380b1015e1a5434885f30d2e08a47d2cfa505b13826057811d012e025484a8e091bd1455e1328e06a27306cc0df8e0a9fdb0cb47f648ad919622b43674feda026065c0268fed22ae089a7f6c0b1015e0a9c15682b51caa390c73b915904c138261c78097023a02c40579095071a0c8c89c82a7055a0ad47048e071c2a3fb48acc2e30d2144e602681972271455e3fc88770f9e44228aac197016202bc8aa822d0ff221dc3e0809f083a19ec7488eab1f4e43228aac0b1015e17cc33b86951d55453e19882b3032e01340d99139a2121f3444e87f72271451e0ef83591d4f099c12b4af59bfa06cc6f44af18ade047436b86e115fe15d42bd8af51d4e2bc21c7c0971c0a06cc71c80af023a425471686e30dae0d2404a8ded01620e3c7148265004e10d4719913f8a823fde5838c0b11fb0dec5b8438f812e38140d98e39015e047484a8e2d012a37b436b86e106b22dfc5b885410af638cc7fb8b6e812f025c08e838e8f67099c7eb428b809a08aa04bc28b11fa025a145c8fd0386047404a81c10182065c057804d1bda38b406d91090f6640dc3e58d9702d605b445a8dbb10523f5c1458e29055e44ce1ac838291fb0cb447e428b84ce013488b828b1c56385c154803105a2016c887d0af10111ece04a8ded00ce03040cb80af009a05bc0e390e70fd20d6444e8e290f660984133802d00e1439e06d80670fca056280ad01500c5436e04a8df301b6019c0e1811d038203040cb80b1009a1d543a8805d0f46230c3c387c7002604841cb84cf086a163473485b707360e7c73284091ccd404e05781d903be436a3f2c7d50fa622d446287cb0fca04840e4c1c91997133c2cc858c91fb0cac716422b8062016a0dbc02d1995025e0608095032e404c04b8df1045637ac14181b71bdd08ae0608095032e02c4057804d03b63f5481d82b510ee38043fc822a812f065c80980970182013488487c711861e8c47e8d9b005a016a809c0c1054e3f5247ec04d032e44243e6889d0fee1f1c46187a3018202c405788fd1faa016c15a8005006224d4115c22b1ad317cc34a4ccb82de01c249ace530506389a47ec197018206de1568fd4812f065c02681b722121f1c3e688c3113a1e8c3fb809691ef1a5473140978182065c05880af009a3f5402d82a7055a0ad40028031012e08ac88b85f30d2a394a0dbc0c1012a065c0578fd5054e0ab46f891171bdd02560cb80b1015e06e40d6809511ee404c0db8e391c0a) (ReplayFast.packedGroup 6 0xdbc7b84e61855e0d64007801102c2107c12e48f7812a0004876901f070638fc1578197009a027c3de88b5107202c473088f707de0e5c1cf911a91ef02c405785f30bf223da57ac775070919be270877517390e0e05880af0ea21d4c85f838289c7013482f43838cde025400090ed203e065c02687370f1a025c1c191391c1637cc6af8e771c8639c40d783871bb2027c06d87bb1fba231431d85410fa61ff4420816102b61094683842706b60d4c2b0876f00220e9c1d28fed04b10e0e00090ed0f1a025c3378095203e065c0268fd3070e027c1c187bd1bd2381c45a835916fe2de441c863b1f490e1e23884e2870706cc0d7866f00021e3487680971fa6025480f8197009a027c3df889d10560e1c3ba8af51c9e378c1ac832b07050e1e04a800121da407c3c68097032e013404f87bf113a20ac0d78385070e37541ac8dcc870f025400090ed203e1e3404b8197009a027c3df889d10560cac1c34fd3812a0004876901f032e013470a911d035e06cc6f38eab1fa6027c3df889d105643641c14fa589c602c402687750cee40440d98e0f1f4e10d47d28e0ca02302c40268e911f4e10d47438fa5872e0fba271cfa508ee404226ec77501b6150431b862f02c2056c2c2858706ae156c27184dd1ee1404623a81b3071d403e7d38e909fdb09bc7b84fdd832e448c04f87bd116a20e473490111f4e0c8c73386a189c2429233ac00121da390c04a901f0162013401881dd002609641cb863b21e519be89e8001016202bc348878d1fda1a848768097012a407c0cb804d1fba025400090ed203e065c0268fe30cde19d461746a1816202bc34890e9016202bc348800121da02543508b791ec6447411c90308d4302c40578691201e2dfc3368eaf0d423a82807c0b1015e1a4404a800121da4474129869d1ca13fb600080b1015e44f4348878d21da02547f68c33180e2dec61582531ca637bc721877502ae054c1bd8e4f037a40dc6ea4fed800243b405880af227a1a443c68097012a065c026901f05ae30cc5bd8c2b0cf6447473b4d55a0ce3a2c2368e948cf339c40de8dd882e7013403140979b6e0aa47214001800206bc6aa8e05018202546f680670cf2065c02680971c72429c04f87b91186213405880af02e61a4434b87a91c69355633c80b1015e05cc34a85f3000206bc04b8095009a35546fe8e1300ce03047f68fef816202bc34a86df0dae188474c8fa708ca3a427f6c197013e1ef445a87f5015e1ed482891369aab19e405880af02e61a542f98001035e02540cb804d1aaa37a406090dd1fc2099401381d9086a1ed40358df89fc3407c6f78e0983be1ed26aac679016202bc0b986950be600040d78197009a019c6aa8e0922a21ed423784732269382605781d903be455a6aac0670cf202c405781730d2a17cc0cb804d0dbe1b5c060862107d23e9c6aa81d9000a077c13290b708de405a6aac7b508d22bc62378e8c9253027c7f082d88fa30d645cf4679816202bc0b98691000206ec33c82b3054e0ab4721822d1ca919e605880af02e61a4400081bb1c5a0abc1548e291c5608b6171826082e700040dd8173036f06dc15a82b71c5906de71e82b31ced05ce33c8001035e06ec04b8095032e02bc02681731c7a380470a8e771d563f4c033809f0f72230c3d181b71ca609940f3828b1c4d06de04a8e0100ce065c0268fd3013e1eec46287fd0fa602c4051835903be095c1338fd902b2057400785411d2a3e9c2188e8b086e163c75041738cf200040dd8097012a05cc71c8e711bfa06dc7278359045a11c423a838f8fa23a42116c1b71c9e077c04a8dfd00ce065c058804d013e1eec3de88c5116a1ff441c825d0c763a447d384351d0e0e5c82441b7812a37f40338197016202bc0268265004e079c21a8e251d2200c4238901682e719e400081bb032e013423b81b702e608b4033809f0f7a22d441c838f125238b4719877515e124a649481bb015e076480982650eea3924578c541181524a623b8197009a019c04f87bf113a21d43dc88c3100a06ec3da8609125217cc23b8197016202bc0548e691cce390c72a854104ca09840138267080e0b5426786730b0d24a63ba806708ee302c8ad85411cb108b600081bb08ee02540cb80af1bda37cc6f88def0eea099449481d922b505ce0db8477012a065c03481731bda37c40ef915a836f11dc33c8095032e02c402681b7049e2bc480f8def21a2027c31d8fa7086a1ef4846822d1bed2bc604a8197015e013488b8d9100ca00b480b41b788ee19e400081af032e0134033809f0f72230c3d18173036e0a2c89341b788ee19e40cb804d00ce027c3de88b5107205cc1c787bf113a21d43dc88c30f461eb400081bb015e35543ba8af10a823924130911704ce06dc6d24d5580ce02bc7218261222e099c0db8d9e95e319e400081af032e16142d08e4b012a02bc3ab8755222e0a0c0c889b902de0a2c6ca438f816202bc0268417086a009c1cb82651c52412485b41738cf202c400081bb035e11dc0cb804d00ce027c3dd88c50fa61ff442087bf113a20ac0b98435072e3e9c3de88b510720e3c70290491c190e3e00081af016206ec23b8197009a019c04f87bb118a1f4c3fe88410f7e22744158173086210dc3dc88c3109a0ccc73585a1091105ce0338477032e1cdc1c783331c5a404c6af8e690a82)))) (q (q (ReplayFast.packedGroup 6 0x43b480f8197009a027c3dc87bd118622d43d187cb21f205bc896915b09c236b483c90191c4944b60268d8f20f237461158dd0a1f3065c02690051b9e368627081208ceb05ac3d9905f06f20e0c04a800121da407c0cb804d1c8639dc70582b102da05bc04f8dc11b3e1eec83c8fd7118a3874133878b0ffa19d23d9d05f06f20e0c04a800121da407c0cb804d21ee027c3dd87bd0f7e231445a889d0fa61ff441c88751c061ecc0d781b32132368487c815922be003406b80db04ae36cc133823f21a637441398d8ea1f306cc0d7800121da0254058804d223a0d6487c8dd51c9e39242708435072e0fb284cd01f225a2e9c0b080db213144b688e83591baa393c3ba84e10b0d36860b58095000243b480f905f032e01341bc90f7013e380c3d981b3035e1ef445a88390f7623143fe87d30706054c8af8da1228a08fc896915704ce095c89581dd1ba1455e05880a30eaa1d4c042808b0036011421a8456a25b1b8436b83e90a0a44b46d8866f1b1d451637086d707d214140368175225a372c3378db29b43065c000809521da407c1c1905f06f243dc026809f1c061ecc0d781b322be45143de88b510721eec46287fd01621d543a9823f22c6455c8ae91592256099c7eb8da122ab455422e512b812a0004876901f04ae096c0ee8e271c4a18ec8955163815e00041c1837921da08fc05187570ea21d4c036829f0d5a0ba28afc6e10dae0fa42828e531baa19bc7274e0386f202540589123086a43cc1d58df48f67025400090ed203e417c0cb804d06f243dc04f87b911861f8c3d991130f66025400090ed203e417c0cb804d06f243dc04f87bb118a1ff43e983591c060562889d1131c0d454621b8430a03701140424d8d9c0e05b46de47b38f66025400090ed203e417c0cb804d06f243dc04f87bb118a1ff43e98d8d06b20584701c00d04ae099c80d4d8d82d6025400090ed203e417c0cb804d06f243dc04f87b911861e8c1c18e0702de366483c822b1c311ece0b58095000243b480f905f032e01341bc90f7013e1eec46287fd07060b3c0a991511c06457c00280311b1a38646ca87b304ad458621b8488a2bf025400090ed203e417c0cb804d06f243dc80b515d9baa363c6e88fd71d4f0774753515b809a0482701c16f1c0e380c0ee827304ad456605880a30862021c6d285411b59455e00090ed06f243dc82f8095203e065c0248041228a36828aac3ab0869454611f8000a29f137c7b8501b812a0004876901f20be065c026837921ee027c3dd88c50fa61ee446187a30706028c11f805f000600b401881591c06406c6ca5145809a44de04f87b911861e8c5715135809a00ac02f512d9bc637246d680db02ea0562894c1e303c2449e32c8f70a24b1b842b786d707d214145d38b9d0a8213846ef5123800243b404a911b849e434470051198c76109a889c197038d26e63ba8541137143e60cb81af0366375472784e10eea15042c350f7855e4512879c7b911861e8c0268ae2a0cf2b8c6fa505f86f2404623a84671d410de61f480b106f211b42338e8d11ef10d41c0c3ab081d0de647b80b1015e1a4434b86950be6025400090ed203e065c026903720be40441bc83f107de13841cb839f086a377c0d78e0e86f3407c0cb80b1107220ec45a889d0f7a1f3404f82af1c0e37bc72581af0916375421b80db09c210c40938e4907020de42a08ba6a02301340588197000243b404a901f015e1a542f988f7206e1a4434b90670366393c8088e98a0cf417c02680b1032e00048768095203e02bc34a85f311ee40dc34886971c0e3844808c2af091e027c2cc87c32232404282fc04d0162065c00090ed012a407c05786950be623dc81b86910d2e419c82f848f0b32404441c883b116a22743de87cd013e0abc6f78e4f037a16346ea90e9899e436e06d8120a02301341f883ef099e0e7c2c69010a0bf23dc05880af0d2a17cc04a800121da407c0cb905ea0cf01340588197000243b404a901f015e1a542f988f7206e1a4434b87a920bf392c15784e2a06f214442988b5105a20e43e183ef013e0e5c1cf82af1fa710d47244de98b42444a47bc0b1015e1a542f9800107d20254876901f032e1d5436b87510dc223dc1278df31bde37ec0d881bb037e37a42d985051b9a37f42d084e109c609545cc48f7816202bc34a85f3032e013447b9005206e382c0d78dd901b63f4a81bc197009a06c40dd8dcf01b613840318a370241401689c8e710362384a47bc0b1015e1a4434b86950be6065c02688f70ade06fc33c8e6b01b640141f788351076230c44e884d0f9a123c6658120a00b001c00890da91ef02c405786950be6013447b80630f46230c41a83ef073e404247bc0b1015e1a4434b86950be6065c02690370376401406d88f6a06f02c473585a1091e214445a883907de40c61cb839f21e5401605880af0d221a5c0268de10b42123c7f6c063215e214247bc04d1fa50e0e0008095032e02c4057804d070637c447b8e55037606fc3c68dd71cba1a548a580db0be6395c2398fd389c243e409048f7870602c405787510ea623dc80290bf1cc523de00090ed070638fc15780951be20d646ae901f032e02c4057804d0e6e027c3dd88c50fa61ff442088f71cae3e9c72c8e612296398c31d8bc11746097412d84230ee214ec2a1800d03c6078432c81591f4b) (q (ReplayFast.packedGroup 6 0x385473b8fd906b2099c0b0800d04ad07267218e4f1ca607063ba8c0a813b053c04a800121da407c0cb80b1015e013404e81af036206cc33a905f06f237241ac809f0f761efc462889d0fa61ff4420882b038207247d3838721e6442c06d8158a2170d6487c8af51d2143e62aa83590e6e18ec2a085431cc22f0412d825d0846359c3b8836f225143ce6f185411bbd0e1e75585411fa10726876837906b23a2c7438ddd0eea0cac1c441c1812a0004876901f015e02c40a7809d0362417c0cb804d0366372404f87b911862134348914b0d2e3a1c742854109164544741409d829e00040cb80b1015e07040df81bd013a417c0e490f30fca3e9c8a590e106b2439c4718386a1cf379c2388dde91c7013487347e5837a06fc0a78095000243b480f8197009a38346ee88e301b61f92879d0ed1c8e452c800505fa0be0abc1588e67229639da82fd0ed1c86391c8a590f6839302740e081bd037e053c04a800121da407c0cb80b1015e013404f87bb118a1f4c3fe88e31f4e452c7eb81c902b2003406d825d2042379a0e4c1c1013a3f5c3de88b50f961ee446187e3037e15bc0cb815706b207247054fd78f72230c3f1800121da444a471cddd1c8e399c06d910a813b054c471809d1ff23f5c1c3c3871c293f5e00090ed029e400404e815302d60e0c04a901f009a05b40b7905f08d611c484e8dc51b4a41e47eb8e2104ce00c40ee82570ffe22d43d3805ca0bf3df47e8478f916a1e3a800d0b708e2394a7fcc14f0706025400090ed203e02c4057804d2296391c7538ff90ffd238e0e081bd037e000487688e32002414e87b9158a00307040df81bd11c6054c0b5814f0706025400090ed203e065c051804d013e1ee43dd87bd1186231445a87e30fa61ff442087cb1fda3a9c7d390011c2a44e47078e610c76108c12d843700de099c0458d92a00305440a9816b037a0e0c04a800121da407c0cb816d02de40048ad84cf0b1a16640e550019b66363c83c915c9d4f05ac706816d02de370c6d190791fae3a9c70f4fed812a0004876901f032e013404f87bd116a1f2c6ea90532211238e0b5814f0706025400090ed203e065c05880af229638346ee8e471cce05bc15787b39b4641e480c8e1e8383053c04a800121da407c0cb804d06f237243d981c10cfa0024158809f0f7a22d43e588e31446378a471c8e3000243b40a78379012a1ecc0e0867d00120ac46e4901f032e15047f68fa71c1e40046ef4fed829e025400090ed203e065c70690011bb9238e04a800121da407c0a78dc9032e01341bc87b3038219f400482b1013e1eec46287fd02d6054c7f688e31d0d3fb60a9816b012a0004876901f0706053c6e48197009a0de43d981c10cfa0024158809f0f7a22d43e588390f7623143fe85411fda3e9c7078ddf02da05bc6e28da520f23f5c133912a9fdb05440a981970eaa1d446ee915b0ae215ec2d98bac8cfb00040a78dc9009a3fb433e47b38002053c6e490ed06f2025480f8197009a06ec33a8359055e027c3d987bb118a1f4c0ac8003012a0004876901f032e380e02690169b9302c40578dc922623a1c8a6900e9b93452c74384691d091ece0b5800121da053c1bc81bb0cea0abc1ac8095203e065c026809f0f721eec3df88c3118a227442687fd105619f43d98e871d56238e7098fa702da05bc7488dc91b5a18ec7eb826704b51ece33a82af06b2150457a8fd08cfb053c00080b1015e1a448a586971d0e38343d48e848ceb399c7388fa70a8239a21bcd0b70a82393a0a7c095000243b480f8197009a0de482f814f1c0237bc70182b1013d053e3d98379000243b433e814f0cea2e8c47181bf1c8639dc8a28cb98c7639a2471c67d029e19d45d18ba711c60de41f480950dbe1b5c0e080090cee186c5d046758cfa053c47187b3032e013433a8cb9037e44e48738dd8997319f4471905f06f2025400090ed203e065c02681c1001232e404f82b122ae376e06d8dd4997319d433e90f301b6376a33ac67d11c6417c1bc81510cea06fc8ab90f88cfb238c3d9837907d2000487686d70dc2070c0d881b3200a390c73b91451bb214142708e690c76150465c414f829e238c3d9905f06f2025400090ed203e065c026916322ce027c8af83e90dae1b8428281c10cfa00228b3c095000243b480f8197009a1ee43dd88c3118a1e8c3e9815b22cb000c02e5163829e238c3d9905f06f2025400090ed203e065c026815721e6027c8ab915f837e456672182b11ced455e00090ed012a065c058804d038200241588dd51c9e13842a0915b1c921f3421a889d072e20ec1f650f38f66065c3dc87bd118622d43f187cb21e615bc0df9139039319e40e4915aa1e71ef445a87cb11c602540cb804d0382376c511ca232211376e47180b11bc615046ef843521e60eac6ed48e38f66417c1bc8095000243b480f8197009a04740dd86791c8639dc158809f0f762314420914511c639a28a2c095000243b480f905f032e01343d983791cee390c158809f01623f7621a90f3075639920a7c7b306f20fa404a800121da407c02686d70dc2054c0a79145038606bc0d881b3200a37642828e431cee13841588cb90c763f728a2c675037e0de433a800903760fa400090ed0dae1b8428290f90cfb0ac46ea8e4f09c232e433e8cbea1f319d40dd8383000205ac3d9905f012a) (ReplayFast.packedGroup 6 0x314234809f0f721eec3de88c3118a22d43d1884d0fa61ff441c87f502b23fb434886950d2e17cc86c8e83229638cc19881df045d3fb674680c5014e40647f6825682db15040d28067070e05b423e80210869430602a815700021d543a8875302da0abc860847d086210d405a869107563f5e7eb8460a18315040d28067009a3a340628469013e1ee43de88c3116a213441c87f521821a4434a86970be64364741914b20a238ca86cc469018a0134247857107e1430603385411d1a03140d2804d08d2027c3dd88c50ffa1f4c3dc88c3109a1e8c053901904ae3fb48b28158a0330134002805e9fdb05ac3aa875304ce3fb4042808b008a115a7f6ce8d08d21d543a9845d1b4a01bc5c58575091105b62a081a500ce0e1c753816d216d0e1e7468469029d055e0aa8157070e40641658fed1ce140660008fed1ffb0e447384ff98d2e0b627ecc5411fa700042c7c3911cd10e1e1c380671fa611f42188435086e0e5c7ec82a3059639ac2c786749fb31d4c7e9847d08621d5421a83ab08c200847ec4fd3870e150400090d71cd10e1e2a08359070e007c01080ab015a09947e94fed80ce0d6472790ed058a3a9c1328e391d2207640f382b31c4a00c474c804d018a11943da809f0be61eec34a88c509021e2c8608e869bb73a342348dda9fb300043a88691016a3f5e06786b69bb700040268e691d1a0b2c062839506460ce471982ad13fb077c4fe809e870f15040aa806706b20e1c1bc90ed058a09940ec8ddb1d4f0b1413280271c3311f421a4ddb809a3a0c7468e330902031423482b31b931a5465cc5f30f690e1e1ac815502db05b4239854100ce00043aa8753029e11f42188435086e009c1cb83ab08c20e1c06687e5016a0b14725414f809a392474690ed058a03140a7416d88e6150403380010eaa1d4c0b6847d086210d421b8027072e0eac23083870fca392c471c2c504c91f96033858f818a163a1c3c2a3055202d413280cf1c7d05b60268e0f1c92030487682c5029f099471981e7056602767108095813e00c47ef4001812a02740628dfb013a031400080b1015e053c0d881b302da42741c390230fca238c7388e911d560d6447c48e38fca0e1c04e80c502da42740a781b111c62e8c5d38dc90eea32e26e4c0af0162000404e80c502da408c75048e3829e06c404e80c50fca0d6473547e58002027406287d5a1da392a1c3c16d013a031484e8e8d02da053c0d980af0162000404e80c520460e1c8768379036219d43d5c3590c762de233eceab09c2379a1c1c6e10dae0fa42828e431baa393c72984e10eea32fa0b6c6e1029e06cc36b81af07d214140d8809d018a000487687ab1c9605b47358e9906b213845cb416d829e027405881b307d2031405c8e991b4e15047468431089e103a0a7d153013b000404a80b1015e053c04e8df71f4e452c891409d829e025400090ed203e065c05880af009a02740b681af036206cc82f8dc9013e1eec3df88c5113a1f4c3fe884110ea19f48a5838302b61f546ed43838cfa3e9c39b87e50706288c06d816106d20d641ad8d5f1ce239a431d9119084a341c00883a5074e15843b7912704b10e0e6f383831ced1f9639b8d5b1c8642dc6ea8e4f1ca6036c3ba81611a0e0da426e467d9bba391c733838381b607261ac816082db02740a78095000243b480f8197016202bc026816d037e06f482f81c907061f947d3867d0faa1f4c46287bb013e439c8708359174e2e8c471867b1c291f560ad815d01b60d646ec467d815e02c4000814f037e417c04a90ed203e065c02690011fae027a1c1c1c902da06f40df809d029e025400090ed203e065c026867d070638647d390e721c2036c1ac8ba71746058433d87d5116a1f2c86c91089c333a2c6aa87b388d642721c1c67d039202bc0588001029e05b40df905f037a02741c1809521da407c0cb80a3009a027c3dc87bb118623143d187d30ffa21047ec87b31f4e288c06d816106b239a48899118944737646ef8e6122311ece73383591d4d19f60e480af016200040a7816d037e417c0de90ed20023fb20e4c0af016200040a7816d037e417c876914b1c8e1f9473383591ff105b604e814f012a0004876901f032e02c4057804d0cfa05b482f81bb00120ac46ea8ffd0392056c3ea88b50f96288a0e4c00121da05b433e80af0162053c82f80090562381c0dd8dd50706065c026816b02de366483c8e190062016c3d188c30f8e288a0b6c67d00020e0c0a78dc9013a0254876901f032e013404f87bb118a1f4c420816d037600240e4815b001e036c6ee8dd51f4e44646ef41c98f663e9c1c181c9012a0004876901f032e013404f87bb118a21043dc88c30f46027480c8e0f2252446280ccfa702d6025400090ed203e065c026809f0f76231442087b911861e8c04e838302de44b489491191b4a41e480c8e20a2530134889c00700b91ece0b5814f0706025400090ed203e065c7068ddd02de1eca0e4c16b012a0004876901f032e381c6ea816f1b3241e480c8e1882db1eec46288410ffa1f4c80f819702da05740ad800f03920d647338e771f4e446473441c98f7e227443a8e431c0e393c72987750b0a1684725416d832e028c0b581c91fb2444c7338e0b1f4e05b40b78e691b82367c31d8041084a10dc043511386b23a9c5d38ba31f4e442e3ba91489fb3))) (q (ReplayFast.packedGroup 6 0x2114004816d00023ff43f28391036d1f961328027086610dc13082670dae3e9c36f862522620694033804d0ea21d4c04f87b911861eb4426912321ea113c88b80830d66274c2ba87e520d612344e4ce350c123a123f2c66d0ce641b40a989c88013002473b4791908a05b47d3815722620694033804d1ca638a472182b50fca3ff43c891128fcb055c7298e29056a0de40b680b3086210d421b83970fc9444e3fa82b500020e5419190b2908b05b442280b3054610c421a8437072e44ac8769112a25705b442280b3086a009c151912b0572098c89b80c3018a396a89bc1570dae05b47d386df0c4a10d41d5843122620694033804d013e1ee446187a3225a1dd44e9c7550ea21d4c23086b30106274c0a98bc1177619ac5e2512d809a2b8c740512b82da21140598435072e10c421b82a322270de43f2c7e51c9521160b681571ffa211487683790a7214fc728d0ed1ca61dd472886079f4e1d443a986ad0c0d3946876913100ce069402690f7013e1f0443b889f0f7a22d441c8e530eea356c39b835706a20e8c343c5f91ca10e8e34383a30d093ff606180b9018a392c72d91171b4d21160ab8377036e1b5c0b68fa70dbe189489881a500ce01343a88753013e1ee446187ad108a1dd47fe826104ca099c0138433086e444c0a98bc1177619ac5e286b3222e43d4891c02d00e9444e21b8267009a027c3dc88c30f5a1b5c36f86250ea21d4c03b90f5222e020c35989d393ae274c33589cea1eb365c6d190c18c12138a7fec77502ae44c403381a506ee06dc026809f0f8221dc44f87bd116a20e436b816d1f4e1b7c31285390a7e1cdc1bc8d5b1c5218246a08bbb0d0a0d5c1a883a38c8e013489283f10746453a422c0670002394c130826504ce009c0f384331c4e10dc422803100ea36c273fc3290711358e2fd8e928c0f2f0436f86d7178a19ac301c61b17750cce74a86df0dae180a0b6c1570a8214e429f9131034a019c0268e8d018a05b4151809f0f7e227441583331c92181c73482c7057a38cc7ff8e588c0f15047468e950ea21d4c1ac87750c0e0aec86046078a8239fc74a46038c4a424c5dd4333a262019c0d28e8d018a0134151809f0f8221dc44f8e951ac61cdc3a88753058643b415c8e691c661acc72c87750d3e1a0c5e2868505ae0d5c1a886070c0619347b8416d8a823a3406281571d2a44c40d28067000201340b6809d1c920ac404f87bd0f7e22d444e87cb0fea20ac19980571ffa39a41ca832321e93ff67468e950ea21d4c1ac8775016a3ff406890c18d66396434f8bc49ffb3a343aa87510b66383c5d6c5a117590cce15880011c660ccc734839506464302199c2b1034a0cca0b6c5411d1a03140ab8e95226206940338001009a12141f4816d1c920ac404f87bd116a1f2c3fa8ffd0cea0e5419190c121ea38ca860c04d01313ff62a08e951d1a1d443a983590eea1ab45e2869b1d2539fe1ac81a505621dd41c485411c130ca4719416d82ae150474a9131034a019c04ec04d21da099471981e7056a02720abc16d02ae3e9c23e8431086a3a1c21b8397075639fc0198e9900ce013406284671c120a8c1658e710346405a704c467018a1a4434a86970be6122c7bd9124865f17fc754426f818611b4271415782da3a4429d85431ace055c033804d0e6e3a6406284651c1202cc15182bf05920b2c1628e5d1c7239c472781df03461ed404f85f30f761ef434688c5116a1a5c3fe87f505ae097404c826f04d618f41974e0982da3a6400090c12246393c70481a31ff9382634a85f302da3a4423280c500ce000402691271ce20e54889904d1d0e452c71c82ad1c114136232804d2099449e34a85f308ca0314033804d055e027c3dd87bd118a22d43e987fd10721fd473091251d0e452c8288e38a24b01341f751238d2200043a8875304c2099400f80b505ca1ada860c16d1d223a6400090c11ff9444e1918e9108ca0314033804d107220ec45a889d0f7a1f3404f82ad1c7243d619c910921e543060b684811d0e0e7c0538465018a055c033804d0346389472782af013e1ee43dd87bd1186231445a884d0ffa20e41f785f30d1e1a5c2458437083610e421f825b1cfe36b47f6c26720dd389602690ed04ca38e40f382b3012a38926edc04d08e61e446ed4fd3818602e46cd4ddb809a43d25ccc26b1ee105b65cc82cb054602cc2a0816d0cea39a47358431086a10dc1cb87e482db2e6416482bf054602cc29c853f0a8206940ab8067009a05b46ed8fa7086210d421b839707563f4c2f9868d0d2e3fb472d8e851cfa030c23991369fdb0694033804d018a11a47ecc09f0f72230c7ebc84d09153f4e0d280671fa6396c74280c308e6138a7e9c1a500ce013406284690fca38247184ddb809a1cdc6b18e8d1cb238cc062846903be027c3da87b90f761ef42f988c3118a22d434688050ffa1fd434b82d504ba089c326826b0b7e0cba5ccc0010eaa1d443a98b990d22376c2188fd70869376e7f68fd89733055c7f68fd30a82069403380010eaa1b5c3a886e108c6120423e8e831cd2376c74683950a0a43cc89280c50646036c2708575214a2e6415285b3201239627e9c54100023f4c75390198722390a7f6c0010eaa1d443a98fed08fa10c421a86911faf00841d58fd701693fb60b682af218215040d2815700ce01348798e8d01b6) (q (ReplayFast.packedGroup 6 0x3a2c83b847f1bce389e2cb80db0662133c8524af5873e000402683ed00be133c01680310b2e36c471380b320b124d63dc88c30f460a2c49a4ae38346019c00084830b26166457190ed0592452c3488e471ffa1a5c57a8835118621342478e4a95c7000424181a315c639fc7178ffd20ee376c714900d9baa3f561988fd49ffb3f1c74184651d093f1e23684671d1939fe15482b31c5538be0008ae30906068c033804d013e1ef445a88390fea2bd47178e47175a0b146b44e2f8906165c26781a300ce41dc6ed8e29059a37526edc7510ea60b1485f4bad809a38c472382c504ca07641144af58002120c2cb84cf009a40340a74ae3890627f62cb85930eaa1b7c36b8751057e1a5431080590da313b42db838581a202d2166c0db02db0cc4852415782ae05b41668fa71d0e0e1436887911ce227f40cc8e132012413a4feceab056211d40338001009a027c3de88b50f9627f471c82c7072a0c8c19c91091bc527f6158847500ce01340ef89298c121ed23c8c6d100ce068c1ac87908fcb1d443a9869f0d662f1433b8bbc8f233e9c7558e8708ea0ac4026809f0f72230c3de88b510721eec46287fd109a3a643c891250bf23aa23c8c2b1072e0044219825d086e181c336848a870b055c0b68eab059a3e9c743847500ce393c8768e39056a18243f283851ce2068c3c847e582da393c0618ffd057239723c8cfa709c63a1a166c16d059a1b460628e988d3b17e45da46838c4a10663048bb487130ae488b42cd82ae05b47558e9108e2019c0a58001009a0b3473883851c9e0ac41c48e39058e0e541918339204e40fc879438982ae05b475583851c9e0ac482780670002013415e9009072a384c191819913f90e16000900a859b055c0b68eab08e2019c02681a3056e027c3dd88c50fa61ff442082cd21da393c31d835921f209740068158859b055c0b68eab08e2019c0d1804d056e027c3dd88c50ffa38e41668e4f0c760d640ef825c859b05b40ab8eab08e2019c0d1804d056e027c1668e5d070a1a747544385856e24a2166c7bb118a1e2c3dc88c30f5a05b4033804d0572445c13082651b5a099c0ec802d0587448c038841902a30544009416d82ae05b416182cd070a0e2406080c51cd621143c643898586055c0b682cd070a00241589131034a019c026809f0f721ef43e088c3116a21dc4268839113e0e243c68e550cea39ac29fc7910d3e14e4341438982ae44c403381a5058605b4166838500120ac4026809f0f7a22d43e588390f72230c426800105760e2429f8e6b072a0c8c19c91091bc114fe7d387550ea243d45e08bad0a7301341d1866b0da10e8e02683a28713000415d8067034a0ac429c853f06b60d4c1c482bb1f4e00043f2804d013e1ee4461884d0f7a22d441c82bb15c6138c30286010d321b46247848b0ae210dc1f6839708651a6636886d70e6e1d4433586991ee21bb43788d4d1f8e32b2571c00121ea0e261c88e6a870b069403383591f4e0e140628ea10eea0e240628fa71d0a180e2fc8e9e870b0abc898804d013e1efc44e882b15ea0e121d1d12507e20e5c2b8916108650e1689882af009a027c3df889d10561ef445a88390f72230c4268fa71d163a843c8838487131b7c36b8602859b0b0c0b6815707120b341d180c3018a39ac15e8e5a8747055c0b682c307120b3400480b3086a0eac1cb82a31f4e44c40d28067009a027c3dc87bd118622d43d1883907460af48358ddb0c122b8c71743a382ae00240268675209238b2166c0b3086a0e5c15186d71f4e1b7c312824d22620694033804d06ee0d6416683a3013e031484e8ea10eea2eec3048e3487470a8c36b86df0c4a06941d1877517762f0433582df17890e8e3df889d10561ef445a88392262013471e8e8b1cfe15ec1f6438987120e8c847c0c1018603147358e5b108b402470843a38586055c1c48009056205b47d39131034a019c026809f0f721ef446188b5109a1fd41d1906b222621148988067034a0024158804d013e1ef445a87f5211e1824828508f8ea21d4c35980090562019c0268e2b0d3e423c6a551138fea20e43c88844a0d7399c7188fff1cad0e8e0ab913100ce0694161838900120ac4026809f0f7a22d43fa88390f72230c42686d702da3e9c36f86250eaa1d4483590f507462eec5e0866b22262eb673390091c1a16cc5d651138c121ea471690091c090e8e03381a50562013404f85390a7e0d6c1a983a31ced43d67d380010f221f92835c8451d090e8e00083a30fc939de0008b9d872238b21d1c7c110ee227c3de88b50fea20e41588001009a1cdc0ef8609074608bc6af89c986460e52422c2b10002013471a8e6b03be18241ca8323045d1f961c88e668713055c36b816d1f4e1b7c31282c3034a019c1ac82af0fca1dd45dd8389018a27221c4c7752262013404f87b90f7e230c44e884d105621141c449d38756033c23048458eea1b5c7d386df0c4a2eec89889d30c12211471a49d3865238c2422cbc10cd6182424787a90ae238148178b9c8fcb1f940628ea08fcb38f41579131009a027c3dc87bd0f7e230c45a889d109a20e44158fa71d1644c473f8ea10f2301342bd857507da12241cb843708650b0e0008845058643b48018e428587055c42280092262069403387910fca0a8c16182b90cea38b472a86090186138a3f2c79102ae) (ReplayFast.packedGroup 6 0x31472d83c506b202440af8491213a0b0a341c3310c0718ec57c42c382be0ddc2b786e30dae3a1474690811c4238d402c834906623e2457c863b1d41057e23f8e848123055c12d80c1017203146d380c31cb60f141ac80b700020fa4048859309220b0c2188e11089e057a248c057057602d2048c15708f60242161c3e9073a3a34750863b05850f166d383891c950e7636f86d7218d024612d80c50172030c0488157009a40447468e5b1b4e0e7c1c48e4b03c6231441b860307dd078e3e987fd1082078a161c3e90dbe1b5c3418e3484b7055c00082c3055e0d6412d841708f6164c7e390e9073a418c84e83c38ea21d4c23591171fa10e760ab847b086a0eac7d38e791ac200042c98599072e00842188437082e15bc03387371c621ecc3348f891cae42740ef8033009a017c3d187a50f4e230c46288b50fe21fec41988510452097412b83c3078a12442df864d04d61544313839c8f67105c3d950e99f8e055c000825b08f6164c16187510ea611d42338ea11cfa0b2483190be9cfb11ec21a83ab055e013471a8e7d0066017c3d188c30fe2444a831c435075600842188753057602d40678f869f8f096c0ab847b086a00042c98431086e0e5c2cb84cf05860abc03381a3009a027c3dc88c3109a1ef445a883921d21664244909c84b70b0c0d181570002096c2318fc720c63a0c83b913722723a542358e8ca2730b248a551379bbe0abc7ea8e32a0c70b0c12d8359083a2de27c4c6df0dae0afc34a86d10c41096e16182af0346055c0338001009a027c3dd87bd118a22d43e987fd10821f2c12d8f8903c63a0c83b847f20c6377a7c4c25b05860abc03381a3009a027c3de88b50f961ee4461884d100a0ddc0ab80011aa6165c2678dc9225641ac7c482cd1d0641dc6ef512b8002164c2cc82c90d221a5487c91429b9300046a98597099e013486d8dc8a1f30aec81186910d2e123a7c4c1570002354c2c985990b2e133c16182af00ce068c026809f0f7a22d43e587bb118a1ff43dc88c3109a0d642b7906b03be097420d82cd1b9232e434686971f1238868408de09973013465c4dc99d1641dc6f342cd8346019c1664d59809a37226a9c47f09063a2a12dc2c3055e019c0d1804d013e1eec46287d30ffa210471081e300ce068c026809f0f7a22d441c87b911861e8c89491250bf23a4a0f1c359055e068c03387370a8614ec730863b0846097412d8bc1086e196400681dd03c60784133877102b205ac1b7806f1ee2354c6ac90f580860232710c1570ea21d4c87c90f51c423a542419117859242fa87ac2c3055e019c0d1804d013e1ef445a87f521ea38cc889c329013143e616182af00ce068c026809f0f72230c4268157000243e415d8e211d2a120c34885930d2e3a34884c599091d388616182af00ce068c026809f0f7a22d441c87bb118a1ff43e987b9118621343d1835902ae00047308e211c3e0fb421b841b087e133c89a825b0b2e099c0538483011236c287cc3e902ae1b7c36b90f51d2a120c863c2bf218d43d616182af00ce068c026809f0f7a22d441c87bb118a1ff43e987b9118621341ac81571cc23884000804d1c3e0fb420d84cf04ba165c0ef84831c793886000804d1c4240462418ea09c3f01341f68ccb09110b0e0d1815700ce0b0c20b8e1f21ea3a9c80887b38f663f4287ac417216e38be2338e4a9c3f000423d8597099e10d41d58397004e3e9c1bb804d1c5e43b47538265036e0ae404f87b90f7a230c45a87a3107244b470f90e9809a0fb2717c00108f6164c2cc8435072e10c421b8417216e374441a88c3109a122472542c39c5e0b0c23584711d190b0e71782b70346055c0338001009a027c3de88b510721f2c16190ed1c921a1c723907708fe418c6ea4dd1800201347104687a1da392c343904c858738bc15b81a302ae389c0a882c302ae068c15b8067009a027c3de88b50f963744835c001009a38c483b847f1ba6418e8748596a093133c0904dd1856e013404f87bd116a1f2c3dc88c3100a0ddc00090490166165c2678e1f20ee41646e88feb9fd6098a6e8c7bd116a1fd43dc88c30f4601340ec81e7044e0cc46e85059809a44840928dd69c3f1ee446188050f46395c82c826704c6079c1458e1ea0b30adc168504980021d5c3aa87510ea609841328267003e079c150904908fe165c2c980b509da03342db50498f72230c40282b705a2395a161c2b700ce068c026809f0f7a22d43fa87b911861e8c1f4822b1c66424c831422b80ce013404f87bd116a20e4000839f058608ac0598e218b2e133c1f6422b8f72230c3d1804d04ca079c1158e1685870e7c026809f0f7a22d441c80010c120fcc2678597016609940ec87b482a3019c026809f02ae000415c8283071209841328267003e07640a886d105863a0a368c7550ea211fc2cb86d10b25365606885b685871eec462878b0f72230c3d68067009a387c6d1803105850546033804d013e1eec462878b0f72230c3d68d95006224a47198d97073e0542494c04d125136563dd88c50f161ee446187ad00ce01347108d95073e00b40a8c15100e1389e15b80670346013404f87bd116a20e40008e491c52409c723907708fe389c6ea50278c1241347254e2f82ae2b8c74a8f7d1ca643b471e8377036e068c0338001009a027c3dc87bd118622d43d1883915ea))))) (q (q (q (ReplayFast.packedGroup 6 0xd646c6415183460244033800f073e05841ac814e81230244847800102a2400c19c415185460ad40ab856f0f2e39dc0a88067000238d472d8e851c423e9c0d08e8d08e23ffc85a8e4a82a339dc0ab800102a2374273bc7970cd20ad40488e671cee3e9c8704797812200245e08339812239ac151c2b502ae00040a885930b2e02441519019001211ac19c878d1caa0aac3cb4339812205440ab80010b2e164c15a82a32032002423590ed099e019c3aa8751057640741ca900906460ce45c285b709da391c6ee82b1219d4076048815102ae00042cb8593056a0a8c80c800908d6417c3cb501980021b5c37082c92272399c1ca83391f8f146428042a382ae00040a88091054600242358e771ba2413a7bdc84d091d39de0db87969ba3164c2cb87550dc61b5c3a882bd20120e542db84ef0689365673390771bb2036c0d08d93813e40b409042a382a2055c3a887530856364c15190be9b27024415a8bc11cce1e5c7d384651cd12f0600090d68f2f0ad40ab80010122019c0268e6720ee37640d09014885700044fe42b582a2024415a842b0f2e20cc3c68e6a973b017400383ec90671d443a991168f2f10ac15a81510122055c033804d0f2e002423a86050ff620e445a87bd013e055436b83e90dbe18943a887531c6a1acc304880a8fcb0fa486447c3872e0e7c21a8e8c8f2f10ac1f48151012243241658e6a88570ad40ab800102a2164c2cc8597099e0244033804d08ce10ac876869900121e347218e5505621a7c247885110a622d441688390f860fc404f81550fc91a6616486988857119c15a8157000205442c985990b2e133c0488067009a2e1c00487fb0f2e055404f860108551e5e36b83e90dbe18944198796970f119c026869905460b2c1628e431c5a077c5c3903107d92e1e41a883d118621dc42687f9091e08a434b85f30d192e160a581992136382c4e4c33907290ad60a881570002165c2c982b50eaa1d4424885191b291a6623386910d2a1a5c2c7c5f30d310ad61f481510122055c033804d073a002423a858f056a181441c88b50f7a027c0cc884f108a382a427d0091cd5181623a83e90002165c267804d0c0a0e5c1cf843521260fc215ac2b51c69181623a8dd08b1f02441f48151073a002423a81570002164c2cc8597099e019c02686050856163c304884f1c5a0ac4804809f033238122c7c04d02a2055c0008597099e164c2cc809107d20e740048605085611d436b86df0c4a019c2c78796909f0fa48498609086a38a401390fe8f2f11d4836869987e23dec247442b88ea0fa43dc87bd118622d4426883909120fb41f88437072e10ac849460581220fa40a8839d001211d436b86df0c4a055c00085930b32165c2678067009a0e7c1f688351072230c45a884d0f7a123c244841b0586163e0aa809f05460ad473b42c38d2e2f04339880a82a302440ab847f09060b0c733904f000202cc048815708fe0b0c73383950646120c004846300ce01348048e0d0332054487683391c8e18146ee415182ae11fc16180911cce40247068199016600041ca83230906002423d846300ce013471882b502a2027c81590b2858702440ab8483058639ac8278001016602440ab82c31cd60e5419184830012118c033804d201238440cc858f21da0ce47258de10c0b0ac481f458f8586055c0488e6b201238440cc8483001211ec2318067009a38d415a860902a21ed40ef8e4a858702440ab8483001211ec231856f00ce013439b87510ea60b0c158858f0d661e5c3c68e691abe395429d863b0d3e2ef46a5815506a6027c3dc87bd118622d442688390916413421e8605211118063de88b510721ee4461884d009a0e7c82683ed0c12133c715858d0d3e44222c7c09102ae120c00482c3056211ec23180b300ce052c000804d0f2e163c734839520120ce4191909b207e377a2c7c58f0122055c2418009058611fc3a887530c762f043008bb50ce61ab45de46018dbe1b5c30d458f82ae11ec05980910002163c23180670122055c241800905860ac40268155013e1ef445a88390f72230c426835306b6150c29d839f209a0fb43008605099e16342cc848f0ce61a623cbc09102ae120c00482c3056211ec23f846300ce052c02686df0dae189442789c921261e5a4e4c15709061b5c23f86df0c4a024400480b3000218ec5da86091739213e04881570906002416182b108f6118c0598067000201340aa809f0f7a22d441c87f51cee077c304904d045e272473442c382ae120c04882c3109e43b43c68e42909f055c24187510ea60b0c3598091001211ec23f84630166052c36f86d70c4a1ecc13082670456055440588338c121f94715480ba0da2eda115c7fb00ce0134115880b1cb11fee15582b51c551ece0268e3f1c52182480e42c38166024400082c321da4062161c09102ae120c004847b08fe118c05980670002013436f86d70c4a1ecc2c787fb05860e247218e2920120ad481390bb0f310b0e0488d9f058640240cc8d928ff71d543a9806d087e11745c38b8b0cee2e123d9c09102ae118c0598067000205540a987b304b60b0c1c49018858702440ab8483001211ec2318d990586365a3d9c09102ae120c004847b08c6392471982c3856a054212dc02d073e10fc03987b10f5e22d44628839109e387a048c1570002096c05b80c30172) (q (ReplayFast.packedGroup 6 0x53c71680110122019c000804d1446165c2c9842b099e16640db80091b2a1b7c36b83e90546182431288351a0233ec461866d1ef5288e048806708fe120c23d8e67001239a4304839f209a109c41b84ed918a21020a7c0110002053c231846708d611944fe8fd0829f068c008809100ce000402687550ea2053c2cb8593099e27f40db809f0f761ef446288b50fa61ff442088390f960a8c5ce8dc920d601647d3907709da0b3451185b71b5a389a5cec0010b2e133c4fe80670346013404f87bd116a20e415187bb118a21043dc88c3109a1e8c2c985991d16122421b8b9d08623a0a5cec09100ce44a421f91191b460e2472342a3809a0ad20a7c1a300220244033804d08fe120c23d81b7013e1ee43dd87bd1186231445a884d108220e40a78e311c6638f41cf8dbb1c3d053e03381a3009a027c3dd88c510821ff43dc88c30f46120c23f847b0122053c74182a3225210820a7c0670346013404f87bb118a1f4c3dc88c30f46024473c80670346013404f90c1126900460488067009a053c0088e37173a39c47168e67034a01647d38e691d0206dc004809f0f721eec46188c50f46210489484269d03000415f86910d2a37442f98e43055a001271bc46908ca0e3a5cec011029e02440008e37036e2e7449d4dad85720e125cec0670346013404f87bb118a1f4c3dc88c30f46068c0488067009a2e746d68e7986b239168b281609b5b3e9c02c87bf113a21d43dd88c51082068c0488067000224d46d687750b0a167472282b9013a374421084871a15391685b8e4d0842102421c8e4492771b7c36b8e871d1618943ba8d01174e341c49d866b06b2342c7238e778572374271bc1a30122019c000804d073a0afc348869500b21a5c2f98dd11c6e38e471482af06b2027c5d387b907fe230c5cb884d0af2123a71bc1a300ce0acc002c04d013e1ee446187a300be00143da4dd184c20fae17280b48023053c0488067009a1cdc059846307d639c46af8e67034a3e9c2408e69036e002404f87b90f76230c46287ad0fa61ff44208427000e003c00883a5074e05840ad83691ba2390c1ad863b1a0e0964212876f0cb210ec7b84dd1871209846cf8267087e01d2213d1190842390c21f83891b3d0fae231814f0122019c02681a307d606dc04f8dd1084d36b67488e4f08420e2421f8dac9c4b1eec46287fd0fa6068c0338fd1126a39847124dd19f4e1eec462884101221d443a98b9d1c4a37443ba8d0707fa340433586ad1a1537460d18463016602440338dd09c4b1eec46288410fa6068c23180a70122019c7e8893508420d6421b8439087e05747408db102d6379602280869ba3389474891191c9d161e3ba8586973b1ee446187a32251109e05980910dbe1b5c7438e8b0c4a1dd45d38d071a020d643358e47045a342a1f5c1a308c602cc033847d09023a0c71882b3013e1ee43dd88c3118a1eb43e987fd10820a8c21080071cc2391c1c482611b46099c03a42a38566029c0338437087210fc73c8da30712011472391470111053e0488067009a1b7c36b83e908ce053c1ce81b70c4a0a8c7388e2d00120694304809f1a0233ec3dc87bd0cda230c45a884d1072123c2bc82b485470fa40a7839d036e119c04880670296000402686e30dae068c04f87bb0f7a1efc46288b5113a1f4c41c8875056a133c21380d107d610d40108025016a0ae4151909887d71ef445a88390f76231442086d707d21b7c31284670122019c1f59125173a424c30484211b77446421f8d979c520e246cb4b9d8f7a22d441c846701221b5c1f486df0c4a0fac8928e3d125317fc75743eb873e0fac7488e95107f1dd4680442788ce0fa41ce87bd116a20e43dd88c510821ee4461884d0f4602443e88427086210d421b8397091641f4892442788ce0fa40488067225244948498609084e38e4702866b0f511f463a887550b6602447558e15126a16843e842b587d20fb41f88397073e10d48498e94829f119c1f4809100ce013436f86d7029e39c471681a5056a00240db86250c12027c6808cfb0f721ef433688c3116a213441c848f0af20fc215ac4670122019c026847d1cd20e7c15a904d0f6f17fc73942b5906e20e446288b510821ef4210809f087e0ab40abcd9f0712390a0a7c46700ce01340d1814f036e027c3dc87bb0f7a230c46288b50f461f4c41c8157099e1edc15a813b00ba001c01791251b9618246dd42b5815a024400082b48f6f019c0d1804d013e1efc44e88750f7623143e980b30122052c84c867d1c4a099427081d91252374a0abc7bd116a20e43dc88c30f46119c0268b9c829f068c2338067009a055c0a787b7013e0acc71c84e109aa374c09e8e368f6f053c0ab847d08ce0fa43dd87bd118a22d43e9883902a244943cb813d0825053e23e81a30166119c033804d1b1a027c15782b3029e38a41cf838904c20fb46cb8267107e10fc3db91229b1b01343dd87bd118a22d43e9883902a20fb20abc47d0346119c0488067009a1d543a887530b66055c04f82af0566053c71c8e291c0a0e242d0845d1b2e10fc624415788fa02b423380910002013437186d70f761ef446288b50fa620e40a883ed224a133c0ab87978f2e17fc71c84e11ba51e5e75484e11bc90ce605682b58dc61b5c0abc15705470d0409c4157834602cc033802301a60384132816102b6) (ReplayFast.packedGroup 6 0x2441c283a586b22e9c3ba8ea0870b05343ea80108393019c39b847d1d1a39ac6b28e4b073e0abc1ac809f17462e9c3dd86350c7a1dcc46287d30ffa21040b0860502b9053600882bb00ae00040a681c903460e145c242558b2e3f1c2c941c9874e053400882bb00ae019c000804d0392417c04f87b90f7a230c45a8805109a1f2c12a83a50d0e39c43688e668d0f0aec87680570122000421e85970b26372483184e306b22e8c31d86d11d05138e267804d1c8e13dc86d8dd4887b3a1c7278eab1f4e0d6447c8e90874b44e48958e8684ab019c026814d00220aec0e4905f013e1eec46288410f72230c42690ed01221cdc12a843d1abe390c0048e671f4e0e947344255829a004415d8057000244e487c85a1070a38320e4c14d002243b404880670002013412a84e320a6027c3dd88c51082003c72180091ce2109c2c990631cd1003e3de88b510721eec46288410fa60044876809100ce000402686990b2e164c267906307da1a1c00781c88d3302440338eab1c9e1e442138e9089c70fa400882bb21da19ec2718e708cf7000402685970b26133c2cc869889c7393c89388f71d2109560a6801121da0244033804d04aa414c04f87bb118a210421e8e430012109c7ee8e68887b053400882bb00ae00041c287bf113a21d42b7801121da02443e88775174e16141ac85a11c0d09560a68011057643b402b809100ce000402686910d2e10f412a83851c1509562b782551bd110f600882bb029a1a542f986910d2e43b402b8001070a0fa4033804d087a19ec04f88f702a110f681b87a8829b004415d800107220532213c39f22310e9e008800105760e421c3cba7173e15e45cb414d829a0e1c0d181a508fe399a1c3c14d002243b41c390530122019c0268737013e1eec462884109c6357c7218e6700123e9c23f8e691ce20e9631d84271746341c21283a5074e0d6c1a9876f087610f47b844e3802243b41c3905300ce013404f87bf113a21d43dd88c50fa6053404887510ea6389426e84e306b22e8c5d3866d0d5a2e92271ce4f08fe391a26ed0ed00ce1cdc3ba8ba71a0e16141ac83510b42167485b8d5b09ba381c4398e4c829b0e1c00882bb21da02440338001009a138c0d18b85034a390c004847b1cd20e7c31d84271746210c0a688b504b626d43d38d9f030e425c6e044e3802243b41c390530122019c026809f09c61eec4628841126a39c4004847b1cd20e7c2134935802243b41c3905300ce013404f87bb118a1f4c3dc88c30f46138c0488e790fb343b4727847b0d0f1ef445a883921da24d43438e4889c70e1c03387d90012138c2fc8e728fb3019c026809f0f7623143e987b911861e8c1f4856f090a024473c87bf113a21d40088091126a1dd42c3858509b6166c7284387802243b40488067009a1cdc241847d090206941c38e671ac2391c7438e8306b20abc5d18ba7013e18d431e87730f7623143e987fd108205740b08e610c0b10842b0800d01be03747d28256834b068c0d28e70870f120c00890ed00ce013449d809f0c0a019c026893b013e11f4241801121da024412a867b070e0abc734839f00c6230c41a83ed09c213546ec813d1cd9018e0268062870f00448768067009a24ec04f80910906095433d847d0576390c1c3839f15e21a3c34b87d90b3a39340b987a3118620d41f684e110e704f46ea47d980ce0134247885110a6213445a882d11861e9c3ec887300be1614001837d02c109563aa8751038616842d9825495e301342f9904d13fb20d446180638f46018a49dc47d0906004415d90ed0122019c02687b90f76054446188c50be61e8c42687d30d1e44d434b848b091e24ec7388e791c9d24ee21b847d02a217cc34780a7127626e4734843f1272367a4dcc0911b1a0d642bc8ba6927710dc23e81510be61a3c05380671c860e1c21f8d9912730b8c044467b9c160abc70346059ce20abc7274255973e33cc676825506fa390a0a8c7bd116a20e43dd88c50fa6413489281511cd110ae15e82b580020e42008c001200e004204ed13b013d00460088e6b0022024400086e30dae027423182b513fa10ac7428fa720ee0d248738ea121520cc45a2867b168510ae23a8ea0856b118c15a91311d5611d4238900f12750ad6231839d1f4e2bc474c409d834600440338001009a027421589fd036e027c3de88b510721f2c15a860520d60274008842b0346019c026800113fa06dc04f87bd116a20e43e582b50c0a165c267856f059a388215ac0010b2e133c02682b51b9110ae04886df0dae11fc241901102be38d43128609180502760088e350346019c008842b173a024449c8fa71d4202741ac8ba322162e9a04ecfa707d2068c0338e99137242dc15c809c9373016400089b9016a0ae472549b982961d5c3aa80cf01a20f14708819102de26e26acc0590dbe1b5c1cb861d080d24e6008809100021b7c36b862512763a84304893919f62e8468083590eea19b47278e7719f92e76000839d057e1a4402c8dd11c6a392c15981df1ab110ae0d180110122019c026842b036e027c3dc88c30f463a647508775174e0d6472582830516388a511c4210c6a18f43b9856101be03747d2442b83460044033804d08fa12047468e351d0a0e7c159809f0f7a22d441c83ef029f17fc74f40118022053c231846708d611942158fd0829f))) (q (ReplayFast.packedGroup 6 0x1a7c3ba8d0a82a31b7c36b8e8b0c4a054206fc00f0ea21d4c06e86b300220244033804d1caa395c731844f03463e9c15b90ed1cb2027c71587bd116a1f2c11584271cba1dd406f832e884f00042cb84f7099e4162197c1a300ce013415b809f0f8221dc44f87bf113a21d43dd88c51082037404885870eea133c2c28685090e3564210422b801e43b471582b703460244033804d016611fc1328e5d03b21dd43da80df9a0e19ac68540dd97820044007809100ce013439b832f045643b44198097090611f424081a51ac23a0c7438e671c8e027c1ac87bb17462e9c46286350c7a1dcc3e987fd108239840b08421001a037c06e843b1732095a115c011065e0004213822b034606840d28e67084b40f46ec422b80220cbc213800f0122019c026822b1cce38b47d38ddb054e39a4721809f03be1eec65c88c50d2a1a343e98841014a1a5c16b826704da09a46cf8e1d00860224042843702d61094129815c845700441978067009a0aa404f87b90f76230c46287a30fa61a1c0078011065e0aa42138ddb0455109e033804d0166120c24081a51c62399c159809f0f721ef446188b5100a1fd421385f31ff21a3a213ce31009a41445d6432f801e019c3a887531caa395c0d184811bb644e471f8e2b1cfe077c65c80958d6e1a32008c00f01221b7c36b87510ea60fa404a86b300221e34450862502a20cbc715860900c741d467d4011801e1d443a980950d6600440488001009a018c876844f084e068c0d280090b2e164c34f8151099e16642c74427812a018c87690530122003c3a887530d66113c0088067009a027c3dc87bb1186231442688410c0a0024721869f084e122c8a88e688c0b025403190ed20a6019c026809f0f7623143e987b9118621343d18091001e1d443a986b3089e004400086050d0f0d6430046059ca61a7c685848f0eea16642c98e4e80c7003c3a88753012a1acc1f4809100ce013436f86d7036e1894031809f034600240a88e5480c71ee4461806282a31a7c19740958022003c3a88753012a0b2c85f4095801e00444198001012a068c0d285970b26133c2cc8b86812b003c033804d012a36dc80a4095801e02540a88e7f054e38b20a8c0950022019c026809f04563a9c1628d6902a108ae033804d013e1ee446188051c521f140024095801e395471f8ea7058a1812008c00f01221d443a9801121da02543c686b3089e08ac0d181a50012390c23d869f074339a431d8d0284570244007801121da02543c687510ea61acc227905300ce013439b809f0f721eec3de88c3118a22d43d1884d0fa620e4115860106b20d6c1a980091abe1a7c6858d03091e122c31c86310cee156489283f10e120e847b846018122019c0268e44889f44347318ba3174e0e963368ba484571d443a986b31c8638fc729869f1a16340c3ba86771c9e413423d8e48812b00440598001090602540d289c9204902560598001072202520e4ce5d09c2375a04ac47d0166003c033804d0ea21d4c04a8db70749025623e801121da02cc0078067009a1d443a98e431c7e0aa41d2401187d2003c04886df0dae1d443a980110d66189411581c903460024197869f012a3952197cd0b1a0619dc67e4095809a38ac04a860920c907260078011209e003c008822b03920934033804d013e0fa436b86df0c4a1d443a986b3089e0cbc71c8e2d1c7a11ec1ac86012126202a227c24d001e08ac048832f1c5a0e1471e432f80ce013404f87bb118a1f4c3dc88c30f4602440a5800500be18240018009223a0582115c1b70ff622820e4c7530eae003c059814b00220cbc130826503ce0a84133802707d2019c026809f0f721ef446188b50f46213441c81c9089e12141158af51d29113e2198437089e122c34f912c865f0fa436b86df0c4a1d443a986b30f66394a0e4ce2b2182398a008c0b30002120c00883910349004605980010722004204ac00101660e5419190451c5500462418067002238e473882b3065e0012008c47d0166003c033804d0392004413281e70c0a38b472a8e1d054e0252302c00f00ce01343a887531cfe0e9604f81510be61adc34741c988fa029c059800f00ce01346db809f0f72054446185f3109a1a3c34b848f091626e421b8e691caa10fc21c82d71b3e3fb4732401188fa029c059800f0122019c000804d1c7e390c71482a9013e00143dc87bb1b1a17cc46188c5099e138434787a3100a1f4c6ea869700be0b5419c802d005e099c6cc8fdb1b79003e000801100ae43b415d800f08c605340e4902322620e94004847102bd0e968988091000210f43688e8483930534231846d08e6057e74c8e8d20c6164a0a6c46308ce11ac2328e371fa2164c89c90631d05003e00882bb0002053400781a3109e2e12007c011057600041c8800f029a004415d90ed0122019c026815f2046417c04f87bd116a1f2c7358687074a392a0afc15f0392392c15a8e6b087a0e161ac8775174d0ad675081c989023a12007c01105760ad40a68011057643b4033804d03921814829809f1cd6003c033801121da0aec0a681c9070a181602686951c9617cc73587c3055e41720e4c14d002243b4033804d03920e9c829809f1cd61eec4628841029a0e9c00890ed0122019c3ec869908f640442138e8c874f120c74c41c9829a00448768091009a0724735814d070b) (q (ReplayFast.packedGroup 6 0x17cc0a682af00d2000c000804d1f12054471b809f0f72230c4268601000a38ca300c6970afa000c127841b0915057e15f857d09ba1a4434b86950be605341578069000601341f48467073a19ec0a8809f02be1ee43de88c3116a213441c90d909164544748457d8006000406080b9018a38446d38ff51bf51376001848302a2120423e8463029a0abc03482bf0002013404f87b90f7a230c45a87a30f96163c2be8dfb074e3f940b484dd1bc1163e0018001009a37dc0b480e3212e370a2bec003000201340af8df91d223f940b48ddf09bb034c6d043c58006120c0a8847d08c600040af8df91d2238cc0a7cfe502d2377c06983310d41053615f800300021d5c3aa83c5029e43b47258def029a05940b480e309ba1244271c0cf01a2065226ec0031bde3f946ea800102d2038c6de802f049e013423e8483090210947278473083f107c213c4e100bb01741f687d70f450b6600180011be60b64721414f878a0afc0018001029e0e7434a869100b20fa42f98dd1216e392c714806b08ca0acc36881510009053e1e282bf000611f42418481084e11cc21281510566053a1e2c0b9018a0f120a7c06b08c60afc001804d013e1ef445a883902be37ec1d3814f1fca412c6f04473800600046fb82d91c8d109e00180011bda0b647144425800600046fc8e4905b3411c0b4415f8006093c20d80b682a3069c0d58de31fca37f205bc06b009a003c04f85f30f721a3c46186971fad003e026806b0f324132001c0030186031472d800f000603140608844812338b400486df0dae1894733860919f5003e00080910006030c05c80c5001e1b7c36b8e5b1cd63a841e28359070a2e8c5d38e990c7619dc7468ba11f4e11ec0af8624801f000c06280b9018602dc04880011cb639ac1e282bf06b223fc05a848309020e9c00180c50182384404887550ea240bc1c380078a6216b2001c2d9178202440a8815b0006003c00390e100123e9c23a8e84874b43c47fb400f82a2000c2318007001e024400086e30dae39ac41983591c6a0e947428fa71d1a11bc710908106620d2457943a5801e000c2318833000e11b42398e8d1cfa3a620a8c003000e024400086e30dae0544898832f08ea11c480090ed071e3a147d3907706923fdc734432f8dc61b5c0048e5321da0d047fb42d98006001c750847508e242e20a8c003001e037c7218e2f216e105c2378ae31c9d037e2318dda8007003c001904f1782000e0038e6b00060544003800f01220d645d38ba30ea21d4c35983a51d41000e0a88007065e019c02680df001e000c8768097013e1ee446188050122394c04b8c05181619b416c4151800e0cbc033804d01be003c00190ed012e027c3dd88c50ffa1f4c3ea8e6b000e003c048806706b205840ae800d01ae05ac12b826704da09a46e38da71c4620cc0238063814e0212001c007065e019c0268151036e027c3dc87bb118623143d187d30006018c73541c1a15638f2031c007065e1a1a008c04d00b5000e0038e6b00c6001c1978067009a05440db809f0f7a22d43e5800f01221d443a980031c7a41ac0088e388007018c003832f00ce01340a881b7013e1ee4461880501be003c04887510ea607042128003084e341c335907a884f19cc16c400381be019c026809f0f72230c3d180028383018c0a880911ca642dc20b8e27038210f2212c09f0f72230c40287b503b23faa031c00702a2003c048806285af098c13382d680c71b5c36f83e90c4a1d443a98e350d663a84304806319f90e86026809f0f72230c4028cb90af90cbe0d18e6a82a3054400380911cd6056e1ac8b7082a3037c0038e351c9639ac15982c504c2068c30040df800e003c72d40118eea1abc68386df0dae342c335861d1a01001e00787510ea6001c231846708d611947e883c317821adc235846708ca3f4471b84630122000437186d70d220b1485b80111f4e41dc7348e330692377c06ec35906622bca008c46508ce11ac7e884630d1a1b7c36b8620800f003c06e904f001e1d443a980dd0d66004404880670002013406f8427000e43b482983a10346027c3de88b50f96054434f822b174a10f41ac84e30b2d054606e800721da414c033804d0122004400787510ea61acc06f83a10346027c3dd88c50fa61ee446187a302960cba003c42701be003c3a8875301ba1acc00880910002054400381a3034210940d2400781ba06dc033804d013e1ee4461880501be001c34f82d8800f03740db8067009a027c3dc88c30f46004406f80039fa2017c033804d013e1eec46288410fa602440158007000600b4210815b0b1e36c421b816b04ce0232213c0df001e1d443a980dd0d660044048842721da414c1d081a309b90e860048e671c861a7c7d383a089bb019c026809f0f7e227443a87bb118a1f4c3dc88c30f4643b400787510ea6037435980110122052c302847f087a137419746059d16391c34f83591749109e06f800f0ea21d4c06e86b3002202440a8847f034a024400880dd001e1d443a986b301be05447d381b70166019c0268427001239a434f8d0305ae18ec13382611c85109e048801101ba003c3a887530d66054423f80b3084e0984300c2670b1f019c227c04d1fc5109e033804d013e1eec46287d30f72230c3d1800f0ea21d4c06e86b3002202440a5843d04560cbe88e86008457) (ReplayFast.packedGroup 6 0x43fc001804d20a237ba239c14f00020a8c2cb84cf0b260fa40a681b70dae1b842398fe51f8d11ce1f48d55000601347008ded1bf20ad4304839f05060fcc6f5883d03b619c2151c6d7029a1b7c1f48625036e053c0018001009a05441518417086a00941cb81691c0237f484684750eea0fbc4a18839116a1ef42be809e85471b5c0a686df07d218940db814f0006093c00086e30dc2355415186011fca138c1a485050572109c03485870c76424c7488ddf0eea11ca2c3c00102d2034c7f2800302a2379c33e8e3d0662429426ec0c1017214e2151c14d07d235540018151036e053c1278001009a1b8c36b80c50b0e3f940b484e30692034c15c842709ba01a404f87bd116a20e43e582a30b1e13848104587818a0fa46aa80031c0237b46fc8609001d138e3ab875509c50ad6001911a829f000c127814f0b0e43b430382b51c9618ec85c4607816602b40a686011fca00040b480230c0a1b7c36b83e90c3518060018dfa8b0f000c0a7859b02a202cc0a68001036e161c6fd8fe502d2008c0698265213a15f42cc459b8166000c1278001202211ec6fd8e8d02d218ec01182651c95161e36b814d0dbe0fa4312814f00061b847508dfb1c6a3a643048fe50eea3784282847389c2336a213c6d70dbe0fa43128e4f09b6109a0a7c0b3015a053400180010dbe1b5c0a7847302a2166c87690f70b0e3f940b480230c0a18047d3861a8c030ff4242459b8006053c2398151029a06dc2cd4473816602b4001824f0002354c368847b08e618ec741459b818a118c0598001009a161c7f281690046034c1328599082e3e9c85b8e311bba01a419890288b33118c001824f009a1094034809f0f7a22d43e5858f0c7638cc0b68dde8b1f01346f3816d1c79109623180b3009a10947148dd500d60cc404f902d2161161e06284630166000c127804d1bee38047d390d11bf20a0c1c4826100d637ac6c88267013e00c421f907100e91616062846301660134007842509bf3714244c06902bf00bc80b414f8dae05340af8fe500ee02b4000816900461b7c1f480b30c36181203bc0b3000205a4011826501a63f94001824f0dc61b5c1a4807708f6053c1c1c1a71bce377c0e0c63b1ba9053e87b80c508c6000c127804d029e136c034809f0f7a22d43e581c1009a18246f3816d8662047a0a7c3e90dae1b7c31280c508c602cc026800f1d2a38cc2128ddf03be01a40b640779fca1b8c36b834907d21b7c31280b3000205a4011826521ee034c012816502d603142318003049e01343708151090a1414219843709ba053c1c18069013e1ee446187ad109a122c24485990b420e1c129807709be19ac29cce151fea36c226fcd010af232da26ec00302a20fa436b86df0c4a43dc0268eab1c9e38e46f180690c12077c0b6c3311f422d720a7d0f7018a000c127804d029e136c034809f0f721ef446188b5109a20e424485390ae2379c0b68e3c89b7394c3048e28829f0fa436b86df0c4a43dc062804d084e01a40a744279ca638a46ea877506622d720afc0c508c6000c127804d0e6e355c70082b702be43b480f8def21a218e4318847b02a237f404f87750f721ef43df88c3116a2274426883910ea14e430385850b0e0d3c1aa859b0747137c26d8f7082bf000c70082b707d20314231824f0dbe1b5c3128ded0c120e8c868847b1bfa057c41f43a3800601341c487891b21057e0018e011bda18241f486d70dbe189415b80c508c601340a884851bfa1dd44a1814f813e1ee43de88c3116a213441c83a2829b000c00087570eaa0afc2be814d1be605940b4801d01c6057c00188571be6437c026846308fa120c2408e691ce2399c1cf8426829b0afc00180010eae1d540a78601029e0afc000858f09ba0e740a680590da238da26ec2bf09ba1a420a6c2bf029e1a4434a85f3029a15f40018001009a1b8c36b839d00b21b446e881511fee0d247f28ded05663f822c7c2bf0d220fa41ce84dd80020b9c248414f829a15f400180010dae1b84231847d090612040a8858f029e37ec1d38e8d1fca05a40358de10a0a034c2708cbf172e0df426e458f8006120c0a8848108c615f415f804d08e601a4157809f0f72230c3d1858e829f000c2418151090211f4231814d0afa0afc00086d70dc2053c2128df91d2201a41578fe502d2377c28280d309c232fc5cb84dd86f642920a7c14f21da000c241815108c602b42be82bf0002013426e8fe502d2008c06986050be64134007883b055e22747278dd50f9a3682302c6e30dae0d0c11e44dd829e43b4001848302a2118c053857d057e37bc15780b7001e10dc21c843f0be637d46c8868f008a24e20a7c0030906054423e84630afa0afc00084dd1c6610946fc8e91056601a40a744dd8006120c0a88463057e000426e8fe502d2008c1328605055e19ee1598e288c0b0e7c035857d009a003c04f87bd116a20e43cb83ec89bb000c241815108c615f46f682b3001e107e2ff8dfe829b15f415f800300021d5c3aa814d1be605940b4801d01c6057c00188571be6437c127804d08c611f424184811cd239c420f8e66829b15f415f800300021d5c3aa84dd029a18066fd84e382ca05a400e80e302bf138c05a414d8afa137400180010eae1d540af814d227237dc0b281690922038c271414d8afa13741ce8fa700b2057c15f86910d2a)))) (q (q (ReplayFast.packedGroup 6 0x3c0918003000206dc02d8fe502ca02540d3819d02a237746e7847f03a6164a04ac123001e024c0db805b01823f941e2800f036e048c049805b0006093c04a824d013a11c420e832e813b43ac035800102d2034c0608fe5009a027c3de88b50f96027403583a0813b01346eb816d1c550256000816901a63f9426e858e80b7000c0008e01056a37c46fc8df71bda01ac238805b034e054483b8dcc80b7030c001824f009a027c3dc87bd118622d43d187f500b63734198809d044e19ac0ec82d680b7030c001805b01c242b46da405b80b2000c026828b00b637ac015803303ce00a41d48df48127003c0918003049e024c87682b51fca03041c182b5000205a407190f707d235540268095029e137c724414f800205a40698fe521ee000c127804d00d602dc04f87bd116a1f2c0a790490b2d053e87b804d00d6027c3dc88c30fc61e8c001824f000205a4071816502d6166c0a7825b0c76071c29c4095856a00040b480d31fca0fa46aa8003049e013404a806b013e1ef445a87cb016e057c31d867d0241057e0268da11c9d02de0e08de6812b01347248ddf1d2201a42708d9281270fa40078123000606dc0498fe5012a054413780770b350256091800f036e024c000816901a6008c36b8fe501820fa4370809504aa003c0db812301263f94060800102d2008c069809507d2355402682b1013e1ef445a87cb0546003c09181b701263f94158800102d2034c37186d7069203041f48d55016e057c87583a184ce113a158c6e10dae0fa428286df0c4a01ac74a8ddf1d22424c270893682bf39648908dd7039201ac85240b781263f94060800102d2008c069809507d23554026815f084e11cc03481df21261ed204ac0b304ca1662049c3e90dae1b7c3128d5500061d443a98e011be237e46f6860901261acc6fd880b0d3e0dfc6a240938c1201ac0018df101860134194809c801f048c0078833016e003c091800107423f940b2816902d6038c87282c5012a024c0d3819d1bae36cc6ea8dcf005e3fd46c7826d1b710256091800f016e0e847f28001018205a487282c501a639fc02682b10b2e133c04a8e291ba638cc03481210f9a22743df84f7013d025600781230ea21d4c04a800f00020ac42cb84cf024602dc1d08fe5018205a487282c501a639fc02685f3201a414403481df0ff232e443b87cf09ee377c198812689ef1b8c36b83490006093c212c41d1fed0ac6091800f016e0e8406090e5058a39fc02682b11c52450471c8069214e405a158c123001e02dc1d08fe5018243941628e7f201a13dc21282b089ef44f434644e39faa3772212c1df00d201342f98cb920a211bc3fc8de310ee0cc481d43a19cfe000c0008df11bf237dc6f680c30742165c27b8dcd034e3f521d0c0031bb637bc0ef806b1be2030c0a88dfd21ba0e821f9c53d0a6e3dc205bc00f024620cc00783e9016e3f941378123018239fc3f282c502be0f1671982b19faa377a137c00300021b5c37081a7033a05446e785970b2616ac28040c18002030406190411fa5057e1cf846d00d639fc000816901a63f94026809f0f721eec3de88c3118a22d43d1878b0f961fd40af826f0547374c851812084df00040b480e301a63f9402681df002600bc6d983310131057e000816901c636f48568e28816f003c09180031bf220cc1cf846d0246000c6f880c3016e00042cb84cf009a27f41f640b7800637b43f282c51bde077c236806b0552030c0268151013e1ed43dc85f311861a344028ff8801f048c0018001009a02cc2318483090215f40a8800f02d2008c0718265012e02dc7418dc300d6057a05bc1230166000400781690046099404b80e31fca000c2418151015a02dc30285f304dd025e6db80971c7d09be2c28e4b1d1a396c034826e829f15f4026814da12e36f205bc0b30002048c00781690046099407180d31fca000c24181510afa118c0268e7f084a01a404f87b911861e8c05b857d1c6a42b46e340b7824639fc001848302a215f40598001001e05a401182651fca034c21280690dc61b5c1a483c51fed003e001848302a215f42408463014e02cc0268df11bf237ec6fb82a900d602dc0078437087210fc2f98df51b22011404482672179048e001824f000201340a681231be6215c004816921be00940a78069056218ec734843508c611ec2be8e710352405a0a7c12305b20ae47214123829a00043aa8753029e048c87682bb09c60ad4218843513a61242091c14f0006000415181231f4e10d46fb802502d1048e151814d036e053c001824f0002013437186d707e63f940b484e30692034c15c85870b2e133c2c786010c7638cc6ef81df0662048c3e6889d0fee358c11746019fca39246ea81a709b9163e0268de71ca638f40d38331147a163a2c3c2b9000205a40698fe50006093c026815108e6137485b838f1c66377c0ef877506622bfc08f82530f9a27e444e82dd0fee2d9c335822e89bb00040b480d31fca000c127804d00d611c431d8e291baa0cc408f87cd113a1efc04f80c10172381c7fa8d9888e7000c0a8800102d2034c7f2804d1ca63aac2c7806922621f3444e87bf09ba027a1f9c003000237dc15a80590572098417080b4854705340db814f0006000402682a30b2e133c2398417086a009c012839702d238046f6908d08ea0fcc41e88770ff2) (q (ReplayFast.packedGroup 6 0x6840d28e691c5a390c0048dd920ee18ec3128e67012218240aa8bb4800701dc6f981a702a2000c6e64077834606840d28dd9000741dc0014005801a1b8c36b80050692037488d8077029e05b47348e2d0012376431d832d01b6077c02883e9168619d423f8597099e049c3e6889d0fee08bc2fd8e7282db1b8c36b8349001a0d640b68e331bbe3a5402881df01b60cc457f8af90eea19dc748822f08fe165c3fc84cf10ee1f3c093416d8dc61b5c1a4814d86b205320afc32902bd05862a090f3066238e20a7c07701ba1b8c36b800506921b7c312814f1cd238b473380091bb2182431d909e829f1b5c06e86df0c4a01dc88d86e3000a0d241ac814f1c66377c74a909306622bda0a7c07701ba446c37186d7000a0d241ac814f0dae1b7c312815d02bf0cac6e9415d866237746f380b70831053e36b86df0c4a2be457b863b1c7a24a4745414d800235dc6b786831b1504f67298d5b0dbe1b5c39b8e470c4a136c57b8b4116ba2d5c1ab83510a8614ec3b886370c5e3dc206ec00101ba35c2091c773069e0d541f940dd857e001403b812309021a5406e83ff0b2d048e00180dd8dc61b5c1a480011aee35bc6be8f7701b9002e24080b4800b01dc002800b223503067388e0b0eaa1d442d98e6b0b4233b204dceab0eaa1d442d9809b1d4102761618bbc81370d641c28b9f0b423852005c0010dbe1b5c6bb8d7d1b02362c1ac863b17463ddc83b8625083235fa002c055057e001406880b5000235c42418001012a002c6c3409580023602005c00500ee003480f800b118a20dc2a0848120aa120c23180010eaa1d446be8d7f06b20e7c5d38095173e04f42d640958af20fb2005c48308c621043fe87d30a82000439b8d771afa35440ef83591cc209740058ba702c2288c0ae4005800235c415f8077001a407c002839d0d2a41dc2f980951c723a447098e9900a2077c232809981921ed204ad07700023ddc3a8875520ee16cc000809506b235f204ac001173e0e1c2788d850b3a360a002c00d011e0012049ce8d0192383a047c0011ae603246c14077800235e2039c5410749017e34d8b58801b003415782ad1c59003633d8e42800b120482a848308c6407c04f8005001a017c8778df280bf118c2409055013e1ef445a87f5090601747168e670f6e414202ec3231fee38242a083291c710036231848120aa027c3de88b50fea00346f68df703be107c117400d88c6120482a809f0f7a22d43fa84830dc61b5c1a080991c5a38cc89f8e388017095c00681df02c238cc2a08e38800b1efc44e88750f7623143e984631c8639246f78e4b1c9e381c2a085a10b06133c19c400389060e72000c0050006413c00090d7000500162158003800600040268123000a37cc72a88571fca05a40608023004a034c0058e691f4e10d42198e670166118c23e847b086e0b641329053001239c403481a9012a027a005c003000a215c6f981230182437c127806b001638b48768e43012e18ec004800f1c0606a4738805b890620ca007c46308da44e4733400b80d6000c00288571be600040b480e31b8205940b581230182437c85687a5118a1ebc005819b1c1639ac7fa8d9f087e01ca005c123000a395400188571be600040b480e31b82030485687a311861f1c3dc82a700d6034c026809f0242118c23784cf0b2e39c2002c12300060004026800f1f4e001487680970016016c047809b02a211ec2cb8435086209bc2678397086e3f946f88df71c020fb46fd88351ef2024a02dcfa7082e000c000804d0dae1d443a986e100b63f445248df7216e030c7f2816900d2009421a843308c611ec21b809f1d0a1acc1c785050f721a7c11587751186339442685710919016e7d38001009a1b5c370805d00b605940b480c1004a034c07184350866118c23d84370a0a017c03b8095013e01a40328dd51c9e36647fa8250812b01343dc87bd118622d442687cb012637846d08e9881271a7c2454077809a394c2448dca80bf05ac001824f1cba375c0e48dbf1c7e398c3ba866f005e01a41298db91482020c6cd405b800600040268df11b9a407c70080c308ea027c3dc87bd0f82230c45a8877109a20e444f805b086a0e5c1f684cf09c2165c6fe405d800601347f28df1203e38040618475013e1ee43de87c1118622d443b87a3109a20e444f805b086a0eac833405b8006380423a8df101861d443a9847b1bf61acc6fe853f0455002e23e8832800b003c7d3800300020134002808f0136054423d8597086a09bc267839707563f946fa8df700660172002c1231cfe003c7d38417000600145248df71c62030c7f284e2800b048c0078e7f00b63e9c00086e30dae1b840028fe502d20d24012843500ee11ec6f08e351d423a6428283310eea138459d40059cfe016c20b8003009a38046f88ded211a11d4061800520ca002c114405b9f4e000c000804d08fa3a9c21a8025075605a46fa8df11bee37b46f780330186017c3d188c30fe2107c828400f8006093c007805b21da0ad47f28383001e016c87682b5000205a40718123018243dc049804d012a3714724802f00d2027404f846307863a3204ec04d1fbd0256007805b21da0ad4000816901c6048c06090f7009a01ac04a809f08e23df204ac003049e43b402687b911861e8c04a863b029902563dc88c30f4601347f4405b8126) (ReplayFast.packedGroup 6 0x26402d807280cf001404a80030126019a06ec3ff0a01019e0008d8b000243b40334093800235f400182bb01ba120c34a85f30d221a5c0a790ed203e068c0ad8e491d1a024c74182af00a6119c04f87b90f7a230c45a884d1072123c66583f082b7068c00182bb01ba120c34a85f3029e43b480f8159800235e40478d831afe0abc2328053073e417206ec005000643b406e414f890244e206ec0011af20d640a7400380ba00040018d7c80bf0b1434a40038002360402f80030ea21d4c35986e30dae055c06e834102b61a7c0ac8e3482b72dec619837b162105667b1866d06522c5206ec6e30dae38ac6ae80dc82af00046c5413d800235e46c183590c76432a06ec34106520372093c0011af23ddc1c28d8681bb3fdc29d85430e6e03747b140df8cda1acc5bd40dd8c6e18bc5768127162901ce0008d8b00cf1eac6bc405f800639fc0d180670eae1d4c02f82c504c20994133801f03ce0a8406e80cd027a037c05a8073090239647469055029904f6001805f058a04f2039c7530eae000c02f82c504c209940f382a101ba033400f82671cfe068c03380df016a120c240905500e60e942a083a7029b032c7f140dd8006037402f413d8162439206ec2c504c2099c73f81a300ce000406f8d7b000235dc7f380511fc5017e02f80b1015e1a443a88003225d017e37186d700be39241ac83411c122bb204dcb7116fe1d543a88e910af615d45b78fcb16e501ce0398e5c813300046bc8f7702b5017e001805e81231194850405f9cfe068c03380011aee360c6bc8d7b00a2032c232835903be027c3dd87bf118a22743e987fd1056095c133826d04d235ac6ba804300be434c0668d6d010a035c0b5815880bf0d640d180010eaa1d440a784830b26165c89985b7066213bc6b74003800601760008d708007000c002c0011af9000e00180af0dc61b7c36b800500ba38cc74a80910692377c19880990c3a3a4c2fd816100be3a3204cce950dbe1b5c1ac8aff15f219dc30e8af68123001402e8e9500061d5c3aa81af037a43c47078e910eea02441ac8e49071236940c8816f1c12257a048ce0915fd017600180af00ba0984133838905060014033819701b9017637186d700ba0d24002814c80bb000c0de81af000a06dc04883e9032e1d5c3aa875321e2026c1c4845d0322017404c409b80ce055c1ac809b1d5610f47098e9908e218ec0f180c9118a1eec480809e813715041c2809a800b02440338003032e02c405786950d2217cc34b80051c660144159813d1bbe0cc40b081df045e1fd445a8829226505861168e48827b3a341f48197035e06f470780931d2238dc6f44005800602c40578691045a001204ccff7027a054c4af40058dc61b5c00283490006019c000800d013205841ac8d7703660ca40ef8051015e02c434a85f3032e2be4579822f083a1fe443b87c1011e027a0b0c1b30eaa1d447258e071c52375423280c9059a133c2c6815d8a6216da04cc6e30dae00141a480011eee3fda002c003035e06f404c82830712019c0008d771ad6361c6c18d73011e35d402882b308de10fc0024099800606f40d7809107d2019c00690f102ae44fc71c81df00a206f40d780af01621a542f981971fde384c04c8e9882af1d443aa85b31c96381c1bc8e4f0b422cf4679837b173d053e3a887550b6600047bb8d871b0635cc2d08b9e827b2be4579841b15dd02460338003032e02c482a839d1aaa06dc09e8e691c5a00247339013073e18240488dd901b6053c31d8e4302ae0a0c70e803700261e2c46287bb106e027c82580bb2009053e0488dd90dc61b5c1a48e2d01620e740048e670c121b7c312909e812338b4058839d0012399c30486d70dbe18943ab8755023a06bc33c8e0b0a82024431d8e4302ae0e240b78191136504f636b800301620e7436f86250dc604f47198e952126066c058839d1d2a424c36b86df0c4a1d5c3aa81af037a3a443ba83331a020d640a98e49139e0e240c8413d800602c41ce81b70dae1b7c3128d5520aa019c0cb80af0eae1d54371816d069205840d981a5027a0934141838904c209940c8826703b205740d48e311ba638146cb8e17073e036c0b780370176004c0a7807083530cc46ee8dcf1b1e182405d87b482bb05748458e8902bb2bdc5a0815312d904f636b86df0c4a04f40ae8e311c5238ec1ac863b0d39069636b86df0c4a1d5c3aa8e3d1bce3a2c1988eaf0bfe2bdc5a0911d02a60e240c8896c82c31b8c36b816d0692000c058839d02c105b636b800301620e7436f86250dc606f41a08ff70a8238e4194816c83370d246ef833116190576198815d06b2375209ec13d06b2180a0a6c001029a35e2002c03720e5000e0008d71000235f40338003000a0ae4130826707120a0c0d180011b0203760008d8b08e235dc02880dc82c3066c0b08ff683371b5c36f8625033638f47188e391c7615042fc8b4083371b8436b850502da2d045978e890cfa3a2a0b6c7370a82150c29d8eab1ace3a245ab8af716ba18dc317812786ae0d443b88f70800700046b88005024e120400080031af9049e15c8265003e3744348400380ce000c00282b904c2099c1c4828320aa3ff4093415589c202fc852414f8f1e1ec2093c0011b0203760008d771b0635d46b582b3006e10fc05f8077a22a01d2002c6df0dae0014001911b0346))) (q (ReplayFast.packedGroup 6 0x2fc01c844700e9124628c85ac891f019c207448d87a6115a244c2bd05d111ce1da83b30dd511be1b9813c88c70cc443583a0889f1b64093443d85ea04f221dc47f00cd0c6e408830e837701540dd80b48133015404c42958b76089a12cc1bf052908060ee825906360802215c51309421cc2092c3990249109e0708138884b1574127433b8906109219ac33b066a1baa14ac2cb1f210a4e14a82930ed91096165869288470ea403344218646429214dc1e904450a5e14d8769052d06260c48084883f3e64113441d804603ac0a8822285870b0c0f143ad875e0eb437541c1802228dc0e04419854a0b42203c77f1f050c6e18d87fe868f08f416b85a4867f0cfc36e834687e742bc008407780ca01da1f8c73921110fbe39c908687db1cfc86a400180023dda1e2c739148d018639c8fb8809b013403043c38e76190a1d3c73b0c810e9639d863e87471cf42a443a18e7a15121cfc6ef0bc1089e37785e280a30144113407580ca01d212cc06904b1014e02983ee80d701ac211412580a60fb2027c04f0249047e027811e861f1bcc187439d8de212f21c7c6f109810e2637884be870f1bc425d43858e721dda1aec73f06b90e0e39e854a86f31cf42a343618e7a3d921afc73f06c10d6e39f835e86b31bc425c43578e721de21a9c7390ef90d467ae898a869f1bbc2f243398dde1772199c6ef0bbd023e37a808e866322f4457432f917a218a190c8bd110d08be465822e863f232c423431d916a206a18dc8b50fdd071e46181c6863320bc41342f3905e205a16cc82f0fc10b5e440887e859b220443742c39102219215ac88110b50ac6440884a855b22043ef42a39152226a141c8a9112509be454884884bb22a444441d991ae076212dc8d71129095e46b888e84ab20b442941cb913a072a0e4c8c50391094646287ec849f234c3a7423d91a21d3a117c8c90e9d08b6463874e8457233c3a74229919a1d3a0f1c8b30d9d077e45886ce83b322ac36741cb901e0bca009c793002507263c58012838f1e1c00941c181b6013c7fd41b78e7a441a0d4c7390ef5069638a851483471bd439a419b8dea3e2a0ccc6f70bd5065e37d831c831b1bec18f418b80ae08f20c2c6f9098d04e602a813882df1bdc2f4416d8dee17c20b5c6f70bd9058637b85ee82bf1be4266415b8df213220acc6f90989055637c84ca82a31bec18d414f8df60c8209ec6fb0631049e37a872e82471bd4399412180ae3d6206fc0011b0d034e0008d84818f00046bf40c1800235ea05bc0011aed027e0008d6e813b00046c4409b9152200a048c18d0ed6062a047c51f0e2a1cb2039d0350ff901c6332845680cf016420340358366165a007c003071a000c15e90cc801b10fc4cc400380023604001800d00d6052c1278fe500021b8c36b8d7d1af635bc01a82a9009e069c7f3800f21d643b41338349084a3f8a01ac06b035a05940c0816b1fea3f940008d7b1ade41a46b58d6d0552013c0d3803500ce01c43d788c50f7602446c140678002099c13690eb1af1003e0358fe5000235ec7f38d6f1ae6013c0d3800f1ada035403381b91b0e11bc04f87b90f7a230c45a87e30f96072c08f8121064615c47fb406780023f946b7804f00d605940b581c70fce1fa445a889d0f961efc090809f099e118c23785971b0d003e0008d791af635443ab87370ea606140718d6b053a05a41368a11141206e450b89fb0c6a18f40918d86801b000c7f2814b00021b8c36b800d21da2b6c1a18d7d1b0235bc6bc800f055e18ec19581ad1fea03440338d8a801f00348768003000236046bc800f0c76362a02dc02507cd003e0008d73033a01ac15d90ed00ae3f940a781590be61a5430280b1004605a2006c0031fca000437186d70692003c0d68169004643fc0068d7d035a05a401190ff01a603447fa814b049e3f940af806700b61d543a9845d00e6392474a8ddf1d1a369403481a7023e11ac05f903880cf05a4069801d0296093c7f287550ea60afc05a845d08c6120c240815100ce39246ef8e8d1b4a3a44741806902a9019e0338ff6801f00046be80031fca1b8c36b8349001d01ce7fb80b708362c041988e290c7638f2033c41b1601016e02780511ba5003e0a5824f1fca00046bb8d811ae635bc02882b300d60674198800f1b1611c431d8d7921d60a0c1c482b904ca099c6ba8d6b004602ec01b807702d2106c0dc8b450eea361a007c06b00a2000415f8d83011e119404f87bd116a1fd4007822f03b2077c1328d78801f0afc00085f30d2a12046c485ff1afd000e0008d71000235f40338359001e000c876807316e2000402d8f7680e700046bd8d810ea21d4c6c586b30279003e007800300e6019c1ac82bb21da015c00086df0dae1d443a98d811b16049c31d81b30da21ab430d809c80e7000c007807300cd02660d780b4812f009c1f3407386b203440008b711eee06cc241849080cf000c00090ed1af1003e0398e69000643b4721901f00ce003c004863b1caa1d443a986b321f639aa007c00f1c16066472a80c721da025c0a78e6700a6027c3df889d10ea1eec4628841073e390c6af87510eaa1cdc7358833090616cc73885410b4203042108b9f0b0618d431e843b06a60d6c1d140738ea2019c00190ed0ea601cc724835916fe2de404d805b01be3a52049c12901e501ce001806721da) (q (ReplayFast.packedGroup 6 0x17631386f480430b24341401f8aae19ba000c01f0156099400e80a902d2407c02a809f00ba036c02c80c7004202b421a809508da20bc02b80b7054e000406f8597099e068400190951fce10841ca40f1837203c228dc7810a350b1624182c5016910c623d84309127121c2d2488f8a6a3e0a444c7090709221e28981589103225c45186a490ff148427e4189819a062243bc64f067121d6373862090e71ba41a2486f884e0522436c483037e164a432c0470235218e5b6836912f9216e1b4897e90a31544428485787821a72429c85310ae19443278c5a90af214c698865518d1214e323864b0c923172274c50b092a13a2428c55f0aba264a427c36d06de279a426c5630309212e38687030e12351a424c0d10975211e32786f5066616f463044f3819e0a3c17442b3994a0f0463241db89e63f32028c1db05660142422c5551f85210e2e4802890631bfc521838483db07b441840f181e205a2402c37110091a3e0f2818a8d1b1a34059868e8c8716ec37a86730c85210632a8338907f20fc496850d125520fe287850b126520f62b481549077154424b83588cfb19f42d443498e3a0d2241cc16f09c31b940aa40018ade02b4054805900aa008400e86e10dae027c21a81690a0a13840008930906b19cc305482f818202b402b8021086a003a220cec708823ad23cbc5510f2d20b62de8649066520ae2e0819890531b9436c850090171bec40546238b760ce230fc6230db2187a413c6ff0709208e332808308c1206e0fe8657069d205e07a81c3027d204e32d816e9023153c1f8480f892a0d62304c05900aa128428044d980b201547648eb709b23b122fdc535024614d42ff87131f061dfc2fd891a8bff02b405485928bf702b4055805900ae17cc34985fb1e2a3c3c2fc8f168bf717fc7a785fb1ea117fe2ff86091ea914ce1ba853290170dcc7b948058cc608742f7c5ef0279200e02b805505ea0d123ffc05900ae1ff62e08620809f28dc02747fb8dca1ba40fb47f9935214344dd43f387e621423fbc01b0042009c7ad815a8feb029c0528694885b0eac21647f1819a060c04246b581420eac02480288d631ac43ad86b48fdf08ac15183a48fdb105c1d247e99172221419c47e78e021ca23f2c4a10fc71c7437547e18b7a0ce23efc6ff0e5112ce36484b3044d18f62ab863c889b0dbc22647dd8b8205ba226c65900de08ac137844c8fb71c7427d46038c9e19b42de860307491f6617c810503191f5e2a7857507411f5633585bf07491f4e1ba866501060a723e8c3cb07ba00a23e7c17f0fba0e2202dc01700b51f36022808c8f970eec0ad47c790be139a3e2c5570de20bc41bd81f48f27192c3c947c38b761bbc7b847c18f823b3c21c8eca8f8310fc2208eea868f121c1a347bf8cfa169a3dec52f1f61146e28d85ea8f77078c3dcc2b506b11ede20d8f568f6b15b422e47b3859e09f23d8c52b03091ebe33483568f5b14841ff84108f57054c1ad47a984ba204a3d3c71901b91e8e2b185110b1d1e7e2de83328f33106c1d04797892e0e1a3c9c5bd04a6106c1e1479185e621723c7c02d00211e36115879d0d451e2e15188228f13229c11547878456097419c477d84a616fc278477b85460e9a278c4f1074d1de6842835683eb1cfc1b381f48eef1cfc0fa47758f3e0e1a29bc53704511dce2f683588ee31bb439488b9110a08bc36183328edf1af436484e48e9f1ce43268677045e236439941f58c9a094c116881d06b907ce0f981f50dd51d1e434887b0b4d1cde0ed81fe89eb04340a743b389ea0ecc0334735819e0a1c04447338e0e0d5a397c0d1036202d2396c0d1036602d237ac64f0ce11b4646a88b68d9f3d4c78986091e991a861fb80288d0b0154342469d8b7a089a34cc6a50f3a22fa343ccc506f11a1602c84fc8d07185c0c5406b8c7601aa33ec2d7047911d60778168854b012c0144073854a0b44039910280a711d42fc8052836b06d407481388cf70bd41b981508cf30b3446f886d054619b41d286bd070919d606780888a6715b40418194834714cc0d146718b760cca337c4950a120e1a321c60d04ae220a31ec4950c7919063a587470e8a16ec83f463f8b4e0b5c46f463d8a1206a41c3885911b518e608481508c63158c0ac462f8e2e18963bf81268c0f19b41ab460582b21b940b746038672180619088988be3196c35b45ef8dce05822f6c2b5047917ae38a8fb08bd3153c2d345e58fe6221419c86c906b1178e10e818c8bc31c7428245df85ea15f22eec71d068516d61ec85af8942056a2d5c3d902bd168606885ad03663e4a2cdc7830b6d166611582a30785163e25081848b0f0bd40cb45858a4a05622c1c3df02c115f638e81310685152e156823c8a93148420a45478e3a04c42a2c52109fd150e43d85a48a831c74098851709fd14fe1ec8fa88a7b1714014453b8ed21d7c35645398aea0e8a29bc859070d14562438651089113de2e285c3005113c612d822c89df143c1ac83bb08c10fae16e83ea898f154426344e3822e063226fc10b030905ee0e1817a89bb14942d644db903a1f6a266c22d05de20741af44cba0b61ca2264c2ef06bd131e24b8382898b1da43b58456898310c421a83ab1f0d12fe848883682c706d4074816288bf199422f44bd8a6212ee2da875d0b5d12e60d181d680eb04e427781488073) (ReplayFast.packedGroup 6 0x15ec4134dfb8ce618ac3514df9982a0d2c5844df787b236f24c9c661132537d61a589f49be719846f8c3df02dd37be2bc850d106137b659e855316350ede1db84348a47148c0cd4deb8a6a066a6f4c7150245363e39e8d8e9bcf121c03784489bc730ac3298a109bc335243298a669bbf352c3298a68990f155c2a78c8698d307f47cd4a658b760174441825d1ec2095c45f89310cde13544d94a25944a31a432c8a649333156c2ac899888670eac2194a258ca2194c5124a559bbe194c3278a549bbf34c432b8a649bbb1c0426549b58ab6153c4da4ddb86d628426ecc6c7061d271632d816c9297271432b894a8743126c1d04dd786d6283a6eac36b14152bbe2ba8aee9ba71b2c187494d86d625326e8c36b1429373e02080cf010937362bd85751991372e55185531591255e4ab89590aaa2b224abc54f0ab6255a6e4cf6f0e51371e4c0854f1305132e37684ca9b73158c6dc4dc58af633026e1c5550ab62ffa6e0c34b12d936de6db8c149b7f171410381989b7b196c3ee4dbb8dfe1c0463349498c9219344a44d858c9236126dcc78309b936de2ad898c9b6b36d44cd8559138536d62b0855b18ad36c66d885590ab6265a6d9cdb3179e15844c14db38ab2156c4bd4db1989e15844dd4d5d8cba35726d6cfad0fbd369e17182a09ac335847f88d909b4b195c1174da38fc21ee63dc888a9b43125c24a8cbc9ab7356c4a74d7186da35c26b7c55f1add01e62b680789b3f17447b84d9b8cae28426ccc5510aae33b26cbc65507821dca6cac5510aae2ffa6c9c23d1ee20ad418283869b2319dc38383849b1f125c3b94d8d878217926c5c3051ee131262a8855d0aae3122679c5510aae33ca003c565000d362606680849b0f141c2094d858c9a28325a1cd771685360e2b285ac9b0319a43584d7f864219c26bec6cd061d2e765ce888a9af715e41c249698aae25a26bcc2e70d6d2786324864d13c114f60b6819907c614f26bbd1110d6d35d688f86b69ae71c6c1a247738de21dca6b8c36b128d35be2ab8982928708a43cd885912860c3a6b6c71d026213fa6b5c34b169d2eb617382df016916665d68a9a88970f0432586f1047a08a42cc82b10642112c13986389ad308ac1518d609acf20ac30f823f0d61359638b81269ac7142c2878cc09a33192468c4d618b7e19dc1d249df8c9a192c4ef4d5f8cd21ab26aec77f0d591ebe3d786ac9ab70dbc4ee4d5986d628126abc3210c7135561a589449aa70bb41874d5188fa02d262dcc5b0cae19545124c5b94aa196462d4d198c9a192c510427f9eda09fa4cec06f047a0ac4225499597c2156c4be4991932a34644c88559133934662ad8561187126562ae85570abe2652665c043010d21464288cca99f7269c2b08c4299972f242b0897c998b2fac523ca4715111ea63d4830e974b2e941874cb9931a32d6462894e98eb192c5e0c64917a12ed6171821305312eb633b8a92974b1b341c44ba38c96192462f4ba18c9619244cb4b9d856a0e3a5ccc70317f92e5e1a58b14970f1f440b74815902a0bcc15a824f0d8a0e225c2c2e30d6d17b62f6838e96cf1c6430d4b458af21efa5a1c47d0d292d066058f5717f92cee39d85bd0c922cbe7cc83328fdf1cec2de86490fdd2bfe2dc816e95f30c8405b4af78e1215ec1f84af588fa1ac2579c5a715e33eac394489d913a2a52577c57919692b9637686ef15b12b8e4928adb869623d256bc66b17c9150e434854295ab0d945b84a8186ca2df2524c36516fd291e1a58b0294870d2c5834a4187aa031a51ec4a7005128de1c78359061612ca43fc13110fd288e0e680b493fb08e430f44ef8ada22e43f984ee93f30eec06347d58faa22624e9c38913930ad4445493b92762a624dcc34b165526ce31587e693531b9436c84fa93270f543ee495b877605ba1e2c6730c560f124a1c6cd070d24ee1b6898c9273146427d493790b20c241c349358b76189c32787869267084c0b649318e0e19cc1c24901920232a2496cc2b0ce6308a495c36d130124a61b6898a920319cc65048ff86da263a47cc66d0cee346247bc66d0cee328a46fc5750af231d246bc66d0cee2b723ebc4970fad235625486ea91a71e0c35648d18af6330a467c4a9026a1782466cd210aea34122d9c7830b6521be437814689930d9426448cb8cd6329a464c2b511821f7a463c66d078923161a5895e91870f8c10f8160917b0f5420748b593aa03dc65748b38dda1bc455b48b18ce61cca457c3e308c122ae1b2836d12ed1cbe286872e91531ce411788b90fbd229e4ad8369150122863008332913f191c69b489d86da262244dc8b90e51226653e8369129d2256544836d12f9215e1a5896a908b307c41ac34b161520be1a5897090470dec1f690fd06ad1f9632386491939166639d86490b3113361b284cc8b3316f42cc44cd8e7e13323eac36506da25ca3e7c34b161d1cde6a4864f1a651cbe339857910611bd6287850915891a7639c873b15c91a0e3418ad50c8e2b5a341c64f0c922b8233cc55f0f9d11362b0844c80eb06f403a441d81c21072321c6270c8519be38388348c73192442b44e98e0613a22c2c369108914e637c87e488db191c33c442180621cda1cac2bd0e5d0a9e2a7853883731e0c35b41a18cba1ada06dc5630b09031e2b68822816f192434e409f8c8e1f5204ac3730c71)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x54238bc0a30e2d22ce37988b29ef7212c7bd4ff586e63fd22ffc5ff0d09401608e87bca0070b2c34a4ff79fee29ba3f1c2f50fc540061b383ec9fff2c1c2ba8b089ffb0d9c5bf4ff59eea3fa47fa4ffb8e363f7c3754c9987523fa203ac075027d32366468c989ff30d1407686ea9fef35341298bc69feb04040a848d58e3a23527f7c1990dce04f27f6c1990dce170c2e2818d1fd704040144fe985ee0be40144fdf85f63f7a7f3c05701563eaa7f1c1bd028d3f8609481409fbf0bf40144fdd870a1c1c6134fdb96fa0dec5894c778af232f246fc8df18ed3f5e3ec818d05ee00a27eacb0f0cee2c322ccc5991529060e5df8677177103a60c180e9027d3f4e3e884a98e3a12a417e86ea9fa315ac7ad8029020606120cac195032607340b4434990da164c2c681bd06913f361a9873319fe15d468d47b581061ed27e5c131067d3f1e084814e9f871ba41a044cd8de61332640c1d3097531de63b857b190117865b6837b160504de09b85e09f7330242ba8c1481cb039407386ea8f031bfc3c04a2383a2288a22fc56d08bd3eb60de833e9f5701540548391067d3ea632884ca9f4b1c0466d4c6986d631a27d0cbe70a162fda7c8c47f082513067c784c108523e527c5c4970aa23982297c56703a614ba7c4c3f708252e663ef8b990e513e0e37f870319c93df62bd8dde878709341e14ddb9bb62a527bdc70719b10f0e20b83c29ef329840fe8ade9eef074c2db4f738b7a0e92570ce4715c13dbe2a8855d16311ebe37f88d90f5d3d9e3c18f129ecb1f3c54a4f638e721cec6564f5d9d5604f27acc551180939b624b8e6c8d3319b434c87de9ea314c42cd4f4f8a32166a7a6ca6b03fa2b9a679ccf310753986730822c967314c420a47bd8e123b141c247818e121c2c59c46878e1215ec24d8687070914be3c0852f0b6d1c5e053859683971c5c3de40138396004a3dec7810f793c5e169805c9e2b01746134f138ace074c0ae426b8c4e19ac1354f0f8ad6061263cc50d18f13bae41a8a90967b154459e47b182161ec2709c73b0aa6384a767c7190dd6210e2e38842891b19742464ecb8b9208cc3104ec7879a0552762c80709cd3ade3668378948719b452140c981923f6275ac50d15153abe08e833e829b0aa40a647c78f8e22da749c6491d25163e289858e9d57081410a80289d531c6c11c85c707f218825cbcb9715353a9e32e86ac9d431c747e24e9f8cba118231cc3c1173a18e274cc6570c92299a59dc2d30ce1290e316826a8f3f290c5464271878218e44e4883a84d7195c377826b045e08b459d88a304b61a941348e8484d709ac4518885112e1e7c1388e849a331bbc39d8d189d2b0b9c3584e938e523dbc3cf4e8d910a1fcc3cf8e8d070d0d862b8836083c71c4417681e299e7272405b444b8e76112a64cccf3193137566ea8a8e9c9f0c8402e48f991f2393c6934e9185da1c441984c8d8aae153c646463f8c7e3e5a225c41b08953a3607a81f903193a2e35f83608cfb121c33e48a183f204f213bc3010c8109ae2de86a504d609dc4508e848a3f1c5428f4a5594aa191c326864914ad3a2629a81229c23384454d4cbb8aea15e465d4e87821614b40c24e038aea380a742c5bd074d3a0e1b58a0c9d031b6c0914e7f8e763e643f04e7d8e2e048a644c5570a9e3222641c5570a9e320a73cc73d0e76340a67ac73d0e7633d23bdc22b0b7a1dea6abc3d31c11002e02c800a8957009c2554d199aae08a262dcd1918b539de2078e7388e6019a738c6ef167539b624a8bee9cd713fc280847f0b2539a61dd88129ccf191c3268a129ccb085c0b54e63894e1baa730c86706f1397608982210319396e07a81509cb321ac42c883a9caf15e44984e559c6e01140c94e538836027a728c3dd02d531562ae8c549c9f19ac68e451f8a3e048a726c3d508ad392e2ac85571539392611788d90709391e1a58b5e9c8b1cec1174aa58e322a92721c3ff082538fe2e0816a9c7b1c6c5524e3b8cb620aa624c6690ade209a552c3ff0c4128be6248c3693c7278c32c864b145d278e61f864d1431277e4ef8aa513c538e624b83609c6f063c0c980cd011138d624b8f6698731cf439d8cec986f30e42ac854f186d30e661c8553190129366248a1f1b1e2ffa522c6bf0ee52876522864b0c9a287250fca4d0c96193450f4a4d98a619645264e33843205b2718c3cf02c137466e88a98915f1c2c1ab407f8ada198403f88ae9c5f155c2a88cf09c5b1c046534e2b892a1dca714c54f1915150e2a7854296bb1bfc382870116b9150e0db85710a85389e2df866b074d2b2e310861b046e1a4255dcabb159615c45634abb8af215d455d4e25836a04fa552c6591549388e2ac854f1541388638287031609387e39e873b1a09387639e873b1809385e2ac854f1631097e15c825e9c2b08640b54e13845a219c7b343478ab20d1a6efc66d104d29a6534864b0c9a28aa534ca690cb231b2536cddf0c9a191c53648878942221a708c36b142d2896512864b0c9a191c5134e0f87b238226f0cde10c9a191c5354e0d9c1a192c3268a289c1b299c32c8c6a9c17193432389f49c1315ac085852b02bd381e38d82390b821872702ce051897192c3268a02948b291432c8c4a9c0b284432c8bd49c0715e45f74d6188363582700c71b218522262bd88889bff1c5c29681229bfb) (q (ReplayFast.packedGroup 6 0x221a872c20f05d11fbe37787eea1c31b74373861aa1bf08e412450dda18e236286dc5351cf921d636e8874a1b319a416050d78472188437383408a7b198429e50d58ebe1da45c250d38cc205ba868c20f1d0d433e07f812b0a2e0512270c56907be13842c150cd8e76192c2b0822e9b9337243f050cb934e155c4e149778ab6155c4cf497592ee2e7c2ad897492ef15542a789769b8f118422e83bb082e180a6e1cdc31b8d33b614f80cf010d26d64da89bf0aaa33b2864c371041e0a62863c36f0ab608ba862c5ad0ece1ab2861c73d17dd43062908148a17f0f043f047af910a1eba85ec1f9049542ee11282408ec30d2c5a647598eb21d8435b50b986962c1285bc3fb0a0135fe184830b1afe08a2858c2e303410b4e16983388ec71d8c3ac90b1016942d632787878b761e1a859c1cf0b1616c273fc6491cfd42c62c48490a15b32743148ca2a1571d643b08d7893ab273431389d4a1530b7c11a8248a07b40f435645a1837216842cd50a78ec61d64852c1d50b6d428e385873906f60da43bc480d8cd6203404f50a1859e136213dc36704f5427e2f2889aa13b1ffc1a0509b842642663318198a12f15a41ef815891ab2354014503d890640f284ac65b0d590b465078c2304a62dda145c2d10515424e250871d02621402848c575104d3ebe38185711f5d3b163848ec51f2d423e24a8709035215e42848ec4a11b403c1d580028a8312842a0508b8f46158c288804902b142261bd82f106b91e6624d8798a10f19b41d350838cc205b2840c56b02a93f0e36d8fc2a0c71c647659063005141fe6148b7706f62c32745c5751ec2219c7458384a0fb15a40af507b8de2157c11750778c5a39fa165c2cb0d2110661368418a0eb0044168d10f05a141ce0768138a0d30bc41ad42698bce41a2039c1dd04d201ca143d079050e07da23cc4790762019a23bc47708d61692838cb0106962a1a836c131028d41ae088814e8bd315c42f440978096025c111448ba0c63f7c750446588ca122a834c04b0445113e10b9069027a1da43af844f033141a636e86e7024e1d6c0cc50679fd200a407e8150a0cb085c2e0813d0ed20662831c5c7080618827d9c4950a1623241c34fab8c5a193c788c6ef0ee21af435d8b2e9e030444295815a9de3196c10b8dbf0b2206640cb83af009203f4014467b822e19ea76dc6e90dba13fa406c4390d45190e3218329101929962b4846088d318ac53241ab88d206ac0a64ae38ed6061249ec28311b920fe10b843c901b22c4841805c8ef7048412146858a6232022fdc369045d13662de825d054624f419942d59f660de2160c6ef0ef50956699865518d5070606582d5091609544064187858202d205cc0b9030323ac055805706963eac47a40b9924a14d402a8145124e02b405485951222007400a86850236243c2bc84d90bf620fc02a8ef100ae3c440a3832d0302061c7808edb017200b40e046858152028402a810b03ae051a24ec49d12222484286850f121e1a14485449d893a248648889250bf61c54571449d91d61274488872112422b8e4878579124d248638e8ae2893b2444376805900ae0154475834b11ea1c6c19f891b124e0ddc39c8fc10da20f1446c86291242092448a82e3117a2394482836b0cb2156411740d581aa127427344df8ad6137a449c5591125417e0a981b68f6315ac3d8505d85de0d941ad505b892a139282cc3d910251a1605680550a2e051c7cf8684a0ab3e6442050538abe0e3a7e3c05700aa1b9c36c83449ee71cfc17781d89ae30bac0ec47758eea1ca249ecd7103f2093414c492f8fe6203a401c71b100520fe267883f125e142449e48ff91fe2a6a321c7070c85117e041845e9d0f0dcc7e34e858c923dca72ec56b1d0d35c63248e84891b15a42464d6f86e639724cacd6f1329356e6b88d5a918719944614ae58cc624ca3f0c6490fc1160e33085828417198c105445b8de62b9222cc45b0ece1162028c32900a136963778da4a0a30ffc2908412a09b0b8c107824aa097154c114504986e2083c09e504782de36fc3e8504586e21db2820c1f9069d40fe293884c9f5318ac7d4503d857e1cb26bacd750d593856098852102892bfe1148859070e1dcc18283bb15fe3dc23ffc2fd05f61c6c3ff85c11d521f4470a8fdea07740ec6a4865118d540ee323864b18dd1b4636887dea07302bc05886909a0f04d441448d59fbe2352670cce11a4615c4683503782520d125b3c1311ada1ba42ee4405880a1a245b3503585be1a2c3584e238db61b7407943e38cb60f8c7194dcb9c46372a1e8c5c307a205ba5d3cba7179a15745ef50158146074480a50319bf22a3a6c7c5511b1d38967128090a05f0cfc11f8199205b1b9c36c83429ef71bfc7bd46158c2a1baa815c497071140a60df8390a04f0ea47ef50258e361882105c5c504160662811c4950f7933c6345826498ef373463b8cf0a043171480c4e638e3a398a80fc0fb01253e964258fa485bb0a7c15082dd04c93fd60fa8cde9cb308847fa47d79cb21f5a13dc25304f52e9e2a885531791030686280c097071cf439f8ba697032e045cf855317052e062a785591701407680e8c970ab2310a80ec5570aba315a80cc65b0331405e3fa86b0a02b05a40c85013940a155c5054261857209820f3c1e704c540461d58028a01f10d4001500d8dd2) (ReplayFast.packedGroup 6 0x469e5a8864916bd469660e86491855468e8388bd8893b12743044791871e1e448b451258f220c3a88bc75f011d256688b8c208dab1b7436a86e30dd24492453c929114d22ae37386dd0dc61ba40f990ed11c618720b3c8ab02ce256253fc64f2145059e455836914fd03be07781668e231e043888b68a34331dc686519181fe043c01444dd8ac613726c6c6551b1945ee1b6917a927b189c49e40dd8e3203726bdc7091af5106605e8418a10f191c843427b8c9a09ea3ccc5530f31119e2959190824b119c092511984ce4462763c5691d8d09a60f58268a127145c84950a78a62429a0c3c057030d16d628985b49f4b1c847d2508b8942422a310c6d70dbe1a3431084811f4e0b2c0014fa98e023ea27f6c3731fd93f764138fdc8f771bc43dd49378e9a24da7fcc2fd1ff10b7632f82dc8693120c1a4444b8aa2112a521c7391485346632a8d189bcf156c6f348158de220526d1c6491b4522a637688a881d3038c074426b8e7609aa31cc55d0c713a463798e90883b005c20e47e38df61f8a7d2c6ff1f4905762b2815c8a2b156428a4bb58cc62ed28cfc79f18113eee0238fbaa33b0aec396433d867a11ca439c6db10e5359e32d868907fa359a726c5650cc239326c1c7831b0512e625c886e8bd316ec314850b0bd1427e2ac83c10a1e427a8cdc1110b1d46662ab8a4522a139a624986e51cd20d622d4c5590b51465e2dd8ec30c4e27248a451958af20dec1f8517d8e0218a432b84ca8bd345f44074171836e05c42f447e989961ca436187e8a32710542118412911f1dfc4475191821e0f6c0ad514d8ca245328c7c5c10ffa186c1649182a31b1bc429b4427a0e6109c0c2518b879205628c4c10b0291461e29881488f8f1f1c39451858a4e137a730c55502a639828c1c4830d21460610990829b1b15746c644fb87fe1c6425084faa2ff0dbc3298228a2fb272419c505381ee414a8bdc0f70abe05e28bcc49517f9275e685815313ad45de54b8b11069630c28bac34b16b145ce8b98d430cee35228b9c66d0ce634fa5cbcb97186945c66a38d4f0cd635326cdc6491b35067e0cf819d0da145be5f680f7131d3db64c2864f13150a061b7806f0ac23db4140516d8ed61d7409386dd02a145ae1ea8812927b16ec498893d0cdd40f681e86b68f2b15a40ac406980d21e528b4c2ef06ca0c3a6b6c56f1ad9459e0a99068a2cb04240a4516389623dc28b0c73f05e222b2884c56f126116762ce8930a197185430e4ec38a12432a3edc6e705fa0bec3e888128d4344243ed81350d413ade7e088d9103e21a475b835a9d83251c1b389729933016464c45ed8de217b2035c47100d510fe761843f1d813ba63e08ee88bf71cfc2fd515f886a11628aec0470086064a713c2531c4d28f60738a3ca2b7158c08881850dd2128c2528eab032d45661d3878b06b9455e1fb871d09421be41ed8fdf013a433c7508fc90051058627b821d02c1152e1b4854b0b093f5e1b8821d1fad3f16020808688071c6411c8fc51f9604c437486e30daa1b9c27f85010f9211fc0df8403016a3fec15e913d0481037629080dc8e8f153c2ba874706f121e62a785751d1621e42d3515598ee34a28a9c02704c5454628784caa29f13dc0b5514d890e1a8a823c52108213dae32e87831ed5369e32f82111b4d38ce8238dbf09ee1f44719514b86e23fa40c65149878221028a3c3e1107939462e08e50a28b0bd4086819693fb0ffc4fe51438d7e1aec2af8536a2830dd40c7513f85ea15f428e843d072242ce3af876b216544f60238144a27706643b4843ca2730bd475051378dfe302a89ad15508c144ce0ea84bca2630bd482444fd8a3213f26a8c05705923542897c57119c932de65b857919d544b66778cbb1a150d0e36d86e90685079602b81e4a12f0eec6e445e38942425a080c37105f204042f1499d86de19644ce427f86de1964037856104fd411637d90449c4f191c713507d87a641f20b0c66302c144ae36c86db0a7d138e1b984e2a253094c178837b06ce0d72893c50b219541061dd9040a19712541e0855d06b13e2e36e80949c5f432c2af855b192d38a67178e29192d1ed639e86f11f151bae33287b48c3331dc1c246158dce1b641a045ff8cc6084c415439b8bfe02e2035c39b00d507960f282a4873314342878bdc806700cc1cc41ef83de0cdc0c546138c26186437546118c221852830c46b056e4182892c1f304c905ce0618172a247070c08e813ea243185c23dc48100cd02660688098854b0eb415243b788f60eda524ca4915353f361ab86ff1f99447e232911913b90b0612982c08eef0d9c1788776a193197c17190c8a23b14840a3511b981a143c5f1511988ca0d9c53e511796160dec5ba511593d627ec1bd8a16a2273f6c61a511197da305c2878c348d1f1a3c125510f8a1e2a3c28780f7130544365f5898d01ee2a62885cfdf0bb904be0978144a2131c7427f446586d60d944fd43f38ada115a1ccc0c507e61192029c39900a534b61598d2ca20f012c1f351038082046a87fc0490235119621c8464a1f704a40a250f9839e12ea709c64b1c2543968728248a1070f5484150f781ee0e2233ec5590cf943ce2bc84e48b53121c2d450f186d601bc07b817e95ff125457f50ef892a142c1c3459b8a4a166a875c3d9110d01ce0658072a1d3192c3b950e78776))) (q (ReplayFast.packedGroup 6 0x192c2f642018ed60dc400a90eb00220dd46e18179003a0bbc39f802d0ed20d8c133828502a60802142c3750ed225f4146849704260e2a100c721040220844128859055a0a442c280bf198908062e682ef0e7e1c84376835b09920ddc1578285092e143c148853710ba216416c886b098e0bcc0be8635040245a2142c90b198a15f417e8e32840300dc10041798e4200441b88179206200445ff876b21d62f8424b801d06ea370c4888015050a303c38083751306054c17786ed06c6426c2dc8383182105e60088c0d00221d7c0bc864f0caa304c8588bce82f3005400e802d00220dd46e1873f0e421bb46fc8bff1306152c05fc521083100760088b730e420dc405f8131003a2ddc7b480dc803b00b400e8b6d0a1e2dc414882b5118226cc86a8b7a803b00543b5875706962bb447d81f0802b00441b8837502f2005400e80551f0a04fc0a38517023505e61b88a7d05aa00441b8837512ae00b43b5875706c614845478a8d02a60ebc0f88a890522217416c81790833070c83643af85aa0dc4546815300222a3c39f837512ae1c8401686ed06c629c438282f1075e331424b850f052214dc42a886703b2131c3198a94875f1c841b882d5151a054c39f801106ea255c376876b06c610ac8758a8715221954127831923722e5a148c50f0f2d07c6250858f110e119c1e4829123223f7c0f88ea085ab0dc41ba894e855304c488e402d85aa0dc4154802d14e10e8e2b7854687071cfc7b88331104221ac1af863507050e2e0b6882b03320eec4c385b90e021eea154c02d06ea0aa407b895f05ab03d470a42a985521dac07a858e855300b407a8e1516050a4e3af87690d6d0a163b287570ed2082c3ee85c11fa500b63b5837106ea00b407a897314fa03dc2c78b6c805b03d4008837506e2099c142910f06461c848cf834b0a4243044a7812f03ae03340a980a501a200b2146c9830a1e25f2145c57501950a1619180f50e420dc43b5858f1989087e1ff909281c7087c0b740bd8c8e192c55340bb804a006c08d40778e3a0a12008c0110a0e0dc43ab80bd211618c428d828b00ee23ec14880be80ef0a2c1b1875f0eae1dac1ba80110a0e02f414983710a3602ec03b8b9681770a2c0088507017a18c484587571fce0a4203bc0e30696004439283630ebe1dac1b883750a0e02f428d8e1d0f4603d413385ad233e257c14688f30ade054c75b837f06fa01dc26480bb05b216140e185b681771bcc438824f074618d43e7407782a61bcc410882506321e6c15682cd11c2093c8b4858502fa0e8c1c28443006e02ec23880768527146c318908b131a302461a892502a60a442d68b131fb646a2146d19f0aaa257a145c28b017a004428386d90c620ebc3ab87650ed6128487585cb03d207c4123428b817a004428386d90c1218c41d787a30b924642071c3630ebe1d5c1b883750022141c05e851b0c620eec5468a7d129e2a642aa86ed0526038c2e0828b152a1a0c5489077152d038e1b1875f0eae0dc41ba80bd0022141c318851b151a29f41498a990e4e1bb44a781530aaa23ac54d83bb1c3a1e8c8458a93051a2a5c85a8673152213dc071868d1e050a4e4a781530aaa2a644758a9b211613742b78eb706f629c4148d093204e14e2146c7a30ed60a3409d8f4e851b1b64008850709421d7c3b484ff0b1616241f586b685170dc41b1875f0eae1d941ba80110a0e02f428d8a9914fa23ac54686310f46422c25087190516210c07084ff1052162c2c4860f23650a2e4a781530aaa23ac54d908b094213742b78eb706f629c47fd83a9212502f605e828a843f13dc10f816c85171dac3af84908513023c60441a78abe054c24b828a817b004428383710ebe02f40d385eb172d069e3af80bd0022141c3b585b703860dd41b881a70a360a22145c2d520d10a261b18b7d131a2a646048beb1626054c8bd84db07d9069e0e1856f06ea0dc41b18721233e331405f8cb50aa2125c0a98eb706f20dec4388a7105b245ea065c1530aaa3ada05ec0110a0e162c3b5875f0b6e16240ea80ca802302f43af876b0a3a16b42db858903aa00440d380cb819604c40a242858a020d0c1638872834f04c438e81d50a3a422c318860921260ea405a81879fbe3fca065cfe706ea0dc406590090722402c1638ea105fa440c4328296819704c41ba83710eca1d5c8168fcb0952061c8818865233a0a5a008c51d0ebe0dd41b885eb233e004405f8153197102fe57691ad14f900463af851d017a1dac1ba81650eca1d5c77f801105260a341448ed11dee3bd405f8419101242bc3c78eb8802314743af80bd06ea05943b585b703aa16b42c480111dea0a140c38240802314741ba80bd02ca3bcc1c68ef91dfe099c15780111da20a4477b80cb05163ae2008c51d0ebe02f41c6837502ca3be4157824d1de60dc43b585eb1dfe467c2d6856f0b6e133c1b1826700da02fc01b829705c645dc15487b5198a1e8c09d8eb91dc60044195804f834e013a154c64f0c8e080205ec51d216500b60b2838b1dee3b4475c8ef9017a00b41549074a377080c10880289fe71c747f9910a8c63128431851b994fa0fb453851b79a9e121c63951b38ebe1da48d951b58de21bcc5444b878dce0bf45c351b387d61aba8d8cbe50cee2f9a8d7cc210c9230ba8d6c34b16f946ae2f591a2a35315bc1f690fd00c1) (q (ReplayFast.packedGroup 6 0x3e52022c045031123968b085d5107523563328083053d200e3ce864f21421a92400c1f9032d1f8e17887050661180620d86008957008c25547af80023d723bfc3cd0f291b3e00081131fd510fe21f8eb08d571aec36287748d5312548c644d7843a198c7f7439b86d239821c9c18d065b1ba442643298776103a0c0c73d209502e6857906081570dd405540ad8c9e093c36182268157020c33282a08153195484f40a18abe235202ccd9f0ee5015e32a85bb20a9015608b8373201a4202000c059000202ac050805721ca015202cc181124a14d40d1839a800301540fc80011236015402b80590c3e247c49388750efe02a412490491006085c35486ab1b0a23d448a840f0b7a0eec47d822706f61eba054c8eb0002246c02a877f00ae016412482e3081e09a48128ada80ab015c12340018efe016402b80a911ea3f1c0008629048e092448a81f9059e0b8c45e821720b2204c472890511d6242c1dd836b0aba015405688010f3621645d2880f01ea385448740ad92222392000c0ad015223d43bf805704920b8c472800100aa0ca4298852101710ca602c80570d9d015602c8d868003015c12381f900aa0cfc1bb8fc710e6000402c87e3042e243c48a89270cae19c4441825d1ec222fc7e087df09ae135477640a9815602a402b8323048e0e4c194832c87270e4c3bf4911923e09ec47d43938c520e4a194c05700aa0cac1948ee4815b17cc05680ab0d290e4e48a8217069623aa196c39300ae01541968f0a8eff24943bf81a31242049a479c6491d192356285880e90e316ec31383388b37158c2cd486b8dde24d241cc66107be15a441c460583f2420a294c3d90a523ec43ad875d0c0921762b5815e874b19ac1d286a2904b1b6436d85290a7d20867a38f3b0c763c7a072c6f901ca130c7dd480985fa15f2300c7e10c023a123e0d0ed0531132655d84c915911ed60c287550c251e5e38186ff17f91e3e38e850110521b8437486328ecb1bbc3788c9e8d5f197c0dc46a78a4a158c0af46359eb60552319ce6311a9183e8c8815a8c13126c5ef45eb97fa2fe45fa8bef0ce642422f1cbf10a162f822edd0ed0539172e0e98567228116862aa8bde8b3f1f047748ecd088e3bba2c2c6651f0d15de0d881d68ae7039c432454b8b6e06cc2d640078e620f4c00384a30876103229cc55d0a163ea222ac4551bc9148e543836d12f5146e63e8d2519c6142465744e39a2233442bc8d3889b708c412044cd86e2083c0a744bf91f2347a01cc125097e00e2264cad30af62af2222cdc51a290e9622284390749131e7a58f230c763d22196c32d1dcd024607d8090893b33ec2af855d13351246563850b157111c66a38d4f0c4e34ea221c7670eb63dda20cd17322e10ebe3c185650d6e117406782ac81c7198c071820b0fa10e2e37484a3094a3aac27143798aba0f045ce9148855f1b74373861c855b117480d8456852f0a5c62f865914b10a5e32b865514510a4674c8a590c9a34ca144c6570caa280a0f8c2e30d5d05f63b5875f0ed214c42d041798a4a1052049c231048d023e17e809280d314ac83e40158a0e050a008c01500221d7c034808f182901a6034875f002a0a2205fc2e302f901a688b801500d243546184069802a01a488b8beb02f2309c3b583750e7a00446e182ad0de60d8c05f8c1f0c4e439c85a40bf8ed60054034911721d62faa034c75f00d2141c2f582ad002a00441ba8b7d131a054c0f882971c7221c416c80bf22f507c600a8b7d055a0dd44c68153095a0dc4886829120ba00447ed911080d30ab400a801106ea0dc41338069222e2df40a9898c80d3370c3af808f092e12b4379836316fa2634491910d05221e5c0f8905d0992215442e82af10ce0b641798379098e45ec8b485730aee18d40e281dd00d10e0e32787c2855b445c156435b8dde193c2fd42d58dde39fa156c371002a2a62153c76b0ed244d20bec75f0be105e600a8371222e2a64008801506ea445c6db817906e21da41b186f316fa302460a873f02a605f48868beb092e0a5c71c886b059a1e6c42c9169071207e4415823d0bb6307a14bcfb918690a46410882510b20ab4166879722f6167c71c41f1892e054c39f87b50a6e167c2a5417d802a445c5be81791812054c0088c1506ea36dc3b48c3503e205f461642018a2e178a0f8cb7d0e7e1bcc1b184cd047a08b41668e8b054e18ec616417d8c92192c60f8bd90b8237c20bcc375002a148c4c6402d892e1dd200ecb0b0caa2c0200ac20100220dd46e18179003a1cfc00a802d0e421bb41b8876b0eae0d8c1a582910a26221c2c783c9085612740f8919f1616257c58080ff02a619548dd85fb047a133445182ad049a05f40368297059e0b8c8bb862d090e1a9a0f8c513093a07c2148c20102f200441ba8dc3003a1cfc01687210dda0dc43af82d5052225f46628be30552070c2a5864f0caa2fa48588bc885230b5400a834b00220dd46e1801d0e7e00b437683710ebe0d8c24b850f052214dc42e82d906b6070c29082a91616193c32a8b11216246aa1adc3750b0a43547b642d580220dd46e1801d0e7e00b437683710ebe0d8c3cf8c0117be143c290906d03860b543278655180e42c45e642d58a6e1efc2498d6c840300441ba8dc302f2007439f802d0ed61da41b190eb04022f7c2878933230230141dd8bcd050b) (ReplayFast.packedGroup 6 0xabc1ff88cf026e33ec5d682450096103a0ddc68b0169016604881bb00b113ae17186ae855f1a241fe861e837740d429882af0826437c1fe82e7072a06ec0a340599d5208e438d85f51dd20162256c3e9023a13aa02cc091055e0ddc02c82390dda3aa485490df048e0b3c17181f91de2356c83c84ad0e7214dc6cd88071286260c5f08a0b05022f3c32e83d314c9250e37f86ed0a1a20445f7480792862fc44038bfe9287356c6e18e0307dd14de39c8c0d17e6306c4c28a0d0352361486e44ad97da30bc60b91af131e285c39d855b050208b45ed8867091a105c5a042af84721c6c1a090d7067e0abc240812d067b2eb486f405981220cf42568ea904721c6c2fa90a921be091c17381f9124a341c778886500b2141c2bb814880b30b8c6ad823900b22a2c5478f751535016625682390dda265439185370e72250c24a8f7500b2282c1828f4e928725fc50380f70cae250a29bc4ad17fa263c8b78a17092a0e1c32b86c70a6d3bc638d9009072204b41a2813f020e249a683c2390e36435c19f83fd1de10cf611c8c0d17e63dd46104091867a341c0484f778a2612848498fb70a82433c233906d07f60fdc0148ccb0e5a08c41244d078c5a21b63148c2490530f2401440dd87fe1c74098852101ba21fc414834310da186a19ec33d0a42341a19ec0910c5218b419e8c249ed3074c8c44f4f8cae4632403c49b0e363d3c2bd86e7100d3c8e2af8f68867b3c8c04886290c5a3ddc61241ef846a08c40f7802907920cf42084f8588f2103a7c0c25d1c3a08aa7bbc71b04723aa42fa90df048e1ef472c8f7f05d2028c0538f811eee1be429584c3829210542618e629eef02443168f7718253e06871900e9eef02443168bf9012218b411c8c331eea2fa22d9c73f0b653dd624a85790a1a1c6c40386e70c2a0d141bb811d211d201e37f871b204a18741f4866909ca201c4134f6d86ca0bbc2ab8f69892a0162048c09118393d6e28c813120da07540e78f5b046a0cfc80382489eb7146405a8f4b87f6104a77bc51903a641b2048cef701223d2c28c8d0787fe1c7411c8ea91c7a27f47658d07135200a48c182bf0822012c1224ef59dde3bb477a8f5b00513d762fa8247054a00a423984109eb703f40a24105820a00a27a5cc1d1e963bda7a7c57b09360d041a28377023a3b127a5cf2301213d262af855113613c8e75482390e3617d486f82471cb21ef477fc2e91df31c5c89947bd8e360af415f90ca8beb0bf481b409181223032161c2ef0e021bb424a82c3023a04fc07a801f10aa3d847b985f5104d0b0e39c87bd09ce17d41614091983a18ac77c8c1921be08e41238ea90e361c9c6108eff01220d0419f8fc3055e04743d8866917e62f8c2bc902281231f2415e9009220a0ba427980911cb119f6328867c9e3f0db45484f178e721de2785cc1b0c0e308277fc52108053be64c28ef91dfe3c0e754871b04720bd41a28ef59dda3bd277fcef91d5208e460e90df048e0b3c5ba8eff0ab6303277fca9106d21cfc0fc86ed1836191c114822b0f36026c8b4827b01ea03dc5068be31cb214ac87d4ef9983a3bde3158c189deb3bbc09480289c7b08e471e4ef388fe02d20e2c1c520c10e1e24a80f7224a0e1a778c12d01693bbe1188205048d3bb610a91449dd324941234d6d92ee157c4dd46a38ece0562253c4a71ad901ce03986a2889b0eec243844c80eb0be403a4dc58a4e3712318c5110c610a2e1b4828a9dcf0dbc6d248e5892e2392772c7830aca16da26cc64909b116ce1b38da480eb159c0e980750b6506461ba80830ada0642408c57510210fb60a9855507d93b8e3c2880a9da319b440143ed845a20741f64ecf8ace074c766c18f1fca050a75cc1110b0d3ace16d82e10169086e1b8906b02a2086c10486e91d8e32d2665c0a51f01176e12582491996176a220c56b030a12940ca443f887e110421c84471d653ade2a78fae9d6305240a281cd027123561ba88d49d5708c40144e8d93660542745c56b0a4e3dda73fc0cf0115039624a86490a6d000600080e48c6b000431a42c580020b123c7c0010f1d18ce00086328c1f00043074e6380023eea1c5c0010715396e000919c9cb300048dd4e3980024642071c00101c505f6000817c830f00040c34b8780022e1a719c00120792eb60008bac9be300048ab4dc58002456a6dbc0011fad367e000914e8fb700043ed4d878002452a0b0c00102c128f60008a3c908700044214d6d80023b3a350c0010d41100e00084028917000424542a580020a9268ac00122151d8e000876289ef000427b4cfb8002418a65cc0011de132d60009066973b00047194a238002288a56dc0011fd92b260009010957b000472c4abb80023f424d9c0011fd1249e0008fde924b0004755453d800214f23e8c0010fa11cb6000872c872b00041ca43eb80020faa12cc00104b1248e0008f92924300047ba40b5800202d2014c0010051247e0008f5a92371994822491583f220b2488c2eb032d17562dd870d1e2d173e381849505e2175402cc0590b9e175c3dd45d58e061254265872911721fcc8b085d5101d21de316874d0782241435e86bf0f7221da487c1090a65242e2ae83c101521af435f87b9108124166c6889a91f70bac72d48f58b7a1f8a475c2ad11d60212066c5650cba360c2db84c1019a062415688eb8036)))) (q (q (ReplayFast.packedGroup 6 0x3e12534c091184929962ae90e892b712542858a4d0ee616e44ad4a4981222fa4048854518fa287c0258a491cf23e0c6728d271a8a352c24a85570b7e2934536864b230231c2526c6ed1b252926048854518fa287c7c1804b064629245268645144a2e740948a6521360ddc8164a6594be33740e28d1e94bf192c5eb4a4d97f203546094a4980961bdc330908323020f546df8b870432434c36f86d900c7103c23c8e7307e6018c22c4a1f8122012c38d82391c0e1ff424082cb00961c6c11c909c943b18ac54949ff8c8e194c52e49fd8c8e1944630428b851631442ae8c9093c31ce439d8d409393272464a8559188127262ab8c5490130dac1b289fe8a8b04c438e804b101208641038f5b1c2a14840a38a3d0a8a22f47cf45e78bce1052404cf5b048e08d440449198b8238f243cc219040e00a23f6c91f0c7d1f767d3840a8d4705ac0b686e50d4518d67de876b0c691d662e185c5020918f63b7840e866f34f43268a5e81e70cdc0a240918096196c07987831aee06e43ed809105ce196c5ce871b1ace08e431e80b48e8f14647214687820a36da31fce39207d016600b83e50d0e0f4437b816f0dca1b7c36c80588c7b04cc1a244c982064202079c0f3091f012c204c3d902e714ac20a40f3809610b40b9804b0812196c5ce87ed0fb61d1c09480fb215204fc0a28e150a0e070c32d9033205a0d0c817881301e61ac41dd814b0cd2123c6ea8465149221e4546448f9c3a28bc2478bed14d21dcc6c78495197d123e517848f143e21e450e448f9c3a1c84376822f0452236442c8fdd0eb2380c41d8bfe82e7012c0b9842d85c6084c12541738c7e012c32d8b9d02521d1c20487ed0fb61f740b9813f028e141c21641738c7a05ca216c1f901ea356c8548991004a13242168391077602c424744c99c3a03d47d28d5b1322196c376902f205a1ac440986690776246446c84c914d208a42f6879b13922ae2264c4c9070927268b48b7e8fbb3a84154823f02e518fe02587471ab6196c5ce81290fda2644204816d0332092c1dd902d0c7a18fc09f82a90a0e03d4216cfa506ee1bb470e891911b210b453485ed17d910b67cb8e03149a237a204c04b0cb6003e5ce80171b7e1fb43ed86f70fba1c6c6b38239085a1ff4204800f1eb9250e504836f130124763e884f702dd24663f9822f071e278a307c3d90a56183a45ec521216d21f66f280cf202d05ce0b986b0801f1d4400785f08bc703ec7f0423b8e361a2c11d861c87330e642f1487b943e143c4f147ed8cb61fb45ce48398cb611648af846108fa1d7484a47eda2d6170c36c908307aa105445e85f50a4208fc89086b08f23021483c90168edf11e422c474785ea32e20b9cccb0fea05cc34a460f87a205bc37285c50c1d1a1e0b6819907ca13da264c4c911be380c3c88b728c7b196c31e902e8c7f092c0a3863d85ce15da2fbc3d107be20e40b785c51c7112b605381738162075a05cc3490cba05cc1d740919eb6108a025c0910172012c25684228b4f1f3420a4543892a365a211c7830a62104c20a842308fe120486244ad9eb602e224fc64b083635a21bfc783069219745a183ae863b28341b38b748587153c2ab8c848517155c2ac8c3c83df283c1b38b7682e719a43f640cb86da03dc8c640c5893e12a2061c50d0a1e31ea05cc0c5181a031461080cb12321c0406280911eee07bc548852b095a2f442ac8bf30a1a15e448989170dda2dd41b2839b0cb22834171824b0406084448f84df130a16346008ec91e560a2c0a9817301860dfc34380b90a85032e06280cb1819071624a85790aae3b1431e863f01ea448a065c91d12320314191891718422dd4489839917c62fcc2ab8579092a0b0c54891311f7e233c4c2834d063a3004065815306fe1d1c34381c50a850b0e24a85790aae1ce438086ed05860bbc0e185a710f621f4456832f0bee1dba48ec0912152202248cc0c5009630622ebc9c9044d12b61e98414873715e439c8b45045e070c4308147095a104a062c629009630a439380c486fb1bfc2ab80d50bae203a0f7c52b01a7044477a83c90fed031637f8739012242a4404862900961a5c3768b77181e2fd406989871b860da40f78be50a5616345bb898706d215e448c8739123a1bb47648c030196054c24d854306fa0dfc343839b08d6031432a8fd883df1bfc39c862900960c8c37680d51eda195c5499131141d034e5bb8fbf15263db45f286f90a56042c70487b101a605140a483db0db61ba425281ef20660d02404c71d02623ddc2908e1520da40cc2ef8809068614041fd8415144643fa497c65f07d61ada467cec106d20dbc4fd48758ac230ea3dfc52b082511162228ce889cf1a2430d44e587d213a20cec92f11b1035639c85570af21bb4116823d07e21efc7b0885f056a067406a8d7a8377316c6ad822e823f1e0c29881ba81ab43bc24a880f01aa1394273811f1f46014a0ddc1bb0d124312419cc79191d1d6646f882683771e0c2989133218a43e40dd461190661d643084105823204121e6c56907c206140ac83cd1c710f862b484a3123e38e41f0815e8b93172437285c71c720612403c5510aae2e7a29bc9e115290d263c18ea6867b073c0a342af8f0604de32e8d831c663b9202cce6302a9012e048805904720ffc4fe82af10ea012c19e858b0691012e71e86e50472) (q (ReplayFast.packedGroup 6 0x1bb41f8822d103a1c9c13e90510a9627ec50285cf140d152e2a5882796da44a45f3454b8dda152c2e7912917ed152e5b981c516dd0d7e5b5912917a909f60098ffe84f71bb4115809b047a0ad4116881d059e1c9c0098959222a0df45bf8bed162a30bc178827b04a6176413e835f02ea17b21bec7230e4e004c37685e112b241441be832508970dec7918b6e86fb004c584837d16090e6e6cd8d851835076e08881da823f14c408f82af0ade316c1f742819292252a0ddc01b01090396072865b1bee264c6b381bb0a9a26443c181b9175a14c42a541bb81ca37dc4c98dbd077606ec4ef869d0dda356c11e82b500261c843938cc5101e29ca0ddc0e5132637dc0098a79002623140728e3b132637dc1a581f900262d8c00987210dda1c9c6628e05157d039600980e5050206ec8388561129d06ee14088350e0a356c1408a950e76112c0728c5b00261c8437681bb11b220a45458b970a561c9c376839b104d20a638c84a107fe433c23390471d9620a241ac01314e1209e547859b1b72209c81a841307fa1cb2273c999137d0a061a582810026257a140c0e505021584009907083b71e0c2cd8db90ac6152c81f87a3006a076c36d86e509cd0a061a58013050220d2413cdb918921ac2140c01301ca0db43768b6318b608ac12e822f11b21c843e78b9720e22f144f58281016e0b3c1dd8d8116723ffc4134b9fa27a088a225c0e50026112c5c38b9f18aa2a742b0895298ab004c53cc34b170d112e2258a778026291a225cc55129e315454a80e50026112c4778a770026039462a8a951ab634648384a7781ca316c62a8a950e761c9c54885d91ab61dcc24a8a73a0a22a2a225ca7314f2276c1b7844b14ed315662a80e500260d2c4b0896b12de25140fe836b1a3131561a580e500262f1439380f7161e2c2c31c8b00978b27ac0fe8b0a96c71ce439d8b62957f03dc1b6822901961e6c6be40e580261c8429b8cc50a6e03942af894f00260d2c430c55f12bd14de1e98bb5091903960098721198a14dc4a7834b01c914de0728d5b0dda0d2c54a85370d3a41ec11e822b10c20ad412e9051178a31541dd80a1016e2afa62ac705082a2ce4207850707d22a2c54d8a8f092a43ca5e2cbc5077630ee0508a8a978b103c1ff8a8b1522176405040e58026257c5e28d5b00261bb461d83bb01ca2a5429b8a790d3a31467cc80b681cb356c009905101ca141c285850f055e2cc261dcd5b00261054207850707fe29c4072c6ed01ee2c545878b0b160a1ce40724bc5802627ac0098a7103fa20d25dacfa7081d2e7e2af855d069625425c3cb87162e15844b14b878abe15744b04a5d97a215844c2497792ee35b464744d786e2135a3bdd0c9041e0b8c3bd49338e061c1459a487d8cb2192c52e40bf8cbe0b8c05f8933042621f41504b4580261d8258cc0bf05c6084c3bd8bb495bb0d2c5944acf894a2482561c2f104a6054c1af4ab58e4245da4ebc9d717892a9e390801322ed29d610b8e8694db145c25085690efe299671c858e949b33e42b88cd2949315842aa8b18943f283460d912916e928765068c1b181a2fcc5ba81a921fa44a24ffc36f14192796509836716f52786362835892d31dcc2f6849501ee29d24adc721206227743e28a7c926f363c3cf438786da0e1a478c55f12d120265068c1b16ea20244c24075812a042403a48ab8df6083c86488ab027923be1a58a90907f004c77548098abe1dda2a2c551167d13f632d860e807b0f6401e448f857e09221dec3cf21a50b86170824a86ab3fe47548878866f27fc19b42cb93fa34f43258c6283c304c427e409187b2024206cc91f02b1030e1b690cc8027123c00940918a4a036c35184a3094a21e2025c559210a35ea01ec16b02da1b942e185c50ece38e40aa4013818602440258a1f002600f43158809156500f64048ab48027012c40480c3143e287402580910186004c1b1883f152d004e0258091018600f44ad801315d100f60488e790096030c2a283bb07ba0f5401e8a9515862a9c285849514c900f610b82ca8027012c04880c30a8a2b944ad8ac30a16030c54a809113ca19342a28ac3092a287c46b804b126e39e47d283230dda004c53680d5159d004e54a85bf13ca23bc4788a25154e15748c68f7109e21dcc3a7803d06aa078406c83bd0025256e10b8eed0b0e03f46cf493795ba202610b87fd9dda0b2e2c3913b01fa13da061c8090c56024402580c305962f92061c8090a8a030c315809100960b2c7d28bf50a16125449b88db1bae198c1098b9d049604a48178c2306ee181c61440c3901218ac50f8c29101218ac50f89e10a8a012c06187fd0a16125459c83bb07aa27f43b9855d17a5030e4048a1f0c5615144ad80c30a16330a4adc5451012287c7d2862b0ffa0c8c4ad89fd01aa303a4adcfa50c5627843fe804b064619848c089ff01aa256c2a88cea8ffb18ac5fa42cb9c0e1c6c11c87fd09020b2c84e4809812229241b5836d149a20245f44a4d8122012c2988a131316198c0e985e31739202652480910a8a3e0c0258c7d18662024331909b173a04a48168c1317f20ddc0e24a498122287c2a28a4917d202445268b438a162fe25a0c76917392936048804b14da2d04526855d17ad2d06025809114da29a652f8c2a949b29a40488e791f062fe461584950b7e2932536ce4d07aa) (ReplayFast.packedGroup 6 0x14346684933926626942ad8c949267155c2af89c0925f2c9c2858b32923b1cec57048d18e061c1459b487d8cda34ba43ac3d915c920e6549836d130d20ce0a480e1028d1f4e78f89848d6f017c14e42a580b60a92194cc7d0c5a0b4214ec0130e4245dc3168eea84e30f644e2409b87b605ca023c3db008e057a02fc09b05c6197c35b875d00be092c108820300f7247c29581850a56462c71c405f813601ec138829d0dd60b8c3e986b115ea017a14ec27100f6026c041837505c60a7435842718136413404d807b06ea004c13882e30cbe17fc109832884e321f404d82e300f601f413886af8a0e1f02138c27104950ca6121812105310a4e2858b3080fb0dd403e8da680f7026c32f83290146029c497875d052601ec89a42938652029c052809b05ca1ac434a829311561aba3e0c413082a0fe41f346af8136176c19482e505261abc32f868f03f21f5441c432981360ca42edc5ff230202fa138c1f900261c847758cc520e23d94138879e8653026c19482e30cbe176c04d84eb1322004c82683630f8207e4419483980262644419c7211dd633148388d191ec91f0604d861785c6092a194c09b209a21f4393809b0cbe0b8c858875f0d1e07e4009904d0d621c847758cc51eca1e7c1248cf30c2e0ca2347c7c104890a76171865f05420a741018cf08be32ff42858bec8a8b1a3c12444fd85ce17c2264c545164d0e2e6418c0c81d703ac27e42d19ac620ca0e2c7011265026e16881c500b2026c32d80130e422e7441c8b9680b3196c2b5905907b2016437284c909ed026e1688f67038a0b4432d809b071635bc56d820d123a009455e4813996e15d4468438b8dce0bdc17c87d11025026e88f838b1c3a004c04d8a2f0f671bb43c88f650f3e127c838438b838a0b4404d86f70cb60f5403f916b0dbe1b9c36c8063882a148403141c585a2071404d87b1071621f20e2c09b038a2522242d12717e9071639382d1002621d47438215013624dc08989db011227c40e68c5b1ece025417c82f7133e2d7437689f3038a12143d9828b0c5228720e2c013038a152a4f9c5211f11121639c822d07e23d842b783570cd21ac45d683f5090a2b2420741c5943a18a46078be5038a2fd24f8c109074e38924edc65d078e2ed41f9499f802625641bfc62920fd0b4604d82d10f060dfc32d88d3129735d4240853108250dfe16888751b8a026c168837f10ea05f429884150826016c1d4892509ea0f9a43ac09b10f913f643a899e85a30b4427e809b126e252c168499793fe26124a5c77710f924de3fa8e9490fb004c43e448d88560f4c7c2848c90fb3bac3148791961a0d2c549477d9692143c59442d18e42026c00982d1172e30a43148c2106fb196c41c8b9c85a31e444c888cf1c3a004c04d86ed126e196c5ce82d10efa0d2c702824f063202e441c837c8efb233c04d80131c0a1bb43be483985f232e23becfd5161e27ac3be8aec85a326444678bd310fa3874376824f063208bc46c8b5d20fe0d5c7ea82d121122dda3c8c09b0f2220e44a4cc210c5230a241cc09b126e1e4632e8b9d21060f540128791107124de4ca80130736233c70e809b16ba1bb411788d9126e18a44ac83570cee306a49bc0130736233c04d8b5d0dda41fc607881118051e46021879091e321748378440918b0d9c5b94117822e0dcc02a827b82a20f6c1e489b2813709ec04d8013106b3edc085852b104f1ec42528eb08faf392c558855d154518467b78b028227044c10a82050c211ece58485590aae2c5a367ccc50aae40c213dc09b1ece09ea1d3c109218109ee39383a704f636f471d83bb042e1c840098cc51c0a2e5c81890710f3e24dc3eb841b1bb5044e1b9846f029e044c4d9427b84f60e9c04d801320a2025474381090dba1b9c17c8215124a0fe430d86890d16288c712813f0112028c09c461186e618421d3c09b08ca0e9a308c9b30d9e05422a5caed06ce27aa232c0951d0e0bdc17c82150052112e1e383f9081d0e9e4c9827b8e42004c3938723198a2e5c818905104f60d2c1bec95b152909ee009827d01aa0396232911913b5035600980d51609026e072827b1b8a026c13d85371b6509ee04d8ba704f614c4157428192be157c581427b932a026a0edc8f1164a156c4b1411f8a4a076a075c55f0aba265a04dc0e50136085c71d409b919e026c14080130dda26244a3895f131e1cec116881d225225ca04dc8cf0e4e026a05cc8271409026e70e839b01d6039400986ed0e4608a404d80b916fe308461782f10b7a3714828833122f22fb205ccdc50dda0e6c116881d143e1c8c0099051023e0c9422585e081370e6c115809b045a096c5768b0b161e27ac2de8253017213c4580866900de1ecc35840eb919e09ec072801306fa092c088852b10521ddc1248205042a051435880a3014e247c09c80eb0c210df670e86ed073608bc46c801304f61c8c1be854b1b020d5a1bec6ed002638741cd822d04b60e9c115825d047a0ad4393895904960df40fc8b7f17da30bc05b85cf07761eb45fe43a787362bb45858b0f13d616f41298d81074d09ee46780e505ce09ec3bbc1110a5605240a281af03ad09f613e89f10c9227ca13ec64d0cae2d3a13dc0131c3a1bb41cd827b04fa152e5bf8b15142e1ddc617427b9c3a0e6c13d427d8dda08b440e801304fa287c585427d8e46))) (q (ReplayFast.packedGroup 6 0x1c9e39380130e42331434183a70bfe1c9c1a58a950026256c54d472786560e9e160862b10120e9a2d5cacd0aae2aca19bc52b02221d9c2d542cb8c8a0b2c4c9882b04262892165c2cb23020cda341c809001a186e298886d01f6173e2218b9c874f004c3c842c180be004c390917700be004c16087af16a2469c5588b5f0e760e9c5a585cf012a434408b81130dba1b9c3b08b2b07f2155c86c861a8583017c2e787af05822954868834b0d050b0602f8aa70f5e173c1d3805f012a434408b81131cf21c9c1fc90e10cd2304c60e8be916f6284c615855705811ebe02f80130e4220248bb45cf874e004c00686fb12661ebc2e7852b02221ddc0a281491052028c06890730272092420982f90f691ebe499805f0e4d008e65a80230f5d25162908f4a9267202400643a7874e27ea417c71907fe463c34243a7905e0e9c494c1110f450e9e49481d3074e20ba494c05f089a2024393491d882a27cc1f341438286109c0de90f8905f1c84009805f105e45da3bec5310ef921b60e9918690af32a46588a3122522e4a417c013105e14c40848567107f074c1b9818f036a0512417c80900be371422687269013085c33a8197027a03f45a047cf9a7218a46a2476196be27d41298afa8e8f0f1c08946758dce0bdc17c87d11cc90a3e14786748e4f21b460e44fb893615ec73044e58a2613ea226c00d06560034194905109ca18b422686059e922f8a226c5310c5a33d402f9051089a1bb41148859065e2f8c3168727023a2fca272c05f065214c473c800d089a1394274cbe90abe262a272c6ed04522164197872700be2fe45f4811da1de203c07a83bb028a104408e84e486530034195832884430884728432b8b8218147329065079626ca194d051001a173c35b805f065218b448e8c1b17c618b400680130dda1cec1148859065e2c2c5f98c0d101e007c1dd80f5081e13341f48809065613a235bc05f089917ce1758f708b9f247402f905118fa2fa4828805f1cf2017c37685f3183a2fe42e78b7a8be7017c0098b10889b214c52a83712092133417b810d017b112c65a400d801a004c4fd862b0f21003635b85ff1ab6032c35b8747001a2a5402f8993017a02444a8873b00261bb41148859089a254c4aa850b101e140e1dd8b38889b1bb439d899312a208a442c8b3920a20eec61d8a4682f318b441f400d82f200341b6805f131618ac41c4179801a0dac1b6805f002624a40bc85ff1aa905e6316836d0026215a006c17913f618b4315800d0196004c048876082f3032c00689fb0c5a02440bc83d3002641441a586ed12d62d3c5998b1d018623645aa866d1bfa2cfa006c013001a1134281862b15ba157c6e0450380be004c4dc805f0026157c417444d801a004c226862b15ba18ac065801316723704315801307762a7407b873b0c8e1c9c2f6444d8696032c59c801300be003455883d50899003635b8993002629e4393800c817302e45f6400d8d6e17fc4c98605011a017c51280cb00261bb4298905108262ce428183bb0be60034114834b10b225944078962801b1cec74b8da9001a3a3a2f9d0510d6e264c02f85ff144a17cc00987ce8c0b0864728444d8e4e25c2065c6b70812032a158c50d0a0e1bb482884151266333c2268c44819727ec31580130f220ac406585ff1ab5032e4fd80cb0c5a2a42158cae113f6032c48e86b7129e2a3c54a86ed0c8e1cec2ff823d056227745438a950c8e2b22065c60513f618ac41c860506d60db43a5891d13f618b4009834b019617fc4a24605869618123bec3d5082918164b4877d123a27ec316862b002618145a649698efa27ec31680131326292c3238d6a8efb24744fd862b002626f44b789fd06962ca44b6877d16ae03dc39d8969154617b24b7c34b12dd113639d844c92df004c4b79051052727fc1498b2493ff143c2868b2292df017c4de85ff144a24740098abf077627fc4b1896f20a21cec715896493ff26f42ff9051123a017c51289fb137a18ac0098b0316c627fa55fc05f137a17fc512891d002638fc0fc8b6312be1bb455f8b02937b27ec02f8853137a292e00989fb0c5a24741a580cb969e1cec82880ca8c0b460430249718696292c4b88aa3877615224b8cb2b12e22c7c5af80f70c961cec2f64a4b965625c458f8b5f166e03dc325873b0d5117de33085f6937b18b43158b449267292c2868a38923b017c4c889bd1266264c31689768c0b2bd4009891d0c5618b4302873b153b0d2c5ab460586962a8c3028b4c923b017c009891d22ea2a741a5862903f2420c5a84af580be004c3a08a55066e420c31581f915392b864c986b695832acc2858ac095b72a2c2858a88943b142c66a47cf943a1cec3e74a1d86da0d2c50e4ac9952a004c6f38abd88361e7a558c01316a218a45ac49bd926618ac4d0c9a10aae157c4de49a19922156c4d04aa3869625b43768b290efa2afa54ece47105e2a741a586ed16962cac2878abe953b19346fa4951953a254c2ae8950953b157c2b08a9c94e703dc8774a1d92d22c0a4ffc6ed047a0ad407b896921de143c59849698dda08f415a896901ee2afc1dd90ef03f238fc59a49fb8026017c55a49f1968e156c4b540cb964e25ac49780cb166527061dd87ac935b0da41f649a59696143459b40cb892a032a4cfc99f13821554677499f8a1a156c4d649499a22) (q (ReplayFast.packedGroup 6 0xeec1e147598576062a343c65b0b21160e4a9842889bb0b3c85d44c58e7600343768be918264694262836310ed131645b88b90e762fa4609855711e63072080c10101c50ede06d875f098a0edc26e4181949225840c0896689c3281c4bf8bf10c9a431a1f2c5830eb213820b6c66307a2082c0b683e50d0d1abe37786ae866f1ba419b40c38de6030a03acfbf00e91ef615d87bc92e31bcc7b9496f8a4e3da2485c50f12151c46381871092db143475b453d877a14f2438c64f10e10af615e8f7e877b170c1de47658dda1d924b5c4a31d8d25a63798d7e89df155c27744f18e7613c24b2c50f2331122e38e848a91ab15844ce46b98d72450a43bc55722a11abe324907688bf1584878444b8f22309a1e1c8d50786117a068c0d10896141c35788cf1f7e025408482f920a23ac2357c363041e434483588630a16414442d444b81a2003422588cf124a29d47df8e87063a152c0fc87051d25112e06883630bfe083c86886af099a41ac43180d51ebe043443b84650896008a4b1ca0506ce2db24adc8f311e90dbe4af836f13d5254e503836f12fd23ce2de88f292a32bb41b4895e9293260c1b48b7290b7216c5b74933934643bc4d548f3892a35c4479492594220d9c5bc48f5940a0dbc4be48d192f60dbc50148c7931e0dbc50b48ab94220dbc4c4486d88ca2414431446596d60da44bd434796f20da44c440d1a0a203443578e1d06e2083c83590d1226217fc0068e2108ca26541a3886d05a2193c63e446581a21334086837108ca207640e802290db003439491a5116e3d84327844c903b14c41fc83c708211efe11b82db0481119606884650d5f0dc44554465a0a203448988e210bfe214c70e84cd021a0dc4107906b21a2003442886af09950cae1e38f868157235405582db04c904de02483e6823f1b8c82440d186563c0c0688465023e04da345c6ed045a207405c41378f0614c459c841307f21a2c09b83e68d170854086817d029d1196068839b1c3a00343df9051068e15344ca809505f23a1c492821502120dcc23283f91c6e43840da86890d16288c09f47bf801a1efa42bc6e9094a128c49281969057256432b91148f7f027408b809a86bf0d7c50147b58bc22fb2068cf0301a200343da905111a21efc3fc8729117222140068c1d17d2157c4c58e8703f220b461547f996862fa23dfcdc511a2295400687bf183a1ca445c88850ff2262c403ce87208201523fcc55b18251efe088854d0a0e06144cf86e901291ed652a80d10f7e1fe46e288d1001a1bb473c822d099620745a187b48ff3234400686ed1cf208a426589a51292301c6158b7b17f2126c47a47bf81a239e452a86ed0456097400683ff208e307461583bb0fc11ed642b8b2a8f5f322460947279926156c4d14723922a3a1a35bcd230aae32b234cc54f0ab626c233ac96b0aaa2cfa309c9850aaa3002082c105124a053a19bc2f7020a451c4d940d19e0603441b98a550df6003439081091d0e025404e81f905f241447108eb10a0e14c419b87850a9a1db423286668c0b404c3028d9904a6201a302c60504a62e342a78b8e8c13155c59e4605990e324a273cb2720f625aa039c7050e5222fc3ce88b9112e3a4c2de88c70cda1a64843837b00e510a65ee907b12fd0346068842909ce2ce482883bb050238843028609001a1f846e48883103a02e4285860f8abe25fa304c9890abe2f9a292c60917b9139e21480d114aa2ce482883bb001a387471084cb0dda08bc46c844d20ee3e82226c9591e15008e4d980228853034452a800d132a387482883479c420e6426540d1822e034219bc00d1f5633d426542c188522b2a106c99909ce158462940d1801a02746e2809b822214ac0a28149035e1bec3bb80d121be092404d817320a21efc8398c990c25050e1ed83c9020a032e48f903e80bf057c3b5814e801b017c009820d156a083400681430196004c3158e0f05820ac4105909b15ca16e41dd87d101f621b43a687451526303c5868be518061c14176850f092e1eea165c36516ed0b062ff911e8563375c549429d8466091a149cd59151108360a180cb06c6085c33a813c82f33a0c5484143828605e4065805f13ca434414e41798196017c7af414382f218b4065814321a20c720a1c62d019603565ba83691309032e00982c10c56050c06588090f21032e0658143041a186c22640cb858218ac00980cb05621e42065c013041a032c02f81430562414414982c10c560b2c53b872300261c8481880d5172d0ac64048142841b050c707860f066e00320a1c013058218b458580cb858218b40658cf501960b0431680131dd6032c106852502860b04316805f0dda04440348853056230345e88bf3180215c41a342b1841a044403480cb0a4a14ac0a182c10c5a004c37681450292045c26684ad199602643fc85450562343c6608c4f19d2126c7098153175114967db84a1001a119c780811123360f243b58e8c865319b46bd4143841a004c29285631b8a00340858fb703a6050a106c0cb058218b467a820d06511a0e1f4905a8653032c0bc82c0841b1a0c10680cb058218b4194838b0582032c35b862d0dda08b440e90d1143e3082341c20d0a62088422643a78a6208860e99164841b0b04065862b0c5a3062065c6830e4e083470780ca841b1c9c1d383d91c7e0884106891f1e01) (ReplayFast.packedGroup 6 0x1c140068729054204740bb85ff1072148429188bf0f3a0034109807f1e120c1c54789a3152d0a860bb8101023a3edc39d8705001a1c8439488b90542291c16586a58dda08bc43b855d179d145626582cb8c96468a150c705001a1ca445b8177023a1cec37682a109ee145424b81d90b7e17fc165451595aa2a32150cfb7148d05de39d8705001a05dc150839b0a2a30345e88559063a132a28ac705001a14546d988cf063d1456382851485431c1400686a51b660c7c352811d02ee003406a87050e5222e474981f910da145c15046a5a1a205da28ac00d0e5222e4442872282ef00340bb87050e4240c44778cc5015241c20bbc11d0e0a00347db8db302ee0c7e39d86ed0e52132c45c88f3174105de08e8fb70e0a003439085230e5222e4460831f05ae0d2c81883e30f3e253c54b841b0b5205dc28a458383a6243a150c3710dda04444ce87ca823f047c15044e18ac6149c088883e89bb33a42aa89ba87d304444b5833701290c9e0e98ee4817f14c44c983d50fb2393203fc5ff017d018e32d86f7132645ac1ea86df0dce1b6403f8a4100c504761938809023905c62a88980823b05c436a800d07d21c14390834b198a253c545855f0a161ca445c88b70fe6217c298811c87d305c40488327864e13845f18bf30daa0fa2150c6fb06e2197c266820f05c641247b5810d05420b9404343e98a161c1400687290fee22e21f2c7f30dda125487788ad01ea2442193c4e107ca05c436a8705001a1bb441e84dd064e0fa445c87290a1625fc5038bf901a2157c1358bf487d316f4324873b0b0610a424a836322c241ec4b943278b7a1924382800d0dda2f745f480d117ca19ac29886a5112222e4305860d0e520fa42698327081a0eec16946a5912e27ea26ec5bd0c921cec00686ed06e2137421488b90e52142c4bf90490abe216c175916305a910a6324873b103e125442d842889bb0dc42de8649001a1bb45f480d1041e2f94335884d1122228c30684dd0d492136292881e907b0f940b880d10845207e2de873b110a22b441682eb11411fde40f89851802256406a916716e91f6623c840c8eef2fa47688bec8a4b39b429244e187ca37140b842098412361a1f2c1710daa003439083e5069623bc662894f151612542af850b0a06368a1f2c3e511dd1316293884d0292051425281cf02710f962de864906961b544a781710ac6149c39d800d11320f941dd83d305aa158483843e58696253c38286ed02b21e7c249855509ee3dc2169c73b0b7a0b4a1c7c7f306e20874402813d029e0eec17c82f701ea0434014838f079e25f443190cd17910d6e1ef83e512d62b3c41e41718daa05c4382880906b5017e088852b07b2056c3fb8acf00bd0d6e39d800d0dda1ddc1cc89950e5222e445b895b06b60e6c3ec84e086b700341cc8729117226542628bf317f225fc1ad8b6e898b003439488b90fe6265439d86ed098a191c11784cd01ea43bc431495b801a1ddc1cc87291172265439d86ed12b64134270495b801a1ca445b88b90e761bb4826839b0fb308bc1b1895b132d1dde088852b099a1ddc0a280a3084e04e43b5841d0fb12486053919291e71cec11790cd178105c636a8705001a1c841a59031129e23cc39488b907c645dc1a58a8b0e0a1ca445c886911820b5c39d855b0c8e132c0b8879e87c71c841a5894f2062156c00686ed124223bc1f185db20e2447c8664921910a1cec4168ee703f2185c4ee43e3a2d61b6437386df13260f5432d86f70bb60f8c03147cb8b7a1cec44288ad0fc2124c3e548f39d6a2a3a36ac6d5104f074c298814710de06f425e453d877a248429e43938ebe3a2a0a1c6a7028608241c946d58e0a209c36a873b001a1c843768be117e240c424a810906e605440a780d1099a29d417581f9181e0e6c60685bf16751b561a5882707321cec382800d0e421ca445c88850fe623cc4f686d512c221dc326864b14ea297e8d1918113b925864048cc48dab1cec3828721122a21dc32486d51b0924566628be306e624540a748f38e0a209c1cc800d0e5222e43f9834b0e421d3453c88f312c2297c0808a8a94bf203c4d9c3bb15c9258653a911e91e71c144138399001a1ca445c8897110a23cc53b89b3105a25840fc8e87223d23ce38288270732003439488b911e621745f948f38e42209c53c874d06c61c141cc800d0e5222e43f988b706961cec376801f01ea26cc4798a5e94f3331408484cd12c523164628a0a94ef1fcc4f6c0f502120d2c544801f151521765e58d8d17b9209e085885d0a0e209a3dbc89b1c120eec44288690fc21eda42ec10b0e0a003439488b910d214ac42e83bb1b921ede6ab8e0f17a230345f987b7180126ce18e86d5899a23ba0b6c21d02d913de17689ec822b26cc09e4103822a040c27b42e58cbe029417286d50531297e5458a87224e2a221d7c56321d50d2632d83af06920ef470c4a4b93d62c245818b0d1616155c8be477b81a21dea524cfd51629287e61f8559192527fe5e4841b17bd27f6326887693f728145f48be51c4e2db24fac64714bd0b2e1658a9293db0bc453e49bd932e0e6c83d898486bf0d7c5ed49b990ee2f3a4d8ca0306ce2daa4d5c3a517d126965ff8ac316e5268e335914c92c319244b0499f8c962c7a4cec2eb02792666326864b13d9259e10b908292c33a4c2de8dc903f2))))) (q (q (q (ReplayFast.packedGroup 6 0x38c20b3c21d031a361c37388c281ab003408e807500c64344332801100e61bb406a834b02ce077c60e89851842191c2af866d21462dd20efc00d00c6047403a80730022199406a90d10696059c0ef81718abe05c20efc06300ea0474008800d21a2199406a834b0e0a01cc0b3837d0b7a1cec376826f06a20d5c0ef825d06bd0df6175904886bf16f42b2866500221cec41687e103f20eec09e84570dd20bac36e84171f4e118c2b7893886af16f439d835716e20bc40ef4351892e12c46038b7113020da4357426f8c9209ba0b3c70517d2059c5f688dd0bc2181a1a5c51d00221bec6c18f6b071a1624001908d0fb90356006811d00ea018c86880730e761c144ca834b06a2307488d80d50c8e132a1a8c00d023a01d4031834b00e61994868899506a21cec32485bd06be1bb42878c1301a2303c4a48b7310d608a425887e286bf1924008870504df1bb439488b904de207a1abcc071da2302a137c8b9092e09ba1a8c0110e7600343768be317d21f94431822b01a22b5c401434b8ef6018a137c9810bf62dc2039c5692335018e03a811d001a018c1a8807304de1df4390834b22ee23bc5cb89dd129e290c2af842b151109be6ad8e670e761c141378201132a0a84265407380ea0d5c3be811d1f6e018c1a88e670e0a003439086ed069645dc4778cc5172e27740398a4309ee12d425782d286af04747db806306a2399c39d8705001a1c8488f903110ee33121a8c07506a2099c21b87210696297a1a8c0750cca047400880630e761c1400687210dda0d2c8bb88ef0b7a2e5c768866d11ba0d5c19281df0856331424b8a8c8693145c2508794863f371c5cb41678eee2f8a031c075023a00340b3831f0402018c1a48d5b0e761c14390834b206233144fe89dc80c701d4031831f82ce01d432e811d001a0c7c13783278a3a15947728d8303aa23ac260426f9ab610ac137431f82ce01d408e800d1f6e038c88f826e82cf059c162c5ff163105fe4958a8c82cf047400880750cba1c14006817f063e059c28e8ee50f06360c0e781d50ade16241f586b30cd20b1414c81f9064e1c84662879f11de154473843278fa623fc1c284d911b9059e18f800d023a01d40bf826f0e0a00340b388950a1e1ca41f188b884df1cec382872104dd0c7e08e842b00e905fe3828fb701c605fa137d031198a23bc324887682ff020c32e872120623314150879f092e13bc39440e38a3a0c9a03ac26f101201d408e80e304de05fc110831f144a24a439d800d0dda0d44115825d0d1603442d1860117a2280c5218bda86a323444a1841b11ea23441a888c7132e0f0430142218a3a088203ac26f06fa05fc62586ed0892038c08e826f125201d4428873b049e0c641148321001a03442d1835f0c031cec85f8c011842127c60c45a397c627fc5f691b10fdd1126071826f02fe01d4467426f82fe09bc08e80e30a3a1cec376834b20e21e7c4ee894f083623541d2c3bb08290cc65cb882f0f6509be08e80e304de074c28e844308910c7e494885082ff168c26b85a3066205fc071873b0e0a00343768c7521a2214418f822f045208ac45188d906420a8c068811f20921a2c175844d0b7a0b547b884b117920e945f245a3866205fc071800d0c02168c428873b0e0a1bb42ff84eb13ea0d2c1178a97152622442df866b0c1a084c352c225048d18060bf800d06622e9c63a873b0dda0d2c1148a89150e2a4419090be86631b5426b86a50dbe035423286a50daa00347af817f10c60f0485f88831ec2096c382800d01a20cc433686070c0223f236fc6d50d4a047c07146d58daa1a9686885a28d172fa460e90bf17ad168e071811d04de145633181d30893430407d8b9c8663302c6198e53185109be39091a301c605fc0068f6711de1c846628b970f3e45dc1e0866d0c0105fe0bf80e3023a18c41dd8fb7125200341ec826e84f715842a9898084df0d2c83888ef129e158416a417f81c604747db89290da905de55e860281c700340bb80e30662233c6d98c4b02fe09bc5e78be10e761bb41508229064242fc404911a84df05dc0bf80e318960cc46d988cf0e76143c345417f81c6312c1988db3023a05dc467817f1306282c39d86ed049e0c644d2417f9896141c39d800d0dda0d2c127822b05b209bc0bf8111233616bc3b5827a82ff312c4a78a8713ba01bc0bf83bb07b20b54548417f8a0e16bc07a8a8d02fe106c2d18448866305dc071811d1f6e0cc443d800d0d4a2f845e785150aba0cc439d86ed04520c8474390bf042e446a352c7210e761bb428782a1179204242ac82290642258448a433192c6143c46240e38dbe038c352811d002205dc39d8705001a1bb46d98599051a135c88d88f30c9216f416a8e71114608ac11481f9054604f4175833109622f24068904d13562f9236fc0e30d4a05dc2cc88630a1e25222ccc1110999038e0bb82a10d4a36cc36f811d001a0d2c83890cf0b32038c477459985aa2a341dd841b0f5a16643f746df8d4a1b561a588988d4b434428ac11d1f6e05dc150c7212062143c66241778e761c1400682a1189605dc6d988cf09950b2e88f84ca82ef05dc53a82ca871f132c3528c36859704747db82a118961c14006911f0e761ca452386a511710a860bb82cb02da0a846d98705001a1bb4394838f11710b2e1508db30e761c1400687210a2a) (q (ReplayFast.packedGroup 6 0x22b41f282eb041e025413e836f09cd045608e80e3038a035439d8063001a192408a814389962c0c2858b04822b071400e8063001a1bb41b1811516062c14214850b113504760318b0b00c6058407181c501aa007439d800d0dda0474115825d020104761b18951002b074c2b381091d0e063c0fc81b5002a3a4a08ac5830a95038e77580d50e42331400e8063001a0454838811d0a3a038c1d282d481c700742b28eeb00c60034390818d223e038c3328083063e45da08ec6490e762c14381850b0996209c0c641159dd61c841e082d5031a2e5c7b3817722ed040658090bf1605035600e80d5022224a426240d59dd6018c00e8835031a003428182d480e71cec10d822e803b018c390801d01aa01cc2fb81db0d9e025417c853c80e70074031810100e6050c137407381aa018c0398609041101ce08080d5003a018c0068073022207144b583e913e23a4c19b88008203035400e80630e421b3c818855b1aae257a06ac01d00c603540b6811d04de007406a816d022a018c080800d13d619344548b14822b0dc408a416d81aa1cec0b6819300c6152c13780d1149508260318b028327018c5848063003a03540b6800d03262c0c1b8850f1616077e39d86491ce2132c0fc86bf029e03d48c6419392a20dc404181090ada14cc04a8193039a11d20b6c0d50286007206ac01d00c61cec006872102da035481882a1198a077c1008209043b19344f542098996259438083bb0f22170486942018e421cec16285ff22ee1e443238ddc83bf00748c0911e81ab05b4031873b001a1c847759031198a192406a82d510ee0eec38087030f221eb458240d58e4205b466282a11dd60074031800d01aa22e439487e70d7e1c0c3c88da313822c120b6c01d00c61cec006872103be08040b69031160a1c0c28684cb0c9a191c8bb82c513d505b61ef816d018e447a0efc01d00c61c8481882090a1a077a104ceeb0c920074031873b001a082416a84cb07761c0c1a48b0484130074031800d01aa22e4394870303bf10ac58240d5912e22143a58b0b223e16f43f0882d077607e41e1818c803b018c06a806303be09bc0068063041200744cc88a900c62c5200ec00d00c600740ef8209059a1cec1b8821d100a053c1dd80f5064e2c941428b1a864f20141dd8063001a1cec5808b030c962592166c73b0e4240c48388cc50c9621dc4b2870107761e443d68e2084130074031820902032544080854a8413077c00e8063001a447c584826f20e217fc1048791114a22ec3f3426f9612143c581421b8a4629c4061895e838b03440e241df83be0074006805f20e2192c10d850707b2105210dc72111522e5a104c721058a17fc8bb89a30f21077e00e80631c1e05b61b7816d031b29c41b6895e803b018c00e80d59c2e37b200ec063001a0634031801d01aa25442cc873b0dda058411582a316022c2c4f58aed0f262c1a0c6cb0916022c2c4858b0281ab018c0068b0101aa2c2a0b0c6490c962c7200ec0630e7600343768b09160200745858a7101aa257c1b682d5047a08ac1dd82cd05462c1c20d8e851eae2c143d68a4881ab2c244858b031f6e2c14710850d0f6d018e06a880900c5054e39385570abe26fa08ec11106b502a650f855d0aae314a031c063183604741cd80a901aa1c14006815302862f9c0b088ab1312157c70e8b7920f6132c46c850b17ee034403a8c23185630bc1bd88b082f719c4611416180c60354054814317ce15940e9810906e6063c0a58f5900c62de470e811d124a2844376824f06324004617415380c6306c08e8a110e0a0034608815317ce155c2878729117216cc5bc415380c6306c08e839b015203540a1c11100d102a60318bd501aa0474382800d0dda02a46e28be70aba0f04482850b17ee088445580d118463e04311411f9c3a3e6a054ca110e0a00343768c110ab202a45f38111124a38745bc824f0456132c16c825d0a1a201c5fb898921823014037815302f504760a180d506e20454031814301aa058408e86ed1312306c6178b79031a2f9c2af80d1023e30ac4968a7e831b0444293903f031a00641f0418d8222149c81f896b04120f820b0c06301aa050c08e8705001a1bb460d8c11068e38745bc816117ce143c43b8729117230143f988e482c3044410d41438286135c06a4143823a018c4c48bd50ac2306c0b0814301aa24a45f383c101a2047c6118e1d068e21ac615416786721b241c4414382c2018c5ea8c1b0caa04744c4856117ee03540a18be7078217a40688c2282870dc42938111028505860318bd518361c140068c1101522f9c2cc80d4823b434406ac0631ec9033628589048173125427740758cba0c9a031c06300ea259c06a811d00ea018c039873b0e0a05840b380cd0172063460e89bd11b211320c6c5650a3a0334467839b001a06343b4875f0b6e16b40ea858909820ab4042801b086902e606880b8831b05c42de873b0dda39c426581f906a217cc09e40b981721e2c4fd40cd8aca147437d865d1dca1e0c6c180cd071a07543b68589098206ec807416782c203541cd811d00ea018c039800d0e0a1cec467818d132a059a0c6cbe310ee30320b3c73b09960b5428383a482c3018c03a811d022614841e383f70819035608e807500c6004406a8115843a059c08680fd02c20f3c08a4167843a19940c681670dce) (ReplayFast.packedGroup 6 0x8a411683211ec20f7c3998d4d19660c7c85f8c72850b0fa415083e5011a02f419688cf071a068c21481f906fa062c3778229064210441428c59063e10d41e082270b76272c5db8cfd07da2d6221ad0ad195d1046377822906423e6c1a886710d7a1b2c15984cb08222f921bed07f06fa16ec70e835088530fa409e82f701dd104625883c107d61f0c5e943eb9b760acc3878b20865b149c19643e9817a0fa41f2832d0f810d6e125835b048d0cb6088832c87d314c405ec3e301790f9610a84f483131bc4720818919350b062e38fa705810f8e6f585350a3e101c057886f034f12b48c940ef84961d6412340bd81de233c1c680bd03f2081410b82150eca005470f82631c5e444c0c28e99045208b41908f61034e076c05b8521077610441fb802284bf1e0412f43df802a309a1e7ccab18d6150c66f427d9a52339c6398ec31965076e10e858d1e3a3fdc3c08f96830b2ec45a98d3305e206120c5c7390e7e36744bc8b8b00de280205ec0ef029e04f408682f703b609f4125824705be062c05e813d05ee091c12582df03161b9c80c814f021a1f0213ec14f03b60f3c07788cf071a0054717911304fa086a1e7cdcf049509f670f88090eca378411788d9027a0bdc131814f021a09f41988cb484fb10643468f071e423b647fb8273116229820edc13d0dce0bac0a780f501de233c283852103b640643b280151c3e38bc889810505f212548c68e9904fa2ec46898d3b14b20d5e3e28d3285f32e6c7fa8a3e83b70bac46788090eca005471791131c3e37841728104830b2ec40fa8a58820b0d5c51940ef919e0e34088906b02a2081410b86e90dba0be400a8185222604144b590f51b6a0a5c07783cf0a2e0f240ed43cf843a16347378efb1dbe3b5c0ba89af13b22bdc4db41858a5a06143ae8fb0838b085c0e243c38f021de218fc31f08e10186377873906a208bc13d88d907e20184384870716690ede1e08bea815f02bc1a5854486ff195c3278a1286fb25641bf911286df351c68d857919b10d7e207824707f2062a1adc2bb05d10d5e65581f517290cb6196815086a31bbc597434b815e028c17442e59b424632033c0670819097e11788d905c907b612f81ed04910b9630382e5069334842bc8cde868f19cc68b43379ce23e6c423867107823282198c3f908250c9e1fc90e0863f1f3c315862d1a5d09ee13d816085cb1e041f842dd816a0ff420942d99c3a17b463f8cb3134e322c27d8b94859b19ac43e42c5926234ea150c2a10ca619443278a2085430a8452b865918b90a8632a8657144d0a1670e86270c5a27346a38b5b19fe26b45dc427b84f60a043138aef14990a064098d010ae2336a13dc26f0c4e1112137c8131a39088632986571a6d087663b9155234215c4673421b94d635245e18d2516ca32bc3e28d4e8413295c6888b511a72327469887c5175d069e6a68b61115623340d342018402132a0efc1df16c108064558e93132d077e70e8d4d1a6627445df8d050dde26b20edd00d02b5071632d8fee836b0be409c41a793a232ac5df81a71a09064e1b484fa831f19841e785ee82db19b43358cda82c305840b6418d8dce0ee20c4cb9104a628b20c0c253146505de2af8551136d05b66638d270af644b20b0ccbb225e44b20a1c5bf0cee364426a860a822b04545f1411d931e155460541158a162fca072c27b179a15544bd40e38b4225f206ac60f17b901d61e983b680e71ae42654063979e0f045f0401d8e061434265401580c62c3c00a80730efa0072039c07300c601d4308407380e6202400a407380c604540718075002a007403980d50efa1bb439d80e51c16093c16c822f11b214743908cc512be468c8bb8b971bbe15bc53889eb0976070c22f40d5803a00543be801d01c6018c03980e5022a005439d8721066101ce0318115002a0074006811d0efa1bb406a80731122063439085ff22ee08043c882130e4a16fc33586a50c19047600e80e30a2a005208ac01d002a038c32d851d1c86234c3c1894a81c701d400a801d00c6038c08a80bf170d038e07180750e76018c0068115038a04741b7821d0285047607184d70029021e172808705b9038e03a80630e42038c08a886119890456413801c81c7007400a877d01c5040607a877481c701d400e873b00c600343908827031a038c5828cc50e06142c26540e380c6192c58040d58c8e267a03ac01d0122005600e80d500ea005403180e304420a0200ac063003a01d406a80e30502018c00e807501aa038c26480d506e6007400681c50029038e2a687490e9a003437685270222057c1dd80e30cea1f8419080690301038e49484e081ab01d4031872101aa038c66285510f3d038e7db895f0ac210ac83840d580ea0074031872101aa33142af882712bd035641a895f0aaa1e7a03ac0631616007408a80e301aa1cec031800d0c9216f408e82d51ce20eec0fc8e870202058403a816d02ee0bac0c480d116b906263769163099505de09e81970ed21d7c0868f87031205720b6c9ef165a290c59541619ce207e416a86ed0c921cec11685bd06e204f41758b0303be12c439281d88203003408e86ed0c921cec115825d01aa018c080411d822a038c00e806306c6254428e81d30ace0424766411581c6035439d8063001a1bb40e2811516662c9c497849501a21ca45a688b90b7e))) (q (ReplayFast.packedGroup 6 0x101c312851f1056141c36e81c708de05440fc80f503ba38742838a2f0d5101865dc805594c234fc6a38d1b0f8a2d6a029ccab194a19dc659403f83062f1a01cc9250cee3ff45374033807e0f1c010803f000a009c03183bd058201540848039006602ac1044033804200fc70e8005004e018c1de8a55071a01548a9810903120b0401c81df012a08ac12e822d10ce08bc46c80150832147c029829907ea03bc0fc8033104219c468b8d4103523352029c055012a0ef421b858d029e3cd47a18f2d1e3a014c2fc85d90ba220dc03084ed1a02336c68e806b1ead053e0b081770cd622c46704039877a0e340048f47007209ec2c68f4480730ef400a838d07ee147c01c8ee28213001402a803f004e018c1de8a550582387400a911320fe25643da85bb0dde147c0e3870d021212540a781df012a1aa447d8f70829f0014010803f002a444c160802700c6042402a87b5002a444c1de851f038e125483f870d12b21bbc2dd9153029e189c4f28a551c3a09ec2c68f250ec218141928f70829f14d47a940958152155c25f88f9068e1ada01cc4191e6e454c7908ff71e6201541408e1d099e02542298e291f9a3d0476c88d9007209d46d240af995606045ca40ab859a306a054c1c511ee2402031c20f015500fe00290d1004e00fc1d483b51cca0b241fb800500420a641fa8063071a098c05480331042306a054c38d007e0ed41d48e65004e0b241fb800500420a641fa806300aa098c0c48853015200ce057859504f63ce479e8f451d763cb434d80328153098c70e805505320e347978f3b1e8e20840ef80a9045609740778ebd1e7e07e421c88470065018e0028015053200848898109031a41fc0e3870d00aa1ed424a895910a6387413180630c4e27244f2829f11f61f0a031c7b512b2214c70e8063029d0426283810880c702a42ab8063098d053e83f81c70e1a1ed424a89590b760a7c07a814f02a207e4175864106a10b261fc803e83bf2794492866b03dd00fe01382c1007e063610780ee807f0014010818d05820b2401f81099f16048a01fc025004e06343e8866704c6001401082c10592147c42983bb022e0e341c080031c3a1bec28380ef015e07e40ef818905ee05441d680f50dfa1cac0ee876d0a9a17b4084803f03890bde18a916d02d239520efc9590f6a41fc0e381df0dde16ec11384950e1a03d44418d7102a10b2601280270fa2045c00a838d222610647a390d1203a214c10d82810c4e07bc1be42c1800a0084032418d800a0e0404ac0950dd2063214fc2a112b21ed483f81c70b761aa414f862713c90a7e3548379136101961938094804300140328299004215b408983a9053e197422b4021800a044c00280650532120401383a90042015416082c90c4a1c4c24786948593009c47190c91c3a00541da83a9071a000c33486fb2226407470683f707f2399438f821d0eca0a04239858d03b63d0c08482eb1e5a23642e88da107820fac45642c180ca0a7e1fc868c85330ec40894281976234ec5a98a59193e0d5c689426f845617b43b9825d096507fe3a48e990279042670e8963045e23645f688df06a5019608481ff000a1d1c03241ff800a0a0404a4109800a044c03289db000a044c012847d0d221a34164810903fe1c4c16041ff8f0a188440541098ada114c084819483bf25643da907f038e12542dd85d70739019603281ff000901962098005012a1b9c86881df002a444c70e8a750dd2316c74381f905d6141c29585210eca407409e810505f21c4424a826f077601943dd85bd12490a0637486e704df0ee40894251857e0ba20ffc0950dba3a220efc0050702044a0eec31d12c6249431c89b083131bbc0c441c797fa2c141bd8b6e838b32c44658cac831f07540a341858e7239220bbc28104dd00fe46f83f0800b001426b800520921b74744803e82431bbc43182d5194224d4654403f87ca00fc0908023078e2ce2090c005041e412417b80ef000a083c8358411007d02f6327865518dd021e6768298807f001482683e5000a021c011904905ee1b9c37186e9041e099c1c682ff0f0a246c1e38015017a444c19384191e0e3cc475f803f024102f6332868d11c60a6414f82db08a21a4420083b8810f0014107904905ee099c1c683e505fe00540439113017a10643468f071d7e00c60188121809a1e9412881ff0842077478681211e4102f61c68005099a083c835801520920bdc1f280872226214c70e89910eca03d482887bf05c2091c0118331064e0d7c28386692072460c6a883bb017a08740ef8c0908ca106c79c40bd8bda0f0c659408d8c9e19545eb4005817a02340d181c5011a02f41c686fb02ee3dac00a9113000905de1f280bd065a02341f481718a622474211413d802a444c0c2406584522be41e74037802a3fdc03291131c3a0e3417f813d1e0a0bac2e9803704e6077408288e713ee07fc38587eb1ee212640e3408d87ca02340b88217031e008a0b8c0bd065a05c40d18176850b16ec650417794aa387400a88cf0eca106488980eb045e23641ef8733186905c604680bd07ca2072075c177191615544d340e382e2038a046c809017a068c1f4838d07ca02341428959031602f419680eb0542233c3b2822d1ec2308460e88b1183110461f283ed8a621f02142c0bd065a2144142437d9c3a005437784192226) (q (ReplayFast.packedGroup 6 0x3e2082c71d05ea1bec77685df026240a43198a3d00520ed428240f99322132a073c8f51b1a2342067c2f5068a386c067407595c63ef2011c005004601d4069c50701a5008e0688022819f0bd41a08035a00e0902011c0051dda1a3403a850705ea1bec011871d0bbe44e409880cf0f921224118878f0052413c2394023800a004c03a8fbf022a0e644678a550a0e00d40fc80e71dda3efc77c8023010a03e2073ce1d01c6039c73883511f3612dc14240f9878e1dbc20540e79c3a1bb407380e31f320cda011c2051dda008c014831721f500d6002801300ea3efc08a83991dda295417a8587087a03e407a80fd00521da477c8035010a0caa01ac8cf1c3a141c07380350776038c376812105aa24d450e40358ed61d7c2db85ad081a11fc01a40e79f4a387437684e9045e08a4116889111b2216443380e7020a04240a18bf882131bb4274822910b2340c4998cdd09f62ef2082cd4b1a1632c44eb8e3518e103e6118824106960984803861503ed039e6318cd7224e328a067c0fd21f502be47a850b12a502ae00b80e7026a1a842ee8187205101d60688074812b22a46104075800a025433d801300ea07e452a80ab023a184c37f80ae814708d48144075800a025433d88cf0026387452a80cf0146370c03a843c8147028c26540cf919e004c0728a551c3a1bb4265822d11521c046dd825b019e35045dd8d010f26298a077c8a9170503663818701199902560028fbf0129033e6978d391766296c7138d34815f1ca474988b9110a05ea055c0ab063a33d42658701183102ae05586bd0d761c040f7835081571ca43b888b9110a279418e805d03dd028e45487011851026e2dd860c812b034452a80e31c3a233c00280130dda093c45484cb06321b047d28701226e177c5dd89cf06ee1eaa045c7d908ad02261c788b880cb26e45e440618dde1e1a02acc2d04d62852029c3c113a64522022cc2717b20f0449a403987ae1052018ceb3048900be1108a6b0c9e2962010c039142900160028769004200bc10b8e3b006100be002802102fa00ba01bc3ed02e100be002876b00420dc41b9875f0ed200bc0d0853b05ce0ab423e8d75000a1da43b58373004200bc1b8875f03420b9c15684170a7619a402a83e30eca0d8c828801503fe38bc01b402f800a1dac02a837306e20f8c3b280210ebe1da41b1802f002a07fc6af8052805f00141b9838d06e21da43af8021005e01840c5876b00aa26441f187650eae1bec00a81ff008a081418880650e320a943d6406583ce0d8c11788d903b50116002837100420dcc1f1876b00aa26441b1838d0ed21d7c017806103161d9400a81ff0452216411788d90496098403283bb0112065c17586e7020a076c20280448113016c1b887570df60c4c08683e7094e076a032c021000a0dc41b983e30ed601544c88363071a1da43af802f031602543d68d5f07850186002837306e20f8c024c015222501161258bad025e141c41d8c08806336fc077402f9af2022a010c005071a0dc41b982ff00c2008404481a30a6200c40a4814502c60054346841922263afc7708efd005e035c02687a50f4203e40ba80451db100c6002808900ca068c0108061071a0dc41b982ff062e012404280150d1a10648898ebf1e0e3b64018827304f23c841308f28811300141b1837306e200843b5805507c620243b280151bc2106402940558222163c2958149028a06bc2134021800a0dc43b5875f00aa14c4032835b062e05240e782dd016608dc12482510c3e0ffc01040658a621dac3af90a480ab00143af8fb5101201841dd837106e61d5c1b1809b0eca01940fc80151bc238bc02a8c2c80cb2024002875f1f6a1d5c1b9809b0eca01841b8835b0496091c05280a31efe033c119905110de141c0328197036a04fa032c3bb06e20dcc3b5876906c603d407e86b508ba00546f0899105b10186002837106e601840d183e280c32ce400287690b220e341b883730ed60d8c04480150d1a295420c91131cea014c088806480a700548898e1d1c5e014c117806111b21ccc04a4089800a1da42c8837106e61dac1b18089002a387452a911300ca086c3b28e2f012a1eb412f4095802a30d2044c0050ed216441b883730ed60d8c18b80151c3a29540558095053a0222055c005002a0dc43b4859114aa387418b837306c614ac04ac7651c5e08bc46c801522260e341258261081e0ffc0ed408982320362035cfe310dd019642b815480c72ec41298a5880ab3874628813c80a732ac4b18cb3194a1d3c519403380660652010c5970b59001601083a7000900fe6868551196500de8898e1d006e04f201cc36716f900de1e187ef1a9900ce04480a302d100860028113006641340198037111e008201bc3cb0d0d0086002838d004200cc013826300c6019470e8015022e3a540c4828103fe00dc1dd83ab07520f1c837901d00d600fc02980550b7600e4115825d0672089c2fc8f331e363b5431d827314cd01ae70e838d1e8e3c8476c8f371fee02bc03085fd0ef209d450a4037800a00840198015022e018c013826300ca3a541cb801b13b60e340c481ff0502387480e808900d600fc02980550b7600e4115825d17b20f044208f19044e3b4c0fc803680d738747988f2105663fdc0578707078226c43bc4063800a00840198015022e444c3da844f1aba) (ReplayFast.packedGroup 6 0x49e251877e801b20942944009a1c602c41c68239200602743a9800d0ea21b5c0938377001235d420c41978e76127a0cac6511019001e2938006815b2234056418b8e1246520c4cdf1212505f6314896882eb001414d416b8dde17520b4c55f070d05865288a2b121628d2074c717109100f600a803d014708e4123403d814600f4074810302d503a61ec80a381462b9405189c5002a003437b819705520274123816b049608d437386d902c20ba2051c015007a028c1ba86632132082c37286e722022e74074901e81470eec01e801502d238141e583dd014605d488f8e1d02fa141c0cb818882fb00340448701051605f20bac3dd079605d4283803d002a074c0c4c5e31d56091a0bac03d02d2447c70e8e05002a003477b8fa5174e132a051c1691c0a0eec00a8e1d223e05d4517818920321b9c37283990a8e3a84051857c831300340bec8a9011205ec71641759ece00f2044c0890e5103be171868e80ff1f54054403d807a01fa054c0ef09950106020817480ff05a403f81af03123e94428817d001a1bb40ca90990b7206d41b18e1d045e22441258247059e08940c5850b015203443068ca2836b05f40b48189001a21447d2807f035e065484c85b915ca0f7433186ed010e092c12682cf036a142c44a80a91ec613c40688ca8836b430c0c5889d10722fe447f866b1102421a0c5c5f117f2062c5fb41958faa132c0ca8f6280ff01fc0be418982fa004400a866315ca0f740c48086835f29a4328864717a906564d9817b8dda05ec45c87290d7629120bdc7f302f506068b78a9a82fb00540ca81b502fa06bc1cc417d801a05a400a8195036a28944c88d5b0496065c73f82a91f4a1ca40be84cb1d3a22e46d78447030106d60ca8991002a05a40069019138a40842e183bb07ba06d47d2817d0a0e00a41258129106640b4256839482fb356c39488b90fe607140be84ca838b278c4ef880f20a625fa0dac6d90dca14840988f8d055222f40c3872d049506560b48531032a065c0a4883321fe10520d7c2a9032f092c12382bb1efd0656298865b0f06234c6ba84810825040e37281032101063654a89e91c4e2a120c5c66d01a1062687690990416410c30a41838dda1bfc3bc41818dda08bc454873b18d905f636283591ec504e60a48145035e04e20bdc9e1045d05d60438fc5014a09920b8c12d201505a63fe801482a305440ca80430065058e38187c682c3029c73b41558cb606e20a9cc5f19ee106c6994151a2ba38da0a7c043051d04f609e8c410cb228c209ec6530ca2286208ecba304a9046663186551a55043608689b70aa6266a086c5610aaa3132068c6ed0f11015e1e080568037006c21d40cf99be34842848caa81830304514865114d5015634c84dc8047325c1e08c56800b008c7818004808b26341b48b7c8047034401140378e6e192444f4023821a00140118119006d008e0a980f5023a01540029131119e008c70f804502321d9414884231c5e033c114822d10b2219c09e815105ca053a0a9c04500aa00148988fbd0b0e08543b5875f0cba1ab43fa8085055a11f4153411d82aa015608e8119000a008c8988054823b044408e405581d6015208ec153004600148988587042e00bc0fc88cf02390556246804482a701a40224151934e26bc00f89c2829f31fc645905f192d04f65ca8b9b003e2eaa097c85917d636841c441219c9e08a208ec7651c3e307c0758c311f323c5208cc967008b043402241159f22464a086cfbf000903e66398cb31a8e353c8cb8d2881a3436c0024045808a001417a8ea10552177c11a903280c70f643514045800a436c0118063093a00148988e0d1c3a233c4048c1f0eca0114211821d045e08f446c82b504fa045c086404580460014898806310120112031c111000a3ef43af8d65000a44c42c3821718b607e470e88cf0046034408a8765093a108c10e80f900c608bc11e8d2d11b20ad413e81179b2230b208ac0050b0e03440119131042e316c10a820503f2233c31a83bb084603e66da8e1d183e1bbc07c40d1804600148988587042e0342022c8cf1c3a127402241138dde107a086ccd9194a31947618d1a821308f411582b504ba089c36485bb07123292031ce1f18be271c52c806304fd04161db8bd880c7018c69940fd99b232942848d1a808b1d940228c3081f33e64070c227016e16ec69f40d181ca01566188c1f00aa309a022cc1f008a2faa060c6590ca631ba011c0232262001203ac029147a038427f4023901203440118005006f44e411882350182161c21e80fd0eae0412011c023006e12340118037000a01d421180cf8a0e3efc77684151dde464c1e384ad10663e7203ac023084600147df88cf1dda00dc00980231c3a3e9449b808500ea0e6c26540758a9a054c4bb90971d3d00de002803700ea033a069d0e30005033e067800501a600da067cfa5000a00dc088858703f2387433d8c5b002608046e28db11d26083203ac4a10a2e044403a4037800a00dc06780c1840a1bec2ef9139026208d411f9033018204fc0628104806f00147df80050026316c06781f91c3a233c07c8215006e008a07ccfa50dda264407c822b05a20974738867119aa007468b40cf800a1bec2c3843d0eae042438e80c5019e08c411a810482133874002843d06c60bd42378c5b0026008c2118fa50732)))) (q (q (ReplayFast.packedGroup 6 0x1d9c3ae8b85041200ac0fc81c703cd020604083d70b0902e605c872884c714742014261869e0e7c3a486c90b760d6461e40658dfe1c04032425f811a3c4212bc6e321c6380211bc74d0e921d0c11b4255825a0cfc819814684a308e47008fc305f618fa126c5cd0c9e46920e8ce150552041c0e6c1cd03a20916290813100ee1c7405a88bd07220d0a03bc18707ee01da119cc1317d202e45fc41d99f4a0e6439488b9110a076411985aa83b322e444288b70e861bbc0e28557181e2fc42dd8671092a0c0c0ec41c5917222141198be481871bbc5f280c317ba16ec18181c5115a1344269893c838b224446c81c4846f0e64044423393f2188a110cfa500260e64544820d920a2a1a0d7c73d1541030e5f2846917b901462658f11061606ba026c0051f4a004c1cc8729116e3d8445c87f310ba014402690ef0612030a028cbe517da2fa40288be0806b083401a8fca84370aa41068fcb072a09020edc0e31f4a004c377821b09222b0439c85bb0c461e1c44188a704ae076a10dcfa5002617c439c8525042e20e41838276842f1bbc114878710b22fd44c38a7317c9014672b8050841f2654327820f152d08564ca87d507321ca445c87f309961cfc34e830b16de2dcc00f8b6c841f262c5fc8a7317d10536338883913423c42029c519016a1d8c2c483fb0d4226a43748632805b00144288013005a014c0a6402d8a462254026802c841b1c740028e150bea2192105c3751c1214ac3d883db07921b9437484a51576396411881f704821cd40d541198b9a0e7c1a785bb0c9e0462104c6650ad20f4c295806902b2049c07f86e50dd20f8472c823104820a1c23041e7805607e46d98013029a39c432a8f1103bf2fdc2868c10838f23fc453883908d200b208fc3bb023d06ae295810b088106567c283f282eb088c255817482c32f7c2a78be0824b05840e3836b03b901463ef88bf0f3a0a0c45c88850dfe16ec33886231bf60f14339860d0c16014482b812480cb0194633418387a62ce202bc0570f8506061e9817282fb305c5f68181003e2ff20a1c5791125019668e890b194d00ae01e802b17a2001403240cd84623a82032c03d005629744c28f1f1836005437680a3183230040cb8c20805700ac1b18015087a0192020c041220101963ea802a809b1c0c066402d95160db44bf402b802a00b475c8851005a00540158eb90b0e03d4009804d009f2f2c5ed8fb317910136016801500563ae421e8371002600f42ef9139009e0b1c814887f07fe38746dd8c5b00c900b6072802d002a00ac0518fa5009a004c4bd8bcf150e2f2c5e9850d0fce22e43f98a73179214ac0a18bd70c9e132c39e8bcc8287092c1718f0903fa280a016c04d005600541548e15199612b40a180f50146004c5e48bcf17a62f342878701005901360158015002601340518423029b3e94061c6ed120e240c5438bcb17b62f4c5eb87390c9e19cc2348183030a1e3406881fd0afe16040a6404d802a013401e80151c2a02ec09b8b3880af0c0c1a8402b805636cc002802b00ae030c0be8c170a1a2ff20bec01500ae030c32a817d1706004c00e8bfc82fb005400986550056030c5f887031872132a061c01500560aa470a8ccb095a030c0a1d0930a82433c08783f70e5a046e26d8028818700ac02b87212222005401582a90386195400981df1e222f8454481fd03de281430b8be880af00ac32a801500261ce402b80c3002a028c32a86ed0e7208a4190822f002a004c454811b003a2fd4338820103fa2fe430b8a06823700ac32a8015002622a43768739045e236444886ff17e2303c0a18c1081872a3c00e8a8a80af00540158f770056005432a801311520a34376873904522164190822f11b2228c2838403041605f410681e70c2e06aa015c0e5002a00ac02b804d00261bb44c780a31d722a6c32a8423185230cc617873b01860b5411688a304b6065202bc02b002a004c37680570146014e002865500263e940298a8917ca16ec2118be90a4a2f7c39e835106060e0a029c6550dda077c2858a8b12fe014c5fa4057970614745f68057080630a2015c0050055013e2ef913f058e44e2015c0e5002a028c00a80130056195402684230e721bb411788d91152141c37f821717ea30946118f7d18050136009818880570054051801500261954428802b042a0822015c851002622a42838323007a133c098820f1c2a0bf476d80bb026e440c08d856f086210fc2cf802b07de013c02642178e7208a4190822d0ac616ec3c386710776056424981d90606253c53e8a8d03262a2a0c4c1890c61085613387390dda195411788d9114613ac10a81ab921224345f281ab17d1085639c86550dda08a442c80570909083e750857d058e40cc1544209802a004c42882090146083639c86ed02fa281402b8a0e82fb1ce432a86ed04521e6c10581fd02fa374c1a8420b9512015c549417d8e7203dc0be8be484131ce432a86ed04520c84009897d129e251c1e0881a840b42e4545420191b2228c2ce8dfa83ff15bc0c241ab8e7219cc6fd88b1126206ac06841ef8dda19f42d486bb15e1014e2dd805701ee014a0f3c50f078245244c186c921ed077e1e0817a83bb3c4445481fd02c1076e339860c838f2b4c55c890b1555071649884d50cdd070634f81c0836b14c416e40538d8a014a0d7c7430d55) (q (ReplayFast.packedGroup 6 0xb414485cd000e009c0988013007600cc6ad802b10a207e41118f110a0e44f2019c0071dee00b41448007004e004c0198ba7024a00b41448013223e22a201dc2fb019900ce09880331c2a1b4c37086e50dd221cc08382310c6500ce098871d0a0e14041548e15117a0fdc08381871445009e00981891eed001e0028007004e00b40098323009a00ec211837f00360eec0198a9315162a2454b8a9b00a217a42af894e80670dfc7d280330ff217c401987390186142c5fa8a0700a20dac06a821680671ca445c88850fe600ca00dc5310aca022c206875b088611e40ae85ad08b2006c6c4403b9f4a0e6439488b9110a1fcc434804715262a3c4768a8b13ba23a41a68a890b76007c32b881900ce0ccc01d83bf03f6072406b81b71519011e7d283990e5222e43f986ef008e1d0432b8a051416283c503801f0b76125418288ac808f1ca445c8885008e19c419982b117ca303c3618876808f011c0fe901280cf221431185ab0bc9013601682391b36028c0fc8007004e013c1cc8013173222dc7b088b9110a1e5c74983330d9230bc608804d17ed013e86f87bd0a620abc77f403380660d3a026c013035215e41bb8eaf02c500ce0268338800f009c29b802d06fe00cc6ad80270ad2004c295806907a60f340938731021e08c42498fc303063e940278489010a09040fc84610eb6001c03381df0b7a20b4738888312ae25c44ba40679e223a4c4da404f814e019a019cd57004f00b4009802700663efc428802b03f20a243cb804f015e39c47d0404f9d2622ac7884033805a009c01985cd009e00ac04b8b38809f004c0138033005a173407280891f4a074c298814901ea3d9c144808d0ff22b6c2f8804f0e72030c28583c100a22fd2046cfa505122e6445c8885011a011c5448d8d150d03960138ba681133aa405191071671014631188831ec24424342404d8d9207f4185839d140900ce016801300663efc3cb8399051200ac4c8872903f23c4407388b8806701340fc802d05120e640098033223e3c42019c013009a07e4016874d006501360518fa5005a0a241cc8013046e1ca445c8885011a011c026820d052501360098237073200b414480890fd21cf40d783c1155d011e18381fd00a22812019c289073200cc3eb8f1080670a241cc81dd191a1bfc11b4027800a009c2b1852712de00ac023807503d600cc7a88423039e075411d81b48067009c016896f0056356c144801302a200cc07a804c80a7235c54a404d805607e46ad82890dde039470e822906a21e6c36585bb061e2a4a019c02b03f21a9c072811e804f00140168013051214ac013803303f2014c49080f31ab6013208cc1a7029103ce295810b11e1014e01681f90512004c86f911f029e06ac026cdb3009a3c42019c027005a00ca013c52b00a600b42e687690ebe1dac0798119008e088c01386ad08f6104a08cc76b005638241ed809300f503ce3b5852b0e36172411d823904aa092430e86891759014e079876b005a014c0158e0907b601ec2958231037e0902029c0f306c600b42e682a100261bbc0fc81511f4a014c70487b10776124c08c825d117e1ca470e81df1f360b4c6e582ef1701014e0fc801300a506fe08584df02920af47e140f381e600b4009818381460546295871b0df208e475490df013a17d43de8f7f098503ce01680f303f200ca079c02d006614ac01685cd01e605140a4841d034e15ac0a8414d89120922079c013005a173429582a101ea042c6ad8db304be10541dd8f9b0e7203ca019c02b021615ac70487b11caa0f6c252803281e730a42dd867106a2223436382f3061e2b4c2868ac6805b001401640818df2057c07981e4805b00b403bc71b047217d47548e590145014e6d9825f009b39c40ef402d809a00b477b804d005a04c428e818f0552073c02980810489014e026802d0552073c03b8013013a04c428e818f0056080c1088052805b0134275802c81c7042c767402d809a00b403fc531022a320203bc23505b60922016c04d005a3e94009818316720eec03f8077048d01fe0168665009a14c420984791f1e2ce41dd81831f4a004c83c824900ef093411281db01c601fa016c02b0422080c026802d00eb158c03d4065839a0aa2026c04d03a201347bb806505c625141548e15049615cc7cf854680cb01347bb8177002601342e68f7700ca01d41088437026214844a28e15043601dc7528693029905de29089450552086c04d824a80eb01347bb81310e3a141c4a282a91c2a086c66580bb0462026c12582111a2a01d40df80b5126e17340268f771c2a02ec38e850700ca251410d82310552026c125821100ea04c468a8013013a10dc19d814c8137396c04d414d84ce219411f80c51cbe3a6c75682ab08d6070204dc39516cd01962e6804d1eee004c01581f90136019439488b9110a1fcc0a686551546098204dc5071c2a02ec09b8414809b004c0e3804d0732026a046c67117a624145f2404d82ee071c1cc8fa500261ca445c804d0cca020c119864f03b207144fc85e4809b3e940098237011a013411041778416071c1cc801301372e6445f88b705063d841718fa504921ac41128669013630a40bb83848417071c1cc8fa500261ca445c88850fe6083c0a6839900261ca445c87f3041e08520e3c1c703cf355c10541c7841200ac101821100f6) (ReplayFast.packedGroup 6 0x346c2dd87391992125408986490d6219a406780b680af015c1dd83c117b201c6858875d1f0a01c202bc2e31c52092c0fc80570e82192435880cf0cd235347bd808d0b7602d436680b786b221547b08618816b36843dd408d99b203f403ac19d1af5015e377808d0a1203f467385bb0e72044a021c02d0c5e006c0028007015a02d40218ad11992293c694865703fa1ce438486ef04560974664800515a2348405b85bd0776033428384148087001c00d802d000a18bc05680b5008601d402b8a9880eb18bc1dd83c100ea19740ca840f08f2115c22c875d03421ab417381bb08f501d60038bd880af001402b85bb1d321bbc03a873919ce29bc28481fd011901d6377822b0452097442c8075044d010e003801b005a18bc05680b50dde173411c90df01463aa40fc82911c3e08ac12e80b707822f641dd840f07fa2eb48af812d0086249c6b940b78dde02dc067808c816b18bc714408185c608e424582110485015e2ab8a610cae032a016c0070102015c1dd802d000a436c6e880c71275015e86d8056811307f41a8405781020eec2a4805680f32e7c0bb4057803601e4002800701aa193c06b808915a2346c6648627092a1c347148e1f0b76015a044c0d5000e02d470f8005000e2a642ab864f0dde08f415a85bb0c4e0d44003830b0111035e32780070dde325c63f8ca51c5232cc045c70d0ce6022a03ac1fd061601d206ac0071861033624a8d8b0d5101e686d808107761eb438d82390bea02041dd802d0036001c2e6807721be028c01787bd09e60ba40fc84150a0e38a40568079000e00145fd8a99019a1ce4363816913b1033688686a880f315b403c8769202902b60038bea8103436c0404093892a1c343dd40818036001400380811ba224ec6188077184e21c444582b503a2021660a8beb0e9a024c042880f1589024e1848089803e2fea040c007182a001400d8089000e024c5f580ad0c9e1bbc040803b1c2a011c07a817703f2042436186c513a6089a040c64f000e033407e80810e72351a066c87110d6222c39e86c5056a0d642848cbc81971bbc7bc80fd011902b60038e28812701dc86f80a30f7a3dfc0fc80dd17d638a432780050dde02b4179808d0a0e02140a480f5174a0c3c15a86c70479023613786c30d8a1ee411340898036001400385cd15ce349465785570126022401b8e1501ea00ec02386ef102a05dc0fc8dd9021102260038caf1a4a155c2e6851b006e001c573808d0111024e00d8007195e34942ab800515ce173403b808d005e037428d80898dde17b4185826e805b006c00390db020a00b2025c7390ce6012a016c00721b600b403b801b000a024c49d8c31184e30540e880888127436c00d802d00ee024c003901d016a030e70f886a816b001c6134093800e436c05e901d000a173404680810a0e146c70a841513e604da046c7391a9d022e2bc818481132fec5f5919717b1021656886f5156d0206377822b0452097442c808110e20222040cae7146e32ba016c00721b6006c082802c80eb007c51f402d80360204003800521b6374480e85cd010a1bbc03a802d00763854154804701ea12b470f821b013642f4084402da03a00b407e851b10d61ce46738d290a1232ca03ac5070a4200b6016873901f2339a016d01d0dde00b4115822900ea097442c8f4d0c4e02266528a3715bd02062e68007010a00146f580a31d5237440fc910701ba1054283810500ea1ce473d91b71a5101d680e86ef047a09bc16b8cb3192e310c657814318fd006e040801b0a4e36e42cd806903aa42a4779841280d304b419e401b8102006c027810f012601d2027c5270ac640fc0af84a509460f6c72c80690fd9006e04080890a4e0f3401d801b0a4e0f3401d804e81130204044810f00ea08c41248081000e0224087807504620bec07f80c30116072c4b780051ba2173401785270dde043470f80e904561224174825d1f86185415c80db03ee0eec0fc80e08117098c7548ef921be122412840898a4e158c0af87a3207e3be41ed80cb046205347e140818116022407f852b01020b8c12580b51cb10206040808b041214ac73e80070112043c07f80c3000a24ec03b8db5017a1bbc70f822d10ce3d8420c8c2d011a1fba061c03b21260fdc014408d843a02347ee80c28127080c04940c38836343204cc1f3010d0226045808100ee14ac0a281490252332c256809901120f241ed8e590235022e0c0808a815f14b40cd408d988e315c5c4899b20be3132045cdff000e02040028d5b0b9a02146da808b011a387c377822b04ba14ac057852b012638e405ac3c9082902be0fc841507760382046c0ff021e14ac38d821f01463aa4421858d043a037c0008414811714ac70a8149028a332c256809921be0462044c15b07661032016c6ef005a1e1c5304085854218bc14b4081810a1ec425286e10db6042c2b5852b010205247e19009049102163d88069123e0f6c704406984621fec7e1817110e5019e1a48d4c805b1bbc016878715bd006e1e9801a807309a40004035847235ca016c65718d1001e0028007004e019c0168033826214740c782a9039e00d411a80b50b120fec0f0402d805a019c003803b0066173401382a90a4212b410d809b049600e4111406783a2001a026cd9502c1011e098871d1c2a148407d8107005228f41fb85008067))) (q (ReplayFast.packedGroup 6 0x19cc802403387760f4c5f1850b0abe05ea013c2591f5a248a012c3d901b5003e0078017004a0244019401d9a86353c6848c6f032e3522007c025003a196c007801d0846005a00ec0250dee007438d82391c0e028c2e0862106a9007601a8027002e00940e588b31ba214c43be80c1003a338c6578d4f18de212c2ae873904522164029856703a620cc5ce875b0b6210640ff405398de32bc2ae8ce3092a22d4029401d802e00940e580270c362fec298801d116628545f5910d186a263424a873922fe2164029c3a5071100d600b81cb1531009e0128091002d009600b8023800e068c60f401d817e127200bc007003a009c00b80ad1819005e011801d000e30342048be107322fc46ea8027009a004c5cc88b90fe6196c5ce81290fb6009400b870321de203c73480f50776023c09f87f1015218f470240278046004c01386f7006a00ec09882a90a42011c04e8ccb1efe092c10c878f07ee025443c4035804e10240268023004e0074204806700260e646ea808b00ae02a2013c01d000e303200ec01d004e196c6df80350112026a01ac01d004e196c0118013006a2ff43ed8b9d081214345f68c8d1732125445c87f310d205f4734901f1816052c1b0403580460074013865b0d2e1f6c5ce8025081201340294025804a1bdc38d8d67132608e42e08035085e3fe409980d280a7004c20483990252447c454805301261bfc2bc8fb3102e2bca029c6ff17ba28145f28909121a15e46f7865915e636b433f86810169009e029801d0046004c86d8079004e285c7088c330ca600ec2908e15008e30bc03180f5131e1cec5f6911100e501e62a690eb03a22652013c0230dfe1ce4029801d0026019c02b911f115221dc283806317d2009c5f24063894243ac2da80630a7e1d9c10386e70b8602ac5ce4053803a008c009806700f2014c6148ac715d2143404b8b9880a701e4011801d00ce004c05b855b0aae156403e80531bde2ab44aa808d153d02de39c8023003a015c0338fa5002610241cc82ca80f3008c00e80671f4a004c03c8a1717fa384461986530a1a102464680a880f3008c00e8067016e155c20487af00f22f7205bc739004600740338fa5002610241cc80b700ae132a05bc399173222dc7b0829306123ecc2f540278dda009a04bc8b9112e063203ec3d507b21f5a033c6f70e363aa44c987ff047217047038067007901e628680130af220c433984090585009e454822f04010076011801d00fa00ec09880270a42011c03c407d800e004c6108697122e2fcc489850d0af22e6446082d7016e30843688831056e1bfc506805d15e6169423b8659016900760118013000e05e46108c1d0e721bfc506865310ee2f8c01c807d003900e6295871b1d52028c86f809d0f7a3dfc0b98039029100766108179012e007405bc55b0ab20e2c4c28d5717a1007606c801d0ca619642718941127e3344695850d0da220c45798dad056e19fc05ac19f0191007639c80d90dda132c117801d19a20804666409794ae296c51c872f14a5008e01190db1829008e04b802300e202b632d80891b7e026e5ce8937002e009409a8d150552011c2bb4097a1b62a6401186f321b601c432d87db173a37442048129006a387c50a809b1c52025c6738cb31096142457f409b8c9a30b204bce1f045e23646138bfb0af2045a011c02321b601b448c802321b601b437b871d08321a34154803b0262148470a8157008e332c7bf824b04321e3c51e83f71cc602562f384a88047436c0118a9880cf00d41a088790c4203b419a402380e2019c03886f30812436c6e88022811b040c6f940678e36028c75482390bea21e2011c41900ce155c0118caf146631fc6528b95195635ec7f88e2680cf10646f08e1f045e08ac04688d905463dec0c28d7b06de019c6718a3f1c4e2e6a046cd4d1fee02346a34089811238ea049cbf70c9a281a046c5bf09e1022e38187011985022611c8219091501f6003802717c501c686d806d800e307a02ec1790129015e7338de280a314c433280830982320201fc84f129900de1b28a98805b1ea402e40239a52155c659401b8dde193c0454007805a008c0e58005000e37442758007000a006c01680230396309c618862712761d2c61a850300a1006e01185cd0036010a016c0230396006c00280070dde173429880430066108c038802d063e015c03f87391672104c08a83bb08f212f40e189d50abe03dc613862719c6125433c838900da0ad411e86451f1e02f2016c071000a006c01185cd008600cc21181cb000e00fc59c83bb00fa022439c8037005902260618d4e80fb351c6a187390c9e00b201fc42303961d242a88cff16720eec01f80eb00a23422038c01b0046072c05640658cae0222019cef70065015e573862715bd010e2988069000a1c6c131807721be028c12b8b390f7a025c1eb81b5214e05d2016c6ef0f0e2b7c3778f9b04520c2c190885902cd008e00d8005000e00b431780231ba224ec5f58c1505c601f403b824b00ca309c0fc85bb00ae0eec1e0807100862aa202bc74b0bae0212021c5bb0e9a1d141808bd917f60f0428480928047006c00280230e3a04c401d8e150552148402384ad0436026c125913d0ae61a840d98e6a804700b4317801b000e010c1718077049607e47148beb00ae3324694884b011a0eec0388022811b) (q (ReplayFast.packedGroup 6 0x14d41978683081500c6034888f180e302c3368c04803f01a4030852f000a001c6008a8d00d200c4034853517de302c5ff8709160e1bbc39c80610336003c601801b0a4a013400f406180c201be00281a300e50186034888f17fe30144c0855b00d2018403786f3180e007446c8c0b0652147c5f7406f800a2a32034c00500e50186002817e80af015c7a6404b8c4e018200fc5bb05da078c0b58383056a0c3400f401b800e2c0c0348be9000a2a240218bed1bd6147c0d1853517ca2f740268be102461b640258be30c860c1c00d404b83462f8428f8bdd000a46d40348be9007e426c5e4813d0526012a034c88f00b900061e88e390b8a05bc000819880bb00140214041806e017201fc3d521a61b640914031911e301a015c70b104500a6378842480472aa44ae806f13cd00763238e44803300fc03d8ad88023144c6f4400382e600a41e484a108ce000c0888d86800710ac7db85131c3a00a401583d90776001c00884a10faa00646d980230f4e000c38a811d08b6309c020886b003a197c07740038a26128401187a71f6e10ac00c8db30faa022470e802900560f641dd84670006004437c84ff03e615bc04386450eb6197c0d2845b184e08b47b080850039008e28980890052128400186f900463f24123402389f2104a00cc0291f6e00c400c8719004500663d18fb7085600a4250813b0006004437c80190eb601a2018cfb70a260224014800309421be43d38023117a13fc7e4858b0061008e3ea842b00560f641dd80070dfa1c54086811d08b6444c275841900463c5c18f40898792299401484a108ce3edc21580110ece021c3b3910104ca029422a402980060f2425084670a261be404481e9005238e4095814481133edc2898089025603fc7118165035a0502044c3c91cb101065a98d1319ee34ec0278bb0800710ac0038755110e10cc00140198082006404c408590d60b12041c1fd005902062a68159009901863168c2680473874429845b0056309c086893b003a0184116825b004501962dd806480ff0dec45740138cae004a03ec007172d01ee003884480f31544815407780ae2b9a039c007233d01c66f484b880db1cf40c9406b88da1e62013c5bd0225002e013800b0979009e005865b0f06234c0aa84fd09060afc34a8e3b0b8208fc55280270a6201aa034c5630a2216da033ca950cee2baa005c5310cb61e0c719865b0f06002c3564063800e468a02ec0071625014e129805303e9015e3908055800e45da00ac015162500e6326825305e200e2023c701008d014e33687490e9a0d748ac83190d7a2384303405189363a42027c70b06f62042023c70f0e0e2da2021c0071989002e3c185ad0976075487c876703720b7c0058412807f001c775403d800e08145fd403b807e213c4ae403986f6456201bc007002900ce003844a802f193c0904003871a000a009c1fd0529003e2968e811cb900262b590ea800f0014007800709d600240e880168013003c00385db001e001c1718017026200ec04085211c2a092c01e80bb049208444328d15006e002485580c4800f005c7ad800f006600e40198013002e001c01d80431c2a0aa40238c1d181a1f4c5e8803d03862f8c28781ee8087005c01d80330026003c0038a6d00ee3854154804700aa30646068be301ea070c380850f0eea2bcc24983a28067003c00b80330262198c1098b9d0a420b841258037205d00f684983f71c7100ce0038c1f0a3e005e007801709d600cc007803d0073084c01c403d8066001c00b8bf30026303400782e3184236046f740338066005c216800e8067005c317806c802f003c00b8213006600e6841803c8067003c01981cb002e198c2ff84090a6246045728b9d116640ec1dd807f0252387c24e893b028a08a407a812e8067003c00b86630bfe084c86d840923022b945ce803d0776426c094902d18622fec1bb903b203a00cc61a4037906605140d880fb03ad00d601b8a81150500ce45987391ef645cc019877911b21fcc04240338e1206a445886071a2d005e00380171841008e6998153013d005e003800f006600d45f18bf3183a005c39c8077183219cc011801317a214e428588311e3e15bc3428984806b00cc2b180070396003c00b81e7009e043c03d82030056307a019d0db002e001c60e8bf3181a307c5e88c01090e004c4b64017801e001c86d801717e62ce41dd83d300a2308460f8013130a2f8c050850b1191005e00780770cca001c00b80831aae2fcc60c8c0d0e1a01c4009839901722f8a00bc00f00ee436c003805504122fcc60c870d183e004c4c2839917c612543ba80f71521003e00b8f5b002e003c298842321be01a485482e705b9003e0198a25002e14c401a800f03a6178c2e7400f801e005c01a80670066004c04885311f4a356c42880390ff2169c01e82070dda38741168f610086142c34681ed17ee05b40688f271dba09b450b8a1b1412065c51d404397da2f945ef89310af62f7201ccea3099500d601980170a62003c009800717e62f44381803512de074c5f181490a1612542ae8100806b001c5e88007001e26142b08179183a004c3768c2100ba1ce4285822d17c63d8401c8c190ce637f46004033802e14c40078013000e1df460e8bf3141a05e43298b3907a600cc5f18043130a142c24a8c1903a61a1461081470ade) (ReplayFast.packedGroup 6 0x38005000602bc2968000800b000c447851f000614d46f58e8908261b6420a919308f20ea405980a70162151403882e921361bac02d81370271000600088352326029c058807080070014004887500050016002800300160604046400b810e01d40018001001e002421b865900d2004402c800b00190046015809700060004007801100d1002e004800b0112028c39e8015045a219c7b0822900060004004800b00aa022444480130741005600180010012002c02a858d0de6024401e8023002a36ac3e68dbc802b000c00080090016015405a8d610055004e39e8003000200ac3cc8637000e0142004c0170006005400980030002003c0348099001202342ac809b003219543778005006a006a00ac0190012023432a80690006000400786ef0136008400a80990ab2006e0c58040802b005400bc0190012023432a800d00321bbc0018001001e00c4034806d013500564b780028027042c0e991850b9603c425e40098302000e001809700ba026c015800900d219b437880ad008a007446c807f008100260038008802301ac006400980120bfc0218003001200fc04d804900221bcc04b806900ea014c01540118092000c00482ff006a1bcc0088097002a01a43858017011a157400940179482007c17f80350de60044026870b00273c5c336802a800700140438017001600dc00b800b00320014043803500d2004c4598011000e012400a870b1e2e19a4001800b00321e0c0fe80750cbe07c200bc041002200144598069006a026c04c804f0019004e0028087003622cc34b8011002601d401a809b004a0bcc00b80a522d207e4030824a802f004c03a801b13f2005c046402580d21ce4014824f011a27e405640138026001c0244013800a021c1b580690e720eec4598011004a02b4052824f05e6026c0099168804b0014043836b00d21ce41dd88b30022009411788d91ece02640d48549001d00960028087016e013200bc3c10171004e0fc81fd138a0062008c01100321924015401180561934008842d00e9004604b8647005500260028086800700ac05080268003004400384a10302000c28980010026017c01283d9001216d482c82711bee00ec04080f50b7207e405a809f0142027400b40139052004405a80051f6e01f40088181000602a400c86ef000a028c0568739045a3d84009856f1b2200aa009c001000e00440018005014602b40c080a900321bbc02380870e7236e46fc80130ece1d7400685751abe0612009c0110006028c00c86ef030202a41148321110e0eec0098074802f00ac03d802f007a021403380388003000c0c08011015601bc07a80010c620ebc1dd801920a202d400280a300c601e44b780ac800341440378513002e43ac7e787672256000200bc0050022000c051845b003202d403780f5030202ac28980070942020c03183bb010208a400b879b005a015c03b8d53006500b605580b50032028c031845b04561e74025802d229a19cc03980650079020e0088019016a01bc07a8003030202ac03180791f6e02b2031c7390d8e01cc0318083007901be0088003030202ac28984a10b6a16bc7878019077602b4006873d000a00ec03780b500f316ec089886b00ad01be28984a10f461e9c27281bd1f22164a00bc06f00f22a3c0fe801680a30254028808e806f007c056402d8126022c01b809106d6001c01682ed01290276379803f06350186171809680ab027402a857100c102262a78553011101c673e8070802f1bbc00b403986ce00e2035c41b0af601aa05cc42d003102b605681810036157c018403f85de0bb401f40b78016007a01bc09103fa024a00fc037003d008e01b802280cf00dc03340b5806e309a01ac037006900ee01b803a815b00dc0864045806e0112055c0370181008601b8020815300dc14b40a5806e4432051c0371ba1028601b8e1e813f00dc706409d806e373204dc03716f9026601b8c14812f00dc6184095806e2c82049c0371451024601b8aa8811f00dc623408d806e2f62045c03718dd022601b8c56810f00dc54c4085806e2a0a03dc03714f501e601b8a4e80eb00dc50a4073806e29ba037c0371a4901a601b8c3480c700dc6a74061806e339a02ac0371a5100fe01b8afc807b00dc5754033806e2d92018c037131900be01b89e6805700dc616401f80320bfc00f802f06ea00c401580428063149c071402f83a6159c327802e8057001c589800722260bfc03e8a81003e074c2b380190dde1c2c5be8f5100aa30b43368f17005615740a5819100c5007e17f81d30ace007c1b1875f0726010c17f807d000e2c4c3858019142a195c88986ef0a6216c42b783f10aa20032017cf5100a9007e17f800700321bbc6e88f130f0601f470f911300aa00bc29880e300863b3c07a801f001a1544117822911b221644588079138200ca00fc007104d00660028018801f007c0d1801f17e200c4026855b001e25fa018c01f007a001c582801f00c22ff4385803117f22fc40028a8b0de6189c3398bf31d1214d436c803f21362894503836b1c060612030cbf100c22fd40188bf917fa163470186730d1a3d52030cdeb003d00f66f58bf48063223c00fc00500790036034851f00d2007c0068c0b17de006c384806f009a2ffc2bc8509006235ec03a88db0776)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok44572 : (runProg 6 (evenMask 217) (s44572,get4 s44572 0) p44572).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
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
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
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
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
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
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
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
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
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
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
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
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h64 h69 h76 h84 h93 h96 h100 h104 h109 h116 h117 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u100 (R u84 (R u76 Z187 76) 84) 100)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s44572 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3530,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z887 u20 20),(R (R Z5234 u93 93) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1803,(R (R (R Z5626 u32 32) u96 96) u109 109),Z1803,Z1803⟩,⟨Z2625,Z6292,Z2625,Z2625⟩⟩,⟨⟨Z292,Z3763,Z292,Z292⟩,⟨Z1102,(R Z5337 u93 93),Z1102,Z1102⟩,⟨(R u71 Z2022 71),(R Z5761 u109 109),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2843,Z6628,Z2843,Z2843⟩⟩,⟨⟨Z472,(R (R Z4405 u93 93) u117 117),Z472,Z472⟩,⟨(R u28 Z1289 28),(R (R Z5432 u32 32) u96 96),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2239,(R (R Z5831 u109 109) u127 127),Z2239,Z2239⟩,⟨(R u57 Z3020 57),Z7392,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z679,(R (R (R Z4983 u32 32) u96 96) u109 109),Z679,Z679⟩,⟨Z1571,(R (R Z5534 u93 93) u109 109),Z1571,Z1571⟩,⟨Z2420,(R Z6008 u68 68),Z2420,Z2420⟩,(R u126 Z3302 126)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3593,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z910,Z5262,Z910,Z910⟩,⟨Z1893,(R (R (R Z5642 u32 32) u96 96) u127 127),Z1893,Z1893⟩,⟨(R Z2663 u116 116),Z6380,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z319 71),Z3826,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1128,(R Z5365 u109 109),Z1128,Z1128⟩,⟨(R u121 Z2112 121),(R Z5779 u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2897,(R Z6688 u104 104),Z2897,Z2897⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4458 u32 32) u96 96),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1340 u92 92),Z5462,(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R u100 (R u76 Z2277 76) 100),(R Z5848 u117 117),(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨Z3071,Z7659,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z716 7),Z5016,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1674 1),(R (R Z5561 u93 93) u109 109),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2463,Z6072,Z2463,Z2463⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3663,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u84 (R Z1017 u68 68) 84) u92 92),(R Z5284 u127 127),(R (R u84 (R Z1017 u68 68) 84) u92 92),(R (R u84 (R Z1017 u68 68) 84) u92 92)⟩,⟨Z1931,Z5714,Z1931,Z1931⟩,⟨Z2741,Z6457,Z2741,Z2741⟩⟩,⟨⟨(R u7 Z339 7),Z3863,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1167 71),Z5385,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2162,Z5796,Z2162,Z2162⟩,⟨(R u57 Z2941 57),(R Z6857 u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 (R Z594 u68 68) 76),Z4683,(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨(R Z1389 u92 92),(R Z5483 u109 109),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2310,(R (R Z5865 u117 117) u127 127),Z2310,Z2310⟩,⟨(R u62 Z3181 62),(R Z7790 u104 104),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z754,Z5039,Z754,Z754⟩,⟨Z1729,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1729,Z1729⟩,⟨(R u121 Z2535 121),Z6136,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3388⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z3718,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R (R (R Z1073 u69 69) u93 93) u117 117),Z5305,(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R (R Z1073 u69 69) u93 93) u117 117)⟩,⟨(R Z1976 u104 104),(R Z5743 u117 117),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u126 Z2815 126),(R Z6528 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z415 65),Z3886,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1220 84),(R Z5412 u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2207,(R (R Z5813 u117 117) u127 127),Z2207,Z2207⟩,⟨(R u121 Z2959 121),Z7144,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z625,Z4955,Z625,Z625⟩,⟨Z1472,(R Z5504 u117 117),Z1472,Z1472⟩,⟨(R u62 Z2368 62),Z5926,(R u62 Z2368 62),(R u62 Z2368 62)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u1 Z828 1),Z5202,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1756,(R (R Z5610 u32 32) u96 96),Z1756,Z1756⟩,⟨Z2584,(R Z6216 u104 104),Z2584,Z2584⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3547,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z895,(R (R (R Z5239 u32 32) u96 96) u109 109),Z895,Z895⟩,⟨(R u100 Z1846 100),(R (R (R Z5630 u32 32) u96 96) u109 109),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2632,Z6308,Z2632,Z2632⟩⟩,⟨⟨(R Z296 u69 69),Z3780,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1107,(R (R Z5342 u32 32) u96 96),Z1107,Z1107⟩,⟨(R Z2052 u36 36),(R Z5765 u109 109),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2857,(R Z6648 u116 116),Z2857,Z2857⟩⟩,⟨⟨(R u76 Z478 76),(R (R Z4429 u32 32) u96 96),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u28 Z1300 28),(R (R Z5436 u32 32) u96 96),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2243,(R Z5835 u109 109),Z2243,Z2243⟩,⟨(R u57 Z3030 57),(R Z7562 u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z692,(R (R (R Z4987 u32 32) u96 96) u117 117),Z692,Z692⟩,⟨Z1579,(R Z5540 u93 93),Z1579,Z1579⟩,⟨Z2432,(R (R Z6024 u68 68) u116 116),Z2432,Z2432⟩,Z3318⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3609,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z940 u20 20),Z5266,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1898,(R (R (R Z5646 u32 32) u96 96) u127 127),Z1898,Z1898⟩,⟨Z2668,Z6404,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z327 71),Z3830,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1137 7),Z5371,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2125 121),(R Z5783 u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2908,(R Z6704 u116 116),Z2908,Z2908⟩⟩,⟨⟨(R u76 Z522 76),(R (R (R Z4467 u32 32) u96 96) u127 127),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u28 Z1346 28),Z5468,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u100 Z2282 100),(R Z5852 u127 127),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R Z3092 u64 64),Z7704,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u7 Z723 7),Z5023,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1689 65),(R Z5566 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2480 u64 64),Z6087,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3675,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R u84 (R Z1021 u68 68) 84) u92 92) u116 116),(R Z5290 u109 109),(R (R (R u84 (R Z1021 u68 68) 84) u92 92) u116 116),(R (R (R u84 (R Z1021 u68 68) 84) u92 92) u116 116)⟩,⟨Z1948,(R Z5725 u109 109),Z1948,Z1948⟩,⟨(R u62 Z2777 62),Z6472,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z343 7),Z3874,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1174 71),(R Z5390 u109 109),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2186,Z5800,Z2186,Z2186⟩,⟨(R u57 Z2945 57),(R Z6878 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R u76 (R Z598 u68 68) 76) u92 92),Z4931,(R (R u76 (R Z598 u68 68) 76) u92 92),(R (R u76 (R Z598 u68 68) 76) u92 92)⟩,⟨Z1393,Z5489,Z1393,Z1393⟩,⟨Z2319,(R Z5869 u117 117),Z2319,Z2319⟩,⟨(R u62 Z3191 62),(R Z7806 u116 116),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z780 u12 12),(R Z5047 u117 117),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u100 Z1740 100),(R (R Z5598 u32 32) u96 96),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u121 Z2548 121),Z6160,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3424⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3735,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1077,(R (R Z5309 u117 117) u127 127),Z1077,Z1077⟩,⟨(R u7 Z1986 7),(R Z5747 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2825,Z6580,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4261 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1232 u96 96),(R Z5416 u127 127),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2213,(R Z5817 u109 109),Z2213,Z2213⟩,⟨(R u121 Z2963 121),Z7266,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R (R Z651 u69 69) u93 93) u109 109),Z4959,(R (R (R Z651 u69 69) u93 93) u109 109),(R (R (R Z651 u69 69) u93 93) u109 109)⟩,⟨(R u62 Z1510 62),(R Z5508 u127 127),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 Z2391 126),Z5950,(R u126 Z2391 126),(R u126 Z2391 126)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u65 Z845 65),(R Z5207 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1765,(R (R Z5614 u32 32) u96 96),Z1765,Z1765⟩,⟨(R Z2607 u116 116),Z6236,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3566,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z902 84),(R (R (R Z5243 u32 32) u96 96) u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R u100 (R Z1868 u68 68) 100) u116 116),(R (R (R Z5634 u32 32) u96 96) u117 117),(R (R u100 (R Z1868 u68 68) 100) u116 116),(R (R u100 (R Z1868 u68 68) 100) u116 116)⟩,⟨Z2652,(R Z6332 u104 104),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z306 7),Z3786,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1116,(R (R Z5346 u32 32) u96 96),Z1116,Z1116⟩,⟨(R Z2056 u36 36),Z5769,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R (R Z2875 u117 117) u127 127),Z6664,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u76 Z482 76),(R (R Z4442 u32 32) u96 96),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1319,(R (R Z5440 u32 32) u96 96),Z1319,Z1319⟩,⟨Z2269,Z5840,Z2269,Z2269⟩,⟨(R u57 Z3034 57),Z7627,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z702,Z5002,Z702,Z702⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),(R Z5545 u93 93),(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6040,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3632,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z945 84),Z5274,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R (R Z1921 u69 69) u109 109) u117 117),(R (R Z5650 u32 32) u96 96),(R (R (R Z1921 u69 69) u109 109) u117 117),(R (R (R Z1921 u69 69) u109 109) u117 117)⟩,⟨Z2723,Z6424,Z2723,Z2723⟩⟩,⟨⟨(R u71 Z331 71),Z3839,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1145 7),Z5375,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2138,(R Z5787 u127 127),Z2138,Z2138⟩,⟨(R (R Z2927 u104 104) u116 116),(R Z6723 u68 68),(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨(R u76 Z529 76),(R Z4590 u109 109),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1358,Z5474,Z1358,Z1358⟩,⟨(R u100 (R u76 Z2286 76) 100),(R Z5857 u117 117),(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,⟨(R Z3120 u92 92),Z7775,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u71 Z739 71),(R Z5030 u109 109),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1698 65),(R Z5575 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2503,Z6100,Z2503,Z2503⟩,Z3375⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3691,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1027,(R Z5297 u127 127),Z1027,Z1027⟩,⟨Z1959,Z5733,Z1959,Z1959⟩,⟨(R u62 Z2786 62),(R Z6488 u116 116),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u71 Z368 71),Z3878,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1203 u20 20) u32 32),Z5401,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2190,Z5804,Z2190,Z2190⟩,⟨(R u121 Z2950 121),Z6928,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z606,Z4941,Z606,Z606⟩,⟨Z1450,Z5496,Z1450,Z1450⟩,⟨(R u62 Z2354 62),(R Z5874 u68 68),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u126 Z3195 126),Z7831,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u76 Z795 76),(R Z5052 u117 117),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1746,(R (R Z5602 u32 32) u96 96),Z1746,Z1746⟩,⟨Z2563,Z6180,Z2563,Z2563⟩,Z3441⟩⟩,⟨⟨⟨Z268,Z3741,Z268,Z268⟩,⟨Z1081,(R (R Z5314 u32 32) u96 96),Z1081,Z1081⟩,⟨(R u7 Z1993 7),(R Z5751 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2829,Z6592,Z2829,Z2829⟩⟩,⟨⟨(R u65 Z431 65),Z4303,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1248 57),(R Z5422 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2224,(R Z5821 u109 109),Z2224,Z2224⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7287,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z655,Z4963,Z655,Z655⟩,⟨(R u126 Z1544 126),(R (R (R (R Z5513 u32 32) u93 93) u96 96) u109 109),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2402,(R Z5968 u68 68),Z2402,Z2402⟩,Z3229⟩,⟨⟨(R u65 Z853 65),Z5216,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1790 u36 36),(R (R Z5618 u32 32) u96 96),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R Z2612 u116 116),Z6252,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3582,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z906 84),Z5258,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1876,(R (R Z5638 u32 32) u96 96),Z1876,Z1876⟩,⟨Z2659,Z6356,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z314 7),Z3805,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1124,(R (R Z5350 u32 32) u96 96),Z1124,Z1124⟩,⟨(R u57 Z2093 57),(R Z5773 u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2881,(R Z6680 u104 104),Z2881,Z2881⟩⟩,⟨⟨Z486,(R (R Z4449 u32 32) u96 96),Z486,Z486⟩,⟨(R Z1336 u92 92),(R Z5456 u109 109),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R u100 Z2273 100),Z5844,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u121 Z3058 121),Z7652,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z707 7),(R Z5008 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1663 1),(R Z5552 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2454,Z6056,Z2454,Z2454⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3645,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z952 84),Z5279,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1925,Z5710,Z1925,Z1925⟩,⟨Z2732,Z6440,Z2732,Z2732⟩⟩,⟨⟨(R u7 Z335 7),Z3859,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1158 71),(R Z5381 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2157,(R (R Z5792 u109 109) u117 117),Z2157,Z2157⟩,⟨(R u57 Z2933 57),(R Z6775 u68 68),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z545,(R Z4630 u109 109),Z545,Z545⟩,⟨Z1384,Z5479,Z1384,Z1384⟩,⟨Z2299,(R Z5861 u127 127),Z2299,Z2299⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7784,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5035 u109 109) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1706,(R Z5579 u93 93),Z1706,Z1706⟩,⟨Z2507,Z6116,Z2507,Z2507⟩,Z3382⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3710,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1046,Z5301,Z1046,Z1046⟩,⟨(R Z1972 u104 104),Z5738,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u62 Z2792 62),Z6512,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u1 Z395 1),Z3882,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R Z1207 u20 20) u32 32),Z5406,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2198,Z5809,Z2198,Z2198⟩,⟨(R u121 Z2955 121),Z7008,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z620,Z4945,Z620,Z620⟩,⟨Z1461,Z5500,Z1461,Z1461⟩,⟨(R u62 Z2362 62),Z5898,(R u62 Z2362 62),(R u62 Z2362 62)⟩,(R u126 Z3200 126)⟩,⟨⟨Z811,(R Z5056 u127 127),Z811,Z811⟩,⟨(R u100 Z1752 100),(R (R Z5606 u32 32) u96 96),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2576,Z6200,Z2576,Z2576⟩,Z3449⟩⟩,⟨⟨⟨Z288,Z3758,Z288,Z288⟩,⟨Z1088,Z5321,Z1088,Z1088⟩,⟨(R u71 Z2016 71),Z5755,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2837,Z6604,Z2837,Z2837⟩⟩,⟨⟨(R Z461 u12 12),(R Z4367 u127 127),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u121 Z1271 121),(R (R Z5427 u93 93) u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2235,(R (R Z5827 u109 109) u127 127),Z2235,Z2235⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7366,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z675,(R (R Z4978 u93 93) u127 127),Z675,Z675⟩,⟨Z1564,(R (R (R (R Z5517 u32 32) u93 93) u96 96) u117 117),Z1564,Z1564⟩,⟨Z2407,(R Z5984 u68 68),Z2407,Z2407⟩,(R Z3233 u64 64)⟩,⟨⟨Z864,(R Z5221 u127 127),Z864,Z864⟩,⟨(R u100 Z1794 100),(R (R Z5622 u32 32) u96 96),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2619,Z6272,Z2619,Z2619⟩,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3531,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z891 84),(R (R Z5236 u32 32) u96 96),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1805,(R (R (R Z5627 u32 32) u96 96) u109 109),Z1805,Z1805⟩,⟨Z2626,Z6296,Z2626,Z2626⟩⟩,⟨⟨Z293,Z3775,Z293,Z293⟩,⟨Z1103,(R Z5338 u93 93),Z1103,Z1103⟩,⟨(R u71 Z2023 71),(R Z5762 u109 109),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2849,Z6632,Z2849,Z2849⟩⟩,⟨⟨Z473,(R (R Z4425 u32 32) u96 96),Z473,Z473⟩,⟨(R u28 Z1290 28),(R (R Z5433 u32 32) u96 96),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2240,(R (R Z5832 u109 109) u117 117),Z2240,Z2240⟩,⟨(R u57 Z3021 57),(R Z7397 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z680,(R (R Z4984 u32 32) u96 96),Z680,Z680⟩,⟨(R Z1574 u32 32),(R Z5535 u93 93),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2423,(R (R Z6012 u68 68) u104 104),Z2423,Z2423⟩,(R u126 Z3304 126)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3594,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z915,Z5263,Z915,Z915⟩,⟨Z1894,(R (R (R Z5643 u32 32) u96 96) u117 117),Z1894,Z1894⟩,⟨(R Z2664 u116 116),(R Z6384 u104 104),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z320 71),Z3827,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1129,Z5366,Z1129,Z1129⟩,⟨(R u121 Z2117 121),Z5780,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2899 u64 64),(R Z6695 u116 116),(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4461 u32 32) u96 96),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1341,Z5464,Z1341,Z1341⟩,⟨(R u76 Z2278 76),(R (R Z5849 u117 117) u127 127),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u28 Z3080 28),(R Z7665 u116 116),(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R u7 Z719 7),(R Z5017 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1675 1),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2472,Z6076,Z2472,Z2472⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3665,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),(R Z5287 u109 109),(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨Z1934,Z5715,Z1934,Z1934⟩,⟨Z2744,Z6460,Z2744,Z2744⟩⟩,⟨⟨(R u7 Z340 7),Z3866,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1169 71),Z5387,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2171,Z5797,Z2171,Z2171⟩,⟨(R u57 Z2942 57),(R (R Z6858 u68 68) u104 104),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R Z4707 u127 127),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R Z1390 u92 92),(R (R Z5484 u109 109) u117 117),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2313,Z5866,Z2313,Z2313⟩,⟨(R u62 Z3182 62),(R Z7794 u116 116),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z758,Z5040,Z758,Z758⟩,⟨(R Z1734 u36 36),(R Z5584 u93 93),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u121 Z2541 121),Z6144,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3390⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z3719,(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R Z5306 u127 127),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨Z1977,Z5744,Z1977,Z1977⟩,⟨(R u126 Z2816 126),Z6532,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4201 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1221 84),(R Z5413 u117 117),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2208,Z5814,Z2208,Z2208⟩,⟨(R u121 Z2960 121),Z7184,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R (R Z646 u69 69) u93 93),Z4956,(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,⟨Z1500,(R (R Z5505 u117 117) u127 127),Z1500,Z1500⟩,⟨(R u126 Z2386 126),Z5930,(R u126 Z2386 126),(R u126 Z2386 126)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u1 Z830 1),(R Z5204 u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1757,(R (R Z5611 u32 32) u96 96),Z1757,Z1757⟩,⟨Z2585,Z6224,Z2585,Z2585⟩,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3550,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z897,(R (R Z5240 u32 32) u96 96),Z897,Z897⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R (R Z5631 u32 32) u96 96) u109 109) u127 127),(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨Z2634,Z6316,Z2634,Z2634⟩⟩,⟨⟨(R Z297 u69 69),Z3782,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1108,(R (R Z5343 u32 32) u96 96),Z1108,Z1108⟩,⟨(R Z2053 u36 36),(R Z5766 u109 109),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2858,Z6652,Z2858,Z2858⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4430 u32 32) u96 96),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u28 Z1302 28),(R (R Z5437 u32 32) u96 96),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2245,(R (R Z5836 u109 109) u127 127),Z2245,Z2245⟩,⟨(R u57 Z3031 57),(R Z7603 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z699,(R (R Z4988 u32 32) u96 96),Z699,Z699⟩,⟨(R (R Z1600 u93 93) u96 96),(R (R Z5541 u93 93) u127 127),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨Z2434,(R Z6028 u68 68),Z2434,Z2434⟩,Z3319⟩⟩,⟨⟨⟨Z35,Z3610,Z35,Z35⟩,⟨(R Z941 u20 20),(R Z5267 u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z1918 u109 109) u117 117),(R (R (R Z5647 u32 32) u96 96) u117 117),(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨Z2671,Z6408,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z328 71),Z3833,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1139 7),(R Z5372 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2131 u109 109),(R Z5784 u117 117),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z2913,Z6708,Z2913,Z2913⟩⟩,⟨⟨(R u76 Z523 76),Z4554,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u28 Z1347 28),Z5470,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u100 (R u76 Z2283 76) 100),Z5854,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,⟨Z3103,Z7727,Z3103,Z3103⟩⟩,⟨⟨(R u7 Z725 7),(R Z5025 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1692 65),(R Z5570 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2487,Z6089,Z2487,Z2487⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3677,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R u84 (R Z1022 u68 68) 84) u92 92) u116 116),Z5292,(R (R (R u84 (R Z1022 u68 68) 84) u92 92) u116 116),(R (R (R u84 (R Z1022 u68 68) 84) u92 92) u116 116)⟩,⟨Z1949,(R (R Z5728 u109 109) u117 117),Z1949,Z1949⟩,⟨(R u62 Z2780 62),(R Z6476 u104 104),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z344 7),Z3875,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1175 71),(R (R Z5396 u109 109) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2187,(R Z5801 u127 127),Z2187,Z2187⟩,⟨(R u57 Z2946 57),Z6909,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z599,(R Z4933 u117 117),Z599,Z599⟩,⟨(R u28 Z1398 28),Z5491,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2320,(R (R Z5870 u117 117) u127 127),Z2320,Z2320⟩,⟨(R u62 Z3192 62),(R Z7817 u116 116),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R (R Z783 u12 12) u32 32),Z5048,(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R u100 Z1741 100),(R (R Z5599 u32 32) u96 96),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R Z2556 u117 117),Z6168,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3425⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3737,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1078,Z5310,Z1078,Z1078⟩,⟨(R u7 Z1987 7),(R Z5748 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2826,(R Z6584 u104 104),Z2826,Z2826⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4262 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1235,(R Z5417 u127 127),Z1235,Z1235⟩,⟨Z2214,(R Z5818 u109 109),Z2214,Z2214⟩,⟨(R u121 Z2964 121),(R Z7267 u104 104),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z652,Z4960,Z652,Z652⟩,⟨(R u62 Z1518 62),(R (R (R Z5510 u32 32) u93 93) u96 96),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u126 Z2393 126),(R Z5956 u68 68),(R u126 Z2393 126),(R u126 Z2393 126)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u65 Z847 65),(R (R Z5209 u32 32) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1779,(R (R Z5615 u32 32) u96 96),Z1779,Z1779⟩,⟨(R Z2608 u116 116),Z6240,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3568,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z903 84),(R (R Z5244 u32 32) u96 96),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R (R u100 (R Z1869 u68 68) 100) u104 104) u116 116),(R (R Z5635 u32 32) u96 96),(R (R (R u100 (R Z1869 u68 68) 100) u104 104) u116 116),(R (R (R u100 (R Z1869 u68 68) 100) u104 104) u116 116)⟩,⟨Z2655,Z6340,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z308 7),Z3789,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1119,(R (R Z5347 u32 32) u96 96),Z1119,Z1119⟩,⟨Z2083,(R Z5770 u117 117),Z2083,Z2083⟩,⟨(R Z2876 u127 127),(R Z6668 u116 116),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z483,(R (R Z4445 u32 32) u96 96),Z483,Z483⟩,⟨Z1320,(R (R Z5441 u32 32) u96 96),Z1320,Z1320⟩,⟨(R u100 Z2270 100),Z5841,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u121 Z3046 121),(R Z7628 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z703,(R Z5004 u109 109),Z703,Z703⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5548 u93 93),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6044,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3633,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z947 84),Z5275,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z5651 u32 32) u96 96) u127 127),(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,⟨Z2725,Z6428,Z2725,Z2725⟩⟩,⟨⟨(R u71 Z332 71),Z3840,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1146 7),Z5377,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2145,(R Z5788 u127 127),Z2145,Z2145⟩,⟨(R Z2928 u104 104),(R Z6725 u68 68),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨Z531,Z4594,Z531,Z531⟩,⟨Z1359,Z5475,Z1359,Z1359⟩,⟨(R u76 Z2287 76),(R Z5858 u117 117),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R (R Z3121 u92 92) u116 116),Z7776,(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨(R u71 Z740 71),(R Z5031 u109 109),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1700 65),(R (R Z5576 u93 93) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2504 u104 104),Z6104,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3376⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3696,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1032,Z5298,Z1032,Z1032⟩,⟨Z1960,(R Z5734 u117 117),Z1960,Z1960⟩,⟨(R u62 Z2787 62),Z6492,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z387,Z3879,Z387,Z387⟩,⟨(R (R Z1204 u20 20) u32 32),(R Z5402 u127 127),(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨Z2191,(R Z5806 u127 127),Z2191,Z2191⟩,⟨(R u121 Z2952 121),Z7001,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z609,Z4942,Z609,Z609⟩,⟨Z1455,Z5497,Z1455,Z1455⟩,⟨(R u62 Z2356 62),Z5878,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R u126 Z3197 126),(R Z7851 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u76 Z797 76),(R (R Z5053 u117 117) u127 127),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u100 Z1749 100),(R (R Z5603 u32 32) u96 96),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2564,Z6184,Z2564,Z2564⟩,Z3443⟩⟩,⟨⟨⟨Z269,Z3750,Z269,Z269⟩,⟨Z1082,Z5316,Z1082,Z1082⟩,⟨(R u7 Z1995 7),(R Z5752 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2830,(R Z6596 u116 116),Z2830,Z2830⟩⟩,⟨⟨Z436,(R (R Z4317 u32 32) u96 96),Z436,Z436⟩,⟨Z1256,(R (R Z5423 u93 93) u109 109),Z1256,Z1256⟩,⟨Z2226,(R (R Z5822 u109 109) u127 127),Z2226,Z2226⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7316,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z656,(R (R (R Z4966 u32 32) u93 93) u96 96),Z656,Z656⟩,⟨(R u126 Z1545 126),(R (R (R Z5514 u32 32) u93 93) u96 96),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2403,(R Z5972 u68 68),Z2403,Z2403⟩,Z3230⟩,⟨⟨(R u65 Z854 65),(R Z5218 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1791,(R (R Z5619 u32 32) u96 96),Z1791,Z1791⟩,⟨Z2613,Z6260,Z2613,Z2613⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3583,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z907,Z5259,Z907,Z907⟩,⟨Z1879,(R (R (R Z5639 u32 32) u96 96) u117 117),Z1879,Z1879⟩,⟨(R Z2660 u116 116),Z6360,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z315 7),Z3806,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1125,(R (R (R Z5351 u32 32) u96 96) u127 127),Z1125,Z1125⟩,⟨(R u57 Z2095 57),(R Z5775 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2884,(R (R Z6682 u104 104) u116 116),Z2884,Z2884⟩⟩,⟨⟨Z491,(R (R Z4450 u32 32) u96 96),Z491,Z491⟩,⟨(R Z1337 u92 92),Z5457,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2274,Z5845,Z2274,Z2274⟩,⟨(R u121 Z3059 121),Z7653,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z710 7),Z5010,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1666 1),(R Z5557 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2456,Z6060,Z2456,Z2456⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3647,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z961,Z5280,Z961,Z961⟩,⟨Z1926,Z5711,Z1926,Z1926⟩,⟨Z2735,(R Z6444 u116 116),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z336 7),Z3860,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1161 71),(R Z5382 u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2159,(R Z5793 u109 109),Z2159,Z2159⟩,⟨(R u57 Z2938 57),(R Z6853 u68 68),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z4646 u109 109) u127 127),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1386,(R Z5480 u127 127),Z1386,Z1386⟩,⟨Z2304,(R Z5862 u127 127),Z2304,Z2304⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7785 u116 116),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z748 71),Z5036,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1712,(R (R Z5580 u93 93) u127 127),Z1712,Z1712⟩,⟨(R u57 Z2509 57),Z6120,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3384⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3713,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1047,(R Z5302 u127 127),Z1047,Z1047⟩,⟨(R Z1973 u104 104),(R Z5739 u117 117),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u126 Z2809 126),(R Z6516 u104 104),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u1 Z398 1),Z3883,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1209 84),(R Z5408 u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2200,(R Z5810 u127 127),Z2200,Z2200⟩,⟨(R u121 Z2956 121),Z7031,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z621,Z4949,Z621,Z621⟩,⟨Z1464,Z5501,Z1464,Z1464⟩,⟨(R u62 Z2364 62),Z5906,(R u62 Z2364 62),(R u62 Z2364 62)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u1 Z814 1),Z5193,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1753 100),(R (R (R Z5607 u32 32) u96 96) u127 127),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2579,Z6204,Z2579,Z2579⟩,Z3451⟩⟩,⟨⟨⟨Z289,Z3759,Z289,Z289⟩,⟨Z1098,Z5325,Z1098,Z1098⟩,⟨(R u71 Z2018 71),Z5756,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2839,(R Z6611 u104 104),Z2839,Z2839⟩⟩,⟨⟨(R u76 Z467 76),(R (R (R Z4370 u32 32) u93 93) u96 96),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u121 Z1276 121),(R Z5428 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2236,(R (R Z5828 u109 109) u117 117),Z2236,Z2236⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7367,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z676,(R (R Z4980 u32 32) u96 96),Z676,Z676⟩,⟨Z1566,(R (R (R Z5518 u32 32) u93 93) u96 96),Z1566,Z1566⟩,⟨Z2413,(R Z5988 u68 68),Z2413,Z2413⟩,(R Z3234 u64 64)⟩,⟨⟨Z871,(R (R (R Z5222 u32 32) u93 93) u96 96),Z871,Z871⟩,⟨(R u100 Z1796 100),(R (R Z5623 u32 32) u96 96),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2620,(R Z6276 u104 104),Z2620,Z2620⟩,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3545,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z892 84),(R (R Z5237 u32 32) u96 96),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1808,(R (R (R (R Z5628 u32 32) u96 96) u109 109) u117 117),Z1808,Z1808⟩,⟨Z2630,Z6300,Z2630,Z2630⟩⟩,⟨⟨(R Z294 u69 69),Z3776,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1104,(R (R Z5339 u93 93) u127 127),Z1104,Z1104⟩,⟨(R Z2024 u104 104),(R Z5763 u109 109),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2850,(R Z6636 u104 104),Z2850,Z2850⟩⟩,⟨⟨Z476,(R (R Z4426 u32 32) u96 96),Z476,Z476⟩,⟨(R u28 Z1291 28),(R (R Z5434 u32 32) u96 96),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2241,(R (R Z5833 u109 109) u117 117),Z2241,Z2241⟩,⟨(R u57 Z3022 57),Z7531,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z683,(R (R Z4985 u32 32) u96 96),Z683,Z683⟩,⟨(R Z1577 u32 32),(R Z5537 u93 93),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2425,(R Z6016 u68 68),Z2425,Z2425⟩,(R (R Z3315 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3595,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z917,(R Z5264 u117 117),Z917,Z917⟩,⟨Z1895,(R (R Z5644 u32 32) u96 96),Z1895,Z1895⟩,⟨Z2665,Z6392,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z321 71),Z3828,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1132 7),(R Z5369 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2119 121),Z5781,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2900 u64 64),(R Z6696 u116 116),(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4462 u32 32) u96 96),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u28 Z1342 28),Z5466,(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨(R u100 Z2279 100),Z5850,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u28 Z3081 28),Z7686,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R u7 Z720 7),Z5018,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1677 1),(R (R Z5563 u93 93) u109 109),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2475 u64 64),Z6080,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3666,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u84 (R Z1019 u68 68) 84) u116 116),(R (R Z5288 u109 109) u117 117),(R (R u84 (R Z1019 u68 68) 84) u116 116),(R (R u84 (R Z1019 u68 68) 84) u116 116)⟩,⟨Z1936,Z5719,Z1936,Z1936⟩,⟨Z2772,Z6464,Z2772,Z2772⟩⟩,⟨⟨(R u7 Z341 7),Z3868,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1171 71),Z5388,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2183,(R Z5798 u117 117),Z2183,Z2183⟩,⟨(R u57 Z2943 57),(R Z6866 u68 68),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R (R u76 (R Z596 u68 68) 76) u92 92),Z4922,(R (R u76 (R Z596 u68 68) 76) u92 92),(R (R u76 (R Z596 u68 68) 76) u92 92)⟩,⟨(R Z1391 u92 92),(R (R Z5487 u109 109) u127 127),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2316,(R Z5867 u127 127),Z2316,Z2316⟩,⟨(R u62 Z3183 62),Z7795,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z773,(R Z5043 u117 117),Z773,Z773⟩,⟨(R Z1735 u36 36),(R (R Z5585 u93 93) u127 127),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u121 Z2542 121),Z6148,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3413⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3722,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1075 u69 69) u93 93) u117 117),(R Z5307 u117 117),(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R (R Z1075 u69 69) u93 93) u117 117)⟩,⟨(R u7 Z1981 7),Z5745,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2818 126),Z6572,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4202 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1224,(R (R Z5414 u117 117) u127 127),Z1224,Z1224⟩,⟨Z2210,(R Z5815 u127 127),Z2210,Z2210⟩,⟨(R u121 Z2961 121),(R Z7225 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R (R Z649 u69 69) u93 93) u109 109),Z4957,(R (R (R Z649 u69 69) u93 93) u109 109),(R (R (R Z649 u69 69) u93 93) u109 109)⟩,⟨(R u62 Z1507 62),Z5506,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u126 Z2388 126),(R Z5934 u104 104),(R u126 Z2388 126),(R u126 Z2388 126)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u65 Z840 65),Z5205,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1758,(R (R Z5612 u32 32) u96 96),Z1758,Z1758⟩,⟨Z2586,(R Z6228 u116 116),Z2586,Z2586⟩,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3551,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z899,(R (R Z5241 u32 32) u96 96),Z899,Z899⟩,⟨(R (R u100 (R Z1866 u68 68) 100) u104 104),(R (R Z5632 u32 32) u96 96),(R (R u100 (R Z1866 u68 68) 100) u104 104),(R (R u100 (R Z1866 u68 68) 100) u104 104)⟩,⟨Z2635,Z6324,Z2635,Z2635⟩⟩,⟨⟨(R Z298 u69 69),Z3783,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1113,(R (R (R Z5344 u32 32) u96 96) u109 109),Z1113,Z1113⟩,⟨Z2054,(R (R Z5767 u109 109) u127 127),Z2054,Z2054⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6656 u104 104),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u76 Z480 76),(R (R Z4431 u32 32) u96 96),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1305,(R (R Z5438 u32 32) u96 96),Z1305,Z1305⟩,⟨Z2248,(R (R Z5837 u109 109) u127 127),Z2248,Z2248⟩,⟨(R u57 Z3032 57),Z7604,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z700,(R (R Z4989 u32 32) u96 96),Z700,Z700⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R Z5543 u93 93) u109 109),(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6032,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3613,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z942 u20 20),Z5271,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1919 u69 69) u109 109),(R (R (R Z5648 u32 32) u96 96) u117 117),(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,⟨Z2677,Z6416,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z329 71),Z3835,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1141 7),Z5373,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2136,(R (R Z5785 u117 117) u127 127),Z2136,Z2136⟩,⟨(R (R Z2925 u104 104) u116 116),(R Z6710 u116 116),(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨(R u76 Z525 76),Z4562,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u28 Z1349 28),(R Z5472 u127 127),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u76 Z2284 76),Z5855,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R Z3118 u116 116),Z7773,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u71 Z733 71),Z5026,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1694 65),(R (R Z5571 u93 93) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2501 u104 104),Z6092,(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3372⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3689,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1023,(R Z5294 u117 117),Z1023,Z1023⟩,⟨Z1950,(R Z5730 u109 109),Z1950,Z1950⟩,⟨(R u62 Z2781 62),Z6480,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z362 71),Z3876,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1177,Z5398,Z1177,Z1177⟩,⟨Z2188,Z5802,Z2188,Z2188⟩,⟨(R u57 Z2947 57),Z6911,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z602,Z4935,Z602,Z602⟩,⟨(R (R u28 (R (R Z1415 u12 12) u20 20) 28) u32 32),Z5494,(R (R u28 (R (R Z1415 u12 12) u20 20) 28) u32 32),(R (R u28 (R (R Z1415 u12 12) u20 20) 28) u32 32)⟩,⟨Z2348,(R (R Z5871 u117 117) u127 127),Z2348,Z2348⟩,⟨(R u62 Z3193 62),(R Z7828 u116 116),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u76 Z785 76),Z5049,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1743,(R (R (R Z5600 u32 32) u96 96) u109 109),Z1743,Z1743⟩,⟨Z2560,Z6172,Z2560,Z2560⟩,Z3427⟩⟩,⟨⟨⟨Z247,Z3738,Z247,Z247⟩,⟨Z1079,(R Z5311 u127 127),Z1079,Z1079⟩,⟨(R u7 Z1990 7),(R (R Z5749 u117 117) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2827,Z6588,Z2827,Z2827⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4263 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1239 57),(R (R (R Z5418 u32 32) u93 93) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2220,(R (R Z5819 u109 109) u117 117),Z2220,Z2220⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7276 u116 116),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z653,Z4961,Z653,Z653⟩,⟨(R u62 Z1519 62),(R (R (R Z5511 u32 32) u93 93) u96 96),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u126 Z2394 126),(R Z5960 u68 68),(R u126 Z2394 126),(R u126 Z2394 126)⟩,(R u126 Z3210 126)⟩,⟨⟨(R u65 Z849 65),Z5211,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1787 u36 36),(R (R (R Z5616 u32 32) u96 96) u127 127),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2610 u116 116),Z6244,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3569,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z904 84),(R (R Z5245 u32 32) u96 96),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R (R u100 (R Z1870 u68 68) 100) u104 104) u116 116),(R (R Z5636 u32 32) u96 96),(R (R (R u100 (R Z1870 u68 68) 100) u104 104) u116 116),(R (R (R u100 (R Z1870 u68 68) 100) u104 104) u116 116)⟩,⟨Z2657,Z6348,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z309 7),Z3801,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1121,(R (R (R Z5348 u32 32) u96 96) u117 117),Z1121,Z1121⟩,⟨(R u57 Z2086 57),Z5771,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6672,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z484,(R (R Z4446 u32 32) u96 96),Z484,Z484⟩,⟨Z1322,(R (R (R Z5442 u32 32) u96 96) u127 127),Z1322,Z1322⟩,⟨Z2271,(R Z5842 u127 127),Z2271,Z2271⟩,⟨(R u121 Z3047 121),(R Z7630 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z704,Z5005,Z704,Z704⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5549 u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R Z2452 u127 127),Z6048,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3324⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3642,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z948 84),(R Z5276 u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R (R Z5652 u32 32) u96 96) u127 127),(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R (R Z1923 u69 69) u109 109) u117 117)⟩,⟨Z2729,(R Z6432 u104 104),Z2729,Z2729⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3854,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u7 Z1148 7),Z5379,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2147,(R Z5790 u109 109),Z2147,Z2147⟩,⟨(R (R Z2929 u104 104) u116 116),(R (R Z6726 u68 68) u104 104),(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨Z535,Z4595,Z535,Z535⟩,⟨Z1379,Z5476,Z1379,Z1379⟩,⟨(R u100 (R u76 Z2288 76) 100),(R (R Z5859 u117 117) u127 127),(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨(R (R Z3123 u92 92) u116 116),Z7779,(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5032 u109 109) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1701 65),(R (R Z5577 u93 93) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2505 u104 104),Z6108,(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3378⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3707,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1038,(R Z5299 u117 117),Z1038,Z1038⟩,⟨Z1968,Z5735,Z1968,Z1968⟩,⟨(R u62 Z2789 62),Z6500,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u1 Z389 1),Z3880,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1205 u20 20),(R Z5404 u117 117),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2194,(R Z5807 u117 117),Z2194,Z2194⟩,⟨(R u121 Z2953 121),Z7002,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z615,Z4943,Z615,Z615⟩,⟨Z1458,(R Z5498 u127 127),Z1458,Z1458⟩,⟨(R u62 Z2358 62),Z5886,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u126 Z3198 126),(R Z7852 u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u76 Z802 76),Z5054,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u100 Z1750 100),(R (R (R Z5604 u32 32) u96 96) u117 117),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2566,Z6188,Z2566,Z2566⟩,Z3445⟩⟩,⟨⟨⟨Z270,Z3754,Z270,Z270⟩,⟨Z1084,Z5318,Z1084,Z1084⟩,⟨(R u7 Z1996 7),(R Z5753 u109 109),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2833,Z6597,Z2833,Z2833⟩⟩,⟨⟨Z440,(R (R Z4318 u32 32) u96 96),Z440,Z440⟩,⟨(R u121 Z1265 121),(R Z5424 u93 93),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2230,(R (R Z5824 u109 109) u117 117),Z2230,Z2230⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7339,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z657,(R (R Z4971 u93 93) u109 109),Z657,Z657⟩,⟨(R u126 Z1546 126),(R (R (R Z5515 u32 32) u93 93) u96 96),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2404,(R Z5976 u68 68),Z2404,Z2404⟩,Z3231⟩,⟨⟨(R u65 Z856 65),Z5219,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1792 100),(R (R Z5620 u32 32) u96 96),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2614,Z6264,Z2614,Z2614⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3589,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z908,(R Z5260 u109 109),Z908,Z908⟩,⟨Z1885,(R (R Z5640 u32 32) u96 96),Z1885,Z1885⟩,⟨(R Z2661 u116 116),Z6368,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z316 7),Z3823,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1126,Z5363,Z1126,Z1126⟩,⟨(R u57 Z2099 57),Z5776,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2885,(R (R Z6683 u104 104) u116 116),Z2885,Z2885⟩⟩,⟨⟨Z493,(R (R Z4451 u32 32) u96 96),Z493,Z493⟩,⟨(R Z1338 u92 92),Z5458,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u76 Z2275 76),(R Z5846 u127 127),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u121 Z3060 121),Z7657,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z713 7),Z5014,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1668 1),(R (R Z5558 u93 93) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2459,Z6067,Z2459,Z2459⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3649,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z969,(R Z5281 u117 117),Z969,Z969⟩,⟨Z1927,Z5712,Z1927,Z1927⟩,⟨Z2738,Z6448,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z337 7),Z3861,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1163 71),Z5383,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2160,(R Z5794 u109 109),Z2160,Z2160⟩,⟨(R u57 Z2939 57),(R (R Z6854 u68 68) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z579 76),Z4666,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1387,(R Z5481 u109 109),Z1387,Z1387⟩,⟨Z2306,(R Z5863 u117 117),Z2306,Z2306⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7788 u104 104),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z749 71),Z5037,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1717,(R (R Z5581 u93 93) u117 117),Z1717,Z1717⟩,⟨(R u57 Z2512 57),Z6124,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3385⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3715,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1049,(R Z5303 u117 117),Z1049,Z1049⟩,⟨(R Z1974 u104 104),Z5740,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u126 Z2812 126),Z6524,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u1 Z404 1),Z3884,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1212,Z5409,Z1212,Z1212⟩,⟨Z2202,(R Z5811 u117 117),Z2202,Z2202⟩,⟨(R u121 Z2957 121),(R Z7036 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z623,Z4950,Z623,Z623⟩,⟨Z1469,(R Z5502 u127 127),Z1469,Z1469⟩,⟨(R u62 Z2365 62),Z5910,(R u62 Z2365 62),(R u62 Z2365 62)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u1 Z817 1),(R (R Z5195 u32 32) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1754 100),(R (R Z5608 u32 32) u96 96),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2581,Z6208,Z2581,Z2581⟩,Z3454⟩⟩,⟨⟨⟨Z290,Z3760,Z290,Z290⟩,⟨Z1100,(R (R (R Z5327 u32 32) u93 93) u96 96),Z1100,Z1100⟩,⟨(R u71 Z2019 71),Z5758,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2840,(R Z6612 u104 104),Z2840,Z2840⟩⟩,⟨⟨(R u76 Z469 76),(R (R (R Z4371 u32 32) u93 93) u96 96),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u121 Z1277 121),(R Z5429 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2237,(R Z5829 u109 109),Z2237,Z2237⟩,⟨Z3018,Z7369,Z3018,Z3018⟩⟩,⟨⟨Z677,(R (R Z4981 u32 32) u96 96),Z677,Z677⟩,⟨Z1568,(R (R (R Z5519 u32 32) u93 93) u96 96),Z1568,Z1568⟩,⟨Z2415,(R Z5996 u68 68),Z2415,Z2415⟩,(R Z3235 u64 64)⟩,⟨⟨Z882,(R Z5226 u93 93),Z882,Z882⟩,⟨(R u100 Z1797 100),(R (R (R Z5624 u32 32) u96 96) u127 127),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2621,Z6284,Z2621,Z2621⟩,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3546,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z894 84),(R (R Z5238 u32 32) u96 96),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1817,(R (R (R Z5629 u32 32) u96 96) u109 109),Z1817,Z1817⟩,⟨Z2631,Z6304,Z2631,Z2631⟩⟩,⟨⟨(R Z295 u69 69),Z3778,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1105,(R (R Z5341 u32 32) u96 96),Z1105,Z1105⟩,⟨Z2044,(R (R Z5764 u109 109) u117 117),Z2044,Z2044⟩,⟨Z2851,Z6644,Z2851,Z2851⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4427 u32 32) u96 96),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u28 Z1299 28),(R (R (R Z5435 u32 32) u96 96) u109 109),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2242,(R (R (R Z5834 u109 109) u117 117) u127 127),Z2242,Z2242⟩,⟨(R u57 Z3029 57),Z7538,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z689,(R (R Z4986 u32 32) u96 96),Z689,Z689⟩,⟨(R Z1578 u32 32),(R (R Z5538 u93 93) u117 117),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2427,(R Z6020 u68 68),Z2427,Z2427⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3596,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z938 u20 20),Z5265,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1897,(R (R Z5645 u32 32) u96 96),Z1897,Z1897⟩,⟨Z2667,Z6400,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z322 71),Z3829,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1135 7),Z5370,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2123 121),(R Z5782 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2904 u64 64),Z6700,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z519,(R (R (R Z4466 u32 32) u96 96) u127 127),Z519,Z519⟩,⟨(R u28 Z1343 28),Z5467,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u76 Z2281 76),(R Z5851 u127 127),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u28 Z3091 28),(R Z7687 u116 116),(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u7 Z722 7),Z5019,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1678 1),(R (R (R Z5565 u93 93) u109 109) u127 127),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2477 u64 64),(R Z6084 u104 104),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3672,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116),(R Z5289 u109 109),(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116),(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116)⟩,⟨Z1937,Z5723,Z1937,Z1937⟩,⟨(R u62 Z2774 62),Z6468,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u7 Z342 7),Z3873,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1172 71),(R Z5389 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2185,Z5799,Z2185,Z2185⟩,⟨(R u57 Z2944 57),(R (R Z6869 u68 68) u104 104),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R (R u76 (R Z597 u68 68) 76) u92 92),(R (R Z4924 u32 32) u96 96),(R (R u76 (R Z597 u68 68) 76) u92 92),(R (R u76 (R Z597 u68 68) 76) u92 92)⟩,⟨(R Z1392 u92 92),Z5488,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2318,(R Z5868 u127 127),Z2318,Z2318⟩,⟨(R u62 Z3190 62),(R Z7796 u116 116),(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R (R Z779 u12 12) u32 32),Z5045,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R u100 Z1739 100),(R (R Z5586 u93 93) u127 127),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u121 Z2547 121),(R Z6152 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3422⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3733,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1076,(R Z5308 u117 117),Z1076,Z1076⟩,⟨(R u7 Z1984 7),(R Z5746 u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2821 u117 117),Z6576,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4245,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1227 84),Z5415,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2212,(R Z5816 u127 127),Z2212,Z2212⟩,⟨(R u121 Z2962 121),(R Z7263 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R (R Z650 u69 69) u93 93) u109 109),(R Z4958 u109 109),(R (R (R Z650 u69 69) u93 93) u109 109),(R (R (R Z650 u69 69) u93 93) u109 109)⟩,⟨(R u62 Z1509 62),(R Z5507 u127 127),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 Z2390 126),Z5942,(R u126 Z2390 126),(R u126 Z2390 126)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u65 Z843 65),Z5206,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1763,(R (R (R Z5613 u32 32) u96 96) u117 117),Z1763,Z1763⟩,⟨Z2596,Z6232,Z2596,Z2596⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3559,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z901 84),(R (R Z5242 u32 32) u96 96),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R (R u100 (R Z1867 u68 68) 100) u104 104) u116 116),(R (R Z5633 u32 32) u96 96),(R (R (R u100 (R Z1867 u68 68) 100) u104 104) u116 116),(R (R (R u100 (R Z1867 u68 68) 100) u104 104) u116 116)⟩,⟨Z2651,Z6328,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z304 7),Z3784,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1114,(R (R Z5345 u32 32) u96 96),Z1114,Z1114⟩,⟨(R Z2055 u36 36),Z5768,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R (R Z2873 u117 117) u127 127),Z6659,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4434 u32 32) u96 96),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1313,(R (R (R Z5439 u32 32) u96 96) u117 117),Z1313,Z1313⟩,⟨Z2254,(R Z5839 u117 117),Z2254,Z2254⟩,⟨(R u57 Z3033 57),Z7615,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z701,(R (R (R Z4990 u32 32) u96 96) u127 127),Z701,Z701⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),(R Z5544 u93 93),(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,⟨(R Z2449 u109 109),Z6036,(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3620,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z943,(R Z5273 u117 117),Z943,Z943⟩,⟨(R (R Z1920 u69 69) u117 117),(R (R (R (R Z5649 u32 32) u96 96) u117 117) u127 127),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z2722,Z6420,Z2722,Z2722⟩⟩,⟨⟨(R u71 Z330 71),Z3837,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1143 7),(R Z5374 u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2137,Z5786,Z2137,Z2137⟩,⟨(R Z2926 u116 116),(R Z6712 u116 116),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u76 Z526 76),Z4582,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1352,(R Z5473 u109 109),Z1352,Z1352⟩,⟨(R u100 Z2285 100),(R Z5856 u127 127),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R (R Z3119 u92 92) u116 116),(R Z7774 u116 116),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u71 Z736 71),Z5027,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1695 65),(R Z5574 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2502 u104 104),(R Z6095 u116 116),(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3373⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3690,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1025,Z5296,Z1025,Z1025⟩,⟨Z1957,Z5732,Z1957,Z1957⟩,⟨(R u62 Z2783 62),Z6484,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u71 Z363 71),Z3877,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1182,Z5400,Z1182,Z1182⟩,⟨Z2189,(R Z5803 u117 117),Z2189,Z2189⟩,⟨(R u57 Z2948 57),(R Z6912 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z605,(R (R Z4939 u32 32) u96 96),Z605,Z605⟩,⟨Z1449,(R Z5495 u117 117),Z1449,Z1449⟩,⟨(R u62 Z2351 62),(R Z5872 u127 127),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R (R u62 Z3194 62) u64 64),(R Z7830 u116 116),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R u76 Z791 76),(R Z5050 u127 127),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1744,(R (R Z5601 u32 32) u96 96),Z1744,Z1744⟩,⟨Z2561,Z6176,Z2561,Z2561⟩,Z3428⟩⟩,⟨⟨⟨Z267,Z3739,Z267,Z267⟩,⟨Z1080,(R Z5312 u127 127),Z1080,Z1080⟩,⟨(R u7 Z1992 7),Z5750,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2828,Z6589,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z430 65),Z4301,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1242 57),(R Z5420 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2222,(R Z5820 u109 109),Z2222,Z2222⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7278 u104 104),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z654,(R Z4962 u117 117),Z654,Z654⟩,⟨(R u62 Z1520 62),(R (R (R Z5512 u32 32) u93 93) u96 96),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2401,(R Z5964 u68 68),Z2401,Z2401⟩,Z3228⟩,⟨⟨(R u65 Z851 65),Z5212,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1788 u36 36),(R (R (R Z5617 u32 32) u96 96) u109 109),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2611,Z6248,Z2611,Z2611⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3570,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z905 84),(R (R (R Z5246 u32 32) u96 96) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1871,(R (R (R Z5637 u32 32) u96 96) u127 127),Z1871,Z1871⟩,⟨Z2658,Z6352,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z311 7),Z3803,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1123,(R (R Z5349 u32 32) u96 96),Z1123,Z1123⟩,⟨(R u57 Z2089 57),Z5772,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2878,(R Z6675 u104 104),Z2878,Z2878⟩⟩,⟨⟨Z485,(R (R Z4447 u32 32) u96 96),Z485,Z485⟩,⟨Z1331,Z5454,Z1331,Z1331⟩,⟨(R u76 Z2272 76),(R Z5843 u117 117),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u121 Z3048 121),Z7631,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z705,Z5006,Z705,Z705⟩,⟨Z1659,(R (R Z5551 u93 93) u109 109),Z1659,Z1659⟩,⟨(R (R Z2453 u109 109) u127 127),Z6052,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3644,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z950 84),Z5278,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1924,(R Z5709 u109 109),Z1924,Z1924⟩,⟨Z2731,Z6436,Z2731,Z2731⟩⟩,⟨⟨Z334,Z3858,Z334,Z334⟩,⟨(R u7 Z1149 7),Z5380,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2151,(R Z5791 u109 109),Z2151,Z2151⟩,⟨(R (R Z2930 u104 104) u116 116),(R Z6761 u68 68),(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨Z538,Z4603,Z538,Z538⟩,⟨Z1381,Z5478,Z1381,Z1381⟩,⟨Z2297,Z5860,Z2297,Z2297⟩,⟨Z3124,Z7781,Z3124,Z3124⟩⟩,⟨⟨(R u71 Z745 71),(R Z5034 u109 109),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1703 65),(R Z5578 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2506 u104 104),Z6112,(R Z2506 u104 104),(R Z2506 u104 104)⟩,Z3380⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3708,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1044,Z5300,Z1044,Z1044⟩,⟨(R Z1971 u104 104),Z5736,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u62 Z2790 62),Z6508,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u1 Z392 1),Z3881,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1206 u32 32),Z5405,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2196,Z5808,Z2196,Z2196⟩,⟨(R u121 Z2954 121),Z7006,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z618,(R Z4944 u109 109),Z618,Z618⟩,⟨Z1459,(R Z5499 u117 117),Z1459,Z1459⟩,⟨(R u62 Z2360 62),Z5890,(R u62 Z2360 62),(R u62 Z2360 62)⟩,(R u126 Z3199 126)⟩,⟨⟨(R Z808 u96 96),(R Z5055 u127 127),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u100 Z1751 100),(R (R Z5605 u32 32) u96 96),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2572,Z6192,Z2572,Z2572⟩,Z3446⟩⟩,⟨⟨⟨Z271,Z3756,Z271,Z271⟩,⟨Z1087,(R Z5319 u109 109),Z1087,Z1087⟩,⟨(R u7 Z1997 7),Z5754,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2836,Z6600,Z2836,Z2836⟩⟩,⟨⟨Z459,(R (R Z4319 u32 32) u96 96),Z459,Z459⟩,⟨(R u121 Z1270 121),(R Z5426 u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2233,(R Z5826 u109 109),Z2233,Z2233⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7349,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z666,(R Z4972 u93 93),Z666,Z666⟩,⟨Z1553,(R (R (R Z5516 u32 32) u93 93) u96 96),Z1553,Z1553⟩,⟨Z2405,(R Z5980 u68 68),Z2405,Z2405⟩,(R Z3232 u64 64)⟩,⟨⟨Z859,Z5220,Z859,Z859⟩,⟨(R u100 Z1793 100),(R (R (R Z5621 u32 32) u96 96) u117 117),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2616,Z6268,Z2616,Z2616⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3591,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z909,Z5261,Z909,Z909⟩,⟨Z1888,(R (R Z5641 u32 32) u96 96),Z1888,Z1888⟩,⟨(R Z2662 u116 116),Z6376,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z317 7),Z3824,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1127,Z5364,Z1127,Z1127⟩,⟨(R u57 Z2102 57),Z5777,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2888,(R (R Z6684 u104 104) u116 116),Z2888,Z2888⟩⟩,⟨⟨(R Z514 u12 12),(R (R (R Z4454 u32 32) u96 96) u117 117),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1339,Z5461,Z1339,Z1339⟩,⟨(R u100 Z2276 100),(R Z5847 u117 117),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R Z3069 u127 127),(R Z7658 u116 116),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u7 Z714 7),Z5015,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1672 1),(R (R Z5559 u93 93) u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2461,Z6068,Z2461,Z2461⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3651,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z997 84),Z5283,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1928,(R Z5713 u117 117),Z1928,Z1928⟩,⟨Z2740,Z6452,Z2740,Z2740⟩⟩,⟨⟨(R u7 Z338 7),Z3862,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1165 71),Z5384,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2161,(R (R Z5795 u109 109) u127 127),Z2161,Z2161⟩,⟨(R u57 Z2940 57),(R Z6855 u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R u76 (R Z593 u68 68) 76) u92 92),Z4681,(R (R u76 (R Z593 u68 68) 76) u92 92),(R (R u76 (R Z593 u68 68) 76) u92 92)⟩,⟨(R Z1388 u92 92),(R Z5482 u109 109),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2308,(R Z5864 u117 117),Z2308,Z2308⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z7789 u104 104) u116 116),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z751 71),(R Z5038 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1720,(R (R Z5582 u93 93) u117 117),Z1720,Z1720⟩,⟨(R u57 Z2518 57),Z6128,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3386⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3716,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R Z1072 u69 69) u117 117),Z5304,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨Z1975,Z5741,Z1975,Z1975⟩,⟨(R u126 Z2813 126),(R Z6526 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u1 Z405 1),Z3885,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u84 Z1215 84),Z5410,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2206,(R Z5812 u117 117),Z2206,Z2206⟩,⟨(R u121 Z2958 121),Z7142,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z624,(R (R Z4953 u32 32) u96 96),Z624,Z624⟩,⟨Z1470,(R Z5503 u117 117),Z1470,Z1470⟩,⟨(R u62 Z2367 62),Z5918,(R u62 Z2367 62),(R u62 Z2367 62)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u1 Z823 1),Z5197,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1755,(R (R (R Z5609 u32 32) u96 96) u109 109),Z1755,Z1755⟩,⟨Z2582,Z6212,Z2582,Z2582⟩,Z3456⟩⟩,⟨⟨⟨Z291,Z3762,Z291,Z291⟩,⟨Z1101,(R Z5333 u93 93),Z1101,Z1101⟩,⟨(R u71 Z2021 71),Z5759,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2842,Z6620,Z2842,Z2842⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4390 u93 93) u109 109),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1288,(R (R Z5430 u93 93) u127 127),Z1288,Z1288⟩,⟨Z2238,(R Z5830 u109 109),Z2238,Z2238⟩,⟨(R u57 Z3019 57),(R Z7388 u104 104),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z678,(R (R Z4982 u32 32) u96 96),Z678,Z678⟩,⟨Z1569,(R (R (R (R Z5520 u32 32) u93 93) u96 96) u127 127),Z1569,Z1569⟩,⟨Z2418,(R Z6004 u68 68),Z2418,Z2418⟩,(R u126 Z3301 126)⟩,⟨⟨(R Z885 u20 20),(R Z5232 u93 93),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u100 Z1799 100),(R (R (R Z5625 u32 32) u96 96) u109 109),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2623,(R Z6288 u116 116),Z2623,Z2623⟩,Z3521⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p44572 ok44572)
