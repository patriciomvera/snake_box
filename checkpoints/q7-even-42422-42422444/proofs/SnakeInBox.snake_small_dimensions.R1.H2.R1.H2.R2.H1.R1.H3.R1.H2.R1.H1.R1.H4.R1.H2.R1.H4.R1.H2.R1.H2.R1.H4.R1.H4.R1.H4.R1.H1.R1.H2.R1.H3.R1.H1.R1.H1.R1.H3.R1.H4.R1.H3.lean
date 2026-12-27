import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s26768 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 837764094731173932) (lf 155653) (lf 155653)) (node (lf 57727649128487) (lf 1130494775062216712) (lf 57727649128487) (lf 57727649128487)) (node (lf 14430134419) (lf 7969759134248457289750) (lf 14430134419) (lf 14430134419)) (lf 3318163)) (node (node (lf 918828892453707908) (lf 12214550582) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1958059) (lf 1130512368859136032) (lf 1958059) (lf 1958059)) (node (lf 794701) (lf 8781442900588476366880) (lf 794701) (lf 794701)) (lf 3473723)) (node (node (lf 14563942551) (lf 14227816532) (lf 14563942551) (lf 14563942551)) (node (lf 8120623145) (lf 1130525566756962392) (lf 8120623145) (lf 8120623145)) (node (lf 127008828350631) (lf 8191264189316566958122) (lf 127008828350631) (lf 127008828350631)) (lf 12214255627)) (node (node (lf 2617548835) (lf 8486511196778003169364) (lf 2617548835) (lf 2617548835)) (node (lf 8412670172895966150788) (lf 765688909446594572) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 2023651) (lf 8634085118581622439964))) (node (node (node (lf 872488965) (lf 1116987273641672748) (lf 872488965) (lf 872488965)) (node (lf 96768366002340) (lf 1130494775330652172) (lf 96768366002340) (lf 96768366002340)) (node (lf 52232641372183) (lf 7969885235038023893014) (lf 52232641372183) (lf 52232641372183)) (lf 3260687)) (node (node (lf 1543675923) (lf 1026920777310224438) (lf 1543675923) (lf 1543675923)) (node (lf 131953275011240) (lf 1103492970520854566) (lf 131953275011240) (lf 131953275011240)) (node (lf 105785658228184424395685918) (lf 7453250307880231714852) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3342663)) (node (node (lf 85231410240267290920763402) (lf 15033172058) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12685107357) (lf 7969714090555602108424) (lf 12685107357) (lf 12685107357)) (node (lf 66527500738601) (lf 909823888732012592) (lf 66527500738601) (lf 66527500738601)) (lf 8412471988117571960860)) (node (node (lf 29140078370853) (lf 1035945568885227606) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630345) (lf 972854492306014220) (lf 1630345) (lf 1630345)) (lf 8121147479) (lf 8486340035802906968104))) (node (node (node (lf 11074183301) (lf 117659824472116) (lf 11074183301) (lf 11074183301)) (node (lf 129205167022243) (lf 1130525562193559572) (lf 129205167022243) (lf 129205167022243)) (node (lf 53332287348821) (lf 7453232287984164061210) (lf 53332287348821) (lf 53332287348821)) (lf 3293467)) (node (node (lf 10182981059645083369476) (lf 123157785346106) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 3557187621) (lf 1130507971886301232) (lf 3557187621) (lf 3557187621)) (node (lf 1153045214564909216) (lf 7969786164642314584102) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3359079)) (node (node (lf 2214830093) (lf 136354743648356) (lf 2214830093) (lf 2214830093)) (node (lf 5033746499) (lf 855758702970912776) (lf 5033746499) (lf 5033746499)) (node (lf 16175177901) (lf 909831585313407038) (lf 16175177901) (lf 16175177901)) (lf 8412535038512355262492)) (node (node (lf 99517145063557) (lf 125352782102618) (lf 99517145063557) (lf 99517145063557)) (node (lf 13691871426) (lf 909808495569223700) (lf 13691871426) (lf 13691871426)) (lf 1153058410315284696) (lf 8265060171711282511912))) (node (node (node (lf 221195) (lf 1053941275965472820) (lf 221195) (lf 221195)) (node (lf 103915728511117) (lf 1130496975293464602) (lf 103915728511117) (lf 103915728511117)) (node (lf 15101272277) (lf 7969903251635556663322) (lf 15101272277) (lf 15101272277)) (lf 3195179)) (node (node (lf 117110136283269) (lf 102263037837370) (lf 117110136283269) (lf 117110136283269)) (node (lf 7986405399) (lf 1130534361105285182) (lf 7986405399) (lf 7986405399)) (node (lf 1603338648727339076) (lf 8781559997477323096102) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3252619)) (node (node (lf 2080595991) (lf 9150539935839179931724) (lf 2080595991) (lf 2080595991)) (node (lf 11953940565910645915652) (lf 7969669056758351577100) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175194343) (lf 999917871512141912) (lf 16175194343) (lf 16175194343)) (lf 7822338307344378200092)) (node (node (lf 10847144904496058220550) (lf 1117015861346893920) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 7449731143) (lf 7305631311597431685142) (lf 7449731143) (lf 7449731143)) (lf 1153058959936815292) (lf 8855473075661373751336)))) (node (node (node (node (lf 286739) (lf 123156845821996) (lf 286739) (lf 286739)) (node (lf 3288670245) (lf 1103489669972656136) (lf 3288670245) (lf 3288670245)) (node (lf 5973385237) (lf 7969786155846221561878) (lf 5973385237) (lf 5973385237)) (lf 3211529)) (node (node (lf 647185) (lf 128655075131446) (lf 647185) (lf 647185)) (node (lf 1450033) (lf 1130494776941264932) (lf 1450033) (lf 1450033)) (node (lf 630813) (lf 891800694129475616) (lf 630813) (lf 630813)) (lf 3244351)) (node (node (lf 14563942537) (lf 128657088397396) (lf 14563942537) (lf 14563942537)) (node (lf 171531867439144) (lf 138003608305758) (lf 171531867439144) (lf 171531867439144)) (node (lf 1071983720075411622) (lf 8781623050071129653290) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 1035945568885194763)) (node (node (lf 6644129827) (lf 1008922873220038740) (lf 6644129827) (lf 6644129827)) (node (lf 12027664488512300269574) (lf 792710507210866700) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 2056403) (lf 94569274638376))) (node (node (node (lf 1409392645) (lf 1035922480751755308) (lf 1409392645) (lf 1409392645)) (node (lf 96768365985928) (lf 1130512367516958732) (lf 96768365985928) (lf 96768365985928)) (node (lf 122610110881991) (lf 909809595080851478) (lf 122610110881991) (lf 122610110881991)) (lf 3195157)) (node (node (lf 10403094675) (lf 8412724203990356328502) (lf 10403094675) (lf 10403094675)) (node (lf 3959873587) (lf 137999850209318) (lf 3959873587) (lf 3959873587)) (node (lf 1835231) (lf 7969786163542802956324) (lf 1835231) (lf 1835231)) (lf 3359063)) (node (node (lf 102814874558611) (lf 16107044954) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564735) (lf 6494001586253917896712) (lf 1564735) (lf 1564735)) (node (lf 1630363545429098570) (lf 8781623053369664536624) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 8412490002516081475612)) (node (node (lf 88253503491431971867082756) (lf 8855446079352376918102) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14564237449) (lf 7453178241490100633620) (lf 14564237449) (lf 14564237449)) (lf 8523800631) (lf 116559507521576))) (node (node (node (lf 188423) (lf 126455917625396) (lf 188423) (lf 188423)) (node (lf 26941055131661) (lf 1130493676490096662) (lf 26941055131661) (lf 26941055131661)) (node (lf 1549304248486510676) (lf 7453277323980437848090) (lf 1549304248486510676) (lf 1549304248486510676)) (lf 3244321)) (node (node (lf 99516339626131) (lf 131953878499386) (lf 99516339626131) (lf 99516339626131)) (node (lf 103915996881045) (lf 1103500667773452336) (lf 103915996881045) (lf 103915996881045)) (node (lf 15504023779) (lf 7453340380972290916390) (lf 15504023779) (lf 15504023779)) (lf 3391851)) (node (node (lf 88521223348365) (lf 136354877866086) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161584323) (lf 7969885227341442498568) (lf 14161584323) (lf 14161584323)) (node (lf 1957999) (lf 8781623061066245931070) (lf 1957999) (lf 1957999)) (lf 8264979100320919928860)) (node (node (lf 125906229502117) (lf 1080992560946430042) (lf 125906229502117) (lf 125906229502117)) (node (lf 1679437) (lf 1071938082557460500) (lf 1679437) (lf 1679437)) (lf 140754200461528) (lf 9150539916047970631720))) (node (node (node (lf 24740152582149) (lf 8634103146174271488052) (lf 24740152582149) (lf 24740152582149)) (node (lf 6936768500368374268044) (lf 1130512368456482842) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16711950553) (lf 8191327230915257237530) (lf 16711950553) (lf 16711950553)) (lf 3457325)) (node (node (lf 10256777031044682629126) (lf 8855491099955487916090) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015642841239) (lf 134703328591940) (lf 105015642841239) (lf 105015642841239)) (node (lf 130307497435301) (lf 8781650069469870669862) (lf 130307497435301) (lf 130307497435301)) (lf 3473785)) (node (node (lf 6375596055) (lf 8412724216084984234060) (lf 6375596055) (lf 6375596055)) (node (lf 117111747289283) (lf 7453178237092054122508) (lf 117111747289283) (lf 117111747289283)) (lf 202317723713640) (lf 9150503880653881835548)) (node (node (lf 12282306727) (lf 8855491124144743727206) (lf 12282306727) (lf 12282306727)) (node (lf 16175079629) (lf 6272631657866327261206) (lf 16175079629) (lf 16175079629)) (lf 1720444884563509310) (lf 1053934680238014504)))) (node (node (node (node (lf 1204357) (lf 131952938975276) (lf 1204357) (lf 1204357)) (node (lf 3288670217) (lf 1130525561388253192) (lf 3288670217) (lf 3288670217)) (node (lf 9002984002601856041108) (lf 7453340372176197894166) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3178765)) (node (node (lf 9961593097067841011718) (lf 7822338321638029361206) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 1369121227708629008) (lf 1130512369127571492) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 69825498701915) (lf 972865487422292000) (lf 69825498701915) (lf 69825498701915)) (lf 3457347)) (node (node (lf 118757323341960) (lf 14362034262) (lf 118757323341960) (lf 118757323341960)) (node (lf 1414164371814629418) (lf 7453115184498247565320) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 62129454243941) (lf 7453340386469849055280) (lf 62129454243941) (lf 62129454243941)) (lf 6346436651858344083484)) (node (node (lf 15235063971) (lf 1035944470984310868) (lf 15235063971) (lf 15235063971)) (node (lf 14430036163) (lf 8781505939988143390732) (lf 14430036163) (lf 14430036163)) (lf 1728691) (lf 98967321215016))) (node (node (node (lf 4630683653) (lf 8412535051706494795828) (lf 4630683653) (lf 4630683653)) (node (lf 10994736873683535806474) (lf 1130485979774369812) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 135804116066455) (lf 8781623039076013375510) (lf 135804116066455) (lf 135804116066455)) (lf 3227927)) (node (node (lf 12013723795) (lf 8855491097756464660534) (lf 12013723795) (lf 12013723795)) (node (lf 12148170899) (lf 1130511270018580522) (lf 12148170899) (lf 12148170899)) (node (lf 6510338137) (lf 855774096133701668) (lf 6510338137) (lf 6510338137)) (lf 3277151)) (node (node (lf 102265051635858) (lf 126458870415456) (lf 102265051635858) (lf 102265051635858)) (node (lf 1432179320012849182) (lf 747672311913824264) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 9224444023324234301610) (lf 8781532989073698357310) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 810733700873879580)) (node (node (lf 99517145063587) (lf 1035945570495938646) (lf 99517145063587) (lf 99517145063587)) (node (lf 58829979623499) (lf 7453232284685629177876) (lf 58829979623499) (lf 58829979623499)) (lf 16712130743) (lf 125355600674856))) (node (node (node (lf 9740061023700435124228) (lf 12080627764) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 97318390292645) (lf 1130507970141470742) (lf 97318390292645) (lf 97318390292645)) (node (lf 136903762043093) (lf 7453340374375221149722) (lf 136903762043093) (lf 136903762043093)) (lf 3227941)) (node (node (lf 12147990677) (lf 8265060181606887161914) (lf 12147990677) (lf 12147990677)) (node (lf 9002857884217955877012) (lf 1130511271360757822) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15772475619) (lf 8781505954281794551846) (lf 15772475619) (lf 15772475619)) (lf 3342703)) (node (node (lf 846764701413228692) (lf 15704506474) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 15235342531) (lf 8191327221019652587528) (lf 15235342531) (lf 15235342531)) (node (lf 69826572574823) (lf 1071964470836527172) (lf 69826572574823) (lf 69826572574823)) (lf 10469720092)) (node (node (lf 8412526040113757855906) (lf 8486529217773582450784) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 112713566560397) (lf 7969687076654419230742) (lf 112713566560397) (lf 112713566560397)) (lf 2056429) (lf 1035920280117788712))) (node (node (node (lf 81000834017446539126980612) (lf 102266795671606) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709974640019669132) (lf 1130525562596212762) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6376087579) (lf 6494001599448057430048) (lf 6376087579) (lf 6376087579)) (lf 3260721)) (node (node (lf 12282159251) (lf 13690945612) (lf 12282159251) (lf 12282159251)) (node (lf 855784546461073558) (lf 1130522267014070342) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9003074083391570215076) (lf 7969786166841337839658) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3359103)) (node (node (lf 1297054836638056464) (lf 1008922871206723668) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 15369609413) (lf 720652913172807692) (lf 15369609413) (lf 15369609413)) (lf 17248952497) (lf 8855392004271011168284)) (node (node (lf 127005875298467) (lf 9150666053121420951658) (lf 127005875298467) (lf 127005875298467)) (node (lf 5839167571) (lf 6494001593950499291158) (lf 5839167571) (lf 5839167571)) (lf 141303889133792) (lf 6715425585324827770924)))) (node (node (node (node (lf 1597587) (lf 918828890439909420) (lf 1597587) (lf 1597587)) (node (lf 97318121824421) (lf 1130485979237498892) (lf 97318121824421) (lf 97318121824421)) (node (lf 48934106587159) (lf 7453367393773962166294) (lf 48934106587159) (lf 48934106587159)) (lf 3293453)) (node (node (lf 2214731785) (lf 8412670160794827784246) (lf 2214731785) (lf 2214731785)) (node (lf 11879686313) (lf 1130496976098770982) (lf 11879686313) (lf 11879686313)) (node (lf 69825364451407) (lf 7453232293481722200100) (lf 69825364451407) (lf 69825364451407)) (lf 3211591)) (node (node (lf 32437673631771) (lf 128657222615126) (lf 32437673631771) (lf 32437673631771)) (node (lf 9224227824150619963546) (lf 7969669054559328321544) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 62129454243881) (lf 7453367408067613327408) (lf 62129454243881) (lf 62129454243881)) (lf 7527028272577902870556)) (node (node (lf 12013887651) (lf 9150666041026793046100) (lf 12013887651) (lf 12013887651)) (node (lf 126458200121538) (lf 8191264172823892541452) (lf 126458200121538) (lf 126458200121538)) (lf 2007253) (lf 8633895973994342301736))) (node (node (node (lf 13221568645) (lf 819754096684089396) (lf 13221568645) (lf 13221568645)) (node (lf 15772000427) (lf 1130496974890811412) (lf 15772000427) (lf 15772000427)) (node (lf 9076770979996205891734) (lf 7969714100451206758426) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3162395)) (node (node (lf 1220629) (lf 112162668904506) (lf 1220629) (lf 1220629)) (node (lf 12550824099) (lf 1130522265135022122) (lf 12550824099) (lf 12550824099)) (node (lf 123710025179297) (lf 8191327236412815376420) (lf 123710025179297) (lf 123710025179297)) (lf 3375461)) (node (node (lf 18143888236557) (lf 15033417824) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819316918) (lf 7969786148149640167432) (lf 12819316918) (lf 12819316918)) (node (lf 15906726093) (lf 891817186803892286) (lf 15906726093) (lf 15906726093)) (lf 7527091322972686172188)) (node (node (lf 125906229436579) (lf 1053965465221333082) (lf 125906229436579) (lf 125906229436579)) (node (lf 99740291179273090748661770) (lf 7453340371076686266388) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1117028512710705334) (lf 136350717116456))) (node (node (node (lf 1188972292932182022) (lf 8265096207105371308084) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 103915460059277) (lf 1130534358420930582) (lf 103915460059277) (lf 103915460059277)) (node (lf 15101272279) (lf 8781505947684724785178) (lf 15101272279) (lf 15101272279)) (lf 3260711)) (node (node (lf 14295670933) (lf 9150539925943575281722) (lf 14295670933) (lf 14295670933)) (node (lf 4228309031) (lf 1103503967247908926) (lf 4228309031) (lf 4228309031)) (node (lf 15772442787) (lf 8191246172719034187814) (lf 15772442787) (lf 15772442787)) (lf 3482023)) (node (node (lf 2214846491) (lf 954875277229064268) (lf 2214846491) (lf 2214846491)) (node (lf 55531042021443) (lf 6051207673089068548108) (lf 55531042021443) (lf 55531042021443)) (node (lf 69826438324303) (lf 8781650087062056714310) (lf 69826438324303) (lf 69826438324303)) (lf 128653330300956)) (node (node (lf 8412526040113757855876) (lf 1035951068054077536) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5302214727) (lf 6272613643467817746454) (lf 5302214727) (lf 5302214727)) (lf 2105533) (lf 8486511172588747358248))) (node (node (node (lf 94568470126724) (lf 837769594705231926) (lf 94568470126724) (lf 94568470126724)) (node (lf 1564849) (lf 1130494776672829472) (lf 1564849) (lf 1564849)) (node (lf 745557) (lf 7453250305681208459296) (lf 745557) (lf 745557)) (lf 3227961)) (node (node (lf 10805764245) (lf 128656551526476) (lf 10805764245) (lf 10805764245)) (node (lf 1107989974220062870) (lf 1130522267282505802) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 61029942616103) (lf 8781505956480817807402) (lf 61029942616103) (lf 61029942616103)) (lf 3506559)) (node (node (lf 1297089471455658000) (lf 1080980466318393428) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 125908377247941) (lf 7453232280287582666764) (lf 125908377247941) (lf 125908377247941)) (lf 2056437) (lf 1053928081825939484)) (node (node (lf 2751782949) (lf 1130484879457419272) (lf 2751782949) (lf 2751782949)) (node (lf 14430150867) (lf 8191102048734865047574) (lf 14430150867) (lf 14430150867)) (lf 3219847) (lf 100067101294636))))) (node (node (node (node (node (lf 286725) (lf 8633913990591875072044) (lf 286725) (lf 286725)) (node (lf 2751782921) (lf 1130496974085505032) (lf 2751782921) (lf 2751782921)) (node (lf 963886882651390098) (lf 765694407004733462) (lf 963886882651390098) (lf 963886882651390098)) (lf 3350935)) (node (node (lf 139275) (lf 123157516910646) (lf 139275) (lf 139275)) (node (lf 1564839) (lf 1130514567882424352) (lf 1564839) (lf 1564839)) (node (lf 794653) (lf 7453340377673756033056) (lf 794653) (lf 794653)) (lf 3506491)) (node (node (lf 14563860617) (lf 123159530176596) (lf 14563860617) (lf 14563860617)) (node (lf 8120606761) (lf 134704670769240) (lf 8120606761) (lf 8120606761)) (node (lf 135805189808295) (lf 909820590197129258) (lf 135805189808295) (lf 135805189808295)) (lf 12482723847)) (node (node (lf 2885984291) (lf 8634085149367948017748) (lf 2885984291) (lf 2885984291)) (node (lf 1630279) (lf 7010555458514021908492) (lf 1630279) (lf 1630279)) (lf 2023635) (lf 8855446047466539712540))) (node (node (node (lf 1409359877) (lf 94566456442924) (lf 1409359877) (lf 1409359877)) (node (lf 792726454291169416) (lf 1130496974353940492) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 103367511432038939215151174) (lf 891795196571336726) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3293455)) (node (node (lf 1812111379) (lf 1035927976699183158) (lf 1812111379) (lf 1812111379)) (node (lf 1466419) (lf 1130514568285077542) (lf 1466419) (lf 1466419)) (node (lf 105785658223678075989245982) (lf 7969759141945038684196) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3195211)) (node (node (lf 85232590831888008332066826) (lf 15301640282) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12685058221) (lf 6125057697579801018376) (lf 12685058221) (lf 12685058221)) (node (lf 66528037642281) (lf 8781560002974881234992) (lf 66528037642281) (lf 66528037642281)) (lf 8633832917002489233436)) (node (node (lf 55528357437477) (lf 1080981565830021206) (lf 55528357437477) (lf 55528357437477)) (node (lf 14564253833) (lf 8781623033578455236620) (lf 14564253833) (lf 14564253833)) (lf 8121147447) (lf 8633913988392851816488))) (node (node (node (lf 13221666949) (lf 12080332852) (lf 13221666949) (lf 13221666949)) (node (lf 1053944578930204834) (lf 1130534358286712852) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 66526426882133) (lf 7969741122048971030554) (lf 66526426882133) (lf 66526426882133)) (lf 3490079)) (node (node (lf 10537312403) (lf 125356808634426) (lf 10537312403) (lf 10537312403)) (node (lf 3557072917) (lf 1103489672657010736) (lf 3557072917) (lf 3557072917)) (node (lf 6913040483) (lf 8191147093527231856678) (lf 6913040483) (lf 6913040483)) (lf 3424615)) (node (node (lf 88521223397525) (lf 15301853284) (lf 88521223397525) (lf 88521223397525)) (node (lf 97322144410151951708749891) (lf 8781505937789120135176) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15906676941) (lf 8781560010671462629438) (lf 15906676941) (lf 15906676941)) (lf 102265050841116)) (node (node (lf 125906229469349) (lf 1053968763756265562) (lf 125906229469349) (lf 125906229469349)) (node (lf 15705145547) (lf 8781559987581718446100) (lf 15705145547) (lf 15705145547)) (lf 140754200477940) (lf 8412634124301227360296))) (node (node (node (lf 352267) (lf 8486511179185817124916) (lf 352267) (lf 352267)) (node (lf 130304007577741) (lf 1130500273828397082) (lf 130304007577741) (lf 130304007577741)) (node (lf 16711885013) (lf 8191264180520473935898) (lf 16711885013) (lf 16711885013)) (lf 3244331)) (node (node (lf 7822230220957683957892) (lf 8634112156672061128762) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 34638307680295) (lf 1103500669115629636) (lf 34638307680295) (lf 34638307680295)) (node (lf 1603338648727339044) (lf 972868785957175334) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3375481)) (node (node (lf 4228112411) (lf 963882476483821644) (lf 4228112411) (lf 4228112411)) (node (lf 13758931139) (lf 8781325796003048243212) (lf 13758931139) (lf 13758931139)) (node (lf 131957436268774) (lf 8781650096957661364312) (lf 131957436268774) (lf 131957436268774)) (lf 918820091930968092)) (node (node (lf 10847144912192706764806) (lf 8855473108646722584676) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 7449862223) (lf 7453205264187376533526) (lf 7449862223) (lf 7449862223)) (lf 69826438225983) (lf 9150620980841263448104)))) (node (node (node (node (lf 548883) (lf 125355869110316) (lf 548883) (lf 548883)) (node (lf 26940786647049) (lf 1130512367248523272) (lf 26940786647049) (lf 26940786647049)) (node (lf 48933972254741) (lf 792716004769005590) (lf 48933972254741) (lf 48933972254741)) (lf 3227913)) (node (node (lf 253963) (lf 131953610063926) (lf 253963) (lf 253963)) (node (lf 26941055115281) (lf 1130496975964553252) (lf 26941055115281) (lf 26941055115281)) (node (lf 1826911) (lf 8191264183819008819232) (lf 1826911) (lf 1826911)) (lf 3277119)) (node (node (lf 87970997764232) (lf 131955623329876) (lf 87970997764232) (lf 87970997764232)) (node (lf 171531867422760) (lf 1130534363252768862) (lf 171531867422760) (lf 171531867422760)) (node (lf 1108012517094375590) (lf 8781650071668893925418) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 128649974726663)) (node (node (lf 11208532131) (lf 8634112170965712289876) (lf 11208532131) (lf 11208532131)) (node (lf 12027736546106338197510) (lf 8781442889593360089100) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 2056371) (lf 8633850937998068514856))) (node (node (node (lf 2483134469) (lf 9150638997438796218412) (lf 2483134469) (lf 2483134469)) (node (lf 1400875) (lf 1130514566540247052) (lf 1400875) (lf 1400875)) (node (lf 118211661586583) (lf 8781559988681230073878) (lf 118211661586583) (lf 118211661586583)) (lf 3227925)) (node (node (lf 12013707411) (lf 8634112154473037873206) (lf 12013707411) (lf 12013707411)) (node (lf 12282405043) (lf 1130534359494672422) (lf 12282405043) (lf 12282405043)) (node (lf 15034212566) (lf 792723701350400036) (lf 15034212566) (lf 15034212566)) (lf 3490135)) (node (node (lf 102265051635858) (lf 16643981402) (lf 102265051635858) (lf 102265051635858)) (node (lf 34638576148511) (lf 7010510420318724866056) (lf 34638576148511) (lf 34638576148511)) (node (lf 1630363545429098538) (lf 1071953475720249392) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 98966515908636)) (node (node (lf 88255274378863047984037892) (lf 8486529212276024311894) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1777801) (lf 7969687075554907602964) (lf 1777801) (lf 1777801)) (lf 7986798679) (lf 117659019165736))) (node (node (node (lf 319495) (lf 128654940913716) (lf 319495) (lf 319495)) (node (lf 24741897609229) (lf 1130494776001740822) (lf 24741897609229) (lf 24741897609229)) (node (lf 1549304248956297300) (lf 7969786158045244817434) (lf 1549304248956297300) (lf 1549304248956297300)) (lf 3277089)) (node (node (lf 117108525670547) (lf 136351925076026) (lf 117108525670547) (lf 117108525670547)) (node (lf 1098981675319574692) (lf 1130525564072607792) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 15772459235) (lf 7969849215037097885734) (lf 15772459235) (lf 15772459235)) (lf 3441003)) (node (node (lf 103914654638221) (lf 15436071014) (lf 103914654638221) (lf 103914654638221)) (node (lf 15235326147) (lf 7969903241739952013320) (lf 15235326147) (lf 15235326147)) (node (lf 62129856929895) (lf 8781650082664010203198) (lf 62129856929895) (lf 62129856929895)) (lf 8633913981795782049820)) (node (node (lf 125905692565637) (lf 128651317035098) (lf 125905692565637) (lf 125905692565637)) (node (lf 13758980293) (lf 5903651740395191353366) (lf 13758980293) (lf 13758980293)) (lf 2056427) (lf 8412679160297501147176))) (node (node (node (lf 42334217805837) (lf 9150611980239078457396) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709976289488486564) (lf 1103492969715548186) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1843417) (lf 972862188887408666) (lf 1843417) (lf 1843417)) (lf 3178801)) (node (node (lf 10256777044238822162438) (lf 1053944575842664506) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 100617327796375) (lf 1103512763743715396) (lf 100617327796375) (lf 100617327796375)) (node (lf 1099008066820260036) (lf 1071947978162110502) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3187075)) (node (node (lf 6375858207) (lf 8486511192379956658252) (lf 6375858207) (lf 6375858207)) (node (lf 125907840311491) (lf 7969687071156861091852) (lf 125907840311491) (lf 125907840311491)) (lf 1657386792662138928) (lf 8265096193911231774748)) (node (node (lf 15503532199) (lf 9150639029324633423974) (lf 15503532199) (lf 15503532199)) (node (lf 1974497) (lf 6493992586751244533782) (lf 1974497) (lf 1974497)) (lf 17249018097) (lf 9150666016837537234984)))) (node (node (node (node (lf 1335429) (lf 136350985551916) (lf 1335429) (lf 1335429)) (node (lf 7046832169) (lf 137997836943368) (lf 7046832169) (lf 7046832169)) (node (lf 1098995421161226388) (lf 7969849206241004863510) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3195149)) (node (node (lf 1140957193) (lf 918834385582129206) (lf 1140957193) (lf 1140957193)) (node (lf 1369155862660481064) (lf 1130514568150859812) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 69825498701911) (lf 8781623044573571514400) (lf 69825498701911) (lf 69825498701911)) (lf 3178821)) (node (node (lf 118757994446984) (lf 123159664394326) (lf 118757994446984) (lf 118757994446984)) (node (lf 1414164371814629402) (lf 7453151213295266594824) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 66527500755045) (lf 7969849220534656024624) (lf 66527500755045) (lf 66527500755045)) (lf 6641584557038233780252)) (node (node (lf 11476983971) (lf 8855491114249139077204) (lf 11476983971) (lf 11476983971)) (node (lf 15503777987) (lf 7453367388276404027404) (lf 15503777987) (lf 15503777987)) (lf 9224480056518695862450) (lf 8855247895680004816936))) (node (node (node (lf 9463472261) (lf 8486322028001467220020) (lf 9463472261) (lf 9463472261)) (node (lf 10994736881380184383498) (lf 1130488178797658132) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 9076798002144061571270) (lf 1071939182069088278) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3277079)) (node (node (lf 14161207443) (lf 1053942376819408950) (lf 14161207443) (lf 14161207443)) (node (lf 12550856883) (lf 1130512369530224682) (lf 12550856883) (lf 12550856883)) (node (lf 53332690018337) (lf 8781505953182282924068) (lf 53332690018337) (lf 53332690018337)) (lf 3318163)) (node (node (lf 12483518610) (lf 128657893703776) (lf 12483518610) (lf 12483518610)) (node (lf 1432213954964701214) (lf 7453250292487068925960) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 9224435015574619766954) (lf 7453376422963449479230) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 8264952078723155656732)) (node (node (lf 125905424130211) (lf 1080981566769725526) (lf 125905424130211) (lf 125905424130211)) (node (lf 58829979639883) (lf 747678908983590932) (lf 58829979639883) (lf 58829979639883)) (lf 16577781975) (lf 126455112319016))) (node (node (node (lf 1188959098322862084) (lf 7822338320538517733428) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 103915728511147) (lf 1130512368188047382) (lf 103915728511147) (lf 103915728511147)) (node (lf 14564384981) (lf 7969849208440028119066) (lf 14564384981) (lf 14564384981)) (lf 3162407)) (node (node (lf 14295474325) (lf 8486421110491804434490) (lf 14295474325) (lf 14295474325)) (node (lf 1098981675319459988) (lf 1130512370872401982) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 15504007363) (lf 7453367402570055188518) (lf 15504007363) (lf 15504007363)) (lf 3375473)) (node (node (lf 846764701413228684) (lf 136355548954736) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 14161633475) (lf 972852293282758664) (lf 14161633475) (lf 14161633475)) (node (lf 62129856897103) (lf 972886378143219782) (lf 62129856897103) (lf 62129856897103)) (lf 123155772080156)) (node (node (lf 8412490009117514285188) (lf 1026943868799320160) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13758931085) (lf 8191048005539336503318) (lf 13758931085) (lf 13758931085)) (lf 2056381) (lf 1053934678895706152))) (node (node (node (lf 95118293049477) (lf 837769592289312822) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709976289488437388) (lf 137999044902938) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6107521051) (lf 7453232291282698944544) (lf 6107521051) (lf 6107521051)) (lf 3309873)) (node (node (lf 14429642899) (lf 123158993305676) (lf 14429642899) (lf 14429642899)) (node (lf 1107989974220161190) (lf 1130525565549002822) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1099008066820014244) (lf 792726999885283370) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3383707)) (node (node (lf 10625756950164884652048) (lf 1026937269984641108) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15369674949) (lf 7010501415318493364236) (lf 15369674949) (lf 15369674949)) (lf 1153054011731837104) (lf 9150539909450900865052)) (node (node (lf 15503646887) (lf 1117021358905032810) (lf 15503646887) (lf 15503646887)) (node (lf 5704933443) (lf 7305658333195195957270) (lf 5704933443) (lf 5704933443)) (lf 3162371) (lf 6862999537914772619308)))) (node (node (node (node (lf 1597603) (lf 9150539918246993887276) (lf 1597603) (lf 1597603)) (node (lf 92919941079177) (lf 1130488178260787212) (lf 92919941079177) (lf 92919941079177)) (node (lf 52232775721031) (lf 7969876227838769135638) (lf 52232775721031) (lf 52232775721031)) (lf 3162383)) (node (node (lf 3288473609) (lf 8486466144289054965814) (lf 3288473609) (lf 3288473609)) (node (lf 16174686381) (lf 1130500274633703462) (lf 16174686381) (lf 16174686381)) (node (lf 69825364451359) (lf 7969741127546529169444) (lf 69825364451359) (lf 69825364451359)) (lf 3227975)) (node (node (lf 50031738724379) (lf 131955757547606) (lf 50031738724379) (lf 50031738724379)) (node (lf 9224218816401005428890) (lf 7453178234893030866952) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 66527500754985) (lf 7453376415266868084784) (lf 66527500754985) (lf 66527500754985)) (lf 7822176177757792567324)) (node (node (lf 15235113123) (lf 1080980467258097748) (lf 15235113123) (lf 15235113123)) (node (lf 1630405) (lf 909804097522712588) (lf 1630405) (lf 1630405)) (lf 2007221) (lf 9150404808059149271080))) (node (node (node (lf 10000375941) (lf 102266661453876) (lf 10000375941) (lf 10000375941)) (node (lf 102815948431523) (lf 1130500273425743892) (lf 102815948431523) (lf 102815948431523)) (node (lf 9076798002144061472918) (lf 720660609754202138) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3195163)) (node (node (lf 46732801187861) (lf 116560715481146) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550824083) (lf 1130525563669954602) (lf 12550824083) (lf 12550824083)) (node (lf 17248821471) (lf 972867686445547556) (lf 17248821471) (lf 17248821471)) (lf 3391845)) (node (node (lf 15944730714125) (lf 126459138850916) (lf 15944730714125) (lf 15944730714125)) (node (lf 1597507) (lf 792708308187611144) (lf 1597507) (lf 1597507)) (node (lf 15906726061) (lf 8781541996272953114686) (lf 15906726061) (lf 15906726061)) (lf 7822239228152575868956)) (node (node (lf 99517413531813) (lf 1080987063388209242) (lf 99517413531813) (lf 99517413531813)) (node (lf 99740291233317385855918090) (lf 7969849205141493235732) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 2039929) (lf 11275321384))) (node (node (node (lf 1122437) (lf 8486457135990288580660) (lf 1122437) (lf 1122437)) (node (lf 103915728511141) (lf 1130491477735243802) (lf 103915728511141) (lf 103915728511141)) (node (lf 16711885015) (lf 7453367395972985421850) (lf 16711885015) (lf 16711885015)) (lf 3309863)) (node (node (lf 99516339626117) (lf 1008908577555562554) (lf 99516339626117) (lf 99516339626117)) (node (lf 4228309015) (lf 1130525565012131902) (lf 4228309015) (lf 4228309015)) (node (lf 8634112179769926238370) (lf 7969903258232626429990) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3359091)) (node (node (lf 2214846487) (lf 8265096220299510841420) (lf 2214846487) (lf 2214846487)) (node (lf 55531042086981) (lf 6272568601973985820684) (lf 55531042086981) (lf 55531042086981)) (node (lf 69826438291535) (lf 1071965570348154950) (lf 69826438291535) (lf 69826438291535)) (lf 131951865233436)) (node (node (lf 1368103) (lf 8855491120846208843872) (lf 1368103) (lf 1368103)) (node (lf 6375989323) (lf 6493974572352735019030) (lf 6375989323) (lf 6375989323)) (lf 2007277) (lf 8486529186987256873000))) (node (node (node (lf 112160656171140) (lf 112162400469046) (lf 112160656171140) (lf 112160656171140)) (node (lf 1958065) (lf 1130496975696117792) (lf 1958065) (lf 1958065)) (node (lf 745549) (lf 7453277327278972731424) (lf 745549) (lf 745549)) (lf 3277113)) (node (node (lf 10134659209) (lf 131955086458956) (lf 10134659209) (lf 10134659209)) (node (lf 9076653868811560468630) (lf 1130525565817438282) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 57731273252903) (lf 7453367404769078444074) (lf 57731273252903) (lf 57731273252903)) (lf 837764092583575559)) (node (node (lf 15100813469) (lf 1117009263874228308) (lf 15100813469) (lf 15100813469)) (node (lf 117111747289221) (lf 7969741114352389636108) (lf 117111747289221) (lf 117111747289221)) (lf 2007267) (lf 1116978477548650524)) (node (node (lf 22542605918217) (lf 1130485978969063432) (lf 22542605918217) (lf 22542605918217)) (node (lf 14295916739) (lf 747680008495218710) (lf 14295916739) (lf 14295916739)) (lf 3252619) (lf 8486322023603420708908))))) (node (node (node (node (node (lf 548869) (lf 116559775957036) (lf 548869) (lf 548869)) (node (lf 7046766631) (lf 1130500272620437512) (lf 7046766631) (lf 7046766631)) (node (lf 1744981) (lf 7305703369191469744150) (lf 1744981) (lf 1744981)) (lf 3482023)) (node (node (lf 139271) (lf 125356540198966) (lf 139271) (lf 139271)) (node (lf 1958055) (lf 1130525562998865952) (lf 1958055) (lf 1958055)) (node (lf 696397) (lf 7453367399271520305184) (lf 696397) (lf 696397)) (lf 3162431)) (node (node (lf 10805747849) (lf 125358553464916) (lf 10805747849) (lf 10805747849)) (node (lf 171527438237736) (lf 1103512765085892696) (lf 171527438237736) (lf 171527438237736)) (node (lf 1108016365720846534) (lf 8781559999676346351658) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 15704342535)) (node (node (lf 2886000675) (lf 8855446078252865290324) (lf 2886000675) (lf 2886000675)) (node (lf 56630151012419) (lf 7453277316283856453644) (lf 56630151012419) (lf 56630151012419)) (lf 2023603) (lf 9150593952646429409308))) (node (node (node (lf 2483101701) (lf 8634112148975479734316) (lf 2483101701) (lf 2483101701)) (node (lf 92919873962120) (lf 1130500272888872972) (lf 92919873962120) (lf 92919873962120)) (node (lf 103367511432038939215151126) (lf 8781541974282720559126) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3326223)) (node (node (lf 1812127763) (lf 1053942375477100598) (lf 1812127763) (lf 1812127763)) (node (lf 3691421747) (lf 1130522264866586662) (lf 3691421747) (lf 3691421747)) (node (lf 15034212566) (lf 765702103586127908) (lf 15034212566) (lf 15034212566)) (lf 3260747)) (node (node (lf 85232590957989897477251082) (lf 15435874394) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12685058205) (lf 7453223270889304653832) (lf 12685058205) (lf 12685058205)) (node (lf 13282196226605860044840) (lf 8191327243009885143088) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 6641602571436743295004)) (node (node (lf 55528894308389) (lf 8412724221582542372950) (lf 55528894308389) (lf 55528894308389)) (node (lf 1777861) (lf 1071933684510949388) (lf 1777861) (lf 1777861)) (lf 8523800679) (lf 837761898123837480))) (node (node (node (lf 13221798021) (lf 123157382692916) (lf 13221798021) (lf 13221798021)) (node (lf 1417261) (lf 1130488178931875862) (lf 1417261) (lf 1417261)) (node (lf 66526963769431) (lf 747682207518474266) (lf 66526963769431) (lf 66526963769431)) (lf 3178785)) (node (node (lf 12147925139) (lf 126456320278586) (lf 12147925139) (lf 12147925139)) (node (lf 1387137825643986964) (lf 1130512369932877872) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 7181475939) (lf 792724800862027814) (lf 7181475939) (lf 7181475939)) (lf 3178857)) (node (node (lf 88521223397517) (lf 128658296356966) (lf 88521223397517) (lf 88521223397517)) (node (lf 13356277955) (lf 7453367386077380771848) (lf 13356277955) (lf 13356277955)) (node (lf 15906676909) (lf 8191327250706466537534) (lf 15906676909) (lf 15906676909)) (lf 7527109337371195686940)) (node (node (lf 125905424130181) (lf 1080990361923141722) (lf 125905424130181) (lf 125905424130181)) (node (lf 128656552321218) (lf 8191327227616722354196) (lf 128656552321218) (lf 128656552321218)) (lf 1153058410315284696) (lf 8265096200508301541416))) (node (node (node (lf 614411) (lf 8634085131775761973300) (lf 614411) (lf 614411)) (node (lf 103915460010125) (lf 1130507970409906202) (lf 103915460010125) (lf 103915460010125)) (node (lf 1777877) (lf 909811794104107034) (lf 1777877) (lf 1777877)) (lf 3260715)) (node (node (lf 1237015) (lf 8855473085556978401338) (lf 1237015) (lf 1237015)) (node (lf 34638307581975) (lf 1130522266879852612) (lf 34638307581975) (lf 34638307581975)) (node (lf 1603336999258325028) (lf 8781623047872106397734) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3408249)) (node (node (lf 6375596059) (lf 1008918473160212556) (lf 6375596059) (lf 6375596059)) (node (lf 14295802051) (lf 6272586616372495335436) (lf 14295802051) (lf 14295802051)) (node (lf 1974385) (lf 1071975465952804952) (lf 1974385) (lf 1974385)) (lf 8265060165114212745244)) (node (node (lf 10847144912192639614982) (lf 9150621013826612281444) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1843405) (lf 720658410730946582) (lf 1843405) (lf 1843405)) (lf 1720444884563640414) (lf 8855491090059883266088)))) (node (node (node (node (lf 548899) (lf 126455380754476) (lf 548899) (lf 548899)) (node (lf 2751766537) (lf 1103492968507588616) (lf 2751766537) (lf 2751766537)) (node (lf 1098997070630109380) (lf 8781442895090918227990) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3260681)) (node (node (lf 253959) (lf 136351656640566) (lf 253959) (lf 253959)) (node (lf 62125695672361) (lf 1130500274499485732) (lf 62125695672361) (lf 62125695672361)) (node (lf 53332690034775) (lf 909815092638990368) (lf 53332690034775) (lf 53332690034775)) (lf 3309887)) (node (node (lf 972865490509791368) (lf 136353669906516) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1531963) (lf 134706147213416) (lf 1531963) (lf 1531963)) (node (lf 1108016365720617126) (lf 1071950177185366058) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 126452293746699)) (node (node (lf 11476967587) (lf 8855473099850629562452) (lf 11476967587) (lf 11476967587)) (node (lf 12027736550504854511622) (lf 7453340366678639755276) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 1859795) (lf 8855211866882985787432))) (node (node (node (lf 4630618117) (lf 1053936879261270060) (lf 4630618117) (lf 4630618117)) (node (lf 58827831877675) (lf 1130525561656688652) (lf 58827831877675) (lf 58827831877675)) (node (lf 122609976533143) (lf 8191327228716233981974) (lf 122609976533143) (lf 122609976533143)) (lf 3162391)) (node (node (lf 14161191059) (lf 8855473083357955145782) (lf 14161191059) (lf 14161191059)) (node (lf 12550840499) (lf 1130500274902138922) (lf 12550840499) (lf 12550840499)) (node (lf 1827030) (lf 7453340379872779288612) (lf 1827030) (lf 1827030)) (lf 3277145)) (node (node (lf 10470252690) (lf 1032282) (lf 10470252690) (lf 10470252690)) (node (lf 69823216705591) (lf 7453232278088559411208) (lf 69823216705591) (lf 69823216705591)) (node (lf 9224444023324234498250) (lf 7453367415764194721854) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 7527082315773431414812)) (node (node (lf 88255274414891845003001860) (lf 1026938371241181270) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 118760544960648) (lf 7453205263087864905748) (lf 118760544960648) (lf 118760544960648)) (lf 16712130791) (lf 11275026472))) (node (node (node (lf 581639) (lf 131953475846196) (lf 581639) (lf 581639)) (node (lf 26941055082509) (lf 1130496975025029142) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709622509781) (lf 792718203792261146) (lf 123709622509781) (lf 123709622509781)) (lf 3293473)) (node (node (lf 117110136283283) (lf 12483280954) (lf 117110136283283) (lf 117110136283283)) (node (lf 1098981675319574676) (lf 138000521297968) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 15369789635) (lf 8191210143922015158310) (lf 15369789635) (lf 15369789635)) (lf 3244399)) (node (node (lf 103914386137229) (lf 131957099724906) (lf 103914386137229) (lf 103914386137229)) (node (lf 13624729795) (lf 8191264170624869285896) (lf 13624729795) (lf 13624729795)) (node (lf 69826572574827) (lf 1071961172301643838) (lf 69826572574827) (lf 69826572574827)) (lf 112160655638556)) (node (node (lf 125906229436549) (lf 131949851967578) (lf 125906229436549) (lf 125906229436549)) (node (lf 15906480331) (lf 7010456384819777716246) (lf 15906480331) (lf 15906480331)) (lf 2056379) (lf 8486466136592473571368))) (node (node (node (lf 80999653353768227677749252) (lf 8634112153373526245428) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707655931444491223180) (lf 1130514567479771162) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16711950553) (lf 1071941381092343834) (lf 16711950553) (lf 16711950553)) (lf 3211569)) (node (node (lf 10256777044239291965446) (lf 116561923440716) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 105015642742935) (lf 1130534361507938372) (lf 105015642742935) (lf 105015642742935)) (node (lf 1099008066820260004) (lf 7010555475006696325162) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3219847)) (node (node (lf 86441664369572614550798358) (lf 9150593979034708475980) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 125908377182403) (lf 693631315408535564) (lf 125908377182403) (lf 125908377182403)) (lf 202317723664432) (lf 8412670146501176623132)) (node (node (lf 127005875314855) (lf 9150666050922397696102) (lf 127005875314855) (lf 127005875314855)) (node (lf 16107962572) (lf 7453223278585886048278) (lf 16107962572) (lf 16107962572)) (lf 17249018081) (lf 1080956278002286632)))) (node (node (node (node (lf 1597573) (lf 11543756844) (lf 1597573) (lf 1597573)) (node (lf 57727649128457) (lf 1130534357481406472) (lf 57727649128457) (lf 57727649128457)) (node (lf 1098997070629994644) (lf 8191210135125922136086) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3244301)) (node (node (lf 2214731789) (lf 8265060179407863906358) (lf 2214731789) (lf 2214731789)) (node (lf 11216124826914660876304) (lf 1130525563267301412) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 52232909938767) (lf 1071944679627227168) (lf 52232909938767) (lf 52232909938767)) (lf 3195205)) (node (node (lf 118757994430600) (lf 125358687682646) (lf 118757994430600) (lf 118757994430600)) (node (lf 9224227824150620029098) (lf 6124994647185017716744) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 57731273498665) (lf 855780693203468336) (lf 57731273498665) (lf 57731273498665)) (lf 6715371533333206204444)) (node (node (lf 12013854883) (lf 9150639019429028773972) (lf 12013854883) (lf 12013854883)) (node (lf 15503909063) (lf 7453376395475658784780) (lf 15503909063) (lf 15503909063)) (lf 2040053) (lf 6863008542915004121128))) (node (node (node (lf 10000343173) (lf 8855256909476329340980) (lf 10000343173) (lf 10000343173)) (node (lf 10994736881380117200906) (lf 1130491477332590612) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8191327264458147414166) (lf 7010483408616565243930) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3293463)) (node (node (lf 14161240211) (lf 1080963974583681078) (lf 14161240211) (lf 14161240211)) (node (lf 12282388643) (lf 1103492970789290026) (lf 12282388643) (lf 12282388643)) (node (lf 6510288929) (lf 7453367401470543560740) (lf 6510288929) (lf 6510288929)) (lf 3342687)) (node (node (lf 1286173) (lf 131956428636256) (lf 1286173) (lf 1286173)) (node (lf 1432213954964668446) (lf 7969759126551875895304) (lf 1432213954964668446) (lf 1432213954964668446)) (node (lf 16175177963) (lf 7969885257028256448574) (lf 16175177963) (lf 16175177963)) (lf 8412526031313100505116)) (node (node (lf 99517413499043) (lf 1026943867054456922) (lf 99517413499043) (lf 99517413499043)) (node (lf 58829979607107) (lf 7453250299084138692628) (lf 58829979607107) (lf 58829979607107)) (lf 16577781943) (lf 128654135607336))) (node (node (node (lf 9740061023700435124228) (lf 918833286070501428) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 97318390292621) (lf 1130514567211335702) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101272279) (lf 8191210137324945391642) (lf 15101272279) (lf 15101272279)) (lf 3211559)) (node (node (lf 12147925125) (lf 954865381624414266) (lf 12147925125) (lf 12147925125)) (node (lf 1499191) (lf 1130514569895690302) (lf 1499191) (lf 1499191)) (node (lf 15504007331) (lf 7453376409769309945894) (lf 15504007331) (lf 15504007331)) (lf 3441009)) (node (node (lf 846763051944411276) (lf 16107159664) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8338874188302428700867) (lf 7453151215494289850380) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 69826438324327) (lf 8781623065464292442182) (lf 69826438324327) (lf 69826438324327)) (lf 125354795368476)) (node (node (lf 8412526037914533249156) (lf 8634112177562782056544) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15906480269) (lf 693636812966674454) (lf 15906480269) (lf 15906480269)) (lf 2105589) (lf 92367433187368))) (node (node (node (lf 112710479093893) (lf 8486340043499488362550) (lf 112710479093893) (lf 112710479093893)) (node (lf 1450155) (lf 1130534358689366042) (lf 1450155) (lf 1450155)) (node (lf 52232909840411) (lf 7969741125347505913888) (lf 52232909840411) (lf 52232909840411)) (lf 3375413)) (node (node (lf 14429905047) (lf 125358016593996) (lf 14429905047) (lf 14429905047)) (node (lf 1107989974220161174) (lf 138001997692998) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1892455) (lf 7453340383171314171946) (lf 1892455) (lf 1892455)) (lf 3408255)) (node (node (lf 10625756950164884652048) (lf 1035944469373599828) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14295801989) (lf 7969732107153134878732) (lf 14295801989) (lf 14295801989)) (lf 1666396739890462770) (lf 1008892084881145884)) (node (node (lf 1035927981128999074) (lf 1117024657439916144) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 5704933395) (lf 7453232285785140805654) (lf 5704933395) (lf 5704933395)) (lf 3187075) (lf 98967589650476)))) (node (node (node (node (lf 106663500726404) (lf 963864886713696300) (lf 106663500726404) (lf 106663500726404)) (node (lf 97318121808009) (lf 1130491476795719692) (lf 97318121808009) (lf 97318121808009)) (node (lf 52232775720983) (lf 882787997316579350) (lf 52232775720983) (lf 52232775720983)) (lf 3211535)) (node (node (lf 3288604689) (lf 9150548930943806783542) (lf 3288604689) (lf 3288604689)) (node (lf 16174686377) (lf 1130507971215212582) (lf 16174686377) (lf 16174686377)) (node (lf 105784551419033653416149022) (lf 747687705076613156) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3260743)) (node (node (lf 32437673615379) (lf 136353804124246) (lf 32437673615379) (lf 32437673615379)) (node (lf 12685107381) (lf 7969687068957837836296) (lf 12685107381) (lf 12685107381)) (node (lf 66528037642341) (lf 7969885249331675054128) (lf 66528037642341) (lf 66528037642341)) (lf 756690505345335324)) (node (node (lf 8338730055520019054755) (lf 1117009264277127252) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13356277897) (lf 8781559983183671934988) (lf 13356277897) (lf 13356277897)) (lf 8523817079) (lf 102265856147496))) (node (node (node (lf 11074117765) (lf 112162266251316) (lf 11074117765) (lf 11074117765)) (node (lf 129204227498147) (lf 1130507970007253012) (lf 129204227498147) (lf 129204227498147)) (node (lf 9076798001593970114710) (lf 7453223280784909303834) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3244315)) (node (node (lf 10182836931262867980292) (lf 117660227125306) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 6863008549520194945170) (lf 138000118644778) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 15101321377) (lf 7453250308979743342630) (lf 15101321377) (lf 15101321377)) (lf 3424613)) (node (node (lf 1946378253) (lf 128658162139236) (lf 1946378253) (lf 1946378253)) (node (lf 4765294659) (lf 7453340364479616499720) (lf 4765294659) (lf 4765294659)) (node (lf 16175177957) (lf 7969903271426765963326) (lf 16175177957) (lf 16175177957)) (lf 819740900128636956)) (node (node (lf 95119098552453) (lf 1117015860944044122) (lf 95119098552453) (lf 95119098552453)) (node (lf 99740291233317385788735498) (lf 8781505944386189901844) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 8121032793) (lf 7822338313941447966760))) (node (node (node (lf 1384585) (lf 8855392017465150701620) (lf 1384585) (lf 1384585)) (node (lf 97318390243469) (lf 1130493676758532122) (lf 97318390243469) (lf 97318390243469)) (node (lf 1777879) (lf 7453376403172240179226) (lf 1777879) (lf 1777879)) (lf 3326247)) (node (node (lf 117108525670533) (lf 1035930175722438714) (lf 117108525670533) (lf 117108525670533)) (node (lf 3691307031) (lf 138001460822078) (lf 3691307031) (lf 3691307031)) (node (lf 1876069) (lf 8191264187117543702566) (lf 1876069) (lf 1876069)) (lf 3424627)) (node (node (lf 4228128799) (lf 8412670172889455689804) (lf 4228128799) (lf 4228128799)) (node (lf 11953868503918561476612) (lf 6493929530858903093260) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 13503521126143666995278) (lf 8191327257303536304202) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 136349911810076)) (node (node (lf 56628540153895) (lf 1053965466563592288) (lf 56628540153895) (lf 56628540153895)) (node (lf 7449731147) (lf 7010483406417541988374) (lf 7449731147) (lf 7449731147)) (lf 2007229) (lf 8855464068462118993960))) (node (node (node (lf 112161729912964) (lf 116560447045686) (lf 112161729912964) (lf 112161729912964)) (node (lf 1400999) (lf 1130500274231050272) (lf 1400999) (lf 1400999)) (node (lf 745501) (lf 7969786161343779700768) (lf 745501) (lf 745501)) (lf 3309881)) (node (node (lf 14563860629) (lf 136353133035596) (lf 14563860629) (lf 14563860629)) (node (lf 3691421737) (lf 138002266128458) (lf 3691421737) (lf 3691421737)) (node (lf 61029808136231) (lf 7453376411968333201450) (lf 61029808136231) (lf 61029808136231)) (lf 11543085063)) (node (node (lf 15033704604) (lf 116556688998484) (lf 15033704604) (lf 15033704604)) (node (lf 125907840311429) (lf 7453250294686092181516) (lf 125907840311429) (lf 125907840311429)) (lf 2007219) (lf 8412724189696705167388)) (node (node (lf 3288670247) (lf 1130488177992351752) (lf 3288670247) (lf 3288670247)) (node (lf 14295916691) (lf 6494019608349008805910) (lf 14295916691) (lf 14295916691)) (lf 3260675) (lf 819749698637578284))))) (node (node (node (node (node (lf 286731) (lf 11543461932) (lf 286731) (lf 286731)) (node (lf 57727112241161) (lf 1130507969201946632) (lf 57727112241161) (lf 57727112241161)) (node (lf 5973385285) (lf 7453277321781414592534) (lf 5973385285) (lf 5973385285)) (lf 3178761)) (node (node (lf 253969) (lf 126456051843126) (lf 253969) (lf 253969)) (node (lf 1958079) (lf 1130534359092019232) (lf 1958079) (lf 1958079)) (node (lf 696349) (lf 7453376406470775062560) (lf 696349) (lf 696349)) (lf 3211583)) (node (node (lf 14563844233) (lf 126458065109076) (lf 14563844233) (lf 14563844233)) (node (lf 171531867439156) (lf 1130534362850115672) (lf 171531867439156) (lf 171531867439156)) (node (lf 1108016365720846502) (lf 8191327239711350259754) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 16107044875)) (node (node (lf 3422904355) (lf 9150593983432754987092) (lf 3422904355) (lf 3422904355)) (node (lf 56630687948871) (lf 7969786150348663422988) (lf 56630687948871) (lf 56630687948871)) (lf 2056419) (lf 8634112140179386712092))) (node (node (node (lf 4630585349) (lf 8855473077860397006892) (lf 4630585349) (lf 4630585349)) (node (lf 96768366002312) (lf 1130507969470382092) (lf 96768366002312) (lf 96768366002312)) (node (lf 103367511405016791359471638) (lf 7969903249436533407766) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3178773)) (node (node (lf 10134659219) (lf 100064014581814) (lf 10134659219) (lf 10134659219)) (node (lf 3959857203) (lf 1130525563401519142) (lf 3959857203) (lf 3959857203)) (node (lf 15034212566) (lf 7010555471708161441828) (lf 15034212566) (lf 15034212566)) (lf 3293515)) (node (node (lf 85232590957989897410068490) (lf 15704342618) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12684992669) (lf 738665112659066888) (lf 12684992669) (lf 12684992669)) (node (lf 61030076604459) (lf 972874283515314224) (lf 61030076604459) (lf 61030076604459)) (lf 94568469331996)) (node (node (lf 55528894341157) (lf 8486511197877514797142) (lf 55528894341157) (lf 55528894341157)) (node (lf 1613961) (lf 7453160227091591118868) (lf 1613961) (lf 1613961)) (lf 8523800663) (lf 112161460944936))) (node (node (node (lf 73735) (lf 125356405981236) (lf 73735) (lf 73735)) (node (lf 26941055131685) (lf 1130491477466808342) (lf 26941055131685) (lf 26941055131685)) (node (lf 66526963769429) (lf 7453250302382673575962) (lf 66526963769429) (lf 66526963769429)) (lf 3211553)) (node (node (lf 14295408787) (lf 128655343566906) (lf 14295408787) (lf 14295408787)) (node (lf 103915996995749) (lf 1130514568956166192) (lf 103915996995749) (lf 103915996995749)) (node (lf 7181492323) (lf 7305766428382346068006) (lf 7181492323) (lf 7181492323)) (lf 3309929)) (node (node (lf 86322065875085) (lf 131956831289446) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624713411) (lf 7453376393276635529224) (lf 13624713411) (lf 13624713411)) (node (lf 15906480301) (lf 972881980096708670) (lf 15906480301) (lf 15906480301)) (lf 837755298638151708)) (node (node (lf 99517413499013) (lf 126452293746778) (lf 99517413499013) (lf 99517413499013)) (node (lf 15705137346) (lf 8781623037976501747732) (lf 15705137346) (lf 15705137346)) (lf 136905708437720) (lf 8412670153098246389800))) (node (node (node (lf 1155085) (lf 8855446060660679245876) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 1130511268944838682) (lf 130303739076749) (lf 130303739076749)) (node (lf 16711885013) (lf 8781559990880253329434) (lf 16711885013) (lf 16711885013)) (lf 3309867)) (node (node (lf 10256632915856606773254) (lf 1035930177333149754) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 65425170161703) (lf 1130525565414785092) (lf 65425170161703) (lf 65425170161703)) (node (lf 1603338648727093284) (lf 999890383721447462) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3449251)) (node (node (lf 4228112407) (lf 1117004865827717196) (lf 4228112407) (lf 4228112407)) (node (lf 15369543875) (lf 6493947545257412608012) (lf 15369543875) (lf 15369543875)) (node (lf 62129856913457) (lf 1071978764487688286) (lf 62129856913457) (lf 62129856913457)) (lf 8412634117704157593628)) (node (node (lf 100616656707747) (lf 9150666049822886068324) (lf 100616656707747) (lf 100616656707747)) (node (lf 1974477) (lf 8781370837496880168982) (lf 1974477) (lf 1974477)) (lf 1720444884563640382) (lf 9150638995239772962856)))) (node (node (node (node (lf 77978150488493595035746308) (lf 128654404042796) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046766629) (lf 1130514566271811592) (lf 7046766629) (lf 7046766629)) (node (lf 1098997070630109332) (lf 7305766419586253045782) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3293449)) (node (node (lf 647199) (lf 12214845494) (lf 647199) (lf 647199)) (node (lf 62125695672337) (lf 1130507971080994852) (lf 62125695672337) (lf 62125695672337)) (node (lf 53332690034767) (lf 8781559994178788212768) (lf 53332690034767) (lf 53332690034767)) (lf 3350935)) (node (node (lf 118757994446996) (lf 14228111444) (lf 118757994446996) (lf 118757994446996)) (node (lf 34638576050203) (lf 138004682096744) (lf 34638576050203) (lf 34638576050203)) (node (lf 9076870067985174806694) (lf 7305766433879904206896) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 1080992560946429959)) (node (node (lf 12013838499) (lf 9150621005030519259220) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821735768159698950) (lf 7969849200743446724620) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1859763) (lf 774711503340535848))) (node (node (node (lf 2483200005) (lf 100067638165556) (lf 2483200005) (lf 2483200005)) (node (lf 10994520700901422022666) (lf 1130534357749841932) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 135804653068439) (lf 972859989864153110) (lf 135804653068439) (lf 135804653068439)) (lf 3211543)) (node (node (lf 10403111059) (lf 1035927978309894198) (lf 10403111059) (lf 10403111059)) (node (lf 12148170915) (lf 1130507971483648042) (lf 12148170915) (lf 12148170915)) (node (lf 1843297) (lf 7969849213937586257956) (lf 1843297) (lf 1843297)) (lf 3244383)) (node (node (lf 12483526811) (lf 125359358771296) (lf 12483526811) (lf 12483526811)) (node (lf 69823216705567) (lf 7969741112153366380552) (lf 69823216705567) (lf 69823216705567)) (node (lf 9224444023324234498218) (lf 7969876249829001691198) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 7822230220953321111580)) (node (node (lf 95119098552483) (lf 9150621006130030886998) (lf 95119098552483) (lf 95119098552483)) (node (lf 1663051) (lf 7453223277486374420500) (lf 1663051) (lf 1663051)) (lf 16712130775) (lf 123156577386536))) (node (node (node (lf 1122313) (lf 136351522422836) (lf 1122313) (lf 1122313)) (node (lf 1351104630041640972) (lf 1130500273559961622) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14564384981) (lf 8781442897289941483546) (lf 14564384981) (lf 14564384981)) (lf 3195173)) (node (node (lf 10537312389) (lf 918836584605384762) (lf 10537312389) (lf 10537312389)) (node (lf 1098977826827436180) (lf 1130534360165761072) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15369789603) (lf 855775195645329446) (lf 15369789603) (lf 15369789603)) (lf 3285391)) (node (node (lf 720662262378037388) (lf 136355146301546) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14161600707) (lf 8781559980984648679432) (lf 14161600707) (lf 14161600707)) (node (lf 62129856929871) (lf 972885278631592004) (lf 62129856929871) (lf 62129856929871)) (lf 116558702215196)) (node (node (lf 6641602578041397330052) (lf 136347898544218) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13758980237) (lf 7453178242589612261398) (lf 13758980237) (lf 13758980237)) (lf 2105595) (lf 1026913080728829992))) (node (node (node (lf 81000833945388945089052676) (lf 9150639001836842729524) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707709976289488486540) (lf 1130522264061280282) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 2040025) (lf 7453223284083444187168) (lf 2040025) (lf 2040025)) (lf 3244337)) (node (node (lf 84023517546408279781031942) (lf 117661435084876) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802505322647) (lf 1130514570432561222) (lf 135802505322647) (lf 135802505322647)) (node (lf 1099004218327990436) (lf 7453277332776530870314) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3416479)) (node (node (lf 1318945) (lf 9150548947436481200212) (lf 1318945) (lf 1318945)) (node (lf 14295867589) (lf 7453205258689818394636) (lf 14295867589) (lf 14295867589)) (lf 17248952559) (lf 8486457122796149047324)) (node (node (lf 15503515811) (lf 1117019159881777254) (lf 15503515811) (lf 15503515811)) (node (lf 1728595) (lf 7969732112650693017622) (lf 1728595) (lf 1728595)) (lf 17248952545) (lf 1116985075021316136)))) (node (node (node (node (lf 1335443) (lf 9150503889449974857772) (lf 1335443) (lf 1335443)) (node (lf 7046766601) (lf 1130484879725854732) (lf 7046766601) (lf 7046766601)) (node (lf 1761367) (lf 855766399552307222) (lf 1761367) (lf 1761367)) (lf 3260685)) (node (node (lf 3288473613) (lf 8265096208204882935862) (lf 3288473613) (lf 3288473613)) (node (lf 1369155862660448272) (lf 1130534359360454692) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 69825364451415) (lf 6494001601647080685604) (lf 69825364451415) (lf 69825364451415)) (lf 3162439)) (node (node (lf 1269787) (lf 126458199326806) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029082) (lf 7453160220494521352200) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 66528037642343) (lf 8781505959779352690736) (lf 66528037642343) (lf 66528037642343)) (lf 92369446043676)) (node (node (lf 15235080355) (lf 1053958869493825620) (lf 15235080355) (lf 15235080355)) (node (lf 127008023044291) (lf 7969903243938975268876) (lf 127008023044291) (lf 127008023044291)) (lf 2007269) (lf 100066832859176))) (node (node (node (lf 11074084997) (lf 9150404814656219037748) (lf 11074084997) (lf 11074084997)) (node (lf 12550774955) (lf 1130494775867523092) (lf 12550774955) (lf 12550774955)) (node (lf 9076798002144061571222) (lf 7453205266386399789082) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3326231)) (node (node (lf 7748434236364146507923) (lf 1116992771602710582) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388627) (lf 1130514568553513002) (lf 12282388627) (lf 12282388627)) (node (lf 15101321433) (lf 7969903257133114802212) (lf 15101321433) (lf 15101321433)) (lf 3514795)) (node (node (lf 18143888236565) (lf 136354475212896) (lf 18143888236565) (lf 18143888236565)) (node (lf 11732696719070832541726) (lf 7453277314084833198088) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 15906726117) (lf 8191246185913173721150) (lf 15906726117) (lf 15906726117)) (lf 100066027552796)) (node (node (lf 125905692565667) (lf 1035951066443415642) (lf 125905692565667) (lf 125905692565667)) (node (lf 99739700883462732043010058) (lf 7453277320681902964756) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16577650871) (lf 131952670539816))) (node (node (node (lf 1188972292462395396) (lf 8265060178308352278580) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 95119232770189) (lf 1130525562327777302) (lf 95119232770189) (lf 95119232770189)) (node (lf 136904298930391) (lf 855768598575562778) (lf 136904298930391) (lf 136904298930391)) (lf 3227943)) (node (node (lf 14295408773) (lf 8265096210403906191418) (lf 14295408773) (lf 14295408773)) (node (lf 3691405351) (lf 1130522266477199422) (lf 3691405351) (lf 3691405351)) (node (lf 15772442819) (lf 7969885243834116915238) (lf 15772442819) (lf 15772442819)) (lf 3457393)) (node (node (lf 846764701413179532) (lf 16644030584) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1613893) (lf 5903633720499123699724) (lf 1613893) (lf 1613893)) (node (lf 61030076833871) (lf 999907975907491910) (lf 61030076833871) (lf 61030076833871)) (lf 126454307012636)) (node (node (lf 8412526040113556504708) (lf 8855473106447699329120) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1062962225558880396) (lf 8781343815899115896854) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 2105581) (lf 8412724196293774934056))) (node (node (node (lf 112711552966797) (lf 8633913996089433210934) (lf 112711552966797) (lf 112711552966797)) (node (lf 1450151) (lf 1130493677161185312) (lf 1450151) (lf 1450151)) (node (lf 794715) (lf 747685506053357600) (lf 794715) (lf 794715)) (lf 3178809)) (node (node (lf 117659959222418) (lf 126457528238156) (lf 117659959222418) (lf 117659959222418)) (node (lf 1107986125593821334) (lf 1130534361642156102) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 61029942616135) (lf 7969849217236121141290) (lf 61029942616135) (lf 61029942616135)) (lf 3441023)) (node (node (lf 1297089471455674384) (lf 1053958868151517268) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 15369543813) (lf 738667311682322444) (lf 15369543813) (lf 15369543813)) (lf 2023669) (lf 1026906483659063324)) (node (node (lf 1384489) (lf 1130480481410842632) (lf 1384489) (lf 1384489)) (node (lf 6107619411) (lf 7969741119849947774998) (lf 6107619411) (lf 6107619411)) (lf 3195139) (lf 810742496966901804)))) (node (node (node (node (lf 1089541) (lf 1035922479141044268) (lf 1089541) (lf 1089541)) (node (lf 792726454291169416) (lf 1130493675819008012) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 48934106488855) (lf 7453376400973216923670) (lf 48934106488855) (lf 48934106488855)) (lf 3244303)) (node (node (lf 1204243) (lf 1008906378532306998) (lf 1204243) (lf 1204243)) (node (lf 132503030833321) (lf 1130512369261789222) (lf 132503030833321) (lf 132503030833321)) (node (lf 105785658228184424664121374) (lf 7010528450110397169700) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3293511)) (node (node (lf 50031738740763) (lf 14362329174) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685107373) (lf 7453205256490795139080) (lf 12685107373) (lf 12685107373)) (node (lf 62129454227497) (lf 7969903263730184568880) (lf 62129454227497) (lf 62129454227497)) (lf 8264898035527627112476)) (node (node (lf 1351717) (lf 1026938369496268886) (lf 1351717) (lf 1351717)) (node (lf 1777863) (lf 8191327223218675843084) (lf 1777863) (lf 1777863)) (lf 8121147495) (lf 837761895707918376))) (node (node (node (lf 13221601413) (lf 116560312827956) (lf 13221601413) (lf 13221601413)) (node (lf 129205167038635) (lf 1130514567077117972) (lf 129205167038635) (lf 129205167038635)) (node (lf 1777753) (lf 7969732114849716273178) (lf 1777753) (lf 1777753)) (lf 3277083)) (node (node (lf 10182981046450943836164) (lf 12482986042) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1482805) (lf 1130534359763107882) (lf 1482805) (lf 1482805)) (node (lf 17248821409) (lf 7453277330577507614758) (lf 17248821409) (lf 17248821409)) (lf 3457381)) (node (node (lf 18143888187405) (lf 131956697071716) (lf 18143888187405) (lf 18143888187405)) (node (lf 5033730115) (lf 7969849198544423469064) (lf 5033730115) (lf 5033730115)) (node (lf 16175177933) (lf 8191264200311683235902) (lf 16175177933) (lf 16175177933)) (lf 8264961085922410414108)) (node (node (lf 125905692598437) (lf 123153758814298) (lf 125905692598437) (lf 125905692598437)) (node (lf 129206375243971) (lf 7453367392674450538516) (lf 129206375243971) (lf 129206375243971)) (lf 1693419988264484952) (lf 918826689000734760))) (node (node (node (lf 106507) (lf 1008905279020679220) (lf 106507) (lf 106507)) (node (lf 130304007577765) (lf 1130494776270176282) (lf 130304007577765) (lf 130304007577765)) (node (lf 15101272277) (lf 891797395594592282) (lf 15101272277) (lf 15101272277)) (lf 3162411)) (node (node (lf 117110136348821) (lf 1053944574500356154) (lf 117110136348821) (lf 117110136348821)) (node (lf 7986405415) (lf 1103512763341062206) (lf 7986405415) (lf 7986405415)) (node (lf 57731139018789) (lf 909818391173873702) (lf 57731139018789) (lf 57731139018789)) (lf 3473779)) (node (node (lf 6375612447) (lf 8486457149184428113996) (lf 6375612447) (lf 6375612447)) (node (lf 11953940561512599404548) (lf 7453160222693544607756) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 13503584176538450182222) (lf 8781623067663315697738) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 10470015004)) (node (node (lf 10846928731713944436742) (lf 1080987064327864416) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 6375989319) (lf 7231844335302459260950) (lf 6375989319) (lf 6375989319)) (lf 1941693) (lf 9150611973642008690728))) (node (node (node (lf 112161730035853) (lf 117659958689846) (lf 112161730035853) (lf 112161730035853)) (node (lf 1564843) (lf 1130507970812559392) (lf 1564843) (lf 1564843)) (node (lf 794709) (lf 792721502327144480) (lf 794709) (lf 794709)) (lf 3391803)) (node (node (lf 10805764233) (lf 117661971955796) (lf 10805764233) (lf 10805764233)) (node (lf 8120623157) (lf 1130534361910591562) (lf 8120623157) (lf 8120623157)) (node (lf 108203214782563847118798886) (lf 7969903260431649685546) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 837769590141796359)) (node (node (lf 1335331) (lf 8412724220483030745172) (lf 1335331) (lf 1335331)) (node (lf 125908377182341) (lf 7969759128750899150860) (lf 125908377182341) (lf 125908377182341)) (lf 2056439) (lf 8486511165991677591580)) (node (node (lf 26940786663433) (lf 1130491476527284232) (lf 26940786663433) (lf 26940786663433)) (node (lf 14430134467) (lf 7453250300183650320406) (lf 14430134467) (lf 14430134467)) (lf 3293443) (lf 102266124582956))))))
set_option maxRecDepth 524288 in
private def p26768 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x36ee141808d153609fc556818503ee012c16a81df0cae17ec30f8a2500be38d42c5857f1b76024404a8a7d1c620bda71ac5cb07ba0f84719cac71b2a2b12718ca2500be35dc56583e30122024c07f8a049b7736ec1e28a631c5f05940ac8acb1c5b35dc53e4de98042024c6f44e2b9b2a2bca714ca691b2a29b2713c0510002039a712c06d0522184c711c6ed0cd925562b389549c4338640484e1f8dc218c24aac5cb12aa25342aa89469c3b02746e44e1b8ba2173c2b94e198c62385e370861e8ce718043394e15800a0e2a709c06100c62982708ca6302c2293a706ca6102c22932704c1491ae1381e02482c3060a039c6f986769beb1a8c1dc4df38dd618b26f4c0510122370e6e18606902f1b3c31f408d9be6205c04685d30ba20a2413f826a9bc3012c2e680910c3e17ec19c865705aa077a6e9c2d50671205e1418817142a2aac6f08dd3150d37866fa808d04ba2b3c40b8a150136095c55f8aab030a381c2e683391556012c2c5857f05aa0bdc0ef8e091b9b378432948179bea023412b8abf155606147038dcd026a37bc53a8e0d009603fc52c881705ba05846f44e0d9b9a04d46f78a750b1615fc5438db9026e0bdc07d8a429c0f37d4046825d159e0a0c0fe8aaa9b9b37d4046825d159e381c50a82111bea37345438e0b14ea36e416a8e07142a011c0468257157e38342fa862d0ca6375455582ed14b2205c707c16101cd38366dc8df5011a09745678e07142a026c6e68a870b1615fc3038e090fed382e0a28dee9c13011c07c80510046290a703c5cd0672373454382830b1615fc07f82f69b9b37d4046825d159e095c55f8dcd013a0a0c55581851b720b546fe4dd38b9a0ce46fa808d04ba2b3c0ff8257157e0614025809d048a374a702c6eb0ca537d6046827903b11a96376863a83b3174c2e8827f04dd023613f8abf1bea09e4567808d049228bc1238a97007a01e40a28a75026a023413f8abf1bea09e45678249145e091c54b803d00f201f435283cf15fe11d40ec4e038dd61a5a352cacf049228bc35283cf15fd3806376861c8d4b2b3c1248a2f0292290c0518063079235dc1e98b0b15da2c1c0b2833f02460edc31f86cf0d4937fe0318df9813a37e26faca871bea04d46f78dc114e937d613f8abf1b7237c41768aab030a0b545438dcd1bea37cc6fec04b03fa077c6fdc1710ca61bac3224df982e237de0488dc30c8937d6543809d1be709e45674df19b72162c2bf87f69bdf17340974ded8bea181c0284deb8bf6182c02c4de981ce379e0ef8de58c661b3c32c4de381ce01443168de18dd6181a6eec6ed0c510236046828304f22aac0fe8ace811b201c04688149bb336ec19c480d8de61b6a149c3cf078502366ec808d0b9a172c19c82d505da09e413f8aab078a2b3c55f804b030a077c53a80630ca6195c2fa85fb0cd6187c1498b0b160e11d40488aff012e0f0c1e78a2e85272aac2c3857f091612b42168af70a1e203414985a509f61bc26ecc08d14b23764585827f095a2afc20b8ddd102f027c05288169bb3296404685cd092e376423a8a75026609fc04f8ddd157d377e161802f0351377602485cd06720b5414180ef155618d40c281df1bb7180432d4dd98b9a172c57f847114ea375e0998019078d1fde14182f68d931bd437786c88fe7196c04886010c450f162e68dca83b335dc585408d811a37345438dd714ea058452c83c5101603e40fb85d30b1615e43f982cd03a3074400981d88fe7174c2e6858b0af22a5c16881a50fee047c3f94dd79b9a2a1c0458087078a202c2e6812f0266050c09a81450022005c04f8a43145e00a403686150bf618ac04681f703a62a5c0d280bc9b9b17340ac815b1b9937560c281de811b023404385cd050609e413f8aab159e2afc0c283391ba70b540ef8dd18ca6373e2fa866b0521373652c8a751b9702bc0994dc98522371e0488dc58cd6370e375861a9b8304d409b8139148628bc6b8c03b00f12c1e2e583df07b61b5e57b8d9515fd181630286d6905735c42df43c5878a17442c38579074a13aa1e2cb070789208600a801b039d205e6de8a74878b17442e785cb0b0e15fc2bc84eb0b820dc41b3882b1042205c1e283b115fd36fe2c4857906e610326dec5cd02652c1e58385bd161d36ee2c5857f05ed36e62e683389b6f16641b7840c88a3166422885c49b6b06540cb85929b67165423185c09b6301741134daf81ea0bda6d6c32501a236ae2cd82ab059936a66c3801c9b4f16a42f44da5864203442ca82ad0599368e2cc83f908a6034c2074da18b320ab406c82cc8dbb1b742ba4d9f8b2a16b42e14d9d8b2a1702354c6f30d511bc62f285690de21bcc3694d9b8b2e10320c7c18f031a36426ccc31704fe36426cbc34d078136561a683c68b9317b42e44d93852a194c375866a8637173418f831a9b23173418d4d859b0a171a6c7c42d0949363637586849b171b3c3194d89863a0ab41654d87831e06442c94d858b5e129a6c1c5ad0b8d36066bb8d7a9aff204c18f88ca9afb16542e4443b818a06d400e44358876160c21a44bf897e178225dc4bb0bc135ee5078475142135e61cd84349aef12f42544d75839a06e400e4d738dca1aee37786ba9ae31b8c6b7c6f30de135b62c685830a160a142824d6b87f60ff400e4d699ad20c0443f8445110535a63d584450f5d) (q (ReplayFast.packedGroup 6 0x29b273cc28303fa084c5544d7b83fa2a8a416c1fd14bd208e6bd89fc903b07f4553449b823e126c53848198b9620b4411881d103210841d88aee9cef084c5844e7585120a1c0424e5787be0f6c72b4e7384162a22738c0a91b79285e7388e73142e04dc50d4e73827e04e45194e71946a296c09d8a1c9cdf2a0c0ad8a549cdb29ec0ac815b14c20f145264e01812238043304e618dd6197a459ce611166288a735c3e11ca20e843124e698b962adc6ca8ab29bc306146f04e67830a13f40f24e658dc2195a731c09b012e27da730c24d04922a2a72fc6491cbb1b8430545f9809607fc2fc4e5b8a4e2a8a72cc5cb07ba0f8472bcaa31b2a2a7a72ac049012238640774e53882e10842568aa6916317442e785870afe15cc28388b115f922ae16e88aa9ca3172c6ca83c3079e28a24f4c4f713d137c604e809b13fd287e33082959c460a52459c247143d22c62b384f911591c2e2e588b3116215444554085810a37c22fcc02300a1021613f80848abf2a8c27e8aee810b021414185f90abe1c2c5514dc78dda184a6ddcdc705291c2e141808d0b963654726455f811a0a0c04285f90abe36ec0fb870b011a2bd627e84f915e9393e2e58a5f14da13f46ca8a688bf30f140428283011a17e452f84f914e5393654f8e4b89ee2aa22fcc08d0abe149c04284730ba2173c2e585f89c8b35bc35c480d89c617ee2ba880d0d7117e64e585510ae627222afc3c51c2602140468dbb03ee0a0c2e685cb1532298402584fd156636547188e45156e2aec1ee816508ea024430e861f0bf217ec31d86a30cae157c7258dd303bd392e12285cb09fa2acc6ca8ab707ba0024006818102460edc545813500d6288c2fac03d00f1157e02583dd012218742fc86a30c3617d43358de1052a00342a583bc810b0f140468dbb03ee0a0c2e580851b2a38c42af827f15322aec5308ab707c6391e0328e45009638c455d85cd02ca024430f85fb0672195c16a81e29c8b026c1d08a028e1f0914032804b0c3a187c2fc85fb0c761a8c32b81e10012003409183b7026a0f24035807f1445157e0428e31078a02346dd81f70506157c38585271c2e297c3878aa69c2f018c025818515e208c432a8df58dda1982387c08d050607dc6dd80850e16149c23a85cb124d1c2e0318e310b9636541e28a6d15462bec0b2818507c6378404d83a1141d157e0318e310b9636541e281f7048a091c124870f0ace0a3c2af8a6d15462bec0b2804b15e20f8c3f946cd9c2e195a2afc1f70b960f742938df50abe012c723870a8abf07dc1ee85271bea018c2af85fb0cae2bc4554455f8b96187c36680910abe126c4934df580c628b454a8aa7007a012c03e8af107920f4c32a8ae70bf20cfc6fa470f9c620f140fb8e4507ba149c2ae86cd0bf6195c3878aa71c93012c578470f83ee17442e785730b961c3c4e48af11c8f11d452f4e458492091c12280631c62172c6ca8a2b15462a4c57d804b15e200f41f186550cae17e42fd863b0c3e1b342ae822d0b9636541e28a6d00f238c409a8afb07c605940488121013a028c5418e09147d390e2a689c69b272a8c5078af10136364a71ec09100de20a630d86eb0c21209e01f807c904b00cc03c46018b9a172c473854d11c510ce2e98033006a0552042c283086602346dd81f71c7a09fc0428a2315322acc04b83e10c02017450146018042384402a81e10c0e00342fa8697071502161e28e3d03b209fc70982830afe161c287808d1b7607dc2e5808500ba18041e183e71c86092441288290a9a209a721c433144228a44fb8af107c23842042c1f7013a026c04b8a1d13ee35dc0424e3d850615fc2c3850f078a36ec0fb808d00ba09fc7098e431c5e18062e586250c02027404d89ff13fa283c6c08527138518961ee83e115dd180621985cd0b96180454f8a6915de2bc4293865711c6270c2fd811f1c7518063128af10cb638443008a0f0d3e38f2312c5cd0b96297c55185270682238c4e1838b023e180e35080910c061892708c6530cb617d430086070d3e3842721c28304fe10cc0468dbb03ee2a645598a0307c2026c7178ab706820e2c34b869f0bea1804303865b1c83015400181e09c77187c0484e158122186c30f85f50bf6181c34d8e119c2a0152580c0910716187c572c6e10d352a9655e85bd15711b1632d86b30d3d10ce025804d153d02160428433154e2bc41d5865316022c242fa85bd0ace1b142924433810a173c2c4857f0af22b945788a9f07562aa42e18aa5086616f420d89ae95e306140f04ae581120214329865b0bea1804362869f15ca0eac5788af50b7a159c2924ae587160e3419e841b074e0eac5724dbb83ee0a0c0468a9b1b7638440418df104fe2ab471d82269c7b0d041c54e3b806606141e28a631c7a195432d85f90c0238ec34f8acb1c6a012c7178ac7095a38c420b8ac509fa0d041c74e3d8096390271dce350cc21a8c7178ac70a4e11d411883bb048a0f2403e4e2f8b960a4a6ecc5cd1bb138466dd82831536023471e827f155a38bc7088e3a9c5f061402581f71c5e39060f08e3f89f22b32717c3c514c638d402586570bf6187c71780909c7b018c71b4e3b949e38d402581f70122187c2fd865705ba012c6ea8e3784fe2ab2708ce371c2238e67058a7c9b7717346dd83389c6f05640ad8a63078a293a718c42d0959) (ReplayFast.packedGroup 6 0xf7c1408ab71d9e0f0c0498021079238f2791c39f086d3c86585842114b13c7e7178a2c9deb2b6c51384751de93b3e55d8a2308ea3b3a78eca5114aa3c6e77e83bc9e33011c78bc00500a53b9631086cf0d622abc5598a7b15762afc2f1849f09663b92766c5e31d9937065438ae11b820c3c1228127001208ba78ac5e312593c4e52b847514a93c4652c83dd14a93c3e73483dd157d1b5e2e586d69e1b172c5698adb1b2a11d456a4f0b9cd211d455d4f098002014a783c42101d13c161e483c29e07011c0744e7b9d1239ec53a43bd8a4e0ef2765cecb14cd3c0620b8eff814a03a277ec30f0016003409383b504693bee10a8e15808e385277ccd9515f518963128af707b22bfa77bc61b01213bd67178ad49de7011c02c4ef180b21acc3074eef861e1ffa776ce1314c206143f94e298b960f6c1ef8e289b8b02446e282969dd7172c1ed83df15aa3ba66ca8ad29c5738ac57d4ee78bc611d44964ee5873e2ae2771caaf156e178c23a89c69dc3149c46f47f38fe60782761cec301213a2e0368e8b0cb53b7e2e68881125a0cb445f4edd808e07ec76dc02500a13b6618783309daf39743374ed5813207fc6f14ed3957e3ac454b4ed1808e014a767ce2f156d3b362938afa946f00840118a211cf228da765c02700a5395e2e58e569d930b6c56a4ec785b62aba6f1c0471c4e1acc32d81df0012000c6f14e27808e183c31a8e269d8b37546f280e6960f0f8c58346cd8d9a078a761c6211d831b3c3454ebf95820b945274ebd814a0584031830f05ca04847528e1f0c79188e311822f1d771acc3334eb1831a3ac275bc16300c23ada75cc27515311a8634786a09d6f0cc4090868d0d661902414c82901213ad630e80908f1b1e3405e4eb3955a0c3c5604eb18b96173412882429d5f397c0b84ead80823aae0c581ce9d53011c049806d00a63a9e72e86149d4b02940734ea3861e08ba750c063045d21be43780909d3f174c2e886ef84e609d4138467f8dea1bbc33f4e9d808e02640ad817101ce3a6e70f86489d331b3c3324e8981760f14430858b0afe0a563fb82f4817702ec5318295042629ca05dc0bb146621842c5857f1d1203ec13c82f49d133a244fe4e978b1615fc1794e899d1229ca74ac2311d2701b4747c6671d171acc30c4e89842e0a5205dc0b910c20a542e985cb1d120c0c7458e8f02a2253c3ac846701762422748c25d0be93a3e2c5857f021204044fe82f504223a3613c8a629d1715e42bf85cf0b9617144a74e898172162c2e98579059a172c4254e878d6617fa742c0911b87370c0294131802200cc0ab81309bef37dc0ba486f8d9e1882432c3410711218674385cb1112173419c8a650ba615e42c585cd10c20b3406280d10261218614a85790afe173c2e5830105fa218443785c508da11dc4324e759c3e198a407c62301211be653283c514a11aae35586b70df10a562e587b50327064c7428e751d120f147458a51101e29fc0ad80491582174c2e68133025e006405481571d1e2b045578063013a172c1e38ad51d1a0a1454e8e17030a13d411885630cc2159414a4e8d95822abc0318e8d15c13a3e1e28a5102b601242e583a500ee0a041e18ae115aa0194746c3dd1c39203e74583c514a2012456085cb0b9a04cc0978e0b003202a409a8a27147a017c04b802900da184c376861d101e0a041e38ae115aa0f740488d7702d22b6a407c5d30ba2172c137880e9d170f14743858b0afe0bd2744ce7514ca3a247434dcf9b9e197a744ce750b1615fc0f482f29d0f172c2e68951118d3a160c982991d07172c40749518b9625447454193832639fe2e585cd118d39f611a86630cc21b8437686570cda29be578886d89ea1a9e14b85650ac5064e73a81928bd3169c24985e88327064c3538e8514c91a9e0c986a710da39d41e282dd14a124f656a83dd15c10e962e585cd074921b61e28e7514a2012412285790afe173c2e585cd153a21b4547821b0316086450382430b862b0473e8aaf013609240288a270c1239e43768a3d0c52028473f82ff129d21b66de858b0ba615e40cf82cb1cea172c0548a3d0586212a353c19314ca0b546dc41938b9625440c943a58486005c6de4193874a0ca42c5857f0b96064c1e28e82832709142e585cd14c2064c0bf8242877302a40994193848a172c2e68a610486004c00d818d032609d414083c714ba297c5318a7514da093402581df00ca0f7450d865b00fa1acc1e486a707720cfc1e98a66874b0ca47438e89074921a60138054874b21a42c5857f0b9621b41228869127a0afc2bc858b0b0e15fc2e785d10b96298c124888914360bcc01e81e703ae170c53984eb129e16f41d28a6e927b15e42c5857f0b9e172c425888903860bcc49e81ed128a170c5398513129d21b610c82f3111121a62e985790b16161c2bf85cf0ba2172c52e82cb1d160bcc0f685c314e613b4746886910da144c4374e8d8b96069c49e4e8b8b962222744c5cb12a13a1e2e58e8712a30cb44a84e8786523a161e2858b0afe172c741c2f511113a061258249151e08745604e7f8b9a39e451e80bd026a04ba73cc5cd1cf139f62e680210046289c51e8e798152051c0984e75850e09e40424e1b85520cb4189478f87a601f23c6c6290dda18223c5c2890b9639d4143808d1cf21e3c3c5854d1c361e3273dca610a4e))) (q (q (ReplayFast.packedGroup 6 0x2b5279acf0108e212b420b8061008e3cd4048861b0c3e1bac37086070d360e2419d8005068239fc02a8ac703fe2a8a79ace4108e205641438f2b9aee29fa780c2771c8211c4030804704f62b841f088e50d361b8430f809102b235dc13c8a7e91cb0f841c184ad082e011c472833b068239fc2af838c9cff172c1e348e587c23cd23f6c5650b96173447585510c011f963f087e50aaa1fb2300c5cd0c022392720c4710b1615fc2e585cd0652390404c809b012638b473f830f1e0209dc7288d7715062a0453c8e3104f60bec5238a8705ca149c43b4f0188e2390404c80931e56026c7168e7f061e09dc7178f009e5735dc50e4f018706161c2bf85cb0b9a09ec2878d7715062a1c53c85271b8939fe6bb827514f5390672085cb1daa11c2720c16308e2011c78084ad0952105c2578e5f1c822bbc7188a55014a03a431686eb0c8a35dc0bb8a829c833904780830f076639fa78cc62d1aee1bac543864502ed397e25484af02c6011c1c183d90c4a35dc541827b050a2b1c55181ff00b2397c0bb4f0182c611c403080470122187c37086311e3211cc5778e311e02295277fc4ad082e011c77f8f2a9e830fac2b14f37808e13d43f981ff040e2b32795caf71c62296224dc16300c2126a78ccf3708e601840b180470122187c370869b0c361bac3038f191e5613dc57e4f379e823cdc1428afe9e833d04720806102c6011c048861f0dc2195c79b8aa3158e07fc7a1c2d91ba93d0679b827b15fd3cde720806102c6011c048861f0dc21a6c30e86ed0cc218ec2388efd1e6939062388e411db7172c76ac4a91d3b0f941e14e4182c611c440e8e9d1c820f8431283dd1e1e38c413e8f111aee39641728a831daa09d45634e4182c611c403080470122187c370869b0c62390413e8ab71e6e2acc7188f011499390674e84711e7209d4720847102c6018402380910c3e1b843188edb1e7f011c54f8e3114963c0678084ac9e3f105c0744edb808e024430f86e10c62186c375866b0652172c2e684ad082e3c7c7188f3b03fe3b6c79ec243048a0a4276dc61f0dc2195c30d86eb0c0e011c0bf818d03be0b9476d8a489e77011c75f80ed149d3c7e30d86eb0cd6181c2e585cd158a07fc14882450486063476e8a909c8301840b180470122187c37086570c361bac30383831e3e2a8c2af8ac703fe390278fc061008e024430f86e10d360d0478f4f3980c2058c02380910c3e1b8434d8ab715323cec5598e311e72293279dc047068213f4769ced3071d3a76238881d0652162c2bf85cb0b9a2afc57f827d15563cec31283b31c620bec52c8d77014a0b94543887702363a7279dcabf04fa2aac0b18061008e024430f86e10d363cdc57b8e3114b23ce625680a505ca105c72a4f3786823cd60238f1f87123b4e20b84ac9c2b186c3758607157e09f45558edd1da52076142816304f620744328e3105022a645568a4d161307fc573c2e51bc5219643287e987b21fa240ec16300c2011c048861f0dc21a6c40e8865095a105c0b180611c620a0454c849b149921961408ab2903b12b420b804710ca1fa61408ab6893702941728e5488e3161c2bf85cb0b9a2b9c2388b0b093636545798e151e3e3c5c56d87e9023e09e45658283010a2074553850f09fa1e823f4cb0b0fd20f840308047030a09e427e8b090fe53c5e78f806102c63c5a78fc0931e3d3c5e58585cb1b2a2bcc1f080470122186c37586111e2e2b2c7178f0514593c5e2e58d9516162bcc1f080470122186c37586070c3e1b8434d827716162bcc1f08047154e13f478b838a9c2b2b9c2388b0b0b96126c6ca8af307c2018455d827d154e13f479a827f15b6058c70a4f3588e22aec04d82751595385613e8aa70b96365457982751c2a2c260ff8aca89372b9c2388b0b15f6126c04d8acb04f22b6c13a8abb0a4e0c3c13b8b0b154e3cd427c8b089e6b161c2bf85cb0b9a141c4714de1954e2c2c2c3857f0b961734579850f1b8b13f4471449b95ce11c45858afb07ba371456d827f1576149c24d87e985062a9a24dcae708e209fc55d8061022e172c2e68279159602140ff87e91bc2126c3d14dc595ce11c458583dd00c2011c0b180910c3a1bb431d86611b8a09f455d8527061e11f4799c235001204826e2cae708e22c2c1ee806102c6011c048861d0dda19845538dc51576149c1878185046937162388aa715ce2c2c1ee806102c6011c13a8acb03fe37142b38b089e630cb42a881e29e0b09247828f3095c302345704aed808e2aac5678aed03fe21a2798c02100e13cbe27c8afc9e4b026c79248e795fe161c2bf85cd11cd39f60ff8de091cf143c2af88e69c7b0b645514ae780c2011c2e58e3d08e239f414083c715760d1c57380271c5e28b4049827b050a2b2c5538249030a07fc1178f2d80aa39743314e7d88e238f403080470b962bec13d8285050e0a045658aa715b62aec04d818503fe058c7968af31e5e0ecc73e4f2f808e024430d86eb0736181c4348ae69e5b0f643f984fb16113cae023838a9e53026c0498a249df7026c1ef84fb1df53c9e0ff87f29e4b09e45634f0b84923bba71ece3d050e3c2c56d4ef58aca0a5a71ec11b023e01840238e3d04f60a1c1408ef5155e3bac560809300420924414806c9e170c3c1408aba9c7b0c3c71e82811e1538f618784750236047c03080470b96) (ReplayFast.packedGroup 6 0x19ac40f806b08e2173c2e885cb03fe390c57680050dae272c2a5857313991b5e2a88296800b207c0ff8061008e024430d86eb0c0e001436b4e43871a21b42388abf1cd20ebc79c8f1515712bb6048861b0dd619ac2e585cd0fe605fc79e438d94de0184023886d0122187c37086570c3a1bb4330863b0c361bac303881f07060e34576830f153a2b840ff84fd15e12bb62bf85870a1e01ac23880610b96173446f88e1024e049446e8009014604d42aa822f14862bb412282490086271603c8a2e871b15fc43685870706143c537881f08e2018402385cb0b9a0e3454e8aaf15c207fc27e89c30fe6271c0bf854d11cb090c1228dba871b11c4436857f0b0e0e0c2878a6f00c2011c048861f0dc21a6c1c68aab11ca392c553438d90da29bc03080470122186c375866b103e07fc77a857f0b0e0e0c28784710b960e3427e8e4313890e3603080470122187c37086310d36207c1c68b0b1df62c3a436ca6f10d93a765698a9d03fe21a61cd886915a11a9e02380910c361bac33585cb03fe3cdc3534a8985022aba537c16302b23cac4e7486d90da207c2388061008e024430e86ed0c7619845378a9d061e049c0928009026a08bc1228249048e28842fa8a8894df187c37086570c361bac33580470b9607fc5374e33861e22fa436c81f05022abc0b1886c903f01ac23885cb1c663a745678283010a2a6c40f83b71c6f09fc556852704061f4a40fc28315362b3c2e985870afe17442e585cd070613f428789c311ba38dc1158527045a2b1c40f8e2f04dd3a761438e3380d611c403080471582058c74e8acf0122187430f86ed0dc218ec33086a30c6238cc56283b71d7209f478d8aac9d732b04567816308e2173c2e88a9b1d722b2c759c5e30ae6172c4e585870afe27342a58507138d38ce0358ac102c601840238e9d0122187c370869b08e238cc56788e51d6538ce13e8e329d3b01ac5608163050238ce74e8aac876f172c719400580aa018402380910c3a1bb4351863b08e2007c002800100420edc0918ee1145e0f2409a824501013b860308ecd808e07fc6e44eb9895a10b420b8f3a9c87390c4e14eb3870615fc2c3850f15822a6c5678acb0bc613f44e34e9d80c2011c03580910c3a1bb431d861b0dd6181c11584711d663c22436c061008e024430d86eb0cd6172c54c81ff10da39024e4cacb0842293a4e2c5cb139a27242aa89c49c2b2b046e08ace80d709dc0354dc18b9a0c3c2f188e095e712b479a84a89573172c2e68af315762c2c6ca830f1dc22bea548c47100c22c2c55d8f1714522bea540ce9b02ed28a61a083bc80a7008c02949cf82c6059456d48a78dd6181c02c406b84f201aa366c6cd012101ae23885cb00d6229c13d893d093e3ba2453c06b08e2018402388a715b63cac0ac827b095a127c20b809115a6187c71886e114a218c47a348a780d611c403080470b96059413d8ae101221874376863b0d46127c5698d9515aa09d45578527077a0eec00584890245127e5708a9d0b0e15fc2e585cd070613f428789c311ba271c2a68275138a2abc14d822d103d01ae238858b0afe172c0b1806b093e12a413d84af139e128c6ca8e3105f63c445148e5905ca229c2ac88a494533c6477f44a38952172c25149cf8952172c1c184a39d3a189224fc5cb04f62c1c58583e107ba3be4780406b82c60184023806b04f6024430f86e10d3618c41c688e51e7e01ac0b18061008e09ec048861f0dc21a6c318838d11ca186c37586450c0e12a425784ad082e126c6bb849f1c6205dc523449f950205cc76e813502722a447488a28871b12b420b8047071a3bfa035c4710b9a09ec0358aa71556178c470830f1d7101ae0b18061008e09ec04886210d9e1ac423885cb0b9a37041c18d9500d6127c18788df1d9a238224fcf4502c611c42f184a3093e09d4238857f0b9e0e7c55c8d9d088a273a035c16300c2011c048861d0dda1a8c330863b08e2385436b830f030a3bf41db8125045e0f240358135048a01fc5174dc188e2161c2bf85cd0a1e3c046e084fd11ba271c1878f498bc63d1613a8aba9b83187437686610c76058c23880611c2a0c3c0c28125024e08bc6e080a3048a290c09e8e09145d392e2f18e4b138d3c2678481269e0317345798af70bc6238418782751565390602380910c361bac303805500061fca6ecc03f00f5128e2f184a29b732aac3d0c4fb161d0e361c18389071a0cec1a08e7f0abe2bfa25bc275155d11c62388e41096e026404d8f2b04f238b225bc4b7050612dc3d08e410b962b4c6ca8285127a3c0225bc471095212b47a284b71b7238c46ec4f47814a3c0a6dcc57f0b1210e407a8db89e8b3d142a487a11c82172c5698f011b2a24f27a2ce4115c20a1c2388e41095a12a43d084af082e01842e58a9d15a63cac6ca8e310502056456a8a51155e3c041d980a5030a3c0c31686330dd61b3c322866502e6046c11a4f3588aa10e2780c7a108e212b420b8e4100c2011c5698e3114a202940b08e198122386407447a188e212b420b8e4100c2011c3d0828515c20a0c1f08f2b02b2024430d861f0dd61b84303869b00a600141c447a19e020e0c720847100c2011c2c3857f0b9a3cd4570850f07c2239434d86e10c3e02440ac811f1c5a3cac0428d7714f213f40ff87a09e6b3cd41ec8471095239042e582871d3a)) (q (ReplayFast.packedGroup 6 0xf140238185001e008c51d8a3103fe0b946ea46938b9a04cc0548aad147217e454c43f5800a29b414283f4896f05740058d7714b50fd61a083d905c60014531809b14be07fc1fa84ad082e011c1c488a70d2d0fd60028a5f03fe0a04530818507b2019404d80470b96002c04887f30c3613d437585630cd63bd21afc05314710b8e0028e890b96173413d82e314ca2b84099801906be149c1e4c3c715a90d7e25b82e384ee00142e585cd05c60d7c6ca83c3878e29a400c813286bf0b8c13d80051d12011c2c5857f0b9a21a41e2813305f6027c13a835f095a105c1c683c30a4e2a8c52a818505ca03ac31986cf0cb23cbc0f243c3878a2adc526816706b90e360238a59157e2aac0b382e50fd218cc36786591baa081c587435f84ea1734099809f078a0014744804700160b9c1ae8e69071a2a8c52a81850bc60b9443c80e7045a18cc3fe86cf0536196445a854b03c90d762e68133013e0f140028e89008e01941ee85271532293417280e70c661b3c31080910132024c53d8e0b14450b9e002800b0b9a04cc04f83c5008e2afc58587e900c62c1c31986cf0c421c3c04842e384f6001402385cb0e1a12b420b881d075e0f0c1e383c900320cec1a38dbd14ce29d452f8e4f004e0f841c786970d321a7c37586ed0d661a4c2fb865b06be0d7413a80051d1213140238e1314c206145788e67001e081c0fd82e705c60fd4406481d8e1a12b420b84a9070609ec2bf8589103a0f1479a481d87061894002804714ea297c536881f09fa0d04758838f14ba1a7c0c081fb0d66196c0f0470d8afe09ec2c383830a1e001402385cb001620741d783c700320cec6de8a7514e2393c1f085e307161c3434d86e10c3e02440498e2f143520762bf827b0b0e0e0c28780051d12162c2c4862510d20f1417d843d04ea128c031886d0a4e157c57d8a550bc62072436c5cd0266027c1e28005001629647908aab05ca3954387c09901261c3a434c275103f001473d481d884226c2251c57f0b0e0e0c2878abb0dae128a3f4c04714b21e7c55547d5947e018c0118e848fa7059c52c8a550fa3149c526479f85ca039a387ca871c1628ba36bcabf09fa2a62251cabf153229342f182e5115d11c627d8a7287bf0e24035ce030c0d002e0b3816b14ae0f1453840058b9611c4002809b001601ac7948e2f1e4a0a1c0468283010a38dc54d406b84f2002e002809b013211c4005806b07be38b470a8aca87bf09dc0358471000a024c00585cb0e1e289c5708e2f15aa149c493407f953a2b842c3857f0b96143c56984fd138501ae23880050136002c04c806b1c5a2b045678aad159609f42f18a9b00fe38fc4e3407f800a026c035800b155a09f436b406b896e09dc387400d8b0e15fc1c184fd0a1e3d244e3400b84f6001404d847115823b7c1428e96800b11c4035800500160f7c0468283010a00341f08e5904fe3c3c0ff807e87bf0a1c00543bb958e0f6c565400b88e217340058e33000a0eec58385cb127a2b6c6ca84a287770a141dd8005011e011c1ef870f1dd62a7456d8ad303fe12b4216841714a20294781862d0dd6181c434470f88e21a8e74b8ede87bf0eec00580050b960f641ef86a315b63b5456a46a3800a0f7c1ec806b08e20c3c3518edb1cbd1a8e11585d30ba2173457d8e2f04de28b4124880087770a140358ac1000a11c42c5857f07762b141db83db15960ef671882fb1dbd0eee002806b07b20f7c5638edb1595002e00284710b1615fc2e5800b160e0cfc1f083dd1e1e09f41c684a31b2a38c417d8edf15a90e362e58e2a867f162c2bf8ae1157e09f41798ede801b38d4567400b800a0a04557800b1cd20ebc1ed881d1575002e1ef87e91db62aea002c06b08e2207c002800b011a0a0c042800d042201fe023804f0b0e15fc2e585cd0f3e1f543e98555045a149c2a687d11b263654287400d80d600140058283010a023440f847100c2045c02385870afe172c13f8a9903fe1f543e985550a9a1f4428783831cd2391c70680910e1e36ea005c287000b207c2388061008e172c537800504fa024430e86ed0c761984351833f071a23844368ae115a6365456a8527077a0eec005800d0792048c1188135048a092403f8a2690db29bc03085cb0b9a0c3c46f8127024a002405180a5026a08bc1228249048e39444368f1d1b82149c55c8e3115dd23861c6833f14de0184023881f0122187437686a30c361bac30884710b9623845708a2915aa38bc7828a2691c30e3419f8a6f00c2011c40f800504fa024430f86e10d36187437686a30cc218ec23885cb0b9a0c3c46f88e1024e04940058009014604d411782450492091c4368dc10aaa3b4c548486d948628bc54b804100f10e3619f8a6f00c2011c40f800504fa024430d86eb0cd611c455f85cb0422249c496854d052d0cfe142800594de207c2388061008e172c43680910c36187437586ed0c0e18ec33086a3071a00144e58ad315c2365456a83bd067e0e6c56849cb88e229bc03085cb0b9a0c3c46f8127001208bc1248e511396396c55549cb94de0184238830f024e000402381ff00a100161c68a6f00c2011c048861b0dd6181c40f80051d391b5e2c3857f0a0d00161c68a6f00c2011c43680910c3e1b84318806b08e2173c2e8800515563cfc7598aa6800b0e345378061008e21b4048861b0dd6) (ReplayFast.packedGroup 6 0x81c0998011002e0f140058007000a3a24171808d010a08541158e0b03b21e2c45981cf057e0b9c293824914550b9e2e68133013e37bc09a8e710016022c0438a390d26008c3c6422b811600147448e6d0a4e39ba045c00704560a0c045422b85ce001a045c22b0b9617346eb822b0016172c6ca8007000a011c52f8a6914c607fc045808d07c213f413f8eec8457001c141800704560b9e17382790d3d0b9e04d8007000a3a32115c00704fe08ac0058007000a3a24023804f0b9a0b8c0468085042a0f841ee8e590aae153c2ac8e6903fe1e941168d9285c70a1c003422b800e09fc115806300ca2ada115c0051d12002c003820704fe0a1c10a808d008e024430d86eb0c0e1a4c2938e7d1545081e003827f050e207a005c279000f00142e585cd000e29940998019079200140038e890016015654e805384fa2abc293828515c1002e00280070df2002c0b4815b1e562b6a005c2e3000e2b0400286f914ca173409980a9147a1a7c2fc86070dd618b430d8065013e011c04880e907b6105c2568ada800f0b8c00285cb00a63654003827d050a01540ae800b095212e41e284bd14b501562e58d95000a17341e185cb0b9a01546eb8005008e298c5228e1314ea026c1f080910c3e1b8434d8e7f06760e2420b8421095a29c202ac005008e0f145318e1314ea026c1f080910c361bac3038e7f068e3b2a003c5cb00a636541718005008e001c043808f001612b473f84b9082e0cec1a383c514ce298c5348a5f004e07fc1ef8054800f0b8c2e580531b2a0ebc0028007076e29a454f809b078a07fc406400785c6014c2e585cd1bae022c1d78005008e29d45318a5f1c9e0f8404d81ff1c82384400381e08117172c6ca8005008e0a0473f8019068e36f45338a6314d2297c5308027013607fc02a86070dd6194c2388af080a70014744808b045609f440f83c50fa6022c115827d103e173409980a905c61a7c1e28207008e013c0298aef147e2adc0118063067e024458382e715f50cfe0238dc280a7022c115827d103e173409980a905c61a7c1e28047009e019402980910c4a0f6c1ee8b0b05cf12b46bb84290219014e0028e8904fa011c30d86eb0c0e014c293835e80a7186c3758607008e014c521422b840e022c171800505ce0f146f7822b02ce05740058a4702f612a2115c2e30116081c173869f078a08ac38683b68457022c171820705ce0014744835d04560e341ee83b3067d0e361d2824500ca1734099809f1bde04d434f83c5008e024430d861f0dd61b8430886070c620e341fa8a3700da288402882571ce50fd603283f4871b011c527879f15350d762e68133013e0f141ae838c85cf001453a881f14c629b45348a5f00ca0f741738167001638c452242e783fe026c0028e89008e172c2e680910c36187c37586e10c0e195c1738a4505ca1b340ef854b02fe2392173c1ff0136001417380a70bf228ca173c005008e3b740288a5d003e009c0c6801d068a299a103c08b05c60014744820704fa207c1e2869f0fa6207c2e6813301520e0c312804705ce10f43ea8ab6887b1734099809f078a0014744804700ca0eec048861f0dc218c478f84ac85cf207c2e68133013e0f141c18625000a3a2402382e700ca024430f86e10c620eec21e85271e4203a221ec0471e0e2aea1ddc7d114b10b9e0238ab714aa2bec03184211c3108565638aad0a4e2b3a103c38301160b8c10383c509720b8c04582070afe0f141c1858915e6022c1718207078a1a7c2e68133013e0e0c31280470776024430f86e10c621a6404582e3040e0f141dd85cd0266027c2c5857f05f61a7c1c18625042a0b9c1d283f5848a3b321ddc5890afe0e0c21e85870a1e019457f8a5515f6157c210870885cf2b1c75f8a4f1392019472a4215840e0f1434f83830c4a011c34b84a305ce2b1c03181850abe3c9a103c3830c4a001453a8a6d14be12dc27e8065000a298c0ff809b008e0b64366408b850a0fd417185cd0d4e0f146f78133026a02a414082070116059c0ae8a4f1462293452380231c1628641248ea8840f0b8c1fa86a7078a1a7c2e681330502027c0238215095a105c1038a9914962a8c03180e90c661b3c31083bb0121081e10a84a90b963d0410a84ad082e0b8c1fa86a7078a1a7c2e681330502027c02384f5040e07fc3f48af100c6061432d8f370d6618d41dd8a5505ca03ba1ddc58b0afe0bec0028e8907663b7a103c2e31d7e293c56682071bc5085617183f50d4e1a7c140804707762a6c54c8a37154e018c72b80911552186c10a8dec87770b8c1fa86a7078a1a7c2e681330502027c00c83bb03fe1fa440687fd0e1e2b9c52a480d95ce294a3fec57f0b123c8c1cc470f830a018c02384f51e6e2bc41ed865b14ae1acc1728e2687770b8c5638ac51d7e293c1dd80651caa1c3c20b83988fd32b9c526470f955a0eec0c28f368d4f00145318a6d14d2297c04d81ff0d4e12b42168a4502ce2b9a353c005050229840c2806514c6026c0058a711c521a9a1fac28507060fd41e284b905c61a7c1408697158e1c365518b0914a912e6002857f0b12059c0ae800b148e12b425484b908711a7e04c809b1c723ca234bc34107b201942e68133013e0f1402380910c36187430f86eb0dda1b8430385f70c62195c34986970d33292c72980e88d2f173409980a9013e)))) (q (q (ReplayFast.packedGroup 6 0x23e1d48ab080e30c3c0ba400b9c0208d2003c00b1aee001c52f8a650b1615fc538807114ea178c17982e280e329c400289fd14be29942c5857f05e61a8c16c888f092201c4441400b800e297c0258a6d00ca002c5328a630176172c2e68a5b02ba02741c682011cf629d41ee80910c361bac335808f1b920a5c122854b048605fc3f9420194ca297c05d858b0afe08041ec83b3077a29a2100c09d02ba01941d78565011e08021d7c09d02ba012c048861b0dd619ac0478296871b002c0038a6314b60274532815d14be012c53680650b1615fc2e585cd14e238a4048861b0c3e1bac370866b0cae0bcc41682d9052e21c444786cd0aca3cc427a856314e9080602585cb0ac60a0427a8eec811f08045394007800e2b540478d7715b615fc23a8005140e15e42e783ab15ae171456e85bd1255023e003800b15aa023c5708ac10b0e15fc2e785d10ae6141c4aa8adc811f2b0453f809d02b22a740258005140e07f41c6808f15b50e3603085cb0b9a0f6c23a8dc9117e249c1168a88811f01c42544007811e35dc00342e385b2223a042c8ad0aaa1c2a003c0070b1615fc0428aff15f6178c1798e3d111d05d62e585cd117e231c23a85271615023e005800702c601840028085141e2a8c5638aff1506012c04e817515f60b8c03384a9011e192c36786211cd60242171cac71506027403085d30b9628ac0a981390ebe1d642548559095e37da0bac005141e2a0c57f816300c2173458385e3012224b4466861b02361bac322817509660eac57c40ef8952023e257803302ea04d4045c3e500f5021623986a280ff00142e585cd142a280c293830f118d001e140858b0afe17340038ab7061e0bcc71e887080e3161c2bf85cb07420fac077400780160b8c6bb808b010a01c41c686a3061e35dc0b18475000e1bb43438d7702c63b6407f808e800f018431d866100fe001a1c6cd77000a208c3514071861e002c0b180610ba617442e585cd04de01c4124809710021bec401847507662a9c04881850c4502166bb8084811735dc04542e38b9617341718a99061e231c45f83b108ea22e455383e509510b8e005804b05c612a41c6830f0d46172c2e683ae871b12a425785cb0b9a2ab453d809d0d460e341d7c8c707620f9445c438d82c601842c5857f023605d432586cf0c4202441d9886512a238c417d435f874e0f5a1aec16300c2172c5568a2314f604e404b81750eb21d4432583b310dd0cfe310809085c7012c005816300c2172c2e6822f05c60c3c04286a308ea2a1404e88c70766024431086cf0d16047a042c08515950b8e0338ecf0d4508be2e985d10b9a09bc0a9822f061e0b8c17384751e1628b2173c5cd117d0b8e2e68a7d144a2b2c09c84750e8d08be5118a7b157604e423a8750823f0b6476c40ef8a16158a046c6871db101fe12288251c1204d452080a3024101c60428a2c80d3012c75e400b84ea002a006c82900e1002e2c3857f0b961734005827b1cf6058c0b089cf15aa2a745578ae114a238c4293850f15a601fc27e811f11c5002e709858b0afe002c17d827b1cf60034046806915aa2a745708a510a4e0b74052818500960e0c2e588a51e1a12b420b80ef0c661b3c32c81e509f22b72034c58b0afe0bec2e585cd061e01a45518a5515fe012c0c280a505ca21e443b85e30aaa2bec0f284ad0cb6105c359863501dd01a62c5857f05f601a4115c2d90455023e23a8f1305ca2a9a034c30f0b96173437f887310ee0ecc23a83bb0a4e0ed40528aab161606142568417093603bc31986310d9e1b842fe86650c7a003c1178121003e01a4122813513890236006827b0b1615fc00582fb0b0e172c287808d15aa2a745698ae114a213f429388aa811b15fc13d85870a1e003473d858b00160bec2e6830f011a2a8c52a8aff0abe0b9443a408d801a09ec73d858b0afe002c17d830f011a15fc2c3850f011e08ae16d8a4a811f172c2e682e514a629641dd8dc4811b15fc2c3850f0b96173443b88750a4e2aac3d08af6801b09ec73d858b0afe002c17d800514062abc55b8a99149a0b941d085870afe2acc28786d708e6228a005c00b04f639ec00683a10119003604680ff0afe161c287808d0ba6172c2e6808f15aa2a745698ae1093e13f429388e3023600343c3408f8afe161c287830f011e2a8c5778aff11ce13f42f1860115f608561f584a8811f0c3c2bf85870a1e172c2e6808f0952085429388e315ea393210ac57f0b0e143c2e585cd15562bdc58784fb11ba238c1d883e511a5023e18785cb0b9a023c29388eb0bc63782047c57f0b0e143c57b8b0b08ea023a103c5270fda23a2047c5cd061e37046dc88dc811b00142c3857f0b9617345008a07141e2854187852711be208c718850f1b8a282a005c005140603fc005408b9576021623a86a280172adc13d8abf07ba2a6402580051406298470985d30b0e15fc53d800b0122025451180330742141c57a8ee3157612a41f2807b001b03ec0a8400b957e0f7454c804b0c3e1b8434d800b1c6212b4559841706821b5c1c7400b957e0f7454c8aaf157611d40068ee4800f08bc0048185024e2a8c23a8aa6800b001c14185cb0b9a02146eb8007000a002c13f8a608017002c0028a6314be07fc2e580851b2a29a41d7808b011e021c003804705c602347278e1115e10216003827f0b9a) (q (ReplayFast.packedGroup 6 0x1547058def0286045c2c5857f05ea218476f83b3076201c4006835d045e0b6c047400d8ba6174413e826f00ca17345278a3114322934014809704920b8c40a87ff065e0032038c007022e162c2bf83c505ea218401c805506ba382c2e8822b06be023a02ac007022e162c2bf83c505ea218401c817503ee01c453f8ac100aa045c37c815b0092019443085cd05ba220443883b31c3a091411683a5155d01c60ba81f7000e00e40c98065022e162c2bf83c505ea218476f83b300e209f410d807f1b7a059c08b858b0afe0f1417a8861013e02a41c6813114ee080451a413182ce012416d8130871b059c5468a3b04030b6c703407f80ca0f14171838c80e3001c2c5857f078a0bd401c8175032601fc03841318b9a02746e4809110e2187c11686e1147218c4103407f878a045c430807f0262174c2bc858b0b0e17442e68def0266005c0548157059a01dc0eb837109d505d6003803902ea064c2c5857f078a0bd408b86f915820bec1008a9c85f70b740fe879682eb001c01c819302ea045c2c5857f078a0bd4430807f040336f41e285870afe005c05481f5021e0a141004175800e0f140ba822f8ba20d7a0c9c005045e281a038c3c50b1615fc17d806503ee045c0c98edf07660ed41e28071071a1734099809f01520e3c53c8a77146a0b940c0802f03be003c743865a871f173409980a91bde04d40b383c500e237e40388a9b14762a3475f81811bce081a1c6c3c5148e293c524815d013a37241228247074a29321aec0651bde050c09a8e0b078a001450289fb1cc627dc4fc804902ce00a41ae806d0c261bb430e809107b635dc508435d800a091412483a514050b9e20e84b312250b8e13e85cb0e0a0a141dd422f878a00145028df113f627fc0b38e7113f2028400283c513f601240328def026a05c4324864b0dc21b3c318862101d2024420b83db095a2842103c0a101cd00e613b803882eb39e41d5810e81df00641c04039800e0f1408b80050ba615e42c5857f05f600e47058def028609d40ba80ef0df2281c54e8a27147a2abc10e8e81059a2a3c74f82dd05c503be13a8e0b022e21841e2857f0ba21624117821d1d3e09ec6bb83ab074210dc10383a707ae03bc57f8a5514562a4c57d824b0bc62062171c2c30fe105d60038039022e0f142c5857f05f62184171817515a90b8e2e681330022005c6f781431c16045c43083c50ba615e42c585870afe1744166822f045609ec6bb83a7074213ac1eb8507040e07540778e9f15262bfc515855f04961fea047c08f1dbd08be0028a0f1406149c13d8a148073001c01c8ad504ea045c1e2858b0afe0bec4308175955e149c13d8ae080ff01fc76f4039800e0f142c5857f05f600e402e8174842b0284703417584ea001c1e2858b0afe0bec01c813104f6161c2c48175033a0e9c1d083ab021e0d54054801c82eb00e408b8861078a161c2bf817507ce0e842838214826300d4098421581de2bfc71e855f110d05d62e683b902e904c62e985cd0261081e2518ab281df3b7c1dd83b101de21ea0bac5d3054209740ab8dee81df0b9454c8527155501fe1d8807f05b621ea047c3b110f501fe52582d910f501c6024804b149500e608b8861000a283c13d8a150a4e09d45014007800e09f401c82851cf500e601c800704ee09f403840398072001c13e85d30ba205d4047830f00fe03bc10d826b042a35dc10342158b9a2b1c1178a92840f0c3c10a82070b9a2a54117c2470ffd0856565820788ea0b9a03fc08f061e05d401c80ef01fe162c2bf85cd05ea3b7c6bb8f1300fe3b24438407f8b9a11d403f8acb1cee1e52100c3a30a0903be047830f0072173445f80051b01023e003827d02ea058c01c8e13000a174c2bc858b0b0e15fc2e785d114062ab455b80ef03ee086c55e85c309da09ac54582cb0402382451c82c3109e211c55284df011d080651188b3012e3a0c40386fd07663722077c039000a001c13e8a030ba615e42c5857f0b9e03fc52682f50212041476385c5059a22343cb8303105d01fe16d8f128073001c13e8175007201c656a8aaf050a2b842938ae11582001450385870afe173c2e885cb074215cc56e850515a6159c4f440398b9e05d4003827d0ba2172c2e68039156e0c3c46688c7050a2bfc2a68573119100e6003807f0742001c0ba807f071a03bc18780390c4a080402e807f061e00e413e85d30af2161c2bf85d10b120e9c1aa83ab0a0a13ac038820704d601f441283e502a2129c07d8438840f162c2c4818b03aa0d040fa801d087603c405b4201861e058c13e8e130b0e15fc117820703ee086c28282e304020d72103c5d304fa1744137830f0af2161c2bf85cb0b9a0e9c10a850509d60d04103835d8ba6174413785cd159e22cc77743418316074a077c27d157e0e8413e8aad14f63b9c55d809d07ba058c7098ab3009a024430d86eb0c8a03bc1ee8e1302c62ab453d809d009a024430f86e10d360d047738abb0ba6172c0a98a2306ba04e425787590ebe129c2aa8417071d080610085270fd90e361428006840308041c68a7d012e28721c6c09d012a2892171c5cd0e050806048861b0dd618441008a7d151a289409c802b049601b2100c8b31b7500e62e885cb0b9a00d401984330072285c1eb87470e960ec43a2407f84fa0a1403f417584ee001a05dc3950871) (ReplayFast.packedGroup 6 0x614030803301f62ee40fe813702e2192c3678665046209141238825195a05442ef832500ba07440e787b5099e14ca199ccf5030a31440308d1101f22ee41998b8d012e0924014813b1d290cce62880f91772028c67a818500c2344407f8b3d0136008c08085f91a7a181c30486eb0dda197c3148231048a091c656803d045701e409a8175881202fa093cdcf0461023601c822b024e12dc0ba808d18822c6c5b48c47186e07fc02f8249030a08c404783ae811b058c046804b06662ccc5be8c79013607fc0108139076f3abc028433380c20c3c0c28235066607fc1db4333963e0eec588408d80c232f45968c7316f20c3c04d813900420924046417581f205d45da8c47197a2ccc5be80a3004601840b1809b027617e430386090dd61bb431c8629024611e405f417581f2018c0ba8ba918822c6c5b48023030a026c0ff8249085208c20bac06301f2058c187833302e912e6589813b162105d60318b7917620924051813b046605d409041278456049c25bcc49197e11ce2398cee86670614199447180c2028c09b8120824f08ac01c8127188e32f45998163013607fc2388c7909462ed401d80a705b21e5c444821f096e01e403e81350a7237f4299817f096512de13381af0a6612ce26b801c8947026c09b8eaf0bf111c665e81ff0136012c0b18061156a03e45da82d90bf2181c305860d0dd61b84367861b0ca619bc33d809103be078c14882970612060427a8553048a15942dd8ca11a0a00f42b1807900fa052c0bd85390be217821fac6d90cd1049e11583f5024e012c2398b1b013607fc2388ef10cb511ce0c28063061e0cce11a86630dc211ca093cb2d188231cc108809b02c60c3c0238063094608d4004800300a2181c30586eb0dc2186c31c86850c920244093833302ee126425784a919b9128e108849f813612560238deb0cc50fd6031822b00720fd40c280f908e61b843318235061e2c6c5d4843d1b9a11c2239c65708e3012c16c80651ba910f604d85f888670f5425f442980963cb21fac063045600e45968c41008e026c0b1830f01f22ec410880230146014430386eb0c72197c09083df826a0802115c22b189232fc677811f80c2061418782350cc21bb43438163023d08ae01c822b05b207f402e879687b30c8c1e4c54704d50f0e22d83c2878b35dc68043c38b5e17021ddc097049204e41dd43bd877a04e409b8b54877b2dbc09d8bac8777018c18782350cce1acc30c8193000201b21dcc6570dc20d7a1dbc6630dc2195c1dac04b1e850ebe04e829080e30b64038419380c6058c1878193024108ae65e8c4100c6058c18780ff18e602741158b79049204e411986670d66186432083ae845702741878163045609144128135074b05c41c7c0630c96191c36786ed0cca18ec799422b861e02740b1806304661984376864701f605c409b8bb0811f388c330408d9d2608ca01cc039011a33246888cf518223144052816100960b740fe8ec4811b023c6248cbf19de301c0308163061e0614172808c811f023c1d2822b071d0ece0b18131045f3a6c0b8422b80c60614115822f179d0ebe0368001024108ae0c2806300960b941d782e5030a018c025830f045608d21d7cb69049208c4115c22b0cc50e9665e8c4117ea2de40318163061e029412482330cce1acc3208121027204ec639810517610b8e1d08cd4811f023c171838f988e2ffc17281310c5a1bac33b81fd06120eac67f85bd1a050e3614b85171a050b8e1718bcf02ce0b9419b838d013a30da1c6c2e502ce06140258337186e0d7c115c6e10cae08aa1afc0630c92198c0b8823106bb04d41228824866f0614031804b03fa375432d86570d661b8431a866301ce08c40508245065f38245d442e3830a018c117c30f046a198c37086570096014c115c1fd1ba904c60b1804b05ca3a92047cc4117ea01240b18cbd061e04c409a8201011e198a098cbf5014a01240b1830f00c6048431e808f8dc218c40298ea4807300e40478c5080b3026c02c4039807232fc65e8b2d18822fd402981308403018c11a8233030609142fa8c988263058c098409f892e125476183368073014c04f8b1b18922f3c04d81ff0071027e0308163013e0c3c0c2808d846a1984376808c813f33bc0b18bff166607fc04f4193846a05d674c863e8263084404d8ed91c4e1acc346409f8136378a038c04b02c63b640388dd480cb07f4032408f9992344459e8c11013607fc042c16100ff0b746f140718cae1b84344406584062cda02ac88100a70b6416d8bf48073059c6f1400d8dd618e2003c0050ba6162c2bf85d10b9a001c08b83c500720bd4430800d141e2b1c52a8ec910e2014c13e8ab7045a1fe4135821b0f2e084c57e40538b1615fc00383c505ea00e42e6800d14aa3b2456388710092045c4308aa31af601545418e0b1456025c0298ab7050222c457f4055801a00e45638d7b1546162c2bf8007078a0bd452a8ec915aa223c2e688710e02059c024811710c202740298ab7074a091470e855905022bfa029cdd5045a3742006c007022e162c2bf83c505ea21840068053000e0154705800d144e37bc0a18a3d0052045c37c804900722b0409a80650b1615fc1e282f50b0e173c2e88a9d05ba07f40388aaf05022b842b9850715ba159c04288b480e3025c6ea82491d15003600383c50072))) (q (q (ReplayFast.packedGroup 6 0x37fa09ec063048e0eaa048c09116f2092404b813d05c604145d8813b014600a403686150c56387c07f8bf50b920bf405e413d96f2025c124813d176204ec0148656827b2de404b8249020a2cb401080510c12371c09e806c8757060c093409189460242171c2111659024617182d5007219e45d8838d1932024404d8b2d075603fc66d8cdf17ea172431a861f07bd024605182d500c60244596802300a2181c3048df31bba17245fa82ef05d203d4078810119b600f45518aa10d0a04d405f84050816334c1a4801d0806361a1a4c34b0692164a342c03d15462a8403c807b02fa0994219409185aa03fc5fa804902c202442e446799c1204141228b2d01f2026c5fa81611c4e172475d8d8b04621834001805085c70b8c596821105c62cb404d80390cd619e45d881490d0a3bca33ccc99007a026c051802300a218243078ddd0ce61a1409a80bf0cf22fd40808cdb0816334c343c291048a1e3a342c6071cc2156c10046798046026c02886091bba028c05f8607001a058423c81228cd7026c012824703060cc6118865f0cc50b8e2518039020a2ec40518331026a03fc5fa81610756336c33580e9083e0b8a335c62f0d4a1986090855b861a0ce21dcc5eb1af90e36123802f01190cc65518aa1020a2ec4019882500f609142a383d319a600c40468c9904ca12fc0be408d83060b0c11881a90c66198a01cc007011a0b54198803907710cd609d867a807300e41988007011a0b542ad833519ea2df463c8c470272025c0b1838d027207f404b81631bf6078a2b2c60b02e10e360fe81710c92193431c86730719156e19881fd000e02341988335188e00e45be82f1012e03fc59980210cf233d45be82f116660b540ef80090ab604ec07c8bb48ab7008404b816300a2181c304800d1b8e11ce091847b00dd0cd61988039000e023416a8185066a2da4124847304610cd60c2833508e7198c73281fd03bd0ebe73285f4866b08d4118830f04922e3201cc33100720cd4688847318910cd601c8331000e023416a8661188e33d4599816303fe026c19a8c7908122ed401d83af00060edc02881350c1e156c03c43af83be196c70281350cd60ebc03c455b8ce60ebe12283ae866b026c0ff8cf502c6018402582d505e203c407c8bb5087a181c3078e051b1a18c433981df03c60cd414b829102fe060427a855b0aca09146508d05007a158c00e807d0a72135c299467d848a073a33ccddb0c1e0142330c3310072001c04682d50cc22cf40ff85f51bb6183c02c4661830a0b5433081ff16360c3c2fc82351bea1a1a330c18505aa17d432a8ddb1bea183c11a830f00b22c6a01cc331000e023416a8039077334446248cef061e058c0c282f98cc208d201cc2f90662001c04682d500720ee463c81fd013a311c0ac80fb176a04dc0b886490c9a399431c867303c60e361c683088773061433c8c51186e057404e81fd077217d233cc1fd0cf119ee05181928cf306142fa86551bea08d4118830f048a320c4128159026a196a17cc007011a03fc178c2f10b0a0be233bc0890cd30e9c1d08cfb1a0633f419e84fb03c6199e362838a87bf16f41844331800e023416a8c41199232f465f830f06622de412482330cca3b042fc4331988233240b18cbd061e001c04682d506621a1c6fa823500120f7c75b46618cca3b04198465f9cba014202cc04700b1027e0b5809e8cb702746fe465780be3892329c04b0fe510ee06a843a8ca3018c751464f8b2a3612325c5cd1b31081e0ad820680a3011c0284057808e015a090c0610241077e02581de8463018c118412380c2048a1c5c04d071501b602f806c871301341c4412580c204920f2c04b03c9078602581e083c7012c0f140e9809203a2075c04901d503b602480ec81cf0124073406f80be01ba11ac063046908ce0318232878716541e146438dce1b7231fc6e70d8518ee37386bc8c731b8433c46338dc21942315c6e10c5518c63758ef68be71bac2f9416d8d6e05b21a1c6d9068518b636c86be8bfb1bcc2fe46298de61b02312c68f0da1188e34786b48c431acc363461f8d6619f230ec6cf0d61186e36786ac8c271b3c33d460b8d9e192a2fbc6ed0bed180637686948bff1bb432745758dbe15d22fec6db0ae90d0e348834282db190c0b6400f8bfe003a2fbc5f7001d17ce2f9800e876f026402383b68bf30c3c0b183308beb012c6ea45c9814a0124707447182b211c2228c5af08a1171e18e8da08b8b16542e445c38b2a360a276c59709d90b3e2cd82ce85a3166c168452f8b9614ba18bc5cd062d103e2cc840e8a67172c29944eb8b2e13aa279c59709e513be2cb84ee89e3165c27844158b321052208c599082110362cc840c8827166420945318b9614c2296c5cb0a590b362cd82cc85a7166c16942cb8b360b2a2e0c5950b85162e2ca85c68633173418c43158b9a0c522bcc59b1b11157e0028a0e8aaf0014502454f800a280a287c00513ed12de0028a128947084c66f40918c661b3c310833301210eee2b3828719c10cce1438ce107c20b8a046c039011a33246888c5119ea01840c28333190602741dd8b8d049210a60fe8126877734441998c83013a31440ac8cf5030a018402583bb167a07fc2048bb90076049c122805900f2182c09a86e10c9205c2204c15909450eee688833319060274628815919ea) (ReplayFast.packedGroup 6 0x2da461b809103fa00e405c8b1b0cd630f401e807f030a0ca45d4843d0c0e381473085f5046208d416e82d7048a2f3c189807d0d0605b45d4840514d629b421983d307aa316c080828718c21054298840b0962260a05cc07f020a2ea40ff81fd071a30f4202803314d629b40c280a105ba05a42fa8c630caa19646fa8d8b046203ac122841700fa10cc255407f83fa02e40828b1b01f2026c03f8bce81732ea40fe80b9163610f43038e051c920a1c63384f918c902e605c81ff81fe2f3a05cc2dd066d003e0488039001e02e40fe809d00c60564025826d16223bcc303860f1c0a07fc318426d83fa1a2c0ac816f04da03ec1de426d83fa02740258dff02e219243268e6503ff19cc72482970aa619e205cc00f012200e405c826d03fe056404e818500c60eec093824505c700ec0ff82e2877707fc3358159013a06140318409024e2ebc122803d00f201f409a83b7004e0f4c5df426d813a07f409e8b25007a06140318127048a0564185826c870b1a342fa426d83fa02740258dff02e219243268e650ce6392414b8553050e2d3a08ecd5f07c6357205cc00f012200e408e80b9070a07f40ac809d030a012c07d8dff06be05c4732864d1c9219cc14b855304d90e1604881fd0756024208cc3d5023104760078091026a209412281fd02390cc616e85c8817302440fe80b8830f092c0c340919882024465e426784ce09942f0422b89f205d61438d228173003c0488039030a05bc01980b9048a01e409a8151064205d20c4c5bd129d05d60c281591ba6196a08ec09d031102e604e80b8823312ec25440598a66132c26c81d6801f02440fe8091030a003c04d8059023204745b7411980b2003c04d8091030a046407c868b023b0924010833082330164007809b009e02440c2804b00c6127c1248b550d16028c011843d0202181c3048e5d172e381473085f31bba392411a811909ea0cec5cb8b55070a2e541cd8399172610c421582271736162c20584110b7a1f2208cce3b023205d202cc059001e024401c83bb07562f8c053809b045619ac637803d07562f8c24f824500fa026c0c2804b00c603dc1e98c85004e0144303860f1cba381473086731c9208d42248e3b02ca047464585f3085a0cf464344498c2a0a5a115c2d5045617d21ddc059001e02440c28039175a10f420c860680b3003c04880390136061402c8e09048a1254118405981360164115cddb0c1e3bca02cc22b007a013c0c28e4900b2181c3048e611bba08c4122807900fa04d414383bb0146008c05e82bf07aa089c32b43bb978613e45e0422b8cd606141d58bed020203e465b83bb175e0914051843d0046181c304860d1c0a377430d81df05aa08ac008803f01ee32d420b840b01820bfc224449f830a127c11843bb813606141628231175e198c72e843c85c30cf427d86671c910a3e1d78662801f024401c800f0112025c1478b1117361a141d3865d17260e843508b9509f60cf41c5428f801e0224048803905c22c7c1dd8e171c920a3c32e86250aba156a1ddcc8d09f60e8464342e181220b842af8a0d077600f42028619048a0a3c704807d16260f541e985e1168a0eac58b810109462d2a30cc03901220b841dd8405007a28342af8087030a08c433186651cca205c0ef82d507562c5c07c8b13014615bc09a86608adf01ec219817c87770eec33a8b1287770e3459242e1820a00cc04883bb05c1128e20a840b121624242b7853085c300e40488e1701fe0b821c3c3d500f90b861d58c2909f209b61438c2a801f02440c282e1001e2dbc58f824904623aec30c84a316de0ef41368bac801f061402580630d122c441248e17046213d43318ebb1c3e186434780f9162e058405280e9101e105c1c38b4707320cec1a2800f005a2d12347cb11097209b45894689820a1a22346c6590c260c12344c0ff0d160924344468b87562d7a344c18504623aec30c83ab174e2d7c014813b00d91a1672484f90cf30a1c5ce426d805201b2134c26d0bbe09a2170c09105c219e458f84a381f6128a33cc1050ceb03e41d58b1685c302440c2803905c22c7c01986750cf20914123882500fa31bc0a885df064a01740e781d103220dc42754679943e08c233acc8d0ace156a32bc7b5039e064429946158aa6156e1438c8e89470eac5f142e18122061401c82e11626028c1d5838d162e2c9401e8189048a01e403e813502022d2c1e98b450062102c05f86270833381473081df046a0b542ad4405807a0994201c14b00f10b86048803305c20eee122882500fa04d41dd80a301fe04241d58c27030a012c03183d3183200c420580bf0c4e17cc19e83a1183d0f7e00b80b1059a075a1ddc0ff174e0eae16e83338bea37942e442e1812206260c280b980c6049a048c4a3012231cc04e80b9165a062404e8159027a326401e82e1048a0b8e171830b826a01e2171c09d02e2192472e8ef285c3018c14881270cde000c32f42c58306009419840b9812231cc04e8039017206265bc81390492018c32b8003024d061e015818300da3a3c11840b998e6056419980b9020e03ec66d8bf5030e0914412813505c5061e052809d027a05640318291024e19bc33881870312387c31c860b01ce03a40bb82e1083211142fe830b0cea0b12199cc73013a05645d8813702e2193433982970776337a171c0490666)) (q (ReplayFast.packedGroup 6 0x8ac07f8c1082f332b46a0807f09f205e4313422b875608061028d4083c306140c98069014603fc5d341ad81fe2d7a04fc3311821015609a802b001e09ec005809f167a2c441878e9100aa2c94130826305320c6429881f90f45027e045827b030a018c025809f171a2e7418782351bea3ad41f083a11729027e045827b026a018c412824504c2098c1d08231063214c46fa8eb5118e0c3c6a183e11a65022e0b181591905015609a882500f22c7c01d81371625002e007827b030a018c025817d097a015459e8b4f169a0c3c0b183e300150156007827b02fa12f4031804b01fe0bc40458b8d173a2e645af830f00a601541f1809f0935022e019808a829b0c3c0b182d905f100ae007827900562cb40a68b790126008465e8c41199206b409086071da106b6620802b165a05345bc80930042003c768813918e604d466481630126011c03086070c6209ec67083e319ba05fe25e817c829b003c13c8c41197a05346398cc903c200ac5968099012105360f081ad03ee003c0158b2d197a310410081491762008c0a680a30242064c313817f030602f464c82bf045507860d6800f00562cb409a81e0840300ac59681ad001e0786748820d193106b6007802b165a310465e81ad18e602640f0814d0242181c02880010006064a090c30f001a398409080090469078604c8135026e3a445d88c99007601e412282c4835b003c0158cbd188208040a68b2d03c205245d880a3004604840d6863c845700f412e81ce82430c3c0b181208403003c0158cbd188204d40a681e1965a3a4464c8025061e080433181ad9cba015a015ccbd1882003c01581ad16f207846398139012a0534048c30f012107865bc81f7197a04145d8814d027600a4051830f02c60cd4090817f030618f43208c990c563aec01b80bd04660afc33e41ad801e00ac0fb803319be083c64c81ab84ba01f40c8c3e70541062612f825b0a66163c0c884cb059a075201cc06d0aca185a015c00f188232f40158c730072053613c8cc880cb113c1fc8db680730c3c01c8b79027202540484039861e053401c8bb101f62fd402980a51d6d00e6019830f014611c403281930c7a32640bf80030c56087401c414d861e04d409b8201176202e633280fb1d82014c2fc409182b20e92015c00f04f232f4620800f19920c3c0488b790056326410e810501fe2ec4178805302761e5438a8321063100ae18781830056092c11a86630c6606ac66f84df074e334a048cc411992058c65e830f001e03fc0828bf500a62ec405280e700ca18bc64c86a51d2204d409040658306028c017819306ba023201cc0bd04ba0afc0e7400f801e31246778cbf0072024459b8065017231ec04c815900c2012c7798607029a18c20bac0a701ed05360a681751a3502e605c8cee82f3381472440b98172024c5c281751a360a1c69184fd1c9205e46ed81490c1e2edc011805682f3385c72482451bb601e4307801f00ad05d61cd8d211a3208ac013815f9c92049e6e6805681733bcc3038e051c9208ac6904091801e32fc093800f012232fc677803902be022405c415f997e312463d815900c2061469083a11a3613ec329814d87c205d2048c00f197e0244093c2051a4102e61d38d19074234841708d1a8123003c6778cbf18920eac07f8c0680ff00bc16180bc801f024400781fd188e00e403f8c7902b202e4599812716fa008409c83b6824f07f404e8159029a0274093813502e20edc32680270ce61a1c67d412780f201ec12283d3052233ec33780270cbd02e663c8c47024e311c63c809d03fa02e41988bff02b204e40b886490c56191c6e3813901f62ed40518029027b01bc24280be824f07f405c833117fe056404e812701f62ed409b81710c92399409e412783fa02e41988bff02b20274030832905ae03ec5da80a3026e05c432486470c9a3994352867308e20a441888681050e0fd4682824f005e057a05cc159013a18d46f986730c8a0a440b88245026a04e44128b7c80ff024400781fd00fe026c59980b90ced01fe0078091188e01fc5998039024e05941e2416d85de0ba42c9415f85ae0b7c2ff8ddd0096060416181ad03c217dc06084c306b213f41f983430ae90536030804b003e00ec01e803f00a22ed46508cfb0c12028c0c082c31bba17fc2fb80c106b206b2093c1fd010a2ffc030804b01f22ed421e86070c620a1c68283e307c2340467e84bd1b1d01fe01c8091001e07f462380b9024e058403f412780c2012c093813d83c60a1c68284f91a05049e6ed880f050e341408cc3a107c233f205cc2dd00ff03fc5ff400f812206140078249012e018c214400f8122003c0fe8b69030a018c01c807f02de027409e8127187a091401e80b902b6057c5e78c6302da2c6c0bc8a6b14da01e403e814d023105e60fe8185013a018c0938245027a30f45d4843d0c1a182c01e816f00f204d40bc81510bbe0c9402c847f096a24242328c6082db03ec0318127048a209409e8c3d007a05442ef85d9064a0164632810318c235f40c440b9813a07f409e8c3d007a06140318127048a02e458d816d05c62ea20b6c02306160eda05cc1fd030a02740318127048a012c412835f026a39946ff81711c92193433982970aa60a1c633407f8122003c0fe8b69030a30dc03f8e09048a03e41188bcf0cc60b741d7407f801e) (ReplayFast.packedGroup 6 0x39a00fc5c502f9003e0ae83b6801b0744192800b83a2074c15782cc80131364259400586a20d3c2c94003864a0b2a000c00f005600040018ab5156e00145998099012631e45be801f156e2ad45da8023001632847488279007a33d4004802f04f607dc6828d0309f20b6409381e2801709e40fd8181176a008c67a82d9024e077a002c003000200ac0078089000a09e467a4005817e0b643344003800200ac0078003000a0264049800b14d630dc5b4800d1752007e01d8e09029209842b7400d840609e4628802305b2049c2fa400b8002000c049802b001e002c006827917190036101800c8017000c015800f040609e400580010006026401581850096007c641404b830a382412282310cc6387c73285f501f2014c04f400b801e09e4001802b0406000c015800f00960034011800b1a81012e0c2801f177100be0a585e1097e15c4150807707d9002e13d8d4309f2057a001c0010056003c0018b1b001609e4628400b801600bc5b48095020a30da017c00b05b2022402a8035030a195432e8df50d4208c4122807d07420f4c62e8c5b067a319427d838a8017021c5d4802f16d2025461b82d9001617d432c8d8b01fe2f3c05080e6805f2ea40258c3d05b20b0c0fc83848007003c13c80028013098c1c34003800600ac0c28001001202240178201074e35041d08d2d05c234ca017c185061e02e411a4009829a2cf2001c02b030a0004041800f0006002402c8069023e2ee4051804b195a07e4017404b8066048a017c033030a012c017808d00fe0914313807d0be60f4c69683a1067a34ca034c0690146064c5c68095190501a65d6809516a901660158185001e000c0f08008801b061400f4009967a19ec5894003826a000c00483bd1d22003409b8068801b07e45d74009800604d40928009001a03fc588400d9d2203fc0fc8b24801306140068009030a3a4441282450462198c70f809f02620162004cb8d00122d7a006c185167a2c5c004c30f026239d411a4003826a01bc004812500063a4407f868a8013061400f800c800701bc09a8125000603fc004406f830a2cf400fc30f05b20a3c11a400980de0024345802f104a0914046400d977204dc6414009967a2c5c1728332800702445894001801e09e400f8001188e00ac0078d0319ea080c16c808517fe058c0b98bb500062df401080510c0e18240068e051b8e077c0048473027203e463c400384060b6409e8ca104ba3a44704813518f20edc0b880030c9239940ef417384060b6401180510c0e38140f184f904f6341209ec1811dba37340ef401f801e09e400f411985560b2a00fc0010056007c05fc2051a05007e000800f166600ac08c800116fa33d4015800f05b2311c13d8d05017e328410e801f18f204e41d9871717fe03ec0a7401f806e087407f810505e21e640c4801f0a61046667a8c47166600cc08c8ca1024708740d5411984f6341459982d9017f058c030804b0302077c6ed8119101d007e29a82a0800300ac000801f040602fc3038185083102fe1018ef2803f000405f800f0056007c628820316d2008402886071c0a0ed200fcc51003e080c0ae8c370246181c76e8051187a008c74881491751048e0c28e051cc217d41958234803f31440918c370406061416c85f50caa19646ed8df50c16183c118817100a2091409a801f00f1048e628818504060b642fa86551bb637d4307823100a20914011832e817f00040158203001e00ac00080bf1de6181c7028e4904f6350c27c8d40824314e429940bf830a0c3c24a82348003003c13c80008117132c275406f87562fb2034c1f918dd01660fc8bec800300ac0008c511636016461b815d00de2da40458bcf017e0b640b880690c9102fe09f80fb1751022e0378b6900b230dc02582e501162ea4014813f040e02843178dc71bba04f2045c2e500b230dc0ae810718c2002c2fa86591b16182c30980ed02ee1114184406f80b230dc0ae818505b20d7c034ce6500a901660ff82e502ce01640828ba880b3028407386351bb601562fa800b840a3192000c02b030a003c0058055011605e402c8b3d163e0c3c0c98121071e00043088173090201ba02cc1870116019c0348c83195a087401b822b01f6040c0a78d3d04022ee40518029030e32b4391818900b2189c6ee800d0c8e048c23b817280b302f405f82bf081601640e884e91a5901a60c2833500d2093a0bcc067030a04e41de8b1f19060c3c11a86631c3e04c407d8be280ab06140928055167a0cd403481ac80ab08cc0c2833500d20152092c067030a04ec0488b3d09720c3c11a86631c3e04c407c8b16812302440828bb88123061418782350cc6387c098805581fe04145d3400b80560614031804b001e0154005808b01222cf458f830f00d20e3c11a8b1702e619946fa84af102e3ad4092848f169a363c5a3827b07c22d3a048c179171a02445b741798056003c13680fb04be05e413d8d4282f3022c12f8bb9014609b46418033030a018c02582970462091403e819103ee08740bc42978cca37d43058eb502e60f8c1f084af1a7e363c699426d84be08ae1158c1084bf06140c980690146093e12780fb01222eb2127c09117c5002e02a802b030a002c59e819300d2028c0d6cb1701f22c4a005c0550056002c5c680690359002e02a802b001605240f0c1e10467))))) (q (q (q (ReplayFast.packedGroup 6 0xbf43dc46b586060bfc3cb46b386061ea2358c2b906291ab623b897a8d4f07fc08946a5899a13aa295c4c70a9614aa351c1eb0a151a861c983ba8d3f120423b88548d370ae418b42bb86420ae400e81290c950ae615c82bb00391a66495847b11f91a5e240847711251a561e383d68d270714277447187f211c2348c3730d191a3e2228da312c51a36069868b88ca1052344c5b503da132428346878926244230ac3b10c291a162d884670b151a0e49b82ff11051a061b9865489cb150c272467d913e11ec44a466d88ce19b233dc46f0b8519e62d7858a8cef11fc23b89768ceb120c23b87788cdb034c20a456589221592335c85708f6217a334c6690e6611f442f466988ee120c39846678cca23cc23d89208ccb11dc24088f08cc335cc2df465f8ea211dc3a9465d892e269232dc47d0906248232cc653126d195e26781b309d9195629e83348ca7120c3ae464f8c9e1da424087848c9f1224241896c8c8b191424084830ecd191e32388f30c9b12243a946478902120c3a6464592d212243be463d8c7a215c24487328c7b1204241872c8c2b1854364863c8c33121c30c464388f211fc4dc438d8b9a0e322aec55d12ad190623c847f124118f62aa85a50bc918ce23c848508fe2592318c47908fe26fa315c5770af61412314c4930bc9189e23f873e811b13cc276837d011918962da82f68c3311fc3a946178b6e03d421b4615898e155429446139206120c3a746118c22184c3b084810ed5184e241848912b51846242847f090e1d92218c4310bf1181e3b9848912c117e647684890e9d17de48685538aa620fa2fac3030f5d0ea61d4884a8be70bfc44745ef905e0c043c845e780a609ca2d5c3030f4d15d619884ea8ae316cc282456f879610341fd83c68acb124c4cf455f86061eb22aec3030f75156e00a81d48aa70bfc43e453585fe2202298c5950bda1782286c3ff003914260fc84fe89d3100400e44e586e20cd2057c0af0259138e0df84f2897f12fc4c944df929a15444a244bf8aa2262a25dc7b705fa222a25cc54d0aaa275a25ac54d0aaa2632259c497134d12c618087b4829716540a5417582ea044a251c54b1321127e072842483c701240f143a9929e0c0c3da410b821e0ea4085449b9282125617f8884891f0e7c1dd43df85fe2222171c0a707bd030601880c0831314440c4406d812e01b2170c2e305c10d762cc835c830f05ec0c34181804a0602239c5c50c9d112610d844882f30c940bc440b855a102a188c5ed06210b5e2378d7c834b069416b4471889e1032205c31d0629030620580c088db005c00881d488d3062c0fa44578b220bda224c0371d5510f6156831d062d05d60ba811483cb06140f244338082038a218c479090e12143b14297852e314a216c5ab0b42169c4f7422f8b6a13242824021804208ba015c0a502720254015442b831a074a214c4d5003908d62ce882b0bc908be049823500a102d605a81328057056c117802a834714e426b83bf0a59068621481a10e4a069439441a18342068c39a44298e221c840d3871287e70c9c2f783f2883321fc441844110f9062626181910aa206221fac2091bbe0fd41484411828a01ea01cc095007110262c68412880b1274311863687eb17fc33643f38a8217821f1c15b02ed0f5626484ec878b16342c08438875f166c1d743bd898613821ddc50d0b0214221dbc59d0bc907ee0b081fa876b14f42754055867a01521d9c3b319ce336427b8ce887670ecc6ab84f91ab10ece27d84fd1acd06b619381ac875f0c942f043ab8992142a1d2c58d0b2206721c7c3d1068e0f021c6c3210bc105a60248169101d0e2e0a28078870f059c050802a870b02cc21580f686bf167c2df435d87f216dc2c9435987320eb21a8c4631b6d0d0e26284e0866f177c0a98151007601f219ac4c909d50cce193854700ee09ba198c36706ee0072077c01101dd0cbe31d86d4865701741144319982a0b74666431388d23672188c45702790c2e02e81108613119420742f980ba11741ca83ac85df017408942e5889a047a171c24b048e2e0a170cb730492329a16fc4c509c50b5e28f84e2858b008402842c38a8209ba14bcbbb02762e3a0cdc6430ded06660cc819b0b2508c603e832700f507ee0528230830307ec0c081a884db0354169426384aa01f212fc25f1676080c662425f842607f41088b3084bb1314272424f9846309427c8bf280db09240368e8f1d4108d6753806c846714e4297423180923862115c249030a3a8210ec0450039081e2da8592811f0a440478ea084030f8427b838a83ff02bc07b41e382b6388407641e185560c9416641df845a153467c41ad80ee055a0d5c46d0b89064e16d8bf68323130c271418989fe18a435c418788da13020bcc0d1059905ce054812a82e315342f3415f881a1634275414d8c761b2a0a5c5eb0bc104f62d78d9c82630ab416641278b6e0bd2092c3730829048e02e8114823f0fe420740bf85560b3a05cc45f0819027e1bc84f0813308fc18d409186e6366a046c4cf0039022626784cd0039021606f82d08107034c207407f847e14ba037c23f062901ae06f82d280d300440e7405980d2058402c406980d22f340b48c5480d3059c0b1816b17a501660b2816318290156013838b00d63b42029c03300f5012e057812a805f151c1eb402b85b6) (q (ReplayFast.packedGroup 6 0x22ce268852e916308fc12081d2915f152c2b4470f8e1e0072456c2af059522ae2a281c907a9229e34982f2914b0de4206433f808e026c19f420b8036004c19086b080a30144105887691470fe42db80f5087110961f885a70bd2124c2208424913b118420a4895806601f23f5c03d00f91f8e3ca8347000d1f86172844d00861032378c5110aa2169437847138b061c4a3efc94b118a0cb444347dd8fba084c1078205192d1f763ee81f9041233123eeccab03fa32723edc01901ed14563ed85150fbe1fac28887e28fb722543f087dd0a2e1f6a3f0c5130a3a1f8244ac51b0a42148c4f145158a2a279c28c89e48a2b145428f89ec80a3009402848798c1619c2074c0a501d121de76b829090eb05745e6405184160142439c0b301ed21be031806116c921b60c18247011d0af600d8019057a0d22073c15b1502039a434c03703aa073c2a284ea90cb0bf442242559d2209540ce4861869a0e62265c537099520f643d82ff1079217e07a811290af01140eb48558eb2007406282cc905f0c74168482d8386132416585df09d920ae155878e90530364209482381be078221bc5910b0a10da40fc27d04411e660228798903b1eec42882fd111d18563d387b50f5a18543d948199b6a07d240bc3cf00f600541e044cb899614ba407c3730769203616d82d917f1201e15385fc80df0c7c037407f8a7601fa402c1d503a61c561918daa831316940c4402f80ee00ba30cc3250e29184e30c861289c71514271409f8a86027a0c3c5ed030d06de2a281b682630c7409841fb80c207ea401c29f037608a2400c4eb0cae0cc23fec3230bc11fee230840e8fe7017407a845d02211a4e15b82b509921b6419886930e891fc607882f68fdb03d430b8591024d1a7e11382850ae502de2c18585016d19ae34f866a8fd313341b684ea8a9f153c478848512011a0e34188448fb3163c2c082f4868b0d143a247d58b6a142a080c2b9020104ce1fe8132820335ac080801c836f133c0db84ec8d370074094869a8d6f0ffc1aa442d885a1ada14dc29b04e51f4e069817b08c2053c05a840e8193073406445ab8b5620f23e8c1cf03161a1a2afc55f1085153e23c847b11d9143e2ab854f0a1d1f263e488db08f623423e4c4770902233a3d2c7a5130e12044b047a588fe12144b647a38bb215ca3d0c7a119e22e1c1258ca88f431e84123824d16fd1e865ba824919451e7e402847f10111e2e13a827b0a5d153e13f878b0492153a034c01700d11e661a3801c8f2b39fc003435386a60f023c8c5910599032619280c88f1f03d43438283024d1e3644084911105040639480cb064204a405b810102a103266ba875901911e1e2da87450b251de642083030f551ace359883e854b344c657824719ed066e152819a8ed70bdc059859281930324166476789da163c1654761819200723acc2af056200723a2c2b50e891d4e01f878e8e9703c40864745856e007239ac32d0f39051e0a2814702291cc6465832d111917d62fa88448abb157442847299ad60074065840e8e4b04cc0aa472381ea0bc238ac0d105a51c4e2c882f28e2322ec196887c84bf097c10b8213040a2ca2387c0ab015a164a2fac5f5126d1ade2cf89b08d6b17bc35b884e8bdf1ad42f7470d83fe0432294c4c50a511c2e23c848511250f7e1ef884a8e1316d428345e58dba0b2a29fc479124d12564ab85a70b5222720a5c5ad0295113e1f28074862716c40a5c5ed062501d60a58075125e052c29f42b3892a211a0a5c44f0bca0acc0a586830bca0ab422788448d1f11e444f466581a60c22227c44f0bca0acc15684770a6917962f28665124211ec37588f28853134c21445e58cca1792333c3690825109635584248ccb11dc4038709089e120433286eb0d1d199633381a7125a113c2ce89270cca097428e83e712511c2623f89008df70174112466782f2210a227c4770ccd047e227811e8deb0d5c34646dd8362070400e46d98b6a07b426983930a1517ce2f988508d0f16dc6d7466d8bf6064229ac5351085199e0a5892a8c63144c29087d884bb16fc6b982de8297097403a892f0296097449943f7867e187424e414b88b6052a0cdc6311311052e333825d1b4a0c8433686850b9a052c26289391242244c42289351106169c1fb8497033519b612e85e5924211e448144b989721b744ef42a588fe11dc4be419b854a066c36c425d8cca097422dc5af08b5097612e853f80ea1c0212ec5cd0642052c6d286fb0d0e097423b880684bb14fc23f84771202249c2f288430cda1bd40d383570d760972382c46f0b151c0e24884931345179648889270b4e15342f2470188ee248a37fc0d30dfb119c20746fb88ee24b2343c477125114fe2488686829714fc0a546f98b06162a37bc5b10b151bce23f847712f11bb623f847712e51bae1b7868c80db061403644a9895210da373c3010ff11b8615681788577070c27740758d221b1c2a1807506e20aec27546df86ee13ba36ec54b13b11b6e13a831488b7116c2c546d98a9a16a42f246cd8b661b3236bc69112191b4626484ee8d9f14f41ea46cd872a142a363c6330d8e1b2e240847712b11b1e4ad847b12e1081e2cb84c9040d1b160e284f28d87133c0d984f080eb150c00a807506fa1a5215dc4cf099a0aea360c0f91af11afe23f847913791af635a86b7911a) (ReplayFast.packedGroup 6 0x176421b8259027a1d7c141868684b3105c21a827f00e2058407486371b16188c11c8259067e0e845a8425987ba0a1c6b140719a0e3004023c165078d008622c85d908a213042578417064e0c8c1228021102e0964132807102c6011c03083db052e341c1e38c0087b732e45f783c788ea0f6c20280e8852f105c0c186510cc6387c0748c2d08ea04f43f689ee80c333fc65b8c27030623b40744047882e03d407c80ff027a011c5a58cff196e084404d852a808f058c1e38047013601845e28d071972060c1fa406180c211d41ed83f680e3351469e8cf702ca11d41ed849d0d5e187470f833f01d22cfc07f8c128043176422c84510982045c2578417048a01c46a281650042304c21a80e90bc618dc69e8623047311d41ed849c80432e3c07c80ff052e2cfc108802080e3176422c84510982105c191824500e2025c09e87ed047225343af80f901fe0f1c4f7821108ea008409d8bc4929b03a431a86730d6a07dc148475f871230b21e3cb51071311d44f742398bb2116409e809702c60a2422884c1082e0c8c122875f01e603fc4a685e304720cec35a85f313de07dc148866f15ca39741628b51169212641c4423988b2176409e8323078e08e413486b5137b06bc0de801c929b35745a585f313de084443cc49913791d7e2ec8459027a114420b8323086a178c61385f313de07ec24c8d5c8bc70f946cb428180c211d41ed83f703f6011c58c4071973e04f43f686b50be607dc2f18ba305020a145bf807116f505de04e829110f205da25ec9f50ebd114625e82bd08b20c9c19185d9027a11440878113006a038c00c80ab0fee0c8c21747f78b6e1fdc4a644518646176409e80f5085f17dc23c89ee857b11641938323063e17742e985d907f20b944e489f3018e233c4fb80f5085e0af4228862913da06644fdc26913f30a6435a49f788b227cc2ec89c9097a0e9c08949f5865a1cda4f9c3f9081917e624385f88e6711fc39943c581e60f124f8c2ff1afd19fe2458e1b0cfe369a4dcc83d11f9205640a894292b302c407b4629818e035c00e438d93720e3205dc5b30175169e2d38628867f018c19f43978b660e5a287c03712b107660ec850e9147114c451442d8b7610b2437c14900f5022e29b808a8fc3017c43745cb87f21f82003c5cb0afe161c2b1850b1b2a0a1c003469b86421a6a3b5c2b70ed50a6e2a0829a85c70044171442d8b3a10b24f7c535125527b60208da881d3058407444578b06115a4f5c0dd019610a24f4c01f02e9279e06c811e824b119409249e5851215b21c6c0750a8e0e322f5c39b07750b5e2f582d6893f0fbc24f84e093c707c40ce49d786ca10324e7c0d30229273623581149397118404149c988c20b941fc86c108192716426888b05fe254a4e1c9c313da15544f849c38a9a15444f545f38be6255a4dfc9ef13ea152c4f949bd80be011c6f44951850209a2296c533050214b2197c551065d019e033895116b51b0636084c0937709040ce49b98a720e32410c0d102291f4607a882113221d143e84603809a180a4d2c9710a0d249e4d2892690db0cc41da406780ce25445f4824d17f914ae187886c8a1b08b429540ad815a14324d9c0d9081e26be2c883fb07fa1b74167476d872216dc1fc859906ea0e743a284b70eda1a1c6da801c934f02a4096407b807601ea05dc45d017522de39888b6871f14cc1c78270934b08144064927901a080c0fc8b268487006c12182810345180e49383e10c05209e00b801103a5200606d88268d8b200432b808906621b124d1c4ef09e6163c2ef82d093430dec20946df89921b7a4cfc2ab01aa0b3a4c9c32702a10e5e26983970a09264602080370221263627685df0231262e1ca83aa904f071c4174247904e2e245bb82471701262624689b2930f268424989b68ad326ec38189cc89c3160c2c882f4865f14442618569065e13823fec59b0ff925f61b7841492f3160c0484085864a02124bbc53704820cc404549738b0a05e23a4c53b047e14ca35fc749090e120c4c346ad8d7e1ab44c343d780f20f5a4b8c58f0b020bca1eac545037e0f524b1c09d1c75209e4138cf3049632aa413c24d049232921e8c3d1104d20be156882e92c3062c10e495b888a111c47f43498a02140c2c9421d869208724acc21b06812376207808302e5230e2a0829f11b90bbe22e82ee902b221419688c28fff1fe43ff832d1029255639889569183220c19688c092a32544125824716b925465ac824917d525363a28126927b01ec1344927867a0802488c5970b36062c0ea40ed883e03b2476c62f1bea1942475c0f102211f364d785210f9920364068c9d042e2c8a406c20d041e2cc218cc80d063123a623f84830e35239e1b8878488e30dcc23848e588be0492471c5850b1e1412470c1ed044d237e23786f6811b150c04647858a8613aa3c0c1bb0c311db606380f308a60442204c3790812027a2d7c4ab0b5e17c20d2c72b0eb6069438b46618cc20d0a3a4c77308fe1e123a3c48308fe1db232fc65f11b6120c3a3465f88fa11dc3a4465b8cb6197a33ac6750f0211f44dc48dd864606ec13548b18af204c402088b08247117409148d385fe21fa468c2770a0d03ae05080ea8bf717ec27048cf87a63762463c39b15d102be057864a917f0a1411348bb853a07a411348b982e2391416f48b58a76))) (q (q (ReplayFast.packedGroup 6 0x1f644348dad02e60d746188c3301da30321aec35d182e300c5ea830f118a23242a888cc86bb1454045816b04b216f46044345843600d4234818b05060e9c01b833d100909662b3894704b2254a19ec7d9047308e44344035874e086c0c5803704ca0a1401a810504c20c1e471806387261d6201ac0370316086c1d3826505060c1c15c82bd04fa102c13b8285068a13d416180351ada0cf406280d102e60424214801d02b2141419d83550afe0d2c1f2807b06c2018c1c38be680c71f841ae8063009a30121aecbd716c604e4133433d868a043a031c09d06ba159c60e8c2318060cf4031804c86bb1c1c4a9891b1216110c1ae438797ca2f645f08bdf00c6180a1b0c36117b6025c5ab4361813a02545ae404d809a0f84580435d985e30843018c1a86970fb42f884e5079a1ff41a040358316086c1418037068a2444281850107261e5401a810e868b062c10d83a704ca00dc1d1810704c20cfe14288e2858709dc14282c2860f16d418342c3874e0b0c32a83a111c600dc10d83410a82062c132832307ce09f4137817900a50b0e1d383e70436062c01b827708d209f4141833f1b5a1f6402983b506820c8c161433f8fb221a2183c2ab05e90bbe489844312050b1613e826e857b35ac41442b981760ffc274429782f6264a148c47d12010a06442894106021ec2133c7170e6e0c043ae4265806e0754264886884c3094c16685df0669058e0c5821b050609f401b840b02c6073a12cc51b0f6d094e0c5834103aa0c8c16641778602222a0aec7b90f2e1edc3d487b50f561eec22187350a9a3522084c5c311be11a2076c2130b7a1ee2060c7970f3a0cb43dd40a1927e254c29087b680730b6c4454031850600c40828c951a9a0e846ad803901f630ca01cc15d05b6094c22482bf0a1e137401b833d020e03446b2807901da2e9431786351c3e0254300861f0c920c1c1f18447005a0d82018cd4d089209f46868bc901423254287821b074e35440188039174a22540bb84e508d100e60ae813f0072092413b8d2a8143112415f80ff020a30cc0848bc91aca02841c3862f1bba0304129c3a71aa108e66d585df09d5059e15585b5045e1324002803482c7086c0c58037063e102c35881d500321334038c54500e10586240864c82b714ec26c823d0a5d05660ac816102b6059c61a4159847205640b18bdc847321d45e5421584fa14ba0f2c4b913b5078632e89d2836f0b7460b4035806a1c3a0ccc1311b560ce20cbc607090e12143b4417f86720ae432541779b560784132882482d7270c4df40618a8a01840db8330810b16441fd83fd0dba02120b4c41b083a303a0b2c5850b1e141a097c0770a8e1a52093c5d90bbe0a7c2b9411d847a067208dc8a50b1a027a08bc1e7044903ae232897c815710fc087404788ba03d4087804701561e3a000c001064e196a074c3710115021e07a82ee80c3021c275405f8b6e017a023c0f5021e217c01a80e28003000421f8323063e174c12280610b9627cc188811701d603a402340eb822e17642e9831f064e000421f8061023603ac08b8001087e01844f985cb0ba603a2075c0eb05fe0c8c19383110239046e18889f305ca172c1fc875d1256255c08d80e90d822234398867e823b27bc23e8736822f045c26c8061000210fc4f9834b0c520b9208bc11700c2000421f858113e60d2c2ec85d30bba0c8c193831107f211c426d81991b0e065c08e88a3119e27ea08ec9c9091627cc032839d124e089430a87ba822f0184000843f13e60d2c17284d50c5103ae1918327108611f439540e991460d141ae4093911e0c043dd40878112072c2794071836e15d2030c32700c21d44243890080c30c9c23e84790e9d017e21c805989c20a0c22b40518e8a1fda023c87113e220ea010c4bd0e85000619384590646176415e8001027a10bc22c80f50042044c0878279006a049c15b80e2804305fc13c87ec8003000415e831f064e04bc22c84af1896008407a8bd105aa105c1938323048a011c58e805900a2021c04b809d16d630e41328105187e08545d5405180a20a4202cc21318d5014633786711c3e182c07583e31756041461c404781ea013c04d805110be044461f817f0866100430b402188b20c7c00084af06720c7c193812f18960c8c2ec813d00421ad44f785f303ee314c1938245008e30e40bf80ff020a31a402c8bd11756126402f82db16d608541328c3e80bf017c04b82910ce605a2023c15d02ed00862ec813d06460c7c193812f0d6a07dc62585dd0ba6091458e809b0042099c5b58877058900866258b1d0136014461f400188b20c9c19185d908a213040008047004203d407f813d00e201846928d131a3e2ce40b588170d6a27bc2f98b8703ee21e2038c5d908b21144010813d01ea0004191806107123492030c5d908b2008409e80f5064627e2010c0470002116422884af082e091421a85e30042094c130825b00c20e84038406180c234f2038c11700b201c41ed8183023a03a46168b611632024c140411d8c5e18dc6fa86230ca208e46a240478002116422884af082e0c7c14b84350bc609e4010cd251a3e011c604400188b2114408b84af082e0c7c0108297086a09642f18d5d184e09fc0b280e919fe18d431b8ddb0c460ce416a8283050e336c000811d1abe07942aa84a0852f03d419c42598646) (ReplayFast.packedGroup 6 0x10de291851b128d10be15b8d7485d70bac088440181420ed427283ec876b0fac1da43af8c521fea1bfc01106fe10043f4859709d616342c38581075d108e065841287b70a1c1ed43b5872e0ed2178c2f104fa0a1429743b5814210bc29e8dad086e07340dc83ff076a0cc407880c5084510de276899f07fd10d6198808909d510be21780a10d22109a217c0a10a7a105c0afc37308ca057a213c5bb0d6611fc2fa442382fa042a20fc17d0229105e1f3861087ff0ffc0788088880b030c3a5439d873a00ac1d542ef92b60bba1ffc58f07fd100627984ed06fe02221ffc58105290fde14182f487c311dc23f8974874711fc240895e81430e8c05083bb87c60fda072c3bb01ca124c1f043bb8c62124c1dd43f79276146c3d843f5803600540e943e38a2614843d940e581ca1f5a1f0c7cb0a3626aa0f0c1e113690f76242897e877716ec28987cc81cb146c4e840a1814203942b084650b6a07cc1e3850687431c7c290877c869716646b5878681cb039405083eb074207cc1a543a1855616d40f982f2869736b42da82b7050e05f42478507077610a41d080d5022903960f983a301420fac2dd855d074602ec2dd85f50d6603941a543db8bbe1e8a1a5c7ab0a422452070c0e106950da61bd840f081a0da4314437b87f635ac314837b08290f1e26a83c6879f16344f5840e878f16342698629081d0ef623c847f11b50ebe4f68412874702841cbc05d11750e2624387328707144c4a3430582f6273a050c3050a2614744a3833b01420c12072c3f1092611142da83830b1e25c417b832901ca10921c1c59d0b6a1f5428383830a92108c35583b6870f03d402e81e905e20d8613c822686bb115402e817b10bd02ee07a80bb072a16340f987d48697033400e4305927e0c14291833b0f610d161c180e5084d0cfe24384790eed0cee0f6805d11c216d413c827b13490ade15b87f0860f120423f895c860b145c49d42d58e8e121c3be4099855a200404c812900fd0b0e23089b2857311344f940b581be02d4207428f8be20eba145c17b02a2372c087406b864a01aa05fc0d9017d09ce20783fd0e4909c607b811084730c9c11c40b5864a037c3c8403f8fa6272c069846102f6105401f83d3016a053a03fc00900fd09960cf82de835b03440d64259807e100a11cc54700ee09c2118c19f059d00d61d8803484570da4206421b851e08aa100c0db0ec107ee0f8870883c707242a28766836f0f6449e41738a7614ba0b3c15d05a1058e6b983bc82bb164420741599a9a334427d8d3a829f0544118814e829b0b0c60a412b864e01dc2a382728213037c1928791082503b616d82d917f5039e0db8cce816314bc03a40a5884230c204bc2c3182502562c78585067e142a048c39d0a1501661b984631b3a175c0af404d8b6236ca024c58308c6024201cc4cf031613b201ac343029a14a2018c27d04d500ae10d818b007200dc05883a708d200d407282830fb221a4062801d0592016413e827707420d540158785079a0f3c137834080570e840ae818b043600e4141803501ca02c408283a708d21f6443480c502c603440958037003a0cec15f827705aa0a1413e83450212014c1f687e1095e0294287808b00620124015804d01da324a026c09d07c6084c3248639060900ae68b8c4f190200ac5c5404981ca05640b58259009a01242de8c7c809b16f468e404980920f8410084f70d3a2b940268d8b12c602542e48b6680630e9c10d8035016204141a281090072062c13b8283050a11a416a80e50fb221a4062816301a204ac0ae827d0fc2029404b8030814b072428a8167012f029463f8c8918762dc4648809707c2107c0fd40a581ce34540528c5681cf05cc5b68b89014b029404e80e682e700ac04a8c6b18be0f8420f81e282cf353464a8c6d00562e920aec0b10316086c1d3803908d200d407282830fb221a416480d104fa09dc01b83b506820f9c2a08166807300dc10d8039068205742a080b103160e9c13282c901a20f9c13e827702cf014c137415d83e600dc10d80b103160e9c13280d1018a03641a28109050a10a400e83930a0a35b42bf835506960f9411c40398162062c10d83a704ca034406280d9068a0424082803501ca00dc272805304ee09f40b3828308160ae400e8173072600e413382850caa13940848335050614dc0e4827d08160a2c0cb815d051a1b9a145c285050604241ae828b0a460572145c261060e0b6c45b4039868a086c05883a70caa062c0b38265018a00dc00e8393006a039415c828304ee246c1458039060d0a2e10d8167006e062c01a80e5074e1954058810509ca0994062801d07260a0c0e4828501a2014c13e840b02e61f840ac833b09ea1edc408821300620a2c026888b05b634e20b3c3a70316086c13280b1066a174401b8911050a059a1aecc7f171204e46264345820e02c219ec31f062902c610d80b108d200dc0c58805050600d407283a7067902862dd851d01410c1e689841f1a1d0b0e1618421083a34d2161cd37083e3512130c87f123a0c043d542398bf2099a058c3a70436062c01b826504c20a141834035874e086c0c58037006a03ec11c826504c202c415582c710aa0a141cb80f6847303ec10d818b006e11a40788805011208e201ac3a70436062c161803504ee11a413e8283050a058c46f8345020e)) (q (ReplayFast.packedGroup 6 0xaec172c0d905c90aee01882bb02f60c1c050861502ed0aee018809505760dfa0a7c375021e07fc0a743078b760284018830713890c2e02e817b13990c1e050830708d603440bd832502a207fc185803102ed0c1e15d8031060e0b0c04a837e8577028401881770387070c15d82cf0596031422a42bb8b1e0abc15883310575036e1bb839d01b6268a1bfc383127d02560de837f09ca02541dd852309390eee0508031037a0dfc04a817686ff0dfc28e833f867e24121bfc0311216121c3ad4309839a1b7a183c03105a302840bbc1770f6d0256264829f057620b41b3875880c7018c04a429f838a1b7a0dfc0310c220c1c0df84e50a3a0b520dec1bd0062018414f854307ca13941b88785099a0b44183c1bf0a2e0c1c23f84870efd0c1e4c084830edd0b461bf80790d290a7e0308031053e167429182d1060e1c643b1812508ee1d92183c47b09021dd4092871c85a3122423e848312ca04943df429f853e0b4439784850e590b46243848910a50a7e05085e2853702840188586844722a42418740837f06fc3b88483130906fe23f84870f0506f605085ef00c206fc27188cf0532207c13440a7872a13242d982850ae1021608a80a70225018601880a10b76271428e82b2806301840188637010a06f401883bb07ce088a100c285044106f6042806100620c8c0de81b5038e35ac42a8365105106f630082ca824f0dd40208414806313a41f38061014218c40428061006206f40d780539ad60c2423289d70c5100c614f85410062049c4a8805304510186030829b05a20eec0424061810a0b44100806085370c1c04242018536071c0da817904020e4c04a429b810a0c9c165809505360e4c03987588777078c1dd4223853e15041918223118500c60188220844709f40dd822280c30214030830780ba200c168c0a10b7617dc23c8534816b094420540618142021416885ef00c20c8c05a42d187d60c1c05085bb050214843d740b5839202d406282d0874713ec44c43a18dda24ba183c7470a4223a20afc59f0b9102160af80850c4e14f4407837306fe1634211808881cb261c24884b2816b163c15782b110d902161d0863902be0c1c1d0808508be02d432440858b7a057c18383a1014201d419c83e31b46119433284a71a8a03940428648860f0e841f383eb0746144c18383dd12d10f8e05088150a261f7a0afc3eb082e057c1d083e3082e107c324c0a10c910f8e20b83e3101e0dcc2c680a1105217ba1f1c0a1074216ec1f146498566144c322c88705fe21221f1c3e3050118e64a18513129518d61d381d887430e8431386350c6f037c1928109059a0dd41b287588c6b189c1d080a109d218c602e8da301a61194332862f87fa09c2313c3eb0c3d188e385887c8c3f0f9c363461d8c1607040d882008a0b14142fb461780ba208230ac0d10245182e192800305a6036c3ac4201864a1d6410082cc8bcf0c041f4c7a908fe1eba1d0c5e707420fa416183e70c8d0fa62a783e90c25140e39b848710f91286281889709061cea1d0c4a10d020f9c1f586450a420e8424184810e310e863228521074212243e044a18142182c27284a08c1702842dd82670502121c29087a882c305843e084830e31128625083010939107e02e80d908ca107a303c2790815180e180879c8c030b4c1578095072603822f3c0a107ce179c2fcc83d09121caa2f3c2ff0bce028439b45e787ce1224050883c8bc70bfc250c4a11122122439d44a1890e121439c449d8942121c24e45b38b66262a2e8c8f50b9712243aa42d58e8e0b544bf450f8a1e23a43e241e38646078a2e4c5a10b46226a2d8c3fd1ae9167647d84890eb5161e2dd89c48aff16ec05089c48ae7070c30c4561938212344d6452b891211f4449451b8b760a02287c48708fe1c7a285c5bb0a0b11fc3414503890e189a280c2ff108d13ee23c88a089db10a428344e9814217ba0afc53d02bd133e1b984ce889322540ab42238bce088a200c36b0f090ed613e8448873b00f4020815687130e24397848310b10a562c78294824b0dcc27440a188020ed409280a1073a1382274c45f0172123c1fd83fd05ed13861b9805d08ca0d641fd8d9a899f13bc2c684cd099e18a420943b5876a145c09280a109c210d448344e1876a1004270851707ca121447b44e1876a100428b843788fe11e44db44358d1216d40f68287114d0ed61da8435086e242a24cc443123511562ef86c4886f0ed41f2848511f510d61da890b076a11fc49a4401824a02843448287024a02842da81ed114d0e8e1d1896b090a26021cec38702490bde0e281b3003904960508401073a10d409288e506e6117c05c848f12f216441fd8359005603ec17b4125814210041ce84c9024a0dcc05c80d70b2212646b543af9ad60eba21ac47101410e761da839d075710dc22a439d814213242da84e1055626340dc81cd073a17442ef820710aa0d3c117c22f050a0eaa1cec4e1014213244c681cd037216d420084eb08d610d41ce80c511d513862708523076a213418184e1876a115405084e509b716ac25ec4850d6512863de84890e3512762428718893316d40f881fb050e0bca23ac0fb08ad10061da8401086e11d2247c4ef0b1a103223ac3b5080211561ff87b688a313bc4d1844d899a133c07043ff8a2e1eca0e5c1cb07fe13aa224c27704d5) (ReplayFast.packedGroup 6 0x26242b44093920a110c48a408d85fe23c423e874c806b0a443a74031806a222404980350c4600c404680cd0b761ad404681250063023404f8031006a02ac281845901a20c94053810d089e0a2a053c1ad0c4500c601a808d013e02ac2818035011a027c05583a3013e0c94046803102be029a055c0d9015603ac1e740ab85ca0f940a7409f811a00d42dd809f0bee121c0b38736813f027c1f18736814f05ec068861902a2067c0ff80ab04b9024e1f2808d806a16ec05380e101261284282817905620232049c0930d6a11941bc412b8e7e11f444f40e1814e00d413080e1019205da070c03501c20c240de40e184c2029c01a803113ce03640af83ab0256088c12e80e10461098605380350b76141434184830dd61cda0dec03510f9029e01a80a682ef220c223887c82bf16842dd8261037a057a053c6970cf9027e2dd86310d69024e06c809e806b00d404980a7019214fc48440c981b203aa053c03511f2024c05380c9090a2422064c035058612c2053c4811265024e1ef8035806a0f9405380c902ee024a053c0930192034419280a708b21b8414540a781260c9401a80d1014e03244f38075060205e41f4858f056218741b183910d6e0a4c39241e3890e1002053c03507ca00c406480350126029c0bbc9e70c25029e05381c90551029e2dd81ad1b461e042d18301050218643d787a9033e111c12e4093806a03241f280650b76141201ac0c9014e05dc01a8093021b11640bd80d1064a055c0a88895021a372c3f5882e82ef0abc0648da30a9d024e1728430806b00d40f1809282470c043d34093806a0c2c053803108621e041f58092806b0c2c01a8430812703442d185bb01260c040bb82810c3204c439a819f117100d605380c9006a15140bd85bb0d6a048c06186c4806b16ec4dc80a7061600c41f585010b7617dc2f98535138a0d6c2a680348617029c0648da305ca0aba17fc48908f61d42157c2ff0bf1029e32380a70192368c18582af12050c2e22386ca814f191c05380c91b460c2c2b985e6861703246d186330aa50abe24288f2814f0abc05386470b4600c42df86e50d760c2a157c5bb0d06120441e41ad82f606b2154c543064a0b2c2c782b1055e13c41b5837d003901ae34d806b0039053e23080d902f60c940ab8151029e2254386412b81b20eac0708178819316ec09580c905520f9c06683010812099c207c4870f51102615481c307cd100623c875086f3150c1bc88a50d860dea154c2a9019204ac16842a987ce03242d180310b76118406c840f082a0fbc1ab84010552037416182808803171c161860287ff18bc20743e782560bfc39583e388fa14d206ec4c50bf5027e1bc809f075616c420940c982560f8c2d183010192070c06e40c98062184c06c846501921b942df841f1ad1032635d80c906860d5c20a43e3825616ec17f872b09061a0a151c9a71b2104ae095817b05460344192815103fe11ac08742a38256059e2dd86b50c6217dc24283e5137102361dd8d75011900fe190803e829f22740a781b502cd09960cf83d48257168c095830104ca00c42dd890312261a0c3d783f101a20c9416682d3037a15cc151819f126224bc263866c84cb0c0409582ef0b4600c42dd85bf0dca1aec1f1826508fe17dc0e187a884cb16ec23f85f7120a0c9413282d287c7034417f83dd88fe20fa095c0d3025610fc04183fd1ad20174138412b81a6168c0188465082a0d5c330869101931c04497400d8192003206fc12b04ea08e2064c10906da032206ec71709061eba065c0dd01960222035c12902fd003603580df0212011400643d593ca04aa1e7c52b0e7211ec39e43bd9ad608ec1d2409f813e113420440e18b220382182c461060902361dd808c83f713540fd43bb899a1002174c2e912b10eae1fd8666826704cc46e43838c8a2522064c0c90c150dfe14c812a8173053c05c43778e22243a19bc49912150c2e1328618845b277423f899681c30abc07089a10eb106f60de81790b0a163c30e83930d4506fe3cf81bf0c8608b41de41bf837e08b446a847711ad0c2623f868e837f19dc4c141bd837a06fc168c3e508610aee0f5822685371d6415d41bf8c2606f631b82c3083d053e1ba836501c202566b587fa81231b142eb84ad09810186041868d079e160c048403180620a6c28e80a1056600c403080950536147406c80eb014f24bc24088f4812b0184018829b0a461474050845f012a06f437580d31b461a340bd814e812b0b0c06c87cf01d611ec3e14061812a00c40304095812a00c414d851d07410256053803105360b4423581bf01290b4628e80a10a350af623581bf82f6185a053c29b0062145c28e893a806300c405386910379029e01880a706e61b4418481b9057900c60df80a10b7617dc01881bf0142142a0dfc0a70612018c0188179037d029e14d8517014e0b4206dc86308fe216a053c1c30536148c1ff4031806206f406d8377014e0f5427280a108d605ec02e830b01861b14353833686ef00c414d851705a3028432240db89d200c606681c3006103361b988e50172114406683fb1ae900c601882d107560c940bd80d102ae036c27288ab00f90b46018809507550a6e018857f05a20a6c0188637060f1bcc49a42d1853600c40de81bf083e0b4215dc855002e1792135c5d70bb209aa14dc29b060e)))) (q (q (ReplayFast.packedGroup 6 0x56e2ae85a70bd2124c2a4832902b6068c24f86291342007407887d905e1080606d80a1085a16ec2fa8779088a06b4232836f01d636dc02c86290b0616441ac815b01f60a1c17a41ad8b7604762df86e50d76136c046811d07521bd41a1411d8a76034c193868d0cca0dd41b2858d07fa35ac10081ac81b70e5c126811d0142036c363424d8c26047608e86eb04a9047608e808c80a303d4126899100a10a4e2878303071109ce23f86b284cb088c24085f480bf1fcc067845d01ea01441c8805e81b710b417785bf0dca1ba435d860504ca036c139819108fe067c1ea886684cb1b9435d86e304ca11fc4988913098606441f882c10bf9099637486050dca1aec483826512150a46242844311dd09ce42e885b04cb09940c8426380ba098c3918279043d098e2db80230fe60adc2194255864e017434684650cca0dd41b2858d0b220ff439489bd03ce067410f83bd04c609ca08ec54706de017423280eb081a0164063858d0b220dec4de81e7023a087c12a8694851f24642228932851b0174182427388ca034c139426d920211dc4814267834608cc120801c840314ec100872504ae0d4c299424d8036156a11fc24d0d3504ae2dd826d0046099c0958301047d04ae130812a84db16ec29a826108ee1a0a130c3e5011906260fe818884b334e427e8cce849b0904358412b8256120c23b873c829f0a1c0a74123824621ea125c1e70d0d058e0b1835e845b08b415c424384ce08fe23e87ac847b234c4204231898618ec31f8509032106860f686fa828332ec6488ba102820682115c4d91375079626a81e480b30fec115404980920162030c46500c108b63b688a2844716ac47e420187821d22065c54f0402088c06584ee84470dcc2a742158ef211142fa4201899e10c20f5c7b30606212208ec1e70239032e2c680cb0825079615a89e282c318f4181816083c70fe422985b701ea12a2080c2410201070e2f0815702f617c20e0c1f113c606fe13f871283771ea4180887c83631c9401e80cc835b08f41c7410982121ee20c1c0450d1505de2ec82cc821304244a9413b804622c208fc0c501aa0072084c28d102503ce077877b08f61da2077c48908fa259a05ec47b125502ae01181f508d222b201cc537007207d2051c0310f71015e11f82a280870dcc24740238046010c411808d07ca196a021c023006b36b401a4027918224e2012c2790db5008e01183eb0359008e055831d06720c8c19282bf03ee009c02e8183035a06ac2358025022a044402580430062158c0b5895516862ef462c80230146015c3048ddd017a04ec12c8b90808702ac0d6805d004a047c0e180270bbe05dc0d881c101e60f940774025815606b40d5805d0306009c18e833906460c942ef82bf03ee0b2402180c500f20424018856302d625545a18cb317220094125824d19f209d468b41ad81560c9402e8613023f036408f846507fd060e02e802703d6089c13d85ea82a30d1c1e5838081e71e64004852c804f02ac192826100ba060c079856301560c7419c803112aa05ac6988b43004e079425781f708d6015c6a4860d0c36101c22540f380ba02ac0c181ad05920b1c0f285d30b3611ac08880f30b72080426b835881e711ac2ef81c101e61b740048151075906b60bb805d0156177c06280d50211060e05581ad037e060c01881e5064a065e1f28196835b017405581e50376174c2cd81ad058e11ac08881e3075a089c1c2834883cb02ac0f28183064a184a100c8730b2505de0bb82ce83cb017405582c904510426004810883c713442ef878a837f02ac0ddc2c900ba06b60f5822482131e2c0848215043d05de05585df0b1e1e2c0bb82150441060e4d78412819b01f439240ab819a0af4055417784f60802084c27b050a087a066c0ab0dc202ac30e80ab019a18dc30f40cd87da0d8c0c083ed034602ac08481bb030606b41dd833915c235340668177094e352a066c39108b6033414741bb815604240c083ed0346060c0d680ab03020fb40d1803112aa060c0dd81e30212068c01889550776116c12181e502ee129c0df8d0a83cb11bc6b241ad82ba11fc0f284b9035a08b2066c3cd019905760ae84b5097d06ee0dd837e83c710fc0d4c9730b15060e0558181030503360668178832713e427b8cc6819b16440664183832605e20c0c05d04f622fa0b3c91f10fe0cb445e415d9336128c4cb40e581ca059a0a8c34d0a59009601280570c1217fc0d481810306334413e8cf88157088c148815102ba06ac01880aa82a309b40a8829b09ae08c2055c0ab12f611f43b9403583c600d2148c2230862057623080d902b9088e130822284db0704136426180ba11bc22d89e8845308a413b82248447088c13080310d7d09861488261038206c40a8823109ae2152148c2230c21098616582d301aa088c35f858f006218440a882318a7214b2111c0d908ca05720f0c39504f615c205ccd6b017106f669e8cf70a4e35220aec15d059906b62a889d483270e4c4714177813e05dc07285110aca1582072c0e5138e12344d8417782ce14440f0416781ca27620afcce303fa349a0a8c3bf0535053e004852e821b04340fe82031671043659782111981038607082dd05b2304a070c1931995029e70487a0813f027c05340cd8b1e0d52055c48708f21dea053c9a913be125c2b4409f8e06) (q (ReplayFast.packedGroup 6 0x10c01a800d0626017c01f8223090a243202fc3e50019010e01a80c7001900d6021800d006a049404a4043801a00d41898043032e0174235817b010a0242021c035024a003201ac00d000206ac4a0400d801a010c46f85f504e6010c00688df000202f401a822308f6157a028c45d00a21f44065405186e2150c2db80f508ba0a543e884f08087003446f8001128217d432c847f0dad00d6232869106e6150c08d80eb00d2049c75683d70ade1194075840d06d2035c389818d029d0036030800d008602ea006c00d000224ba006c397001a00d4238805f0c25003601a800d0086066a006c00d006a001c23f8043060e014447f40078b2e16d436c84e50d2607b42648689000e032a028c4450142124c11a855100860f8201ac001090612041d087550dd623d2006c00d11be24da006c08b00a200d429e8657001a021a045c8df006a010c356405180a201860438061001b02b40be4007801a0bcc17b8007016605b2028c035086a00d402188df0116014403a86be811700d402188df01160dc43d2405182d611fc0288999103625bc4c788d9132a169c364850c8087119427080431b7e1b6414f84c903660d2a05ec7b10606211a01ac8df1282000605e803511be00046d683e501e502f646f8001006a36b432c4083830616d412982f303a60a1c0fd403591be00d400080c30192020c48683e5090a088a041c6eb017a088a01fc03f010503260618001006a031e46f875d07ca122411140c391be0004356803511be17d406184810dd6088a061c03511be17d40008652817319ec42440538a3e16942a882310daa15ac1048188809b0aac02680d902ed01464f0847f133900d602883eb00020cec02883131292254c01a890d12ae0cbc1ad8052812b0d74064405387ca23f2028c8df006a00043564035806a02e402e809501ae0144029409588c21fec20a83fd07f60dd44de8095075d02e601a83e5006a000418980f300b300fc05c808280a306bc08b403580a2119402e80eb06de019402c803506b10146342800100a2193a01ac0c701ae00d2028c0c30cca0ff42c4858301a6119402e805106c21c4a061c665012a35ac1ba868c812b079c0df83a4801b07b43124001800220ac04a83e5000200342138001001a030c064c1e904c5030e02f80008177190413640ad81ea16dc3f9845d0186033c00e80ad072210e204ac001001a153a030c2b504950036050822d03c500060068001012a0f940304095800203240064001801a0f940008095084d000604a800d0002028419d83e501760f7442240bb885a0bbc2df86e50d7602ec0c88437120d02ee0d3879e812b000405d800d014216ec26e809503a21de423280eb06de01640668359104a04140a0844507ca17d2066c00d08ca36dc2c18369056a000404a84dd03a207c40f2827f05e5025600080bb001a028426e846501d60dbc02e836900b236dc06b82b503ce0fbc2c68713012a10b413c8079043e067c0c680cd0d2a177c15183e501ba0a3c26282df0d7219a4403865e81bb097433a40cd850e08ca04ac095034102ee375800c8173034c230817b139600fc1b484150b1a0a2c0ab83d1089e0904090403580ba00d2006c00d0a9d00d62da81ed0852238413d8506801b00340008035011a020e0bd80d308920c1201ac00d007e0232006c001006a008c006865a806b16ec01a808d0d1a0dd4029826508ca01740f38083043d00d623280350bbe000426e80a1033e074404a8127085a075c00b81e7031a191c346866506420d5c1f7871309ce18b437485bf029e0a3c06e866b054e1f22041c08304f21c4a01ac0350b76000405084dd012a02340d080d30d1a19942fa877906ae0dd42c883fd1ad616842228661019a07c411583a8812b0cec0e840358b7600040508095033e023401a868d0bea1de40f58357088a058a04ac465000202842dd8095197600d410a409588ca000426e81d100ba0254088811505c605f434681270362215c1b28075047e079c1b0409581a6191a01ac08d01a61a34332836506ea16342c883fd1ad603340f3819d020201d2000c001006a02540008323023206d438a804101710256000871501b201866d6861280a3166420a82eb12c1011e232836f06d20d640c580508003000405d80df07ca037c2358047000216ec11184850d660234193817b0d1a034c182810f06ea0a2c04a806105da08ec10540df808e02843bc85a10b7617d422285bf0dc61aa400080df084e11946db83c707de0dec0f88457068a1f5206fc04701421de42d085bb0bea111408e4047800216d40f682b70db226f40d0400181b6000402383e5000216ec11184850d661a341d3830481b701740f480778532089a028c40d08ea1052023c2610003011c03b8da301b6136c26e800108ba0142000c547047209fc00040db80ee017c023400180020ed4391404780ee0234032817d008d01de06d842700ee16ec06d85f50ef21114050842d0b7e1b8c3548d6f0aba17a42498329093e199203bc0db0526028406d85bb0bea1de4222842d0b7e058403b86e30d5235bc06f83a90aba169c2aa81ea81bf15040ad40778b76036c2fa8779088a10b405084dd035a151c0d2832700ee109c2cc80d302aa037c2368dbd0385069621680db0b7617d43bc8445034a080414941a5814216fc37286bb0b760ea426284830349) (ReplayFast.packedGroup 6 0x46040867b01020ee4143881d0056004a006c00d103a0204015801101f619ec1438013802e007c009855100520bf44434017903a00ac00e87b30aa2339461882dd0f2d0046008800d103a020419c830d00560a1c019801d04fe09e433d8017007715443d94033850e00ac009801f103a02042a8802905fa170c4434029903a007c2a880810b86212200fc4bb1099005e6728c931a1234a400b809d030a2094122808e803b12ec3c9401799ca324c5e38ba31a1234a409f802900d9004e13c801280230204008801e802733940fe8d2880230ce4008831f001a09fc13c80ff020a0204009854504de162c0a28581016e01c2009c00d04fe004413c801306720204020831f020a00740a2826f0bae35f2008c00d04fe09e4009828701020ce4008803303a21e84412807d08060e2c0bd801702fd00ce26585c500ea007a009c033006e09a43d080118f121fd417e87f8801b020419c802b04fe0a1c13c810d002600ec006803d002209c409e83110bae17640be80550f1201d4265852f03a2163c3d081471b210156039826e807b00ec009827904fe020419c85cd007a0c7c02081d50a8a015404a853102f9015613c803d06720c7c13f8013010200ec02081d50a8a09bc015810d001a0444208864b08b60ba2020c31f04d209ac1e48d9d08221614325403d867209fc13c802b021a004c01d8287039e1e243d0807900fa100c0bd806b002f068c03a400d8102005c00681cf014e1e22006c5cd063e00340ea8269079221ba006c54504de0524437817d0bda003201dc08108b605d200bc041007609a40594013802e0204050817504e235f400d80130bb217b40bf814302f900ae141803d005609dc056827d00aa0a943c4826b1af9015605680c100f60152059c7a10f1101ee01e8277015a09f40ca820b067a1e2400980790f41015601585c303e900f601585c308d100ae056827d0d6a0a0c20580c100f6062c234827700560a1427a8d13167e352404d803d0646071c45a885500621f9c00c87ef037a15643cc834d1a5e015469a403d815a09f435a82830816030403d82771a2611a467b878904922e3c01e807d09ca0d0203dc6b50c3202b413e82830816030413b82a50f120c8c13483d900f60b4a056c277015a02cc05e820f0412349a05ec02b1952084c65d40b39672084c5a940ad8422085c13b8d268143116c040409984f6234204bc0010bee008c0dd409581d20eec1b8812e80df01bc1438098812700041404091800217da007c00f012d022e00082b28113000411e891c810f03b4073400781b2001c37e40858836108461740078b22160c00382cc810700042f7408180021ad2030c205042e2caa02fccd7083a2fca013c441004d0146000812a809b0004018404780020e0a01fc18d03ae008c215400d8b2e0032016c4670df21bfa00ec1990672063c0ea400f82d20532006c5430bc1001e2ec8d9c800b005c00881d68003000441580068003001c0068001000a007432a800f0fc609e43a98634801f00342da80050992001c155859b00021b3c32a81b9043a07cc3b54005800e00046d6800501b20fac0164005800e003400082ab059a07cc2da82f304f20f6a000c00f000e008c000801d054200342da8dad000a173c2e985c1023200fc01585570212028425b403f8b6a0aac31282f301f635c40ec4005801e000400685b5000e0aac2cd8207007e047c002822e807f132415581b90381003e00382ab059a177c00082cf001a16d419a836703e610ba000c007000203646d6802d000e36b41304001800e0aac0118715059e209c6d68001001a16d4007803f005a0134179828709da11ac15080370f62011c086404d83e6003201fc00700461c5415582cf01060032007c67b001b001c6d6800f001a10c2007c00d07ca184a006c00d01b2001a006c007001a0aac16781b9039a003c01f82d0808712243ae40358fca153426f400f800e003415582cd0bbe05f40078581006a042c2754035800e0034155800f0b020b3c0dc82cd0bbe03c42ba400f800e003415582cd0bbe0b3c0e681b9001e0d9c352401d8646072408c400d801a0fac0008755090624ba006c0070002003438a80d9067d0036003800d003a008c00082a10a2a0b54021846b006a057c023c0931281010e00082d50046010c1fa834100560114235835880870004011880b054214544cf802d006a1f7413e824707ca020201ac721090e1f1a016c00105a900760038023000202fc1fa80470ba1003600383130002013416a4007801a007418980070002010c01a800d003a0c4c02882230002010c1b9848500590146006801d06260004021800706e200d2021c0bd1281007600688df0bea11dc00e40358a8a072c279402d8d66243200ec55f1255003e3a2801d01e20fdc15b400d81b6001e0008035000e003402880bc801b0e1c003c035000e000405e805f0b56003434884bc801b017c0464007801a0fac02f800d08d601740fb80350142010c2cb8007024a032c25b81c50366018409a817b080a044c36282f701120cc42eb8537075a13043f5834f091607a40b682270512003c19b856d0da635bc148890f02ba0eda007cba116a632446a78d47005a003a030c00d0086017c09284308087017c006800111ea010c14684851209010e00088f50002172a01fc461075e35ac1b6840c806b))) (q (q (ReplayFast.packedGroup 6 0x36007891702b2064c12c400b80121ea4011807d0121002600680090002008405581ef0016163c269811f0599002e00d8301004200ac4ab85a903ee0004004827d001a0a0c03a82850156004401384cb046622d401b88fd0eba12040058936804f067c205895512ae254c013894f0392250428f88b88023006c1808021005601d400482850002003413e828308160044169861901aa1d7401b81b7004d00de11980ee80570024000800d004219ec055402183ee0004004827d001a0a0c205859b00ea006c18085df0ba60c8c01085910b0a2064142802a8043003419185d90bbe07dc000800904fa0a0c205807500360c0401081f5050a22cc6cf8026805722cc33d802792a6255c4aa88cb1026077c4a74021801a0c8c2ec81f70002002413e82830816004400d830103160b3c06c802105b625541bb87ff0786059c01b806701fa00ac0d58026806f003419183251ae10086004818b001a0c8c19282830022008401b8d7105c100de0068323064a006c18088130e4e120c0d5880880430044004827d19da082464f401184ee0022006c01b00f221442d48075109a0c04427800903b607dc000867b109214640298847007201ac425400980ea006c0fb8009040a07f416c800d00220a8468a4011801208140fc801b05b2003400882dd03fa07dc000802104be302c07d803700d204c419c4037801208140fe801b05ba008460581f905b2004412f803703ba0c0400080f708b6016c4a4402180ea00340fb82a0801b006c00482d903f2081400680118fba09e4658400d8036002416c81fd040a0034128827f1a29003600d800905ba0b640ee807903ee0034040884908b606ac2e18851108221142338425107d003600d800905ba07f4102800106460034008819904be03ec605400d8646006c00482d903fa081403a8301010e00ec68a80fb059a040c13d85850b1e35340b981650b1605aa004c009009e097c13c8009009e203412f81f700ea0a84128801b060201e4000803b001a213c3038954801b0024027801b042e021c0fb825f00ea0a84406807908b606ac045800c801301e40fb80430012020422d81ab001b214442088450926129c673400980862cc403a801b060207dc0008021010e2fec19c8279055a04c42bc8cc5050e05e40828107001a33ac63b800908b606ac25582e719cd002606280d503ee254c4ab810900121a8421d40218042010c598801b0602000407d81ff0262116c19c8955199d00860218b3100360c040008c4500c603fc07d8c7702622ecc19c8137199e255401081030351018e021801b0002021c19c831d055a192a02dc45d0d9a0e541e28428808701ec036801b060201d403c81f7109e254c28f85190126252402d84e500c623f40bc804280db01d403c808d042606ac22d8075003607dc000846f0cf6162c6be85850bb20b3407d8105001a020c00884ab00da0c62041c07517e231c42d782e7198501ee00d880d04be01ec01d82db162a020c03a807903ee0a84045808d909a146405c408b84b600040da81c708b61f6c42a408380f600ec0fb825f101a01d400d830100f20004150884f016a255203dc27904bd01d61f582d700360c0449b847700e9004600883388037020c00d807b00a20c9406886e100e211ac1454083800211bc03d800703ee06ac22d8d7d0b1617642c282cd0832003203dc079000201ec41b867b08de20cc1dc8839106a014c418804900fb06ac05d407b83ee020a03cc07900f612bc17e8001111e00043c6867b08de221c22d83b908e6222c0298519110a3584024841880f70afc0fb81ab006501e60fb804080eb0004440830112561c1417e88430b0a16040bc875100ea248c473848911e101d6180892b0b5a2494496805305ae24a2039c4f50a4901be156806e80e302ec000812b0c6e16ec01a84770079012e045804b10d501966d18065011901b604f851901c901ae2a584c709fe18fc36a88ae80ab0c9c02a40618002048a02bc0010be5012e000849a8083000435e403d800227ba01dc0611682080c667403580021a0a019c7af00022194441400788ce001a014c05d0101007e00089b8803b16542cd80808017034430c832502f60e74005401b8002223200bc0011389004e00d801503ad0036068800d0e2e0364207400d801a00ac0148013003a03e400f4013805600340148017002603440b7810d004200cc597820d19363a440898b7b009604e4621403385b2080c4388275166a0c3c58e804b022500a6006802b01f6007e07080d901a2140a00ecc7504062c8200bcccb04062cfa009c131001a10f405482ad02f204b2006c02b06720034008801302be084c1028cc0801315442a68757128a0024133848911ed004e3dd8339001a0ab4009831d02f202ba009c00d06720ab40bc8131063a00ac143801d002e015c0188797002600d433d87b8802f007419c800d055a005c143817902620044186802b1ae2007c014812b02121e6c66082dd181100a633d803b0f6d007e6728d091a52004c10d8ba2803b003419c82ad02f2007200bc00d06720ab40bc8017003b0ee412140178672003409880c5002e007405140178672003409880c5002219ec1438017006a00764bb813a802f00ac6728c3105f634a2009cce505ba30c2008c2750c0d003619c808107720034190801108b60ce417481ff0c95) (ReplayFast.packedGroup 5 0x6000801a801700741f64009803a000e011803c8003000c094802504fe0004014853b04f20a1c0224001804a09fc1948009007600840008279066600440058065002e00d41d8802b0a9a05c43648528801711e40054011803e17340088036804b009411b833c804b009400f4003803e05ec1908153003e000c012c2ad0049000e00f831b04ae000c012c0250059007e0048041006217c400f404580aa01fa01dc009012a11ec01a401b803600ea007c00f008e0114127404789ee0212007c00f049e10746aa404580be107427c8d528083189c00e8040806311ec23b80308087120401c4017802e1252020c0170d3100f600b890c8077005c0794039802e24da01bc01712a500d600b88fc8063005c4b6402d802e213a015c01712ad00a600b894e804f11dc0044017805200040388031025611ac00b806f01a2009a00bc001025601c42dd808100ba0c1400b402980a201c42dd8059002f025c1f28485002d009e192828a804b0afc0208023051a0242011c4790011008604980230095004600883f2803f00441c6401d803a118c37c8350803b1bac00dc3e500a2196200bc5bb003e008c0304009802e006c02480090175006e49680170036248c00e814b124a061c1f5848b0de224a200ec017003600b405d401b8036002600481ab0079006e49084830ea1005e01e8009804600243d64011802216542cd80288023005c00885d50b2a176c2cd869f0101005e00b80110b2a166c1958080802f005c00d8599075a11ac05d401b8012006c00b8a0900222b0c04d8ef30c1e188400e839f118e089c57182850b7a2bac2b38073004d005e02280250b2e15ec2ca85db0b3600ac29680170096011c0268511004100ae00e8011057500962cb859902a1006e00e83570b2a166c012801b07ca00d403885950b36166404885970096005c008822700562c34288894905f218ac044839f08822c12015c5950b36166404880170022009c17c862b01120e7c2208ac90ace2c0a013c57b0b2a176c13e852f02d5009600888be8037165c2ca85990b36012c048835b003d00462bd85770afa176c00882790f1609dc00d401180220fac2bd85770afa17742ca85db04f209ec3c5827704ea02640134011804a0044015402580e21654008857d0bba12ac000827915b200944aa402b8b2a166c01a85950b3602242498056802300442bd81e0804f0bcc18a895502d62b7a010c5950ac605ac5864011804e00ac2ca859b004225240088057002e154413d8b0c805716542cd8021129200442888016804f165c2ca859b009500862bd804d0bb61e2a00dc2f3006100462ca859b053a0202007c41b0149)) (q (ReplayFast.packedGroup 3 0x160c0801b0b0a00442ec80210002003c0028315062e09f40ff800904ea0882004c991007d00160108001003e003c0018007000a09dc2528009001a0e6402e80130449002600380ff001203da002c0210002003c003832b000a03dc003800f1322075c0c58db0801f006c011801f0b02239c1f6400d867200343ef8167001e0eca000c6790001008e1dc800080431bdc000401f8b8a000200ec46f0001006e2c58000802f116c0004009800a08a2003c0010012001c05d40119afa0002004c1ab0001000e2e180018036000c0048001002e0042004c009006a010c00d80590005005e069846102660a5a008c0270071) (ReplayFast.packedGroup 2 0x1d000e000400f8027006500060108017000201740ba4001803e008c00580210046000c00f8001000a0174003800910c20e6c1ac83ed0032005401780e304e1002600f802307da001402e83ad07a600442eb85d90dde01dc10c82c4800b006c2c080110bae008400f8181000a0ce413f80b102f9))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26768 : (runProg 6 (evenMask 217) (s26768,get4 s26768 0) p26768).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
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
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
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
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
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
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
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
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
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
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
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
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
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
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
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
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h46 h64 h69 h76 h87 h96 h100 h104 h109 h116 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u12 := (R u76 Z546 76)
  have u23 := (R u87 Z1129 87)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have good : Claims4 f s26768 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5227 u109 109),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z977,Z5980,Z977,Z977⟩,⟨(R u121 Z2125 121),Z7234,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3326⟩,⟨⟨(R Z298 u69 69),(R (R (R Z5435 u32 32) u96 96) u109 109),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u87 (R u71 Z1171 71) 87),Z6324,(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z7443,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3594⟩,⟨⟨(R u76 Z579 76),(R (R (R Z5609 u32 32) u96 96) u109 109),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u28 Z1403 28),Z6692,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2655,Z7675,Z2655,Z2655⟩,(R (R Z4319 u32 32) u96 96)⟩,⟨⟨(R u1 Z814 1),Z5769,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1763,(R Z6980 u116 116),Z1763,Z1763⟩,(R u121 Z2955 121),Z5038⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5290 u109 109),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1018 u92 92) u116 116),Z6052,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z2207,Z7274,Z2207,Z2207⟩,Z3386⟩,⟨⟨(R u1 Z389 1),(R Z5482 u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1234 u72 72) u96 96),Z6426,(R (R Z1234 u72 72) u96 96),(R (R Z1234 u72 72) u96 96)⟩,⟨Z2426,Z7506,Z2426,Z2426⟩,Z3651⟩,⟨⟨Z620,(R (R (R Z5625 u32 32) u96 96) u109 109),Z620,Z620⟩,⟨(R u126 Z1536 126),Z6789,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2681,(R Z7721 u116 116),Z2681,Z2681⟩,Z4915⟩,⟨⟨Z875,(R Z5791 u109 109),Z875,Z875⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z7032 u116 116),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,(R u57 Z3021 57),Z5110⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5343 u32 32) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1067,Z6160,Z1067,Z1067⟩,⟨Z2243,Z7326,Z2243,Z2243⟩,Z3447⟩,⟨⟨(R Z464 u12 12),(R (R Z5514 u32 32) u96 96),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u28 Z1290 28),Z6500,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R Z2503 u110 110),Z7584,(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3784⟩,⟨⟨(R u46 Z667 46),(R (R Z5641 u32 32) u96 96),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u1 Z1672 1),(R Z6854 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2813 126),(R Z7785 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4960⟩,⟨⟨Z904,(R (R Z5827 u109 109) u127 127),Z904,Z904⟩,⟨(R (R (R Z1919 u69 69) u103 103) u109 109),(R Z7161 u116 116),(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R (R Z1919 u69 69) u103 103) u109 109)⟩,(R Z3118 u116 116),Z5141⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5393 u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1116,Z6248,Z1116,Z1116⟩,⟨(R u76 Z2281 76),Z7384,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3519⟩,⟨⟨Z486,(R (R Z5565 u109 109) u127 127),Z486,Z486⟩,⟨(R u28 Z1351 28),Z6600,(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7622,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3854⟩,⟨⟨(R u7 Z716 7),Z5715,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1736 u36 36),Z6913,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u87 Z2858 87),(R Z7849 u116 116),(R u87 Z2858 87),(R u87 Z2858 87)⟩,Z5002⟩,⟨⟨(R Z940 u23 23),(R Z5852 u127 127),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u7 Z1996 7),Z7195,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 (R Z3210 u110 110) 126),Z5184⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5240 u32 32) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u28 Z981 28),Z5998,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u46 Z2149 46),Z7244,(R u46 Z2149 46),(R u46 Z2149 46)⟩,Z3352⟩,⟨⟨(R u7 Z306 7),(R (R Z5439 u32 32) u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1182,Z6352,Z1182,Z1182⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z7472 u116 116),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3609⟩,⟨⟨(R u76 Z590 76),(R (R Z5613 u32 32) u96 96),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R (R u28 (R Z1419 u12 12) 28) u32 32),(R Z6704 u116 116),(R (R u28 (R Z1419 u12 12) 28) u32 32),(R (R u28 (R Z1419 u12 12) 28) u32 32)⟩,⟨(R Z2662 u116 116),Z7684,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z4603⟩,⟨⟨(R u1 Z830 1),(R Z5773 u127 127),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1787 u36 36),(R Z6990 u116 116),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u121 Z2959 121),(R (R Z5060 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5306 u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1022 u92 92) u116 116),Z6076,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨Z2220,(R Z7281 u116 116),Z2220,Z2220⟩,Z3413⟩,⟨⟨(R u65 Z418 65),Z5488,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1248 57),(R Z6444 u116 116),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),Z7518,(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127)⟩,Z3716⟩,⟨⟨Z631,(R (R (R Z5629 u32 32) u96 96) u109 109),Z631,Z631⟩,⟨Z1553,Z6807,Z1553,Z1553⟩,⟨(R (R Z2740 u54 54) u61 61),Z7729,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4931⟩,⟨⟨Z885,Z5799,Z885,Z885⟩,⟨(R u100 Z1859 100),Z7062,(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u57 Z3031 57),(R (R Z5117 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5347 u32 32) u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1079,Z6180,Z1079,Z1079⟩,⟨(R (R Z2266 u12 12) u36 36),Z7347,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,Z3471⟩,⟨⟨Z472,(R (R Z5518 u32 32) u96 96),Z472,Z472⟩,⟨Z1331,Z6518,Z1331,Z1331⟩,⟨(R u121 Z2535 121),Z7599,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3803⟩,⟨⟨Z689,(R (R Z5645 u32 32) u96 96),Z689,Z689⟩,⟨(R u65 Z1694 65),Z6865,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2825,Z7793,Z2825,Z2825⟩,Z4972⟩,⟨⟨Z908,(R Z5832 u109 109),Z908,Z908⟩,⟨Z1924,(R Z7172 u116 116),Z1924,Z1924⟩,(R (R Z3123 u92 92) u116 116),Z5155⟩⟩,⟨⟨⟨Z259,Z5404,Z259,Z259⟩,⟨Z1123,Z6268,Z1123,Z1123⟩,⟨(R u100 Z2285 100),Z7392,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3531⟩,⟨⟨(R Z515 u12 12),Z5581,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1379,(R Z6622 u116 116),Z1379,Z1379⟩,⟨Z2605,Z7631,Z2605,Z2605⟩,Z3862⟩,⟨⟨(R u7 Z723 7),Z5732,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1743,Z6926,Z1743,Z1743⟩,(R (R (R Z2899 u40 40) u54 54) u64 64),Z5010⟩,⟨⟨(R u87 Z948 87),Z5863,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u104 Z2070 104),Z7203,(R u104 Z2070 104),(R u104 Z2070 104)⟩,(R (R Z3234 u61 61) u64 64),(R Z5189 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5244 u32 32) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u28 Z987 28),Z6020,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2186,Z7259,Z2186,Z2186⟩,Z3372⟩,⟨⟨(R (R u7 Z317 7) u23 23),Z5454,(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R (R Z1203 u23 23) u32 32),Z6376,(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨Z2404,(R Z7484 u116 116),Z2404,Z2404⟩,Z3627⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R (R (R Z5617 u32 32) u96 96) u109 109),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6725,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2667,Z7699,Z2667,Z2667⟩,Z4904⟩,⟨⟨(R u65 Z847 65),(R Z5782 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1793 100),Z7008,(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R u121 Z2963 121),(R (R Z5075 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5321,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1046 u23 23),Z6104,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2235,Z7289,Z2235,Z2235⟩,Z3425⟩,⟨⟨(R u65 Z427 65),Z5503,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1271 121),Z6464,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u46 Z2455 46),(R Z7537 u116 116),(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3754⟩,⟨⟨(R (R Z650 u69 69) u109 109),(R (R Z5633 u32 32) u96 96),(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R (R Z1574 u23 23) u32 32),(R Z6816 u116 116),(R (R Z1574 u23 23) u32 32),(R (R Z1574 u23 23) u32 32)⟩,⟨Z2769,Z7775,Z2769,Z2769⟩,(R Z4944 u109 109)⟩,⟨⟨Z892,(R Z5810 u127 127),Z892,Z892⟩,⟨Z1879,Z7101,Z1879,Z1879⟩,(R u121 Z3048 121),(R (R Z5121 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R Z5351 u32 32) u96 96) u127 127),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1103,Z6200,Z1103,Z1103⟩,⟨Z2271,Z7364,Z2271,Z2271⟩,Z3491⟩,⟨⟨(R u76 Z478 76),Z5535,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1339,Z6572,Z1339,Z1339⟩,⟨(R u121 Z2544 121),Z7604,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3825⟩,⟨⟨(R Z701 u110 110),(R (R (R Z5649 u32 32) u96 96) u127 127),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u65 Z1701 65),Z6878,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2830,(R Z7817 u116 116),Z2830,Z2830⟩,(R (R (R Z4983 u32 32) u96 96) u109 109)⟩,⟨⟨Z912,Z5838,Z912,Z912⟩,⟨Z1957,Z7184,Z1957,Z1957⟩,(R u126 Z3197 126),(R Z5167 u109 109)⟩⟩,⟨⟨⟨Z270,(R (R Z5418 u32 32) u96 96),Z270,Z270⟩,⟨Z1127,Z6284,Z1127,Z1127⟩,⟨(R u46 Z2299 46),Z7412,(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3548⟩,⟨⟨(R u76 Z522 76),(R (R (R Z5600 u32 32) u96 96) u109 109),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1388 u92 92),Z6640,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2611,Z7639,Z2611,Z2611⟩,Z3880⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R Z5761 u109 109),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R u100 Z1750 100),(R Z6944 u116 116),(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R u104 Z2924 104),Z5018⟩,⟨⟨Z958,Z5869,Z958,Z958⟩,⟨(R u57 Z2086 57),Z7216,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R Z3315 u96 96) u127 127),Z5193⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5267 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z997,Z6036,Z997,Z997⟩,⟨Z2193,Z7266,Z2193,Z2193⟩,Z3378⟩,⟨⟨(R u7 Z339 7),Z5467,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u87 Z1209 87),Z6404,(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2415,Z7495,Z2415,Z2415⟩,Z3644⟩,⟨⟨Z602,(R (R Z5621 u32 32) u96 96),Z602,Z602⟩,⟨Z1497,Z6760,Z1497,Z1497⟩,⟨Z2673,Z7706,Z2673,Z2673⟩,Z4910⟩,⟨⟨(R u65 Z854 65),Z5786,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1817 u67 67) u103 103),Z7024,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,(R u126 (R u121 Z2997 121) 126),Z5098⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5326 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z1053 87),Z6124,(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨Z2239,Z7303,Z2239,Z2239⟩,Z3441⟩,⟨⟨Z440,(R (R Z5510 u32 32) u96 96),Z440,Z440⟩,⟨(R u121 Z1279 121),Z6480,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2487,Z7561,Z2487,Z2487⟩,Z3775⟩,⟨⟨Z654,(R (R (R Z5637 u32 32) u96 96) u127 127),Z654,Z654⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),Z6835,(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨(R u126 Z2806 126),(R Z7780 u116 116),(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4955⟩,⟨⟨Z899,(R Z5819 u109 109),Z899,Z899⟩,⟨Z1894,Z7139,Z1894,Z1894⟩,(R Z3069 u127 127),(R (R Z5125 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z5375,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1110,Z6232,Z1110,Z1110⟩,⟨(R u76 Z2275 76),Z7369,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3503⟩,⟨⟨(R u76 Z482 76),Z5549,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u28 Z1346 28),Z6590,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u121 Z2551 121),Z7615,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3830⟩,⟨⟨(R u7 Z707 7),(R Z5709 u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1720,Z6903,Z1720,Z1720⟩,⟨Z2839,Z7831,Z2839,Z2839⟩,(R (R Z4987 u32 32) u96 96)⟩,⟨⟨Z916,(R Z5846 u127 127),Z916,Z916⟩,⟨(R u7 Z1990 7),Z7190,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z3203 126),Z5173⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z5430 u127 127),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u87 (R u71 Z1163 71) 87),Z6300,(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z7428,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3583⟩,⟨⟨(R u76 Z573 76),(R (R Z5604 u32 32) u96 96),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1392 u92 92),Z6660,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2620,Z7659,Z2620,Z2620⟩,Z3885⟩,⟨⟨(R (R Z784 u12 12) u32 32),(R Z5765 u109 109),(R (R Z784 u12 12) u32 32),(R (R Z784 u12 12) u32 32)⟩,⟨Z1755,Z6965,Z1755,Z1755⟩,(R u121 Z2950 121),(R Z5032 u109 109)⟩,⟨⟨(R u28 Z972 28),Z5960,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u121 Z2112 121),Z7224,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3320,(R (R Z5209 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5231,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u28 Z978 28),Z5984,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z2131 u109 109),(R Z7236 u116 116),(R Z2131 u109 109),(R Z2131 u109 109)⟩,Z3328⟩,⟨⟨(R u7 Z302 7),(R (R Z5436 u32 32) u96 96),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u87 (R u71 Z1172 71) 87),Z6328,(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z7455,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3595⟩,⟨⟨(R u76 Z581 76),(R (R Z5610 u32 32) u96 96),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u28 Z1409 28),(R Z6694 u116 116),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2659,(R Z7676 u116 116),Z2659,Z2659⟩,(R (R Z4369 u32 32) u96 96)⟩,⟨⟨(R u1 Z817 1),Z5770,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1765,Z6983,Z1765,Z1765⟩,(R u121 Z2956 121),Z5039⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5291 u109 109) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1019 u116 116),Z6056,(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨Z2210,(R Z7276 u116 116),Z2210,Z2210⟩,Z3388⟩,⟨⟨(R u1 Z392 1),(R Z5483 u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1235,Z6428,Z1235,Z1235⟩,⟨Z2427,Z7508,Z2427,Z2427⟩,Z3663⟩,⟨⟨Z621,(R (R (R Z5626 u32 32) u96 96) u109 109),Z621,Z621⟩,⟨(R u126 Z1544 126),Z6793,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2684,Z7722,Z2684,Z2684⟩,Z4917⟩,⟨⟨Z877,(R Z5793 u109 109),Z877,Z877⟩,⟨(R u100 Z1853 100),Z7033,(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R u57 Z3022 57),Z5111⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5344 u32 32) u96 96) u109 109),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1074 u69 69),Z6168,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2245,Z7328,Z2245,Z2245⟩,Z3465⟩,⟨⟨(R u76 Z467 76),(R (R Z5515 u32 32) u96 96),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u28 Z1302 28),Z6502,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u57 Z2509 57),Z7585,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3787⟩,⟨⟨Z679,(R (R (R Z5642 u32 32) u96 96) u127 127),Z679,Z679⟩,⟨Z1680,Z6855,Z1680,Z1680⟩,⟨(R u126 Z2815 126),Z7786,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z4966 u32 32) u96 96)⟩,⟨⟨Z905,(R Z5828 u109 109),Z905,Z905⟩,⟨(R (R (R Z1921 u69 69) u103 103) u109 109),Z7162,(R (R (R Z1921 u69 69) u103 103) u109 109),(R (R (R Z1921 u69 69) u103 103) u109 109)⟩,(R (R Z3119 u92 92) u116 116),Z5142⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5398,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1118,Z6252,Z1118,Z1118⟩,⟨(R u100 Z2282 100),Z7385,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3521⟩,⟨⟨Z491,Z5577,Z491,Z491⟩,⟨Z1352,Z6614,Z1352,Z1352⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7628 u116 116),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3858⟩,⟨⟨(R u7 Z719 7),(R Z5717 u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1739 100),Z6916,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R (R Z2872 u103 103) u127 127),Z7850,(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩,(R Z5004 u109 109)⟩,⟨⟨(R Z942 u23 23),Z5854,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u7 Z1997 7),Z7196,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3231,Z5185⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5241 u32 32) u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z982,Z6004,Z982,Z982⟩,⟨Z2151,(R Z7246 u116 116),Z2151,Z2151⟩,Z3353⟩,⟨⟨(R u7 Z308 7),(R (R Z5440 u32 32) u96 96),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1194,Z6356,Z1194,Z1194⟩,⟨Z2401,Z7476,Z2401,Z2401⟩,Z3610⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R (R Z5614 u32 32) u96 96),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R (R u28 (R Z1420 u12 12) 28) u32 32),Z6708,(R (R u28 (R Z1420 u12 12) 28) u32 32),(R (R u28 (R Z1420 u12 12) 28) u32 32)⟩,⟨(R Z2663 u116 116),Z7686,(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R Z4633 u109 109)⟩,⟨⟨(R u65 Z840 65),Z5779,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1788 u36 36),Z6991,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u121 Z2960 121),Z5069⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5308,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1023,Z6080,Z1023,Z1023⟩,⟨Z2230,Z7282,Z2230,Z2230⟩,Z3415⟩,⟨⟨(R u65 Z421 65),Z5499,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1265 121),Z6448,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),(R Z7520 u116 116),(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,Z3722⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R (R (R Z5630 u32 32) u96 96) u109 109),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1565,Z6809,Z1565,Z1565⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7732 u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R (R Z4939 u32 32) u96 96)⟩,⟨⟨Z887,Z5802,Z887,Z887⟩,⟨(R u104 (R u100 Z1862 100) 104),Z7064,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,(R u57 Z3032 57),(R (R Z5118 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5348 u32 32) u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1082,Z6184,Z1082,Z1082⟩,⟨(R (R Z2268 u12 12) u36 36),Z7349,(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,Z3472⟩,⟨⟨Z473,(R (R Z5519 u32 32) u96 96),Z473,Z473⟩,⟨(R Z1336 u92 92),Z6524,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R u121 Z2538 121),Z7601,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3805⟩,⟨⟨Z692,(R (R (R Z5646 u32 32) u96 96) u127 127),Z692,Z692⟩,⟨(R u65 Z1695 65),Z6870,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2826,Z7795,Z2826,Z2826⟩,Z4975⟩,⟨⟨Z909,(R (R Z5834 u109 109) u127 127),Z909,Z909⟩,⟨(R u104 Z1951 104),Z7173,(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R u126 (R u121 Z3155 121) 126),Z5159⟩⟩,⟨⟨⟨Z267,Z5406,Z267,Z267⟩,⟨Z1124,Z6270,Z1124,Z1124⟩,⟨(R u100 (R u76 Z2286 76) 100),(R Z7393 u116 116),(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,Z3545⟩,⟨⟨(R Z517 u12 12),(R Z5583 u127 127),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1381,Z6626,Z1381,Z1381⟩,⟨(R Z2607 u116 116),(R Z7632 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3866⟩,⟨⟨(R u7 Z725 7),Z5733,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1744,Z6928,Z1744,Z1744⟩,(R (R Z2900 u54 54) u64 64),Z5014⟩,⟨⟨(R u87 Z950 87),Z5864,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u104 (R u100 Z2073 100) 104),Z7204,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,(R u126 Z3301 126),Z5190⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5245 u32 32) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u28 Z988 28),(R Z6024 u116 116),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R Z2187 u110 110),Z7261,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3373⟩,⟨⟨(R u7 Z335 7),(R Z5456 u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1204 u23 23) u32 32),Z6380,(R (R Z1204 u23 23) u32 32),(R (R Z1204 u23 23) u32 32)⟩,⟨Z2407,Z7485,Z2407,Z2407⟩,Z3632⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R (R Z5618 u32 32) u96 96),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6742,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2668,Z7701,Z2668,Z2668⟩,Z4905⟩,⟨⟨(R u65 Z849 65),Z5783,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1794 100),Z7010,(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R u121 Z2964 121),Z5085⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5322,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1047 u23 23),Z6108,(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z2236,(R Z7292 u116 116),Z2236,Z2236⟩,Z3427⟩,⟨⟨(R u65 Z428 65),(R Z5505 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1274 121),Z6468,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2461,Z7538,Z2461,Z2461⟩,Z3756⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u109 109),(R (R Z5634 u32 32) u96 96),(R (R (R Z651 u69 69) u79 79) u109 109),(R (R (R Z651 u69 69) u79 79) u109 109)⟩,⟨(R (R Z1577 u23 23) u32 32),Z6823,(R (R Z1577 u23 23) u32 32),(R (R Z1577 u23 23) u32 32)⟩,⟨Z2770,Z7776,Z2770,Z2770⟩,Z4945⟩,⟨⟨Z894,(R Z5815 u127 127),Z894,Z894⟩,⟨Z1885,(R Z7105 u116 116),Z1885,Z1885⟩,(R u121 Z3058 121),(R (R Z5122 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z5363,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1104,Z6208,Z1104,Z1104⟩,⟨(R u76 Z2272 76),Z7366,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3498⟩,⟨⟨(R u76 Z479 76),Z5537,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1340 u92 92),Z6576,(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R u121 Z2547 121),Z7606,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3826⟩,⟨⟨(R Z702 u110 110),(R (R Z5650 u32 32) u96 96),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u65 Z1703 65),(R Z6879 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2831,(R Z7828 u116 116),Z2831,Z2831⟩,(R (R Z4984 u32 32) u96 96)⟩,⟨⟨Z913,(R Z5842 u127 127),Z913,Z913⟩,⟨(R u104 Z1963 104),Z7185,(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u126 Z3199 126),(R Z5168 u109 109)⟩⟩,⟨⟨⟨Z290,(R Z5423 u109 109),Z290,Z290⟩,⟨Z1128,(R Z6288 u116 116),Z1128,Z1128⟩,⟨(R u46 Z2304 46),Z7417,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3550⟩,⟨⟨(R u76 Z523 76),(R (R Z5601 u32 32) u96 96),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R Z1389 u92 92),Z6644,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2612 u116 116),(R Z7641 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3881⟩,⟨⟨(R Z780 u12 12),(R Z5762 u109 109),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u100 Z1752 100),Z6950,(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R Z2926 u116 116),Z5019⟩,⟨⟨(R u87 Z961 87),(R Z5871 u127 127),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u57 Z2091 57),Z7220,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3317,Z5194⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5275,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z999,Z6040,Z999,Z999⟩,⟨Z2194,Z7268,Z2194,Z2194⟩,Z3382⟩,⟨⟨(R u7 Z340 7),Z5476,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u87 Z1212 87),Z6408,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2417,Z7497,Z2417,Z2417⟩,Z3645⟩,⟨⟨Z609,(R (R Z5622 u32 32) u96 96),Z609,Z609⟩,⟨Z1498,Z6773,Z1498,Z1498⟩,⟨Z2675,Z7712,Z2675,Z2675⟩,Z4911⟩,⟨⟨(R u65 Z856 65),(R Z5787 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z7025 u116 116),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,(R u126 (R u121 Z2998 121) 126),Z5100⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5327 u32 32) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1054,Z6128,Z1054,Z1054⟩,⟨Z2240,(R Z7305 u116 116),Z2240,Z2240⟩,Z3443⟩,⟨⟨Z459,(R (R Z5511 u32 32) u96 96),Z459,Z459⟩,⟨(R u121 Z1280 121),Z6484,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u104 Z2488 104),(R Z7562 u116 116),(R u104 Z2488 104),(R u104 Z2488 104)⟩,Z3776⟩,⟨⟨Z657,(R (R Z5638 u32 32) u96 96),Z657,Z657⟩,⟨Z1659,(R Z6837 u116 116),Z1659,Z1659⟩,⟨(R u126 Z2807 126),Z7781,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4956⟩,⟨⟨Z901,(R Z5820 u109 109),Z901,Z901⟩,⟨Z1895,Z7141,Z1895,Z1895⟩,Z3071,(R (R (R Z5126 u32 32) u96 96) u127 127)⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z5377,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1113,Z6236,Z1113,Z1113⟩,⟨(R u100 Z2276 100),Z7371,(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3505⟩,⟨⟨Z483,(R Z5559 u109 109),Z483,Z483⟩,⟨(R u28 Z1347 28),Z6592,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2556,Z7619,Z2556,Z2556⟩,Z3833⟩,⟨⟨(R u7 Z710 7),Z5710,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1729,Z6905,Z1729,Z1729⟩,⟨Z2842,(R Z7832 u116 116),Z2842,Z2842⟩,(R (R Z4988 u32 32) u96 96)⟩,⟨⟨Z917,Z5847,Z917,Z917⟩,⟨(R u7 Z1992 7),Z7191,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z3204 126),Z5178⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z5432 u32 32) u96 96),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u87 (R u71 Z1165 71) 87),Z6304,(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z7438,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3585⟩,⟨⟨(R u76 Z574 76),(R (R Z5605 u32 32) u96 96),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1393,Z6664,Z1393,Z1393⟩,⟨Z2623,Z7661,Z2623,Z2623⟩,Z4197⟩,⟨⟨(R u76 Z797 76),(R Z5766 u109 109),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1756,Z6967,Z1756,Z1756⟩,(R u121 Z2951 121),(R Z5034 u109 109)⟩,⟨⟨Z973,Z5964,Z973,Z973⟩,⟨(R u121 Z2117 121),(R Z7225 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3322,Z5217⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5237 u32 32) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u28 Z979 28),Z5988,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z2136,Z7241,Z2136,Z2136⟩,Z3335⟩,⟨⟨(R u7 Z303 7),(R (R Z5437 u32 32) u96 96),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u87 (R u71 Z1174 71) 87),Z6340,(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z7462,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3606⟩,⟨⟨(R u76 Z583 76),(R (R Z5611 u32 32) u96 96),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R u28 (R Z1415 u12 12) 28) u32 32),Z6698,(R (R u28 (R Z1415 u12 12) 28) u32 32),(R (R u28 (R Z1415 u12 12) 28) u32 32)⟩,⟨(R Z2660 u116 116),Z7677,(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R (R Z4453 u32 32) u96 96)⟩,⟨⟨(R u1 Z823 1),Z5771,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1777,Z6986,Z1777,Z1777⟩,(R u121 Z2957 121),Z5040⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5303,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1020 u92 92) u116 116),Z6060,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨Z2212,Z7277,Z2212,Z2212⟩,Z3390⟩,⟨⟨(R u1 Z398 1),(R Z5484 u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1239 57),Z6436,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u109 109),(R Z7510 u116 116),(R (R (R Z2449 u79 79) u103 103) u109 109),(R (R (R Z2449 u79 79) u103 103) u109 109)⟩,Z3666⟩,⟨⟨Z623,(R (R (R Z5627 u32 32) u96 96) u109 109),Z623,Z623⟩,⟨(R u126 Z1545 126),Z6800,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2691 u36 36),Z7727,(R Z2691 u36 36),(R Z2691 u36 36)⟩,Z4921⟩,⟨⟨Z879,Z5796,Z879,Z879⟩,⟨(R u104 (R u100 Z1855 100) 104),(R Z7036 u116 116),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,(R u57 Z3029 57),(R Z5114 u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5345 u32 32) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1076,Z6172,Z1076,Z1076⟩,⟨Z2248,(R Z7330 u116 116),Z2248,Z2248⟩,Z3469⟩,⟨⟨(R u76 Z469 76),(R (R Z5516 u32 32) u96 96),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6508,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u57 Z2512 57),(R Z7586 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3793⟩,⟨⟨Z680,(R (R Z5643 u32 32) u96 96),Z680,Z680⟩,⟨(R u65 Z1689 65),Z6857,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2816 126),Z7791,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4968⟩,⟨⟨Z906,(R Z5829 u109 109),Z906,Z906⟩,⟨(R (R Z1922 u69 69) u109 109),Z7167,(R (R Z1922 u69 69) u109 109),(R (R Z1922 u69 69) u109 109)⟩,(R Z3120 u92 92),Z5150⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5399,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1119,Z6260,Z1119,Z1119⟩,⟨(R u100 (R u76 Z2283 76) 100),(R Z7386 u116 116),(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,Z3522⟩,⟨⟨Z493,Z5578,Z493,Z493⟩,⟨Z1358,Z6616,Z1358,Z1358⟩,⟨(R (R Z2585 u54 54) u58 58),Z7629,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3859⟩,⟨⟨(R u7 Z720 7),(R Z5725 u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1740 100),Z6920,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2878,(R Z7851 u116 116),Z2878,Z2878⟩,Z5005⟩,⟨⟨(R Z943 u23 23),Z5855,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u104 (R u100 Z2067 100) 104),(R Z7200 u116 116),(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,(R (R Z3232 u61 61) u64 64),Z5187⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5242 u32 32) u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u28 Z984 28),Z6006,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R Z2183 u110 110),Z7247,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3355⟩,⟨⟨(R u7 Z311 7),(R (R Z5441 u32 32) u96 96),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1195,Z6360,Z1195,Z1195⟩,⟨Z2402,(R Z7477 u116 116),Z2402,Z2402⟩,Z3611⟩,⟨⟨(R u76 Z594 76),(R (R Z5615 u32 32) u96 96),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1447,(R Z6710 u116 116),Z1447,Z1447⟩,⟨(R Z2664 u116 116),(R Z7687 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R Z4707 u127 127)⟩,⟨⟨(R u65 Z843 65),Z5780,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1790 u36 36),Z7003,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R u121 Z2961 121),Z5070⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5309 u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1032,Z6092,Z1032,Z1032⟩,⟨Z2233,Z7287,Z2233,Z2233⟩,Z3422⟩,⟨⟨(R u65 Z422 65),Z5500,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1268 121),Z6452,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),Z7533,(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127)⟩,Z3729⟩,⟨⟨(R (R (R Z647 u69 69) u79 79) u109 109),(R (R (R (R Z5631 u32 32) u96 96) u109 109) u127 127),(R (R (R Z647 u69 69) u79 79) u109 109),(R (R (R Z647 u69 69) u79 79) u109 109)⟩,⟨Z1566,Z6812,Z1566,Z1566⟩,⟨Z2766,Z7770,Z2766,Z2766⟩,Z4941⟩,⟨⟨Z888,(R Z5806 u127 127),Z888,Z888⟩,⟨(R (R u100 Z1868 100) u116 116),Z7076,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,(R u121 Z3046 121),(R (R (R Z5119 u32 32) u96 96) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5349 u32 32) u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1088,Z6188,Z1088,Z1088⟩,⟨Z2269,(R Z7351 u116 116),Z2269,Z2269⟩,Z3473⟩,⟨⟨Z476,(R (R (R Z5520 u32 32) u96 96) u127 127),Z476,Z476⟩,⟨(R Z1337 u92 92),(R Z6528 u116 116),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u121 Z2541 121),Z7602,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3821⟩,⟨⟨Z695,(R (R Z5647 u32 32) u96 96),Z695,Z695⟩,⟨(R u65 Z1698 65),Z6871,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2827,(R Z7796 u116 116),Z2827,Z2827⟩,(R (R Z4980 u32 32) u96 96)⟩,⟨⟨Z910,(R (R Z5836 u109 109) u127 127),Z910,Z910⟩,⟨(R u104 Z1953 104),Z7179,(R u104 Z1953 104),(R u104 Z1953 104)⟩,(R u126 (R u121 Z3157 121) 126),Z5160⟩⟩,⟨⟨⟨Z268,Z5408,Z268,Z268⟩,⟨Z1125,Z6272,Z1125,Z1125⟩,⟨(R u76 Z2287 76),(R Z7397 u116 116),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3546⟩,⟨⟨(R Z518 u12 12),(R (R Z5598 u32 32) u96 96),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1384,Z6628,Z1384,Z1384⟩,⟨(R Z2608 u116 116),Z7634,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3868⟩,⟨⟨Z728,Z5736,Z728,Z728⟩,⟨Z1746,(R Z6930 u116 116),Z1746,Z1746⟩,(R (R (R Z2904 u40 40) u54 54) u64 64),Z5015⟩,⟨⟨Z952,Z5866,Z952,Z952⟩,⟨(R u104 (R (R Z2080 u72 72) u103 103) 104),Z7209,(R u104 (R (R Z2080 u72 72) u103 103) 104),(R u104 (R (R Z2080 u72 72) u103 103) 104)⟩,(R u126 Z3302 126),(R Z5191 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5246 u32 32) u96 96) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z989,Z6028,Z989,Z989⟩,⟨(R Z2188 u110 110),Z7262,(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3375⟩,⟨⟨(R u7 Z336 7),Z5457,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1205 u23 23),Z6392,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2412,(R Z7488 u116 116),Z2412,Z2412⟩,Z3633⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R (R Z5619 u32 32) u96 96),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨Z1495,Z6751,Z1495,Z1495⟩,⟨Z2670,(R Z7703 u116 116),Z2670,Z2670⟩,Z4906⟩,⟨⟨(R u65 Z851 65),Z5784,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1799 100),Z7016,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u126 (R u121 Z2992 121) 126),Z5088⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5324,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1049 u23 23),Z6112,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z2237,Z7298,Z2237,Z2237⟩,Z3428⟩,⟨⟨(R u65 Z431 65),(R Z5507 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1276 121),Z6470,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u46 Z2467 46),Z7540,(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3757⟩,⟨⟨Z652,(R (R Z5635 u32 32) u96 96),Z652,Z652⟩,⟨(R (R Z1578 u23 23) u32 32),Z6825,(R (R Z1578 u23 23) u32 32),(R (R Z1578 u23 23) u32 32)⟩,⟨(R u126 Z2800 126),Z7778,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z4946⟩,⟨⟨Z895,(R Z5817 u109 109),Z895,Z895⟩,⟨Z1888,Z7112,Z1888,Z1888⟩,(R u121 Z3059 121),(R (R Z5123 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z5365 u109 109),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1105,Z6212,Z1105,Z1105⟩,⟨(R u100 Z2273 100),Z7367,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3500⟩,⟨⟨(R u76 Z480 76),(R Z5543 u109 109),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1341,Z6580,Z1341,Z1341⟩,⟨(R u121 Z2548 121),Z7612,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3828⟩,⟨⟨(R Z703 u110 110),(R (R (R Z5651 u32 32) u96 96) u127 127),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1706,Z6895,Z1706,Z1706⟩,⟨Z2836,Z7829,Z2836,Z2836⟩,(R (R Z4985 u32 32) u96 96)⟩,⟨⟨Z914,Z5843,Z914,Z914⟩,⟨(R u104 Z1966 104),(R Z7186 u116 116),(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R u126 Z3200 126),(R (R Z5171 u109 109) u127 127)⟩⟩,⟨⟨⟨Z291,Z5426,Z291,Z291⟩,⟨(R u87 (R u71 Z1158 71) 87),Z6292,(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨Z2310,Z7419,Z2310,Z2310⟩,Z3563⟩,⟨⟨(R u76 Z529 76),(R (R Z5602 u32 32) u96 96),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R Z1390 u92 92),(R Z6648 u116 116),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2613,Z7654,Z2613,Z2613⟩,Z3882⟩,⟨⟨(R Z782 u32 32),(R Z5763 u109 109),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u100 Z1753 100),Z6955,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5029 u109 109)⟩,⟨⟨(R Z967 u67 67),(R Z5872 u127 127),(R Z967 u67 67),(R Z967 u67 67)⟩,⟨(R u57 Z2093 57),Z7221,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3318,(R (R Z5195 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z5284 u127 127),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1008,Z6044,Z1008,Z1008⟩,⟨Z2196,(R Z7270 u116 116),Z2196,Z2196⟩,Z3384⟩,⟨⟨(R u7 Z342 7),Z5479,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u87 Z1215 87),Z6416,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2423,(R Z7499 u116 116),Z2423,Z2423⟩,Z3647⟩,⟨⟨Z611,(R (R Z5623 u32 32) u96 96),Z611,Z611⟩,⟨(R u126 Z1533 126),Z6775,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2677,Z7714,Z2677,Z2677⟩,(R Z4913 u109 109)⟩,⟨⟨Z859,(R Z5788 u127 127),Z859,Z859⟩,⟨(R u100 Z1848 100),Z7026,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u57 Z3019 57),(R (R Z5102 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5341 u32 32) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1056,Z6136,Z1056,Z1056⟩,⟨Z2241,Z7314,Z2241,Z2241⟩,Z3445⟩,⟨⟨(R Z461 u12 12),(R (R Z5512 u32 32) u96 96),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1282,(R Z6488 u116 116),Z1282,Z1282⟩,⟨(R u104 Z2489 104),Z7572,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3778⟩,⟨⟨(R u46 Z661 46),(R (R Z5639 u32 32) u96 96),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u1 Z1663 1),Z6850,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2809 126),Z7783,(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4958 u109 109)⟩,⟨⟨Z902,(R Z5821 u109 109),Z902,Z902⟩,⟨Z1897,Z7144,Z1897,Z1897⟩,(R u28 Z3091 28),Z5138⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),Z5379,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,⟨Z1114,Z6240,Z1114,Z1114⟩,⟨(R u100 (R u76 Z2277 76) 100),Z7377,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,Z3506⟩,⟨⟨Z484,(R Z5561 u109 109),Z484,Z484⟩,⟨(R u28 Z1349 28),(R Z6596 u116 116),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2560,Z7620,Z2560,Z2560⟩,Z3837⟩,⟨⟨(R u7 Z713 7),Z5711,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1734 u36 36),Z6906,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2848 u23 23),Z7837,(R Z2848 u23 23),(R Z2848 u23 23)⟩,(R (R Z4989 u32 32) u96 96)⟩,⟨⟨Z926,(R Z5849 u127 127),Z926,Z926⟩,⟨(R u7 Z1993 7),Z7193,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z3206 126),Z5180⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z5433 u32 32) u96 96),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u87 (R u71 Z1167 71) 87),Z6308,(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z7440,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3586⟩,⟨⟨(R u76 Z576 76),(R (R Z5606 u32 32) u96 96),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u28 Z1396 28),(R Z6668 u116 116),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2632,Z7667,Z2632,Z2632⟩,(R (R Z4201 u32 32) u96 96)⟩,⟨⟨(R (R (R Z808 u72 72) u79 79) u96 96),(R (R Z5767 u109 109) u127 127),(R (R (R Z808 u72 72) u79 79) u96 96),(R (R (R Z808 u72 72) u79 79) u96 96)⟩,⟨Z1757,Z6976,Z1757,Z1757⟩,(R u121 Z2953 121),Z5036⟩,⟨⟨(R u28 Z975 28),Z5968,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u121 Z2119 121),Z7227,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3323,(R Z5221 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z5239 u32 32) u96 96) u109 109),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z980,Z5996,Z980,Z980⟩,⟨(R u46 Z2147 46),Z7242,(R u46 Z2147 46),(R u46 Z2147 46)⟩,Z3351⟩,⟨⟨(R u7 Z304 7),(R (R Z5438 u32 32) u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u87 (R u71 Z1175 71) 87),Z6348,(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z7468,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3608⟩,⟨⟨(R u76 Z587 76),(R (R Z5612 u32 32) u96 96),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R u28 (R Z1417 u12 12) 28) u32 32),Z6700,(R (R u28 (R Z1417 u12 12) 28) u32 32),(R (R u28 (R Z1417 u12 12) 28) u32 32)⟩,⟨(R Z2661 u116 116),Z7682,(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R (R Z4459 u32 32) u96 96)⟩,⟨⟨(R u1 Z828 1),Z5772,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1782,Z6988,Z1782,Z1782⟩,(R u121 Z2958 121),Z5047⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5304,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1021 u92 92) u116 116),Z6068,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z2213,Z7279,Z2213,Z2213⟩,Z3412⟩,⟨⟨(R u65 Z415 65),(R (R Z5487 u109 109) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1242 57),Z6440,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z7513,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,Z3668⟩,⟨⟨Z625,(R (R (R Z5628 u32 32) u96 96) u109 109),Z625,Z625⟩,⟨(R u126 Z1546 126),(R Z6804 u116 116),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2735,(R Z7728 u116 116),Z2735,Z2735⟩,(R (R Z4924 u32 32) u96 96)⟩,⟨⟨Z882,Z5797,Z882,Z882⟩,⟨(R u104 (R u100 Z1857 100) 104),Z7047,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,(R u57 Z3030 57),(R (R Z5116 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5346 u32 32) u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1077,Z6176,Z1077,Z1077⟩,⟨Z2254,Z7337,Z2254,Z2254⟩,Z3470⟩,⟨⟨(R u76 Z470 76),(R (R Z5517 u32 32) u96 96),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1319,Z6512,Z1319,Z1319⟩,⟨(R u57 Z2518 57),Z7598,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3799⟩,⟨⟨Z683,(R (R Z5644 u32 32) u96 96),Z683,Z683⟩,⟨(R u65 Z1692 65),Z6863,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2818 126),(R Z7792 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4971 u109 109)⟩,⟨⟨Z907,(R (R Z5831 u109 109) u127 127),Z907,Z907⟩,⟨(R (R (R Z1923 u69 69) u103 103) u109 109),Z7169,(R (R (R Z1923 u69 69) u103 103) u109 109),(R (R (R Z1923 u69 69) u103 103) u109 109)⟩,(R (R Z3121 u92 92) u116 116),Z5151⟩⟩,⟨⟨⟨Z247,Z5400,Z247,Z247⟩,⟨Z1121,Z6264,Z1121,Z1121⟩,⟨(R u76 Z2284 76),Z7387,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3524⟩,⟨⟨(R Z514 u12 12),(R Z5580 u127 127),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1359,Z6620,Z1359,Z1359⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7630 u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3861⟩,⟨⟨(R u7 Z722 7),(R Z5730 u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1741 100),Z6921,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2885,(R Z7852 u116 116),Z2885,Z2885⟩,Z5006⟩,⟨⟨Z945,Z5860,Z945,Z945⟩,⟨(R u104 (R u100 Z2068 100) 104),Z7201,(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,(R (R Z3233 u61 61) u64 64),Z5188⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5243 u32 32) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u28 Z985 28),Z6008,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R Z2185 u110 110),Z7258,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3357⟩,⟨⟨(R u7 Z315 7),(R (R (R Z5442 u32 32) u96 96) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1198,Z6368,Z1198,Z1198⟩,⟨Z2403,Z7478,Z2403,Z2403⟩,Z3613⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R (R (R Z5616 u32 32) u96 96) u127 127),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨Z1461,(R Z6712 u116 116),Z1461,Z1461⟩,⟨Z2665,Z7698,Z2665,Z2665⟩,Z4709⟩,⟨⟨(R u65 Z845 65),Z5781,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1791,Z7005,Z1791,Z1791⟩,(R u121 Z2962 121),(R Z5072 u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5314 u32 32) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1044 u23 23),Z6100,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2234,(R Z7288 u116 116),Z2234,Z2234⟩,Z3424⟩,⟨⟨(R u65 Z424 65),(R Z5502 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1270 121),Z6460,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2454,Z7535,Z2454,Z2454⟩,Z3753⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u109 109),(R (R Z5632 u32 32) u96 96),(R (R (R Z649 u69 69) u79 79) u109 109),(R (R (R Z649 u69 69) u79 79) u109 109)⟩,⟨Z1569,Z6814,Z1569,Z1569⟩,⟨Z2767,Z7772,Z2767,Z2767⟩,Z4942⟩,⟨⟨Z891,Z5809,Z891,Z891⟩,⟨Z1871,Z7089,Z1871,Z1871⟩,(R u121 Z3047 121),(R (R Z5120 u32 32) u96 96)⟩⟩,⟨⟨⟨Z141,(R (R Z5350 u32 32) u96 96),Z141,Z141⟩,⟨(R (R Z1101 u30 30) u54 54),Z6192,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u100 Z2270 100),Z7352,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3489⟩,⟨⟨(R u76 Z477 76),(R Z5534 u109 109),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1338 u92 92),Z6532,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u121 Z2542 121),(R Z7603 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3823⟩,⟨⟨(R Z700 u110 110),(R (R Z5648 u32 32) u96 96),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u65 Z1700 65),Z6873,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2828,(R Z7813 u116 116),Z2828,Z2828⟩,(R (R Z4981 u32 32) u96 96)⟩,⟨⟨Z911,(R (R Z5837 u109 109) u127 127),Z911,Z911⟩,⟨(R u104 Z1954 104),Z7182,(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u126 Z3195 126),(R Z5166 u109 109)⟩⟩,⟨⟨⟨Z269,Z5413,Z269,Z269⟩,⟨Z1126,Z6280,Z1126,Z1126⟩,⟨(R u100 (R u76 Z2288 76) 100),Z7405,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,Z3547⟩,⟨⟨Z519,(R (R Z5599 u32 32) u96 96),Z519,Z519⟩,⟨Z1386,Z6632,Z1386,Z1386⟩,⟨(R Z2610 u116 116),Z7637,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3875⟩,⟨⟨Z758,Z5759,Z758,Z758⟩,⟨(R u100 Z1749 100),Z6940,(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R u104 Z2912 104),Z5016⟩,⟨⟨(R u87 Z956 87),(R Z5868 u127 127),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z2083,Z7211,Z2083,Z2083⟩,(R u126 Z3304 126),(R Z5192 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5266,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u28 Z990 28),Z6032,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2189,(R Z7263 u116 116),Z2189,Z2189⟩,Z3376⟩,⟨⟨(R u7 Z337 7),Z5466,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1207 u23 23) u32 32),Z6400,(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨Z2413,Z7490,Z2413,Z2413⟩,Z3642⟩,⟨⟨Z599,(R (R Z5620 u32 32) u96 96),Z599,Z599⟩,⟨Z1496,Z6758,Z1496,Z1496⟩,⟨Z2671,Z7704,Z2671,Z2671⟩,(R (R Z4908 u32 32) u96 96)⟩,⟨⟨(R u65 Z853 65),(R Z5785 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1805,Z7023,Z1805,Z1805⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z5089 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5325,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z1051 87),Z6120,(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z2238,Z7301,Z2238,Z2238⟩,Z3430⟩,⟨⟨Z436,(R Z5508 u127 127),Z436,Z436⟩,⟨(R u121 Z1277 121),Z6472,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u104 Z2485 104),Z7553,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3763⟩,⟨⟨Z653,(R (R Z5636 u32 32) u96 96),Z653,Z653⟩,⟨(R Z1579 u23 23),Z6833,(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨(R u126 Z2803 126),Z7779,(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R (R Z4953 u32 32) u96 96)⟩,⟨⟨Z897,(R Z5818 u109 109),Z897,Z897⟩,⟨Z1893,Z7122,Z1893,Z1893⟩,(R u121 Z3060 121),(R (R Z5124 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z5366,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1108,Z6224,Z1108,Z1108⟩,⟨Z2274,(R Z7368 u116 116),Z2274,Z2274⟩,Z3501⟩,⟨⟨(R u76 Z481 76),Z5544,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u28 Z1343 28),Z6588,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u121 Z2550 121),Z7614,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3829⟩,⟨⟨(R Z704 u110 110),(R (R (R Z5652 u32 32) u96 96) u127 127),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1712,Z6902,Z1712,Z1712⟩,⟨Z2837,(R Z7830 u116 116),Z2837,Z2837⟩,(R (R Z4986 u32 32) u96 96)⟩,⟨⟨Z915,Z5844,Z915,Z915⟩,⟨(R Z1975 u110 110),Z7187,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u126 Z3201 126),Z5172⟩⟩,⟨⟨⟨Z293,Z5427,Z293,Z293⟩,⟨(R u87 (R u71 Z1161 71) 87),Z6296,(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z7421 u116 116),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3581⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R (R Z5603 u32 32) u96 96),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R Z1391 u92 92),Z6652,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2619,Z7656,Z2619,Z2619⟩,Z3883⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R Z5764 u109 109),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R u100 Z1754 100),(R Z6957 u116 116),(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u121 Z2949 121),(R Z5030 u109 109)⟩,⟨⟨Z970,Z5956,Z970,Z970⟩,⟨(R u57 Z2095 57),Z7223,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3319,(R Z5200 u109 109)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5287 u109 109),Z35,Z35⟩,⟨(R Z1017 u92 92),Z6048,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2198,Z7272,Z2198,Z2198⟩,Z3385⟩,⟨⟨Z387,(R Z5481 u109 109),Z387,Z387⟩,⟨Z1221,Z6424,Z1221,Z1221⟩,⟨Z2425,Z7503,Z2425,Z2425⟩,Z3649⟩,⟨⟨Z615,(R (R (R Z5624 u32 32) u96 96) u127 127),Z615,Z615⟩,⟨(R u126 Z1535 126),Z6787,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2679,Z7719,Z2679,Z2679⟩,Z4914⟩,⟨⟨Z864,(R Z5790 u109 109),Z864,Z864⟩,⟨(R u104 (R u100 Z1849 100) 104),Z7031,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,(R u57 Z3020 57),(R Z5107 u109 109)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5342 u32 32) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1058,Z6148,Z1058,Z1058⟩,⟨Z2242,Z7316,Z2242,Z2242⟩,Z3446⟩,⟨⟨(R Z462 u12 12),(R (R (R Z5513 u32 32) u96 96) u109 109),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1288,Z6492,Z1288,Z1288⟩,⟨(R u104 Z2500 104),Z7582,(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z3780⟩,⟨⟨Z663,(R (R Z5640 u32 32) u96 96),Z663,Z663⟩,⟨(R u1 Z1666 1),Z6852,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2812 126),Z7784,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4959⟩,⟨⟨Z903,(R (R Z5822 u109 109) u127 127),Z903,Z903⟩,⟨Z1903,Z7146,Z1903,Z1903⟩,(R (R Z3092 u58 58) u64 64),(R Z5140 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5390 u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1115,Z6244,Z1115,Z1115⟩,⟨(R u100 Z2279 100),(R Z7381 u116 116),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3517⟩,⟨⟨Z485,(R Z5562 u109 109),Z485,Z485⟩,⟨(R u28 Z1350 28),Z6598,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2576,(R Z7621 u116 116),Z2576,Z2576⟩,Z3839⟩,⟨⟨(R u7 Z714 7),Z5712,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1735 u36 36),Z6911,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2851 u23 23),Z7839,(R Z2851 u23 23),(R Z2851 u23 23)⟩,(R (R (R Z4990 u32 32) u96 96) u127 127)⟩,⟨⟨(R Z938 u23 23),(R Z5851 u127 127),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u7 Z1995 7),Z7194,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z3208 126),Z5181⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z5434 u32 32) u96 96),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u87 (R u71 Z1169 71) 87),Z6316,(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z7442 u116 116),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3591⟩,⟨⟨(R u76 Z577 76),(R (R Z5608 u32 32) u96 96),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u28 Z1398 28),Z6672,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2635,Z7674,Z2635,Z2635⟩,Z4313⟩,⟨⟨Z811,Z5768,Z811,Z811⟩,⟨Z1758,Z6978,Z1758,Z1758⟩,(R u121 Z2954 121),Z5037⟩,⟨⟨Z976,Z5972,Z976,Z976⟩,⟨(R u121 Z2123 121),Z7232,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3325,(R (R Z5222 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26768 ok26768)
