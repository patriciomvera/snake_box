import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s18703 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1116992775226589238) (lf 90117) (lf 90117)) (lf 127005875364007) (lf 14430134419) (lf 2105585)) (node (node (lf 112710479126669) (lf 9150621005030519259220) (lf 112710479126669) (lf 112710479126669)) (lf 132503030833297) (lf 999920078253867162) (lf 3506533)) (node (node (lf 14295670933) (lf 1103496269324222506) (lf 14295670933) (lf 14295670933)) (lf 1613893) (lf 1603336999258325028) (lf 1026913084487008296)) (node (lf 6375596055) (lf 1053962173398212802) (lf 132507057660081) (lf 8043600163634562908200))) (node (node (node (lf 1597603) (lf 1035944474608189524) (lf 1597603) (lf 1597603)) (lf 97318121808009) (lf 9003002018649834291348) (lf 3162383)) (node (node (lf 1695889) (lf 134699302060040) (lf 1695889) (lf 1695889)) (lf 12550824083) (lf 53332690034775) (lf 3391859)) (node (node (lf 100615985488019) (lf 134703731245130) (lf 100615985488019) (lf 100615985488019)) (lf 15369543813) (lf 108203214782563847118798886) (lf 117659825045590)) (node (lf 123705863938193) (lf 8707854109071898132620) (lf 2023635) (lf 8486457129393218813992))) (node (node (node (lf 11074183301) (lf 1035953270701211748) (lf 11074183301) (lf 11074183301)) (lf 129205167022243) (lf 9076798002144061472918) (lf 3227975)) (node (node (lf 11879587985) (lf 134700913049622) (lf 11879587985) (lf 11879587985)) (lf 450601) (lf 1585320401457315920) (lf 136349911933048)) (node (node (lf 118757994446984) (lf 7453376409769309945894) (lf 118757994446984) (lf 118757994446984)) (lf 127008023044291) (lf 62129454227497) (lf 112162669559884)) (node (lf 1351717) (lf 999913480378728646) (lf 2040055) (lf 9150666016837537234984))) (node (node (node (lf 1188972292462395396) (lf 9150620988537844842550) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 1062946280693858444) (lf 15101272277) (lf 3277145)) (node (node (lf 12013756563) (lf 16442982504) (lf 12013756563) (lf 12013756563)) (lf 12819292335) (lf 7181475939) (lf 963886877550231636)) (node (lf 981886983818403986) (lf 118761216065672) (lf 15906726093) (lf 1116987276863143976)) (node (lf 125905692565637) (lf 132505178579089) (lf 136905708437720) (lf 123157785968736)))) (node (node (node (node (lf 286739) (lf 136351925567608) (lf 286739) (lf 286739)) (lf 8486322024707362447494) (lf 48933972254741) (lf 17248952545)) (node (node (lf 112711552835717) (lf 9150611998930776129622) (lf 112711552835717) (lf 112711552835717)) (lf 1080961229026328720) (lf 15101305051) (lf 3391851)) (node (node (lf 117110136283269) (lf 134704134488144) (lf 117110136283269) (lf 117110136283269)) (lf 11953940561512599404548) (lf 125909316706469) (lf 12081004700)) (node (lf 14966595743) (lf 1495239061920104516) (lf 1153054011597390000) (lf 8633895973994342301736))) (node (node (node (lf 2483101701) (lf 1008923976355545174) (lf 2483101701) (lf 2483101701)) (lf 92919873962120) (lf 103367511432038939215151126) (lf 3162391)) (node (node (lf 1695919) (lf 1103489670241091596) (lf 1695919) (lf 1695919)) (lf 134152566751380) (lf 15101321431) (lf 3424633)) (node (node (lf 10805764245) (lf 792724803009429512) (lf 10805764245) (lf 10805764245)) (lf 125908377182341) (lf 135255434215590) (lf 126455918067814)) (node (lf 2885984291) (lf 5436465223) (lf 1728691) (lf 8486466136592473571368))) (node (node (node (lf 73735) (lf 1053968768722354278) (lf 73735) (lf 73735)) (lf 1053944578930204834) (lf 66526963769431) (lf 3244363)) (node (node (lf 1204243) (lf 134700913082394) (lf 1204243) (lf 1204243)) (lf 105015911276699) (lf 123710025212113) (lf 126455380754443)) (node (node (lf 102815008792731) (lf 108863463161926) (lf 102815008792731) (lf 102815008792731)) (lf 13356277897) (lf 61030076604459) (lf 126456320720998)) (node (lf 125905424130211) (lf 12396644407632502292496) (lf 2023655) (lf 116560313548884))) (node (node (node (lf 11342585993) (lf 1117012566838542426) (lf 11342585993) (lf 11342585993)) (lf 11879702699) (lf 16711950553) (lf 3473755)) (node (node (lf 151734014066692) (lf 134702926430244) (lf 151734014066692) (lf 151734014066692)) (lf 5033730115) (lf 15369789635) (lf 1035945568885194763)) (node (lf 86322065875085) (lf 99740291179273090748661770) (lf 16175177901) (lf 954862088324022312)) (node (lf 8412490009117514285188) (lf 132506252353681) (lf 2105565) (lf 131953878990960)))) (node (node (node (node (lf 1204357) (lf 1026932877306921036) (lf 1204357) (lf 1204357)) (lf 2751782921) (lf 1531272257522401300) (lf 3482023)) (node (node (lf 918828891648401540) (lf 8855464099248444571744) (lf 918828891648401540) (lf 918828891648401540)) (lf 12282405043) (lf 15101305045) (lf 3285391)) (node (node (lf 10256777031044682629126) (lf 16443228264) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 117111747289283) (lf 1099004218327990436) (lf 125355869569124)) (node (lf 12819095703) (lf 114912724082829) (lf 974931) (lf 1008908582387449896))) (node (node (node (lf 4630683653) (lf 1080981570393604182) (lf 4630683653) (lf 4630683653)) (lf 10994736874783047434250) (lf 119311441649815) (lf 3260709)) (node (node (lf 5435957257) (lf 1103500665357533196) (lf 5435957257) (lf 5435957257)) (lf 105015642841255) (lf 14967070935) (lf 3187075)) (node (node (lf 14563942551) (lf 87970997403670) (lf 14563942551) (lf 14563942551)) (lf 12027736546106338197510) (lf 1108012517094375590) (lf 102266796474422)) (node (lf 12013838499) (lf 7449731143) (lf 2007253) (lf 8486511172588747358248))) (node (node (node (lf 1122439) (lf 1117021362528911466) (lf 1122439) (lf 1122439)) (lf 95119232770189) (lf 14564384981) (lf 3490125)) (node (node (lf 1812127763) (lf 134701315784742) (lf 1812127763) (lf 1812127763)) (lf 104466155389082) (lf 123709890896033) (lf 112162266251275)) (node (node (lf 120409073885339) (lf 909835983359918150) (lf 120409073885339) (lf 120409073885339)) (lf 14564335813) (lf 129207851638955) (lf 1080989265364385892)) (node (lf 99517413531813) (lf 15101206735) (lf 16577781943) (lf 126455918198886))) (node (node (node (lf 106507) (lf 1117021362931564650) (lf 106507) (lf 106507)) (lf 12819226795) (lf 1558297154224209946) (lf 3440993)) (node (node (lf 99516339626131) (lf 1103500666968145956) (lf 99516339626131) (lf 99516339626131)) (lf 14161584323) (lf 15504007331) (lf 1035953265466703883)) (node (lf 720662262378037388) (lf 129207314784459) (lf 62129856929895) (lf 1035926881616838696)) (node (lf 56628540153895) (lf 6107603027) (lf 140753864851676) (lf 954863188640956470)))) (node (node (node (node (lf 1335431) (lf 1117004869854494796) (lf 1335431) (lf 1335431)) (lf 7046766601) (lf 9003002018649834406084) (lf 3227913)) (node (node (lf 81605370723245044590002182) (lf 9150666049822886068324) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 12550856883) (lf 14832803997) (lf 3441009)) (node (node (lf 14429642899) (lf 134703328591940) (lf 14429642899) (lf 14429642899)) (lf 15369609413) (lf 61029942616135) (lf 100067639001142)) (node (lf 123705863954589) (lf 121509793800333) (lf 2007267) (lf 9150503887250951602216))) (node (node (node (lf 11074084997) (lf 1026943872423198816) (lf 11074084997) (lf 11074084997)) (lf 129204227498147) (lf 9076798002144061571270) (lf 3277107)) (node (node (lf 14026940557) (lf 134700913033236) (lf 14026940557) (lf 14026940557)) (lf 1107989974220161174) (lf 14967038111) (lf 12080873607)) (node (node (lf 87970997764232) (lf 114359947558992) (lf 87970997764232) (lf 87970997764232)) (lf 15503777987) (lf 66528037642343) (lf 1026920781068402742)) (node (lf 15235080355) (lf 14966989007) (lf 8121147479) (lf 9150611973642008690728))) (node (node (node (lf 1122313) (lf 8486466144289054965814) (lf 1122313) (lf 1122313)) (lf 792728653582860428) (lf 15101272279) (lf 3473749)) (node (node (lf 14161191059) (lf 134703731703882) (lf 14161191059) (lf 14161191059)) (lf 105015911309471) (lf 9445746397716005191840) (lf 1035927976698888203)) (node (lf 120409073868947) (lf 118761216065732) (lf 1062978719843958954) (lf 1117024659453182064)) (node (lf 125906229469349) (lf 16174948557) (lf 1693419988264484952) (lf 102266796605494))) (node (node (node (lf 1206973497100812292) (lf 9150548947436481200212) (lf 1206973497100812292) (lf 1206973497100812292)) (lf 132503030849709) (lf 122610245066955) (lf 3375461)) (node (node (lf 12147990677) (lf 1103490771497566246) (lf 12147990677) (lf 12147990677)) (lf 15235342531) (lf 1876069) (lf 1117019159478976523)) (node (lf 990879889489035404) (lf 981897982156300482) (lf 62129856913489) (lf 837769597523771432)) (node (lf 127005338443943) (lf 14295916739) (lf 140753998954686) (lf 1026920782679015478))))) (node (node (node (node (node (lf 286725) (lf 125356809289828) (lf 286725) (lf 286725)) (lf 6715398561535624495238) (lf 14698569923) (lf 2105569)) (node (node (lf 112711552868493) (lf 8412697199984778100822) (lf 112711552868493) (lf 112711552868493)) (lf 132503030800529) (lf 999920078253801626) (lf 3359079)) (node (node (lf 99516339626117) (lf 1103500667370799146) (lf 99516339626117) (lf 99516339626117)) (lf 55531042021443) (lf 1603338648727093284) (lf 1035920283741765672)) (node (lf 10805829787) (lf 1679437) (lf 140753663525072) (lf 8264961092519480180776))) (node (node (node (lf 873787397950718084) (lf 1053958873117704276) (lf 873787397950718084) (lf 873787397950718084)) (lf 792726454291169416) (lf 1761367) (lf 3244303)) (node (node (lf 1695879) (lf 134700912967692) (lf 1695879) (lf 1695879)) (lf 6863008549520194945170) (lf 123710025195735) (lf 3252619)) (node (node (lf 118208171532435) (lf 134704133898320) (lf 118208171532435) (lf 118208171532435)) (lf 125908377247941) (lf 127008828350631) (lf 119858848301146)) (node (lf 15100813457) (lf 8707854107422429315212) (lf 2023603) (lf 9150539916047970631720))) (node (node (node (lf 13221666949) (lf 1053967669210726500) (lf 13221666949) (lf 13221666949)) (lf 837765199746654370) (lf 1777753) (lf 3260743)) (node (node (lf 14027071633) (lf 1103472078725873686) (lf 14027071633) (lf 14027071633)) (lf 991287) (lf 193520556818520) (lf 98967321894952)) (node (node (lf 118757994430600) (lf 909818391173873702) (lf 118757994430600) (lf 118757994430600)) (lf 8486466157489704943750) (lf 66527500738601) (lf 116560716070996)) (node (lf 1315073083908046852) (lf 1712209) (lf 16712130791) (lf 100067639132214))) (node (node (node (lf 1188972292932182022) (lf 1117004870257147980) (lf 1188972292932182022) (lf 1188972292932182022)) (lf 1433647) (lf 16711885013) (lf 3359067)) (node (node (lf 14161240211) (lf 16442982510) (lf 14161240211) (lf 14161240211)) (lf 12819292319) (lf 7181492323) (lf 1008922873824018516)) (node (lf 981886983952621714) (lf 118761216049288) (lf 15906726061) (lf 819754099502661672)) (node (lf 125906229436549) (lf 16175079633) (lf 140754200461528) (lf 125356809224292)))) (node (node (node (node (lf 548899) (lf 954875283268862028) (lf 548899) (lf 548899)) (lf 8486322024707295297670) (lf 1531272257522516036) (lf 3187075)) (node (node (lf 112711552966797) (lf 9150621006130030886998) (lf 112711552966797) (lf 112711552966797)) (lf 1080961229026295952) (lf 14832853205) (lf 3441003)) (node (node (lf 7822230220957683957892) (lf 134704671359064) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 13758931139) (lf 130307497435301) (lf 100067102130230)) (node (lf 10671579287) (lf 1495239061920104460) (lf 140753663295664) (lf 8855256902879259574312))) (node (node (node (lf 4630585349) (lf 1026938374865059926) (lf 4630585349) (lf 4630585349)) (lf 96768366002312) (lf 103367511405016791359471638) (lf 3277079)) (node (node (lf 927837191354318982) (lf 1103490769752735756) (lf 927837191354318982) (lf 927837191354318982)) (lf 1098977826827436180) (lf 15101321423) (lf 3449251)) (node (node (lf 10134659209) (lf 96766150901768) (lf 10134659209) (lf 10134659209)) (lf 8412670172895966150788) (lf 127008761233574) (lf 128654941323370)) (node (lf 3422855203) (lf 5302214727) (lf 1108019663920054450) (lf 8855401018067335692328))) (node (node (node (lf 188423) (lf 1080990366486626406) (lf 188423) (lf 188423)) (lf 1053944579064422562) (lf 66526963769429) (lf 3293515)) (node (node (lf 1543675923) (lf 1103500666297057306) (lf 1543675923) (lf 1543675923)) (lf 105015911211163) (lf 123710025179297) (lf 100067638829110)) (node (node (lf 120407194837147) (lf 111062486417482) (lf 120407194837147) (lf 120407194837147)) (lf 14564335815) (lf 1630363545429098570) (lf 131953878859888)) (node (lf 99517413499043) (lf 14027448525) (lf 2023639) (lf 117659825176662))) (node (node (node (lf 1187977) (lf 1117015865373425760) (lf 1187977) (lf 1187977)) (lf 11879702695) (lf 2040025) (lf 3490139)) (node (node (lf 10537312403) (lf 1103489671851704356) (lf 10537312403) (lf 10537312403)) (lf 5033746499) (lf 15369789603) (lf 1117010364392734806)) (node (lf 121506572230805) (lf 129206509478091) (lf 15906676941) (lf 963869287578779688)) (node (lf 8412526037914533249156) (lf 8855446076609906966672) (lf 2007277) (lf 136351925502072)))) (node (node (node (node (lf 1335429) (lf 1035940076561678412) (lf 1335429) (lf 1335429)) (lf 7046766631) (lf 117112149942421) (lf 3514795)) (node (node (lf 385041) (lf 9150621011627589025888) (lf 385041) (lf 385041)) (lf 12550840499) (lf 15101305037) (lf 3309935)) (node (node (lf 10256777044238822162438) (lf 1103490773510832196) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 125907840311491) (lf 9003074083391570215076) (lf 128654404452458)) (node (lf 14966579351) (lf 114912724033677) (lf 811091) (lf 1026922980896964648))) (node (node (node (lf 4630814725) (lf 1117010367412633686) (lf 4630814725) (lf 4630814725)) (lf 102816082665643) (lf 118211661586583) (lf 3162407)) (node (node (lf 9731940489) (lf 1103503963892465676) (lf 9731940489) (lf 9731940489)) (lf 100617327796375) (lf 14967070927) (lf 3219847)) (node (node (lf 10805747849) (lf 96767090425878) (lf 10805747849) (lf 10805747849)) (lf 12027736550504854511622) (lf 62129454243941) (lf 918834390011314230)) (node (lf 15235063971) (lf 7449862223) (lf 2007221) (lf 9150593959243499175976))) (node (node (node (lf 1237127) (lf 1117024661063794800) (lf 1237127) (lf 1237127)) (lf 130303739125901) (lf 136903762043093) (lf 3244369)) (node (node (lf 10134659219) (lf 134701584220202) (lf 10134659219) (lf 10134659219)) (lf 102816283967642) (lf 123709622460577) (lf 126455917625355)) (node (node (lf 102815008776339) (lf 909835983762571334) (lf 102815008776339) (lf 102815008776339)) (lf 14027366537) (lf 129758144512202) (lf 1117018062383415396)) (node (lf 95119098552453) (lf 16174948559) (lf 16577650871) (lf 128654941454442))) (node (node (node (lf 221195) (lf 1117024661466447984) (lf 221195) (lf 221195)) (lf 12819226791) (lf 1558295504352788506) (lf 3473761)) (node (node (lf 117108525670547) (lf 134701181108260) (lf 117108525670547) (lf 117108525670547)) (lf 15235326147) (lf 15772442819) (lf 1053968765702455398)) (node (lf 990879889489084564) (lf 120410416439491) (lf 110620845065368920025317422) (lf 1053941280126353448)) (node (lf 88859811084653856798556166) (lf 6107619411) (lf 17248805055) (lf 963870387895713846)))) (node (node (node (node (lf 1597575) (lf 963886880570130516) (lf 1597575) (lf 1597575)) (lf 97318121824421) (lf 9003002018649834406036) (lf 3260681)) (node (node (lf 1187975) (lf 9150666050922397696102) (lf 1187975) (lf 1187975)) (lf 12282388643) (lf 14832738461) (lf 3457393)) (node (node (lf 12282224791) (lf 134703462809670) (lf 12282224791) (lf 12282224791)) (lf 13758931077) (lf 61029942616103) (lf 12483723420)) (node (lf 15100813471) (lf 8707854109071898132676) (lf 2007251) (lf 7896161319033439420456))) (node (node (node (lf 10000375941) (lf 1053965470187470944) (lf 10000375941) (lf 10000375941)) (lf 129205167038635) (lf 8191327264458147414166) (lf 3350935)) (node (node (lf 10805715081) (lf 1103475377126588436) (lf 10805715081) (lf 10805715081)) (lf 1107986125593821334) (lf 8265145767599913156766) (lf 100066028216374)) (node (node (lf 972865490509791368) (lf 118757994070104) (lf 972865490509791368) (lf 972865490509791368)) (lf 14430101703) (lf 62129454243881) (lf 1053942378832674870)) (node (lf 12013887651) (lf 13893198023) (lf 8121147447) (lf 8855473075661373751336))) (node (node (node (lf 9740061023700435124228) (lf 9150548930943806783542) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1062946280693907620) (lf 16711885015) (lf 3490133)) (node (node (lf 10403111059) (lf 134704134357072) (lf 10403111059) (lf 10403111059)) (lf 12819325111) (lf 9445746397716005126304) (lf 126456320278539)) (node (lf 837756402579759250) (lf 972891882010476680) (lf 129207784521898) (lf 98967590600744)) (node (lf 125905424130181) (lf 14027432081) (lf 1153058410315284696) (lf 1026920782142144566))) (node (node (node (lf 9887797105876965343236) (lf 8412724220483030745172) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 132503030849705) (lf 122610245066907) (lf 3391845)) (node (node (lf 14295474325) (lf 1103500667102363686) (lf 14295474325) (lf 14295474325)) (lf 14161633475) (lf 57731139018789) (lf 94569275555880)) (node (lf 1302559) (lf 1053955576194228418) (lf 1657386792662138960) (lf 7527091329569755938856)) (node (lf 127005875314855) (lf 14295916691) (lf 17181687998) (lf 1035927981933772854))))) (node (node (node (node (node (lf 548869) (lf 126456320917606) (lf 548869) (lf 548869)) (lf 8486285992611741450374) (lf 14698569875) (lf 17249018097)) (node (node (lf 95118293049477) (lf 8412724221582542372950) (lf 95118293049477) (lf 95118293049477)) (lf 797232803100295312) (lf 990912328639266970) (lf 3424615)) (node (node (lf 117108525670533) (lf 134701583761450) (lf 117108525670533) (lf 117108525670533)) (lf 55531042086981) (lf 130307497681093) (lf 1080956280015552552)) (node (lf 10805829783) (lf 42336231399437) (lf 140753663525040) (lf 8412535045109425029160))) (node (node (node (lf 872488965) (lf 1080980470881976404) (lf 872488965) (lf 872488965)) (lf 96768366002340) (lf 48934106488855) (lf 3195157)) (node (node (lf 1433759) (lf 1103472078054785036) (lf 1433759) (lf 1433759)) (lf 99517816152213) (lf 15101321435) (lf 3375481)) (node (node (lf 118209782145171) (lf 134705073422430) (lf 118209782145171) (lf 118209782145171)) (lf 117111747289221) (lf 135805189808295) (lf 123157383184480)) (node (lf 1008894837821505680) (lf 8707854109071898083468) (lf 1859795) (lf 8265105207707556298792))) (node (node (node (lf 13221798021) (lf 1080989266974998628) (lf 13221798021) (lf 13221798021)) (lf 1053937981860438178) (lf 53332287348821) (lf 3293511)) (node (node (lf 14027202705) (lf 1103489670912180246) (lf 14027202705) (lf 14027202705)) (lf 991273) (lf 193520556818512) (lf 819747500218302504)) (node (node (lf 1269787) (lf 909818391576526886) (lf 1269787) (lf 1269787)) (lf 14027382981) (lf 66528037642281) (lf 117660227698774)) (node (lf 95119098552483) (lf 62128917192783) (lf 16712130775) (lf 12483723436))) (node (node (node (lf 1122437) (lf 1117009268303659092) (lf 1122437) (lf 1122437)) (lf 7449468971) (lf 1777877) (lf 3391835)) (node (node (lf 7748434236364146507923) (lf 1103473179177041956) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 860289795624386718) (lf 15504023779) (lf 1035944469373550603)) (node (lf 88521223397525) (lf 1663051) (lf 16175177957) (lf 102266662354984)) (node (lf 6641602578041397330052) (lf 15101206673) (lf 2105589) (lf 126456320852070)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963882482523619404) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1384489) (lf 1531272257522515988) (lf 3260675)) (node (node (lf 774704907479523460) (lf 9150666042126304673878) (lf 774704907479523460) (lf 774704907479523460)) (lf 1080961228892078224) (lf 14832853197) (lf 3457387)) (node (node (lf 1237015) (lf 16443113576) (lf 1237015) (lf 1237015)) (lf 14295802051) (lf 1099008066820260036) (lf 12483657884)) (node (lf 12819095707) (lf 114912724082885) (lf 1153054011597390000) (lf 918836589839876136))) (node (node (node (lf 4630618117) (lf 1035945574119817302) (lf 4630618117) (lf 4630618117)) (lf 96768365985928) (lf 119311441748119) (lf 3326231)) (node (node (lf 1140957193) (lf 1103492968776024076) (lf 1140957193) (lf 1140957193)) (lf 134152566636692) (lf 15101321375) (lf 3473785)) (node (node (lf 14563860629) (lf 765688909446594572) (lf 14563860629) (lf 14563860629)) (lf 1630279) (lf 1108012517094375590) (lf 131953476206704)) (node (lf 11208532131) (lf 7449731147) (lf 2040053) (lf 9150548923247225389096))) (node (node (node (lf 319495) (lf 1117019163505655910) (lf 319495) (lf 319495)) (lf 97318390292645) (lf 1549291054346977364) (lf 3375437)) (node (node (lf 1812111379) (lf 134700510019610) (lf 1812111379) (lf 1812111379)) (lf 104466155454634) (lf 141302345490641) (lf 12483723399)) (node (node (lf 102814874558611) (lf 118759067811928) (lf 102814874558611) (lf 102814874558611)) (lf 14027382921) (lf 1630363545429098538) (lf 136351925371000)) (node (lf 125905692565667) (lf 123709085573325) (lf 2023607) (lf 123157383315552))) (node (node (node (lf 11342585993) (lf 1117018064396681316) (lf 11342585993) (lf 11342585993)) (lf 12819243183) (lf 1558297154224275530) (lf 3318163)) (node (node (lf 12147925139) (lf 1103490771363348516) (lf 12147925139) (lf 12147925139)) (lf 13356277955) (lf 15772475619) (lf 1035947767908483083)) (node (lf 88521223348365) (lf 120410282221763) (lf 15906676909) (lf 1008905283852566568)) (node (lf 8412526040113556504708) (lf 1728595) (lf 2007261) (lf 1080990365949755494)))) (node (node (node (node (lf 1597573) (lf 1053954475071193164) (lf 1597573) (lf 1597573)) (lf 57727112241161) (lf 119311307415701) (lf 3178761)) (node (node (lf 647185) (lf 8855473108646722584676) (lf 647185) (lf 647185)) (lf 12148170915) (lf 15101304989) (lf 3375473)) (node (node (lf 10671546515) (lf 1103496271069052996) (lf 10671546515) (lf 10671546515)) (lf 125908377182403) (lf 1099008066820014244) (lf 131952939335792)) (node (lf 14966841503) (lf 121510062301325) (lf 1666396739890462770) (lf 1080966176425508904))) (node (node (node (lf 9463472261) (lf 1026940573888315482) (lf 9463472261) (lf 9463472261)) (lf 129204361732267) (lf 122609976533143) (lf 3309863)) (node (node (lf 10805715085) (lf 134699570495500) (lf 10805715085) (lf 10805715085)) (lf 855784546461073558) (lf 14967070879) (lf 3416479)) (node (node (lf 14563942549) (lf 11812470888) (lf 14563942549) (lf 14563942549)) (lf 13893165251) (lf 66527500755045) (lf 954863187030343734)) (node (lf 11476983971) (lf 14027448523) (lf 2023543) (lf 8486529186987256873000))) (node (node (node (lf 1368199) (lf 1116994974384062518) (lf 1368199) (lf 1368199)) (lf 97318390243469) (lf 14564384981) (lf 3391829)) (node (node (lf 10403094675) (lf 134703329050692) (lf 10403094675) (lf 10403094675)) (lf 855786745484361882) (lf 141302345375905) (lf 128654941151338)) (node (node (lf 120407194820755) (lf 111058057232458) (lf 120407194820755) (lf 120407194820755)) (lf 14564237449) (lf 129758144512170) (lf 1080990364876013670)) (node (lf 125905692598437) (lf 132506252353743) (lf 2039929) (lf 131953476337776))) (node (node (node (lf 352267) (lf 8486466156383682871372) (lf 352267) (lf 352267)) (lf 855780697969082534) (lf 122610379350219) (lf 3490145)) (node (node (lf 117110136283283) (lf 134701181157412) (lf 117110136283283) (lf 117110136283283)) (lf 13624729795) (lf 15772442787) (lf 1053968763756265483)) (node (lf 990879889489084556) (lf 129207314800843) (lf 13503521126143398363182) (lf 1080962877890625576)) (node (lf 100616656707747) (lf 14430150867) (lf 17181884638) (lf 981884786405228598)))) (node (node (node (node (lf 1335443) (lf 1008922876843917396) (lf 1335443) (lf 1335443)) (lf 92919941079177) (lf 9002984002601856041108) (lf 3178765)) (node (node (lf 1302673) (lf 134700912934920) (lf 1302673) (lf 1302673)) (lf 12282388627) (lf 8265136760400524181660) (lf 3482023)) (node (node (lf 14429708439) (lf 134703462858822) (lf 14429708439) (lf 14429708439)) (lf 15369674949) (lf 57731273252903) (lf 112162266906700)) (node (lf 10805813393) (lf 8117504253868195217548) (lf 2007219) (lf 8265096200508301541416))) (node (node (node (lf 11074117765) (lf 1080987067951743072) (lf 11074117765) (lf 11074117765)) (lf 102816082649251) (lf 9076798002144061571222) (lf 3227973)) (node (node (lf 11879456905) (lf 1103496267847827476) (lf 11879456905) (lf 11879456905)) (lf 1107989974220062870) (lf 1843297) (lf 117658214260822)) (node (node (lf 118757994446996) (lf 972867686445547556) (lf 118757994446996) (lf 118757994446996)) (lf 15503843527) (lf 66527500754985) (lf 1080963976596946998)) (node (lf 15235113123) (lf 14966972619) (lf 7986798679) (lf 9150620980841263448104))) (node (node (node (lf 1188959098322862084) (lf 8855464076158700388406) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 1062946280693907596) (lf 1777879) (lf 3359063)) (node (node (lf 12013723795) (lf 134704671227992) (lf 12013723795) (lf 12013723795)) (lf 12819325103) (lf 9445746396616225063072) (lf 136351925198968)) (node (lf 981871590655615122) (lf 114362498449544) (lf 16175177963) (lf 102266125484072)) (node (lf 99517413499013) (lf 132506252353741) (lf 140754200477940) (lf 112162669690956))) (node (node (node (lf 86321394720901) (lf 8486529211176512684116) (lf 86321394720901) (lf 86321394720901)) (lf 97318390276241) (lf 122610245001371) (lf 3424613)) (node (node (lf 12147925125) (lf 134701315325990) (lf 12147925125) (lf 12147925125)) (lf 15235375299) (lf 1603338648727339076) (lf 98967322066984)) (node (lf 2080595991) (lf 1053962173398221003) (lf 202317723713640) (lf 7822239234749645635624)) (node (lf 100617059360931) (lf 14698602707) (lf 16510599358) (lf 1053942380443287606))))) (node (node (node (node (node (lf 548875) (lf 128655344173162) (lf 548875) (lf 548875)) (lf 8486322021408760414342) (lf 8043744303020015894674) (lf 17249018081)) (node (node (lf 112710479093893) (lf 8855464093750886432854) (lf 112710479093893) (lf 112710479093893)) (lf 1080961229026328744) (lf 999919527894007962) (lf 3359083)) (node (node (lf 117110136348821) (lf 134703329181764) (lf 117110136348821) (lf 117110136348821)) (lf 55531042021381) (lf 130307497681061) (lf 1116985077034582056)) (node (lf 12819112095) (lf 44535388872717) (lf 132506990543024) (lf 8486322021404397453352))) (node (node (node (lf 1409359877) (lf 1117009267901005908) (lf 1409359877) (lf 1409359877)) (lf 792726454291169416) (lf 103367511432038939215151174) (lf 3277077)) (node (node (lf 1695903) (lf 1103475376589717516) (lf 1695903) (lf 1695903)) (lf 134152566751396) (lf 123710025162959) (lf 3408249)) (node (node (lf 7896026205551422750854) (lf 16442572904) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 125907840311429) (lf 135255434215622) (lf 125356406440036)) (node (lf 2617548835) (lf 1695823) (lf 1859763) (lf 8412679160297501147176))) (node (node (node (lf 7231862348606289805445) (lf 1117018063994028132) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1053944579064430763) (lf 66526426882133) (lf 3342663)) (node (node (lf 7674638256168252833928) (lf 134700241584150) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 105015911276715) (lf 193520556769360) (lf 100067101958198)) (node (node (lf 87421711769747) (lf 12752126056) (lf 87421711769747) (lf 87421711769747)) (lf 14564253893) (lf 1925227) (lf 125356809093220)) (node (lf 99517145063587) (lf 62128917192781) (lf 16712130743) (lf 112162267037772))) (node (node (node (lf 11342520453) (lf 1117010367815286870) (lf 11342520453) (lf 11342520453)) (lf 7449468967) (lf 1843417) (lf 3440987)) (node (node (lf 1220629) (lf 1103475378200330276) (lf 1220629) (lf 1220629)) (lf 4765294659) (lf 15772459235) (lf 1008923973335646294)) (node (lf 88521223397517) (lf 58829979623499) (lf 16175177933) (lf 918833291304992808)) (node (lf 8412526040113757855906) (lf 16174948497) (lf 2105581) (lf 128655344107626)))) (node (node (node (node (lf 1106053) (lf 1008918478797406284) (lf 1106053) (lf 1106053)) (lf 57727112241189) (lf 1531270608053633044) (lf 3318163)) (node (node (lf 918820095555379332) (lf 8486529217773582450784) (lf 918820095555379332) (lf 918820095555379332)) (lf 1378131176212152338) (lf 14832853149) (lf 3506539)) (node (node (lf 10256632915856606773254) (lf 16443113582) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 15369543875) (lf 1099008066820260004) (lf 112161730035788)) (node (lf 14966579355) (lf 121510062301387) (lf 974947) (lf 954865386858905640))) (node (node (node (lf 2483200005) (lf 1053959972629332054) (lf 2483200005) (lf 2483200005)) (lf 1400875) (lf 122610110881991) (lf 3195173)) (node (node (lf 5435957261) (lf 1103496267310956556) (lf 5435957261) (lf 5435957261)) (lf 1499191) (lf 122610245099727) (lf 3506553)) (node (node (lf 10805764233) (lf 96766419337228) (lf 10805764233) (lf 10805764233)) (lf 12027664488512300269574) (lf 135255433986214) (lf 136351522717816)) (node (lf 11476967587) (lf 6375989319) (lf 2007269) (lf 8412724196293774934056))) (node (node (node (lf 581639) (lf 1080992565509881962) (lf 581639) (lf 581639)) (lf 97318390292621) (lf 123709622509781) (lf 3457357)) (node (node (lf 3422724115) (lf 134701181567012) (lf 3422724115) (lf 3422724115)) (lf 104466155454618) (lf 123710025113761) (lf 112162266251271)) (node (node (lf 120407060603027) (lf 118760007336024) (lf 120407060603027) (lf 120407060603027)) (lf 14564253833) (lf 1630361895557480490) (lf 1035953269090599012)) (node (lf 125906229436579) (lf 132505178595533) (lf 16577781975) (lf 125356406571108))) (node (node (node (lf 1384585) (lf 1117019163908309094) (lf 1384585) (lf 1384585)) (lf 11745452199) (lf 1558297154224275482) (lf 3408225)) (node (node (lf 14295408787) (lf 1103496268921569316) (lf 14295408787) (lf 14295408787)) (lf 13624713411) (lf 15504007363) (lf 1035951066443415563)) (node (lf 121506572181645) (lf 129206375243971) (lf 15906480301) (lf 1026919682362081320)) (node (lf 8412526040113757855876) (lf 5839167571) (lf 1941725) (lf 918834391621926966)))) (node (node (node (node (lf 1204359) (lf 1080976072835465292) (lf 1204359) (lf 1204359)) (lf 2751766537) (lf 121510330671253) (lf 3211529)) (node (node (lf 647199) (lf 9150621013826612281444) (lf 647199) (lf 647199)) (lf 12148170899) (lf 14832804045) (lf 3408241)) (node (node (lf 12282159251) (lf 1103500669115629636) (lf 12282159251) (lf 12282159251)) (lf 14295867589) (lf 1892455) (lf 136350985846904)) (node (lf 10805829789) (lf 130306155323533) (lf 2023669) (lf 1116994973444538408))) (node (node (node (lf 10000343173) (lf 1117012566435889242) (lf 10000343173) (lf 10000343173)) (lf 102815948431523) (lf 135804116066455) (lf 3162411)) (node (node (lf 11879456909) (lf 134699570544652) (lf 11879456909) (lf 11879456909)) (lf 1107989974220161190) (lf 14967038159) (lf 3383707)) (node (node (lf 14563844233) (lf 108862389420102) (lf 14563844233) (lf 14563844233)) (lf 14430036163) (lf 57731273498665) (lf 1008906382558887990)) (node (lf 12013854883) (lf 14027448519) (lf 8121147495) (lf 8855464068462118993960))) (node (node (node (lf 1630343) (lf 7896161326730020814902) (lf 1630343) (lf 1630343)) (lf 130303739076749) (lf 15101272279) (lf 3424597)) (node (node (lf 12013707411) (lf 134703463268422) (lf 12013707411) (lf 12013707411)) (lf 105015911309487) (lf 9445746397716005191888) (lf 136351522545784)) (node (lf 120409073901723) (lf 14564335753) (lf 129758144315562) (lf 1117019161895043174)) (node (lf 99517145063557) (lf 15101206733) (lf 8121032793) (lf 136351522848888))) (node (node (node (lf 614411) (lf 8412679184486756958292) (lf 614411) (lf 614411)) (lf 97318524526761) (lf 122610379350171) (lf 3514795)) (node (node (lf 10537312389) (lf 1103489671985922086) (lf 10537312389) (lf 10537312389)) (lf 14161600707) (lf 8634112179769926238370) (lf 1080990361923141643)) (node (lf 990878240020267148) (lf 129207314768067) (lf 1974385) (lf 1116991674909655080)) (node (lf 100617059377319) (lf 14698586323) (lf 17181884606) (lf 1008906384169500726)))) (node (node (node (node (lf 1597587) (lf 1026937275353432148) (lf 1597587) (lf 1597587)) (lf 97318121824393) (lf 9003002017000365523092) (lf 3244301)) (node (node (lf 1433745) (lf 1103496267042521096) (lf 1433745) (lf 1433745)) (lf 12550824099) (lf 1826911) (lf 3506545)) (node (node (lf 14429905047) (lf 1103496271471706186) (lf 14429905047) (lf 14429905047)) (lf 14295801989) (lf 61029808136231) (lf 116560313417812)) (node (lf 15100813469) (lf 8707800064226900869260) (lf 2023651) (lf 8412670153098246389800))) (node (node (node (lf 13221601413) (lf 1117015864970772576) (lf 13221601413) (lf 13221601413)) (lf 129205167055019) (lf 9076770979996205891734) (lf 3162439)) (node (node (lf 14026940553) (lf 1103500665894404116) (lf 14026940553) (lf 14026940553)) (lf 9076653868811560468630) (lf 53332690018385) (lf 126454307012619)) (node (node (lf 118757323341960) (lf 96768164167718) (lf 118757323341960) (lf 118757323341960)) (lf 15503909063) (lf 66528037642341) (lf 1116992773615976502)) (node (lf 8338730055520019054755) (lf 14966972615) (lf 7986798647) (lf 9150638995239772962856))) (node (node (node (lf 9740061023700435124228) (lf 9150611981338590085174) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1062944631225090188) (lf 15101272277) (lf 3424599)) (node (node (lf 14161207443) (lf 134705073881182) (lf 14161207443) (lf 14161207443)) (lf 12819325087) (lf 6913040483) (lf 1035940071326973963)) (node (lf 981886983952629915) (lf 118760544960648) (lf 15906726117) (lf 1080958479844114472)) (node (lf 125906229502117) (lf 123709085556881) (lf 1153058410315284696) (lf 116560716202068))) (node (node (node (lf 95118293082253) (lf 9150611997831264501844) (lf 95118293082253) (lf 95118293082253)) (lf 132503030833321) (lf 999920078253867210) (lf 3457381)) (node (node (lf 14295408773) (lf 134701315375142) (lf 14295408773) (lf 14295408773)) (lf 8338874188302428700867) (lf 1603338648727339044) (lf 819747501627588648)) (node (lf 6375596059) (lf 1053962173263995074) (lf 202317723664464) (lf 7896026211044618059816)) (node (lf 127005875298467) (lf 14430134467) (lf 2105593) (lf 1080963978207559734))))))
set_option maxRecDepth 524288 in
private def p18703 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8ec166438b946201cc03b80710d7e1264247849b14761b9437686df0dee28b4334864f133a0e2a51dc07300ee1264247849b0dca1bb436f8a2d145e28e63278668946328c437b85690d9128ce0d78244946328cc37a4a2f80ee01c451846f58dea1bc42b686c88deb28bc37a85630d9128be03b8075145d28ce03b80710d1e1944519856f0d9128de08382ac946b19543454a338dbe28c61e3838a8db3170437c85cd05861b62517c4e10a9d28b61f88472945702d40554a2980220792320c48d0909016e198864100b527760c480c313b9289e2d985af03d528962768552944712540bc4a218c82191a50fc035011d12be25783fd08fd28760c580db02b50e1e2b783a2815f03540c1816502b501ee0f381e9052a0aa2016c0af005a0e1c03d45db89ea176a50dc4f70b55286624c85f0942f0d0c1ae4a1584da0a22509c5cd0be90be617c82f70b5528463048582941f0a4415340cd819a00ba506c3bf0685282e0298191015528262e58603095217e2503c5610ab128162ae8a0389ce1432500c55d0aad27b602989ec93ff065417249fd855207aa1cac26d032a277a074c45107ea114a017c02f01d1095e12b85f082df02e40b78395011d27ee4bf81e885db0bb41a149e192fe07b24ebc3b7068527162e585f48d6f0c6428646b387b21632358c5610be11aae00e80dd055207b2350c66308d91a762b1825c85e70bcc17885aa8d2717fc4b842bd8c06172c25485f4856b0ad42d182bc8d23186402d460f80e2183a02fc04f00bd01e603880788d1b015c4f0436980e2275a02dc04900b50186024806080f701c403d423180ea08c2198c04f06610cce03b8368865f013c19741f3809e0cca026c04d03e5044602581108227012c089410f8096043a343c3c70711116e2d6845a8d0b1aac342465f8d56197a33ec6ab0cf919de35886a08ceb19dc33a466b8cee19aa32dc6770cb5194633b86508d071a74346464f8d3a193a33fc69d0cfd19b635b86868cc31adc34146398cda1a4a147c691051d18be34886608c1b1acc317428f8c720a3a006c60d00190346068804b1389268624c89a0837317140dc49898b5a26222f1c5ad0bc525ce2d689728a1f16bc28742ab8b660aaa101c0550405082e02a820a840f0154103420580aa0812104c0550411106e2d8841a824f014c093450d8b5e143228ac5af0a2914462d785108a2716bc28944218b62108220ec5b1083910662d88418883f16c420f42a98b660aa2156c5b305590a9e2d982a68bbb16b42ee49818b6626024acc05512b127e624989f78c0617c22edc4f30045116e22d85c50bb527d62b7839a8687015c1a149f38c0217ea4f8c3d9073527be00f832a93db061405549eb80420caa4f4c11701c9279e0d681e893cb0cfc21f49e388ce13724f0c0c5076e02aa4efc0c513bb0ee4055460f8c1e01ea351c3e309b9189e34886268c8318fc30a462388ce135a310c2690155026614080aa80bb00fc04740058132188431186b10d461854320805d000a0cba4edc05504d602aa4ecc3db0155275e012807a811b00fc04646b585de0e02350c6210131018e02480628b2b1ad435085948c8f012402e463d8d4618f231dc63b0c8d183e307809893ab00f412889d3835e079203cc049015a01e24e8c09d050901e603c805d139f186430f446f87e6128423746a980aa1aa24e6c26104be09a412549c7816e0954142461d816e095430e49b7836a09bc12546138c26196a354c26b136d199635a86648cab1aac35446378d6a195231ac1f7056d18ce35886368c331a8c30c461d807a0232307c6210d621872305c03f0121017e31986350c16183c30a8645138e017a4e5c271049527261da80aa938f001419846298d6218a24e2c17d021d18fe358863e938718a435886148c4b1acc31249c18352070e01781c2937f09cc15d46898d6a1a220f7c271048d079e0f3801303dd26f606d8162937700ec04649b980aa09cc4dbc1ad04051a6e02a8273035a0812308c6110d35177e30085f688a716c418b8497083106e62d884530bbd06de0db81b90b55184e30986ae936b047c15d49b381020e924d8c0f9135b16cc4d649af87ce02aa4d6c291055117862d6845b0bc126ae2e389a98b5a17824d3c97f0045269626183ef0ce2195c20649a3807a07a24d0c19d01f605ca4cfc5b107ea115424c80fb083526761e18582933716c414981010551195e3558656933317042fb45c38b5a170c2ee46638d6e198a4cbc0c10509197635b865c85a30b3c168829f0489265600e801f09ed264e1388242932309bc122498f8bb213044c6c6a90d5619c24c5c5af0a1a17bc20c49898bfe17724c3c1b1035e0b4a4c2c2cf05a606bc4c1c2710489110617a84408c0f0eec17a83808bc7181c2f1462b8d2218aa4c0c293054d25d62e589748147028c011497f836206cc2d5497d877a0e024bdc0d9080d25e624983a092ef167c2d2843c92eb062425d49738b8617824b8c5ad0b82177a26ac0c1051111061dd8378887711042d0843a89a3135426885f0899b133426485f092df0bbc1c6896d876a0de24b5c1e3039e008a4b4c49b0be1259e0da824292cb1a9c33dc6b50cf5258e2b784930be125862d485a103f60aea1e8c3d107ca02aa4afc0e302b925762d285a10a4d256e1fc83fb004525660da826f0415255e25083f308d9) (ReplayFast.packedGroup 6 0x2d4e2d2859f08712d4618c8aae969f0ae45a6c18b01b605723fdc2c30ff52d2e16187f696930b0c3ff4b478b92149a53dca7b07012d160ea851496871a2434b857a9683031414542d985b20ae259fc5c10bfe17d259ec02305422cee20085aa9673170456541a1959618040d0476d8eda0b1441f4b37858a1dba58dcb1b10a12cd62cd85f0966706bc2874b31891a17c2597c04507492cb616187f896570c9c0f0851296531a9c2ec4b27827a0d5409c4b2585861c62591c0d502152c8616187fc963f1ffc161885291bf0c6c1d244bf91ba12fc46f4b1d889611144194b1b858a1dca1e4c0b1079115ce1d685728d57034c35545518bd6154255dc3fd0db51b8e2b186e2956312345584a818b622aea1cbc0b9072d273e1368a808d67180c4e740798ace1aca012c02500f128b62488a2c962b123c58a4b0d89162c32572c18f15c9016e24d805a947f172c51f46bf891e1afa37bc55f0ded2b0e0c78ac29633180455f416f807605ba4ccc5ff1331259e1378966962f01bc1ae40038a3e000a58ac15109052c4e0a88b11890216a41694b0f8b460b32586c15115ed2c2e14c82b692e311ac4b84a2188a21062003c45d0875001600e801103d500060028001000e2882103c1ad040d2c26273855f0a1d1aa62d482ba809b086c354400380060132583c5cb07fa12c421c4b058c0617e2581c04102152c060f6827703d52bfe1828a7c95fb124420d4afb8ba213942934ac381c62b0a50fc0b3143d2be60d781e895ef0fdc2404af5831e297a579c5ab05e62bc62788022932306d44c84a1394260b92577c56109e60dbc2a94aed850a15a41454aeb892a182456f46e7835a082a371c23b04b51b8637386e308921b82373c44b088e1b9a574c167011d2b9e1f8840a95cb11f40ae4ae3880e16aa513c48d0741006602b800f0032289c4764ae18ba60afa56fc5690be1194e0a8865295a717345694add89ca143a56ac5a50b3e10fa4b4c5b312d114be26f84fc8a5714bc2cf852a80b715bc04583a48017172456a40038016000c02d4adb8aca143256cc56d0be12b5e1f7840a95ab015c02a852e95a7015402982db05320afa568c5c113112b3e02a805305220aea566c4e50a591546513825e80bf1544293404d80be0132348c5a50b5206fa329c299059d1926247817887930f2434886528c7b18f43244acb8c0217d2564c4ed0a4d2b1e1778378958b17342fb4ac388f6058a325c1b7040515ce19985730c72192a53dc3ff0b170bf42d5409b81360bbc0218022882b010c195841506c1161e2c385e70b15115e22b84d714f60f4251fc4a90c06113c26b83f5147e10e2560c6030bed2afe2e485f4957b16dc2ec4abb87ea2ae62e985aa93af0d7c4eb8362956f118c2294ab589c213f2559c18714ed2ac61b883a2955f1394286468b89c21a2c2a54aad852e03d41554aab8ae2138c2a54aa9861e0c8401149ef802227ba33ec67d0d312a9e037822c954b17242ef4aa38cb6102a550c5650be12a7e24d83a0953b119420d4a9b80de117419f835e953301bc0a04a978b9e279227fc4e109fd2a561b3854a95270d9c2364a9187e21032547c3f7090919fe33f84fc939f12a426c4369804a191c4e783688c27184c2064a8d84de06d41024a8b84d606b410d8204837706ec0de85aa95131284332866f09852a1e06283ea950b03f41564a83816e093c0484a818182061c0554a7f831202aa49fc269049a24ae0d78242842324ac108893e94f7014c53d46bf87fa1afa53ec4e10a012886510832e94f7015c21d4a7984da0b9253bc27101550e5e1cb80910ad20faa53ac045004529ce30185f494e313bc537c5d10b550cc61d88519066129b60c580db024d0a3605b8090850f0a3404f828694d7126c04581788bc7178c53587770a82211a535c5450a7e1dba2f1c8530eea150c422446988d2178a4d2c445134929a626f84fe94cf0fbc222840c94cb03e41544a6389221062530c5c70c0a177252fc0d502b52976273831d0a19296e1fb841894b315742f84a5781720faa345c4fd0cfa1a2a52ac5650b19294e05c809094a3122c1fb841a8b2718dc33d84fd0b26102a527c3ef0c6e102a526c3f7083d292e0ef82aa94930a4c1554a4785260aa2522c48d0116290e0a881769483174c15c4a3d87ea1072351c6090d4528ee1fa841a945f0a441554a2d88be1062497c5d3023e0ae2496c1df13011be611d82d28def139c2a946f1891a0dc423f46ef891e1afa36fc06f06c51b6e2e9811f0da7117421e46c98cde130235fc151090101ce275802280e31b6c369898100e61b2435f86ef0dbe022c36986010dee17fc37c807100ea077c378853f125a093449746ef80e61b6c36982930d92180437b85ff0df2180c37783c7145e194434f8a2d0556077c378853f0afd28b636980f90d7d1bd627584e900451bb6225840b06020e94374c3c3098d19a61b8855287170fdc23f4073871628ec03986690d061bd21c5c38b0dde125435f409984f202620d0c5970be106660d0819901551b9608382aa8db303ec20d407380e61bb41c586ef094a1b642fa447183b20a9a03bc4a50be901ce1c586ef147a01cc03b8a2d08e211cc372849f07da0fcc37485cb089e10e426b8a3f868a106251ec07300ee122424886ed145a1b92518c23b0aa90e2e518838b147717c42d986d2933b)) (q (ReplayFast.packedGroup 6 0x32ae06c817696672ccc1254ca989d6326a653c023029a2f9a1ffc3ff05fd329608c80e49823174c6084ca3829a27a607589e89943097c1308279049531de0f18c76993f06b457f4a71852229c264ec31507f2107a64dc5650a1d32660b18174992f06541674c9581e2053c0bb457385d6152428f857298bf053c62f4ab987fa2ae2142c0a90509324e1348554992309a412149d1814a2742142c0a10509323e0d78248991b06340b14a29803a28a2645c2ef004532260658110846315241184c8785f60de2640c5a90551306e2d78c810b5e2cec60d4c85823e2bfc5208c8384e60812640c291157131862478405029e3184603848498c3123c630848106f6053c0514c7f8296120263ecc6701e60534072813102e531de4b58c7118ed31ee2e88c6b0b5531e615d80df0b5531de07882a89677174c59d4c758a1e169c1534c7381e2008a638c295052e008a635c29b18d531be0c9814098db0ff46304c6b853a008a3b2c2c50ec92ab655682ab052a008a06dc16701b604e20a3c14701d6065c0b84c698ba6100414e85aa98cf12644ad802301e6106a632c17902ee065c0b1492981162a7a10cc11f0569084e07c82ac809f16a415b4001809e0002108c2110432084c49440d781ae03642d54b65833a2d92631c49b070d3186247847e98bf10142404b7d8ec62df262ec4e71463158c5184c5b801e006c028805706560d7a62cc3bf06c1212e29a853f1095153e117854e98af0544242454f86ca153a62ac19f09b9314e26b84dd09560662628c4e10a95313e2e88528989b30f415346a388ce1a8a625c4a916311ace24a8459033e1aca624c06f08ce0d8a147c28f0019311e1eb89e287bf0b742fb43cd87be0f3405549a3835e268a622c44910ed2a7607d8a9c95e313bc57849f18ace0c5c4f84c439796008a620cc29103128ee2288a3a987f0c045eb4c3d838e075c0114c3b8ba207ec27783390a5930e6161877c95ff174c4da4411860a104457f4b118ace2c425d6c567175930de037835e986b0c1457f8b5d15cd30ce3008b190b0a0e542c147b18a6a150c3d84c3195a220fa617cc15185e2e8c3e14c2f982a30b656887d698570a0c1f38586947317644b284fe931328e41c446a18d4219e22e3c5c7131126a62d089a88a43138c2df857103e307c42904c29862e2f5a613c4b7067610ea612c3bd097527661e589d8984700842034a8f893205445474c2186ce0e2260fc2f9068530761828b3898370ffc4b54c198b9217da60bc3ff066e0bfa60ac29314c90df61de837c982707642884c1187fe16aa607c3b506f9303608181e30555302e5fb803f02ed1a5619085108cc3198434a45e18b8a1782302c60508b51ade2b586b698130c641cd4c07877a0dea602c3c7098d300e24f85f498030f4c2c14bff89ca14425fec33f16a92fee2b28adc97f3193c32c4bf782e605dc05a809095c3047c5704a6f8b5e13945374bf583b6145235fc4b10d7d1d8e16182c50ec52fce303843897e32f841664bef82e629b409e49a1893203ec4d0860b02ed2fb61de8b3e8a9b138c2b8854c97d7061c0b94be98a8a14f44254be797c20b3a5f2c3f516f12f8e18e8bd697c30a7c150802297470a6416d85cd17452f7e2b5850c96ef2ddc1d14bdd876a0e025edc5e70bed2f662d485a105b60ae2510c3f514411b2625086c912ad2f5e24c80fb08ca10825eac5d103f613942944b518ad62d42239c14508e52f4e14c8ba297a30a6416d82ce979f0a6416d82cc95e717245794bcd8aca14525d1cba305992f2e2e884f10b551dae162876a93070b4c4c182ce979325942ec4bc78b4e0b325e2c4eb0392143a5bac3f716e92f0e2b28aae978313ac0e6850e977f173c2d54bbb8aca2d6a5cfc565173d2dbe5b7843896ff09fc1304b39956a2a8e55186809367159c5d54327893626ca0d0c1a10ace2dfa0d0c601170e068459c837d17760c9a5decb4b107d2eee1da8bb98ad2160a5dbc3050b252e660fd8b98976b01bc1b04bb38b2e16642934b898b46169c29341a18342179c5c48b870ad20c9a208c4110d012ec63008970975f0a0c2c64bad8c022c425d5c6010b050c9e3e187d680e71454287832700e52ea61fe8ba78ba6047c21e4ba5850609ec0554ba393222c2a588c3d90b0506865888709091e0682589c48f1625162e17d858a9743111c22588848f870b0c3e14b9f8c0a160a5cec6050b852e6e1f18582973317445854b5996b209125cbc03d011d2e5629a8abc972709fc0ea825a8823196c2084b1196fe2c4459c872f0c022e1c59247ef85861fba5c8c22d171f287c1304767858a1d9a5c6caa90a192e2e1da837a971317042fa4b8785b617342fc4b85860a2b5a5c1c2f507760dea5c0c5a9059d2c46247815109022c4420282fb046e0dec051808501ee05da5bfc1a10bd20e3c2c14b7d8eee0b044004b0f961e17e2441c3f107de220a5bdc2cd031a05725bcc5cb0b552dde1c083b507492636261898d0bb12dd623284528d9319943644769858a1da25b9c01503d52dc618c805a96df16942934b6d87fe008a5b5c0e714d52da6336869496cf209c16187f08feb0b0c3fa4b65832e02aa5b1c1fb0a551bb624d86a70d5e18dc33a86ec96c3180c55f4b5f8602016a5aec65b0d012d6e17e82ef0a192d661348584966706f45994b578a722af25aac5cf0a4d) (ReplayFast.packedGroup 6 0x2e9c4da84a704e602aa440c5ed0bca066c0ca84d88eaf12dc565457391ae238c46988d10ae62362381c07d0eae08340378d091142009c03086150c52220444288870dc3110c2d685b101561c0c37086ea910f05ec0c28c89118d22162f285eb19752206037844319dd0fa61f48b9e90fb17942f5858290ef17942f587b18772160a3d5cb650156063c44c47598b2e166c0c4818508791c0e0408d090155115e253845680fb1eac38185990b2e01f43ac833f03f214b23acc5ad0b661d642eb884c8eb3175c381807d10fa14cc2f285ad0bd616cc65d885280fb110c3d5870300de12fc2eb807c8eaf17942f583e7175d12fe2cb859b067610e41dc836080fb16bc2d685b3108e1c0c03784430f56020407385970b3612fc03e833f087a04ec0c485ad01562d94615887680fb110c25f833b066e0cfc040843500f912fe037808101ce16642cb85ad0b3610fc21c8361023a0ee43d88b5519ce21da040c5970b36014c02b843e80fb165c221859b087a047407385ed0b5a01f429980ab0102030c05c83e702f21d62040c06f06c617942d685eb0156020425f8b65018216343ac44bf8bda16b40bc80c705061d62040c5af0bca16b42d885eb007e02dc195858d01021d6203ec5970886166c21e811d01ce17b42d785e50b5a16c44408757081202ac22b8b6502f201f40408893097e02e4195891490f310d409f48778eae14cc3ac47b196ca17b40bc889101551eae2d685b30bae20ca3d3c27b03ee08aa3d0c5e50bd62e6a381c5af0b5a17ac381879f0f421eb43d3844b0a7e1e943d787aa8f4316bc2d685eb0f42222437585370a82222c664888c8f5f0f8c50847a18b5e17942f5844b0a8a150c4428b9b110d1e7e2d685b110ee21e2381c4430f3e1e84685844b0f5e16bc38085351a0a1c0a3d7c5ed0bca343462a85af0f5e34143d84d0d8b5e16b468287b707c61ec43d74d0b8f4216b42d987769a1317942f58c009a0f0f9c2c647a18f4214dc2a185ad0b662134682c5990b2e341a3d0c7a110f9224605c80b306c121f62d685af0b66211a3d0c79f089614f42a287a10a7a16bc2f285ad0bd60cfc3db887d0b051e862cd8597088610fc2cc87a10a4e21f62d785ad0b62223c1f187b68f4317b42d785e50bd60d8409784dd0b0622423cfc5af0b32165c2d685b10f3e1e8443f853d10fa341429347a18b32165c2d685b10a6e150c68388808f3f16bc2cc85970b5a16c43cf87a30a6a1e84683c33f0a4d34162d785b1067e21f243bc5af0b6221dc2a1879a9a0717b42f283e5173f068c26e45bf8ac6340a0f8c5bf03e125562b285ff173e25542c24d0389da155250cc5b11431340606b802297330b6c5cc4cff8b262ca2601c4ed17f91a8660186a099fb08dc1694cfb8ada077c56e4cf983aa33de2b6850e96772cec0114cb78b9612e42fc4c978aca160a549c18f192d294e2e48528931f17bc0ba4955967e0e544cc463d8b7212844c743338bde0972184c2e9066618f41844035806a32da4a9c03d14a51a861f884e1060a13f41b386a092a30fcc549494589da333a4a1c56b0a29250606a80d90901226e24c841e913317b40b9489786da0bfa027c5a1009d000e1d88002912b125c21047bb8f76250c4a8851f12a91eee3dd89410a3225123ddc51d0a36254a3dbc7b7112e1ee43e085330f791ede44a87bb0f6e14e43da47bb8a6a14fc3dd48958a7a150c2a28894912f226c44c853b112d226e29b85411135277e273855f1926277a67ac1bb132533ce2848ce483cb00e40f581e50ada1432137c61d049e06fa0dac1b504de080a447c88f10fa112c44b434387760bd41a14ad38abe2b4a320c3710c8133c624484a5090133be073814299db04041564ceb8942130a674c04513d607b264fcc9f18d62bfa673c439087e064c05583e700da0d82672c04503d9338e29581f901553386638802301da0aa266fc34d0455327e27783410a5932161488c9f19093376080846508390bf62d28481090a0bf46034cdb877a0de2645c5a90b4610f2538c5b314e131b6276852897f307645074bf386ee11fa5a1c401087d2bde4ac82248a972d0c2a54a5792fa2fca4e4c04519150e461c88a56875712c4636432f888a1a1c5fc8ad6847f08fc1198c2e85d7060c06189c8848f060c0ad41bd87560bac197417d848e090c0de8552822305f40884ad389ce155252ec55f14b91b5e2458af68d9b1b3436582c315a21b5a366cad30d9933662768a30970305445c046d988861b8424c86d8953b126454e4cd788ca294266ac31d15b5184e30985d899a718045624a4f949e1a9a668c9ad03d532562478c94999f15742aa4c638c020f7a62fc08b18c5315e2478c5693e3125c4f84b2b8ade2caa5a2c56d16892ac62b08ab09783123c62f4a5b8ada2f0251fc48b14b50e7e2488a3e873b0e7c2f7839c9387270c03044db8c06122426d4ccd83a20a9a665c1f90a5133266198aa4998f14345e28aa8998b049c14b82a895fb118457e4cc383a2260226dc4a509b53306037811f08ba04fa59dcc6b167532fe08b82ba997b09ec2c34cbb84f6161265cc5a10b460392652cbe1004603ac0a68401194932de0598090996b13a418a850c993302740ce8c98856b0ad410d850f1967169c2cf82b8996307d40df4caf8ba214b263ecbe118f932b608e814098fb12644ad8c7d0045))) (q (q (ReplayFast.packedGroup 6 0x9fc2d985ad16fa01640a0811f11ba00960198096803316cc37e400f91ae15a400181c104be003413f828104f2006400780251145003e09a8129005a061c007819f004a22bc458803307a61b82007c5b10b66042c0078043005500b62cb859d0b5a16cc470402b8bda17940c38a77034a0f5445784d7015a0da41de8048803315a400181c104be09fc140801900b2165c2ce85ad0b662df410b83d30d86188408d89110271006601288ae800715a40168002802f0114195400384fe000c02b824d0aa216bc2d88017008a0cac1c183d9115e02b41b440178006005c13f82790056009445788b707660ec4459801913b9012648a8385123d00ae13f800300ae09342a880170b3215a401588af0aaa012445683d91715012645b824d0ad216642aa88b5114e165c13c854900921a3445585270a321bcc1e980988093165c2f281870bed00ae056836904fe000c02b824d0aa201242cc82790ad20e0c01288af114e22a403a802b116a155445b8b8b04ca22b417486470c2a18fc33b833102f61a34455405780060094452402d8786226200dc03b0215000e46b801b04aa093c473801711de000c47a826500ae23b41d8802c80af095402b401b84aa005c14082790126025405888ef003600b402bc057076e273c474402d91d623d4479857711da0b9c19885190c8a18e42ba401b8b5e16c401f8393011e0cac1e9801b16c9005e13f8279002e02b446789c71145005e00b802d119e235413f824d0aa216bc2d8804506560e0c1b488a280e3010c085402d84aa233a00bc01704fe09e401588cf11b6271c451802d0c32187a00bc0490b32165c13f82790ad215dc00188cf11aa238c4e3824d0056228c2a888d30aaa099400b88dd07b20d2c5c5852711b22a2c1c28572802f238c13288a311aa110c47185af0b620f641e98b8b18b6026446c817b075a0e1430740038b5e16642cb85b304fe09e41ec83450a4e005c102817f11e623d447688e504ce085400140178b5e16c400989ea801b09e400e827f0b2e167400680d30b6616b45be82bb040a0ae400b85691865003600680590b3a166c038811501ca060c09c4071802e012e04c83d311a100ce2d685b10b6600cc2228449104d00ce2d685b3119a0602006c27f0502227c2f282790ad2160c2d985af000a005c00e85990b2e166c1a6835307c60f4c1ec83570a4e02ac102817b022a10fc0068919118a244c475891711ee146c212820f0f5100362cb859b087e166429385b30b5e001406485ad0b62003447988c311e223b428d8425111e1e7c1828874801b16642cb8527006613ec1318927118e246c47e82af0096043c17381a70a3e18ac038800c89f713ec3da851b91f2146c28e891c91f323fc28c88f88f6b16bc2d685b10f6a223c10788fa913f09fc46b889f113a098c08b80170b2e16741e98911939e0ae2470c2b916f9235e1e188d18ad22262466c447107d22662f285828c3318643234551804200542a8489385a60634166489183361362446c18f08ee057a445c3710aad2226070815a910f15746498584910b15943d746d989ca172436c8526910312540cf86a290f30c644a147ab87b2289a381c3ef088e1032375c49513ed1b663008bc30aca0d142c146bd83f608aa317c5c9159101ce2b580728c530744109461b81de046422a813e899f2f2455a44a7894608dc5f844a3804605645f3445784761b8c226c25f016e023a21ac1d104b5102625889c485af135c2f7858280fb112403e40818102209a0bfc04503d502ee42588410a722112040c305103100060738443000201f416b808102fe10243ac85ad0b662df40d2811f017604fa204c5970b3a16b42d9859b033a2df408f892f136a2e9c21f8273077e1eaa040c2d7088616b42cd80810d7a1b6437540978b5a025a1d7c33b087d0b5e03e81a30002110c2ce85ad0b6605fc5be84a7125d05fe00085b30ed605fa131c5ad0b662df203ec07d11c106062d885b31039044613f8078819717b42f284570155000622180e700de00040a1402787260172000c0e70b5a16c42d980cb19822d9c037807d0002009c450400180de01f4450844300fa1c0c037800101960444204820d00c2185431f8919097e0d8448d80c307d606f41c689208223044407380cb088601bc43c411181ce032c66084430102000403e85970b5a16c42d9859b08720cec5b385b30222112c5a541118b5a16cc39787d716ca09dc48640978b66025c58e85b10b66206a065c5b10b66206c00085ad012e16cc58e40978b6620a2000c06f0002133c22183630002133c440819b033e12f4037820d00fa16bc2d881811142248c01380610c2a18a413184a3086a231c0658c890222025c46683c902ba0e0c4f74263815216642cb8ccb05d9060600084cf00de110c1b0417f8b5a16cc41940019102098c0cf84431a0601bc03e85ed0b2e17942cd84d707ae11341a2805d1142246c45a892508720ebc056800102fe060446688c71222287416b8a6c889b01f422684091231113625e806f041a01f4226862f0c362464450803100c12206221819f110a066c2f685e51102221c03784cf06c52206221819f0336220444285ed0bca221e1e884d69103340c0cd888100de133c1b0488581021af2440c5ed0bca015c1a284d7077e02aa381c5e50bd62e6c38144a79102165c2ce859b0102) (ReplayFast.packedGroup 6 0x4544278b1b034e17bc44741a7818e04544278ad110a21b5466488490a6a119442181a701de0e12214cad110a2045442786010d45031e08a884f0c022b4442880c7105e16e4373883b0892263424f86a2818f10a408a884f0b961d5c36a87d30e56201c63182df01562d9404c83e7018d10a608a83e9109d0036260846d07860d940064115822a10d421441158fa62274424811515a22144373883b1132208c2258b1b05861ff42e886710bb216e4417811f12c210b2338c843022a2b4442886e710762264411844b0d4e1ab45db8611102a15fc1e1889e886b2274424811515a22144373883b1132208c22586d50cde19c431b8655058617643fe85910b722c6c205882f060210d45ff4429913a212456888510dce20ec44c882308963014214489f9086045456888510dce20ec44c88230896164c5af872a913b2b4442881150dce20ec44c882308962af435786750d4e301440a889d06020c642c98842913b2b4442881150dce20ec44c882308962af43578675098e30141e188150fa6016c39541158aee2b44428853f108615143b9811505862f543fe48998aee2b4442886d5113204542a2853f0ee6210c272831d17fe07240ed895b08ca262a44cc899105e267c395438b8962122c5838b830715226656888510dce20ec22485b90bb21abc33a8899180a205244ccc290e5515ee1e1857e86af137c2bd853316ba0d5a44ac56914311e9e2b28d068cbf16bc55044c389662b2a214cb511029109e411882f07de16e4373883b0896175436a8b1b05861ff4261866f0ce218dc32a865f0e062b5c2ec8429084e039c180810d065a01bc09c835d018622543d383d907a62054055817f030e210c6598ada912b213c08a853f0ba207ec5668842818f01ac03f80c6911f180456f87d290eb0f9c3dac36305da0d823d4c3f715391e7e07f831f08391b9e373846910a11bf618684188de703ec0a146f18b9a2f4414c82db169d1b9e30182c3100e1ff4017c5cd005d1b862e7833f16dd1b0e0ea88788d6b16bc56c46a38bea1734590469585c22b12346c63912b20b32342cce101fa26b233ec3710bce155a33bca250ab6158c4b3464786322b6a322c4970831148629d85208c7f09040df40d185720aec13980d08c7309cc1054631806a04e2313c291183518962588ba8819b157c066461f89622aea30cc4b107fa1bc20f8c6990d0a07c230bc9ad141e03f44f3460f889228e2306c12f0a5115ee2228b848aeb169c14e829b15522b6a2b9c27f0b0915662e484ab0be905861de86b482b7056c0b0818f08fd154613989fe873b040c0788af087030e9424683810739087e10f82048a93010401e81768a3b03645b6451b852229c4621451983be2ab227dc0d502b9023e01d808e897b1014201896a886b07ec2e881db193d10b622e89e487d3172c2ef43d58ac219a2124c02115de09221e4c37114010ede00e801103d10ece0ca8aa48763158c11d825e875b0f1c2bd43a788ba30da1d1c56903a62dfa02fc55d144a2514220805e8727180465d4385998e2f1437a8aa917e90b6608d829905b10da663882aa86af0c1427e434189ca1a52198c29101fa0aaa174c4ef0682149a173c041007204fa140c29115fd099e1488ccc84cb0ef453f4263831e3092127c5a10b520ae2126c53309be15ec33e84fc84630d9c4c489508013180c00483e9015504564248539109d015602a8114842f0a5c0788a4a842b1234107c5b30be1070e18b8894834f0c7420e85a515b506062b6851282ff111c5c2417b838229f20b6c563047615620b4c5610ade30ba0b3c499010e0c941d141318ade24a2097c5a70b3e0ada094c56d03aa2b7208ec087194d04560d68052821f10b41b0410b88ee0572068c1b7040903362738512815b09b44cb40978b9a0ae204ac4ed14a5024e29185250b5501f62fa859f0aa501d610f852a80c3099411840598376092a02bc055056616ac17980df12b6101a029c2f314e9012e08d82b8809301fc0bc40338b9a1804017c2db0bed00b62b4827f086900ae22e8a9880530824373822c804b31ac520401b823a04fa00cc48f18fd003624d839a8007180465b40018b2e167413f80030002098c00682bb00a622740c2804a801b0004001889d04fe098c2cb859d050209e402a88d107a627b448840018b5a16cc13f8b7d003216b42d9827f00360094097800d1172000446e4025803600642cb859d027a0ae402881870095006e2f2856906ae160a00cc0510bda165c2ce85ad0b66166c13f8133025604dc35188dd16fa0ae4012843d087e0cec0ca8098801f16bc2d981ad03d500063b685ad0b6216cc000807d088a209a006c0530bda179426e84d907aa064c04c400989562b2a001c5b30b62003400780090032093c00185ad04fe0a0413c8b7d042e006c09889ed030a047c0148167033e009448188bf119606a40e180cd0c4e18c2014c3a7042e00a42f685e5034a12f41ea84d7077e00ac02e838300c20f2430b860d005900ae02c835a803716cc2d68b7d0b2e167415c82bb030e34244ed401982da006a004c0090bda1a8a004c00304fe085c00c827f0b6616b45be82af0006085c007824f005201640158009027205a446488c113860342004c217005204b403086170c4a183401988bb038600240174033842e06a40e188b8805b24044e088bc8057)) (q (ReplayFast.packedGroup 6 0x5dc1b28472918715bc045825e8afb18442be417d84e205f40288cf48dbb280436e8cce91830d9c34548bf8a46157430085830d9a01f42a98395117b167c2ef48bb8b4e299245cc01d184519de3178095088219da028c5a100a217d22adc4ed0ab522de2e48bdb1449222e11d8bc702d9217e5c08c5690b716a462b42cb90b60b2c320485b8ac2222a403c523043e2fcc01145db8a46176a3d2c0ed0dfd1cfe0d184da8e0f129453946ff8a463132358c48d0d611bbe29181c7187a13cc1d446dd89e6336a366c55d11551366252860309b10e1e2b185f085f708dc24d808b0d9a0bc417d83868d9b148c6538023059632aa365c52316261bbc11b821e8c8b13b42aa85e7157d0c4618886448d8f148c0818c728d8b0304134828a8d8307fc62746bb83be15b463a46b98b6212444fb469d92ca14ba33fc107113519862458a4c8c87076458446318ae2031a292c08b0ade0982290c6590a661482291c52305860b1429286cb0d8a1aec31486c68a4b173456786cc8a472b4436686c1182a1b72290c4df0cfd143e0838c81113511e62b4820e869f137c29984fc85d309c4403421d82f229b43184203951a2c2a0f2c5210cc215f209bc499084104ce2d880d7082605aa06ec4eb035a143a001c2e3000503264db825a80af0acc08f83a900ad014623c83bd190d01362e9843f15aa16a46088b3a806f00dc16182c10f5900de3bf82c510b5003e026821d035a00e4028800f025600dc06482a901ba0a441018ce1014a0ba40934037825608740d6803900a2081c08b8cd10dea00da007c04d043a06b40078207190632cc0f285cd0c5900de4d681e4801f013410e81ad00720144064800f02660aa45c4833918e1003e0288039035a087402680c9001e00dc0768af1168d00de09b813c801f06b410e8039026e003c2928523067200dc09e4137835a087402680c9069e04dc5c482a88c7703fc20e462d85220ae2315cac10975183e2dc860e8a2f025c34244258c0630621d4c5ab043f1014201802283e707cc42f82c50f0907ce16182c10f71044e08982c1058a1cfa089c6ff05861c1a064c03903d613940f2409785f629c2026c04d043a0d4c01c81ad00a20324089821f040e320c2c385c70f6e0c3c6358096837b111c22587a482270d2410e8039001e01444ae8b8915e6087408981ad007207ac028801f19c1044e1a481bc81930d2410e81ad0072014409580c9040e2e2408981bd8a122d1a089c1ad13f9032666881171551013602680c903e6087401c81ad00a2044c6688aa9022e24ca089c1f3043a081c1aa897306922e241548b7c809b01341d48a8a81930874064804d1372251a064c2af03e60d541a4821d035a00e402883a9043e2a341028c8301523344187831915a62aa41bd80c9129206f40898425129d06f6316863b129a10940de894a875317440f983550692087401c8afb0d3a149c4f385ef0ade1694277841b065507ce09981f3009a24d20f9c355043a04cc49d8349126e04ac498842506a624e41d48039001e06b402881f3043e24d20f9c2af0a2e17440f986430c56044c064805315520a940f5469d8d3a08740d6803919a11a7657d84e50692143206cc0d916051666209897a87330e6402e447588ea1cbc384871b04760b0c5e7871888eb1c6c45b85a709ce13cc2cc869d0e1208ec44982cd0df2158c35c855717da0b742ff8b3f015617c423a8ae506f2001404183b08d3b1c2438d823b0b4e224c16684f30b32158c35c855717da0b742ff8b3f015617c423a827d06f2020c34e48b78e3628c438448b5814e0de2459c56309ea22c611c85548d3b08ec34e48af83a20ab20f7c96703de0ada444c159080a0392164c18d05922222456c4f309ea03fa324cb57146a153201bc051006e34020b8c1710c9202e21d0c58d074202dc04648ab8c021612447c56d111e296c55446e58b520fe41fd8c3d0dc922365618af5111a106a1cdc5a30b4e14a2046c3a1011a0e6a454c08b0ade2dda453c23909ea32c2452c239037d070e23281c29147110c09e489f878e15fa44ec3190ead00ae08f802a9133061c65b402783aa09fc5e68a55004e0982447c88f0a19213e2e9884e911f1bd40f0851490a3296c5c6484f887e093c1398426908731ac4214849838a074c01148438ba626fc012483b87ea298a417c5a7053a2e32411c7ef1031205602e8258900f168c2ce85a900b11e7e2d385a3136e14a20adc15b090903fe07780ff004519de27686768da70074369400b80162a922e7c4650f3d08562b78214843f09ac10f42e98b9e0ba23fec25113451f4e0d98cf28ee7119c6814391876a0e422acc6030ab11d5e2af8a028317172c3ab40b9831626f2013c0b9004d1b9e14e8c788dab15a465046d38022318206dc0d501b5002e0058c328d57004435546a98926311a351c601180119c62b68b9289830a6c5e5433383ce07ac0d78332886b1fd441b442d816a2ba2131c47d04c505ae02089a68217063c06a816b021510a623e897c884f168435441a7963215445524115860a112c67f40c78daa2b444288115109e031c0d385cb0eae109c2b288430a8614d43b98849067e2c6425c8c2b19c5109e08a884f034e172c3ab8601018e2b4442886d51992212429a853d10861dcc1c283930802046436984b9135e160a0d3cad110a210a424f84270b62) (q (ReplayFast.packedGroup 6 0x13ac2f780ff083d27662b58bdf070a045c65949cf8b4e0a744728510923b24742a949c983b6072401147ed8a0e189a3bac7710a721dd229ec53d0fd90e5e3ab85af008203ac47786f500462ae42868bdf14b617bc1cb83eb185e32624e3c56d10a126e64dc850c8f370814135825a837b06f43cd49bf937e1442159c2b3027d14665e6822106b903d607a8518938b03fc57e4269848a09a42c349c391ca1bd42864749824a1d22068c5750b5e03424e0c31d08ca1f921d7c45d075d26e63a481170de9269e1a4800f1599201606b813e885f181c2178bc09007301c0d047e5996a14342d284eb0c751d262d3859f01b91b7646c84e90c4d01ce28a831300e5037615d82b901ba320a304c3e1079e02aa256c0a1014e069220ac5cd05c612b42fc42d787c618242338bb50dbe0bb41df82d682e31d2436e8171006626c440141718dba10540b8853500661f9413388048e931d2420a872704ce1c423a4c6dd006605c429a87489347173430085df0e02160a196c46514a20cb451f499784fe1b8a280cb5d0a0121f62b4876f8132163220ac6dd132e161c43e8601175a1734669858304da15a45768285017a05c43b78a0f135a0a440208c8503d2307c0108414932f1b7438089968edf268c420853d0edd268e29a85430ee1265e66986dc931f008400a81e8931b11945da46d78dae0ef40adc3f70916056c06a8484929713c4360484b820226b2380c2e305c221ea342c5b107ee16aa158c0f5055105c60b889a30d0a26320b8c6dd02e208044d389c1032a21ec1588755109617442c3887d00160b6c5d685ef0aba15a45768701050a265c05b84bb0e3617bc4c789c3158616aa0b8c9a7138206544dc86dd1296174463687550a520e6c2c388e104da02ac00582db175a02dc2f7870109760bf40b882ba938713bc0bc86d3138505c608b8a1d02e2270e07b891e93832a9436e49b98dba252c4d383e713722a924dfc00f06b9268e2e889a30a5126360ff85d1131a149a342c1ff06721a1243dc3d307ce02aa049c339080e024a3cecc4510f51e6e3cd84490f3926f61db816a937306544dac2e10155105620a835c935f08dc12d49a796321b721bfc37f063602245bb49a389e22636277868489930e542c141098c1217bc264858281eb042407a498b81fa07a2192c49707f2235c07f83250841262627885a509de03fc20d4973833605024b5c5ef0bd21612425c84b0db9252e19e852a90972a941708c2b109523ae07b88ee90971d4458c8aa5032a02aa3aac33f0ba6047c22e8ad50a4d1bce0cf86f28e9f1244380470589261c062ac893908551b7638085350a7e1b743aa89b11095104e0a186df082605aa36ec7010a8614fc36e874f0e09019e0fd806704511b7638085d103f625a461d806f04522124475853f0fa903d607a80228857119c30186dd07a2252a196c30d01fd0436196810d085518362e8826d0c1925a614e8cbe8e9f17544d885e28a47180c24a84670a461b741e8465385b6194a380c74f13621c023a7c8450e0226c440185d50e9e178a377c5cd05b61bbc378496585f232ba3a7c53917322102033c751187607ec2e8806700da23bc15b82bb05c2282a380c7010e9e07ec2e88c3b12ca1c9a3a8c33d16c51d3e3a885390e9d2596148806f12b60aec4b28117004525960fa81c70451256e0eb83308e031d442a28700907714745df444f889e20ea4aac3770aa5253e2b38968919f124c4674473893611ca05cc495033e05cc05c813c87772b241dd8a24857f2d3415f417d8c0215740be85de8dbb12b4448417d82fa1b724a5cb9f01551bbe3778bd2929309dc13e80aa928f17242fe44b7896e02aa4a2c49914a2106c4a1c3fb18c924ee6468163095a2c122bdc57b00b524e61708424926f050c09f8197024d24d60458c649267096c12f80b7051524c6022807a925307d4011458f831a2faa291c4950b1d015e29180568267148c099404d8a4601321d4c5230751087e291821e8a2f148c28b463b8a4618ea456c523115905ae291816a8dcb148c37248498a46212207fc52301fd223e291888e9087148c42148518a462142417c523105d1a162918684924b148c5d245198a4614622bac5230ae90da62918368897b148c25e42658a46099228ec5230a39247e2918af0873b148c1ce451b8a46146a004c52300110476291811c80a7148c029491d8a462722012c5230049032e29180ca894f148c25349198a4631ea251c52309451bd629186f4922f148c59e49158a462552489c52313bd24462918bf085d7148c17549038a4633821c2c523070924062918ca691ff148c65248fb8a462d9247cc52318f923de2918c768c4f148c31348f58a46319a478c52318e10f3629183cc91df148c63548ed8a462762475c523187923a62918be091cf148c5f340738a4601ca472c5231551238e2918ab28c43148c31048e18a46273a04cc523013123762918a2a8333148c0cc48db8a4627721cac52307292366291896a8157148c05543d18a460f42011c5230045235e291895a91ab15a400548d38aba002a468c2db1411233e2b7820e919b0a6416d892e9197176c518458f8a46180c62944838906100c5c544fd8a7e0c1427e88c8822b0c1408a84fd8b1e164455184fc91932edc59448c78b46169c14a85df1326333a462c24b04e217da239c08b18be) (ReplayFast.packedGroup 6 0x44416b827f0ad201c401642d781ba051c01385690016268a064c0c9044901c64ac81d100e1069e2ea8b2d16ce1fbc5908c350fe9055e0ab848482a70324113414781ba051c35d8340828f03742b4800b1111048e161878281cb0a84200812302a6039206ec0dd05ae30bc0a380a10d46159c5eb80fb08ca24720a3c14706e60f9c0d380dd05ae2f5c4cf82ed13190dce06e82d709322f5c07d8a9d18521ea43058c2f12850b5e0a380dd034e0b5c189837285af0e7c16b437381ba051c4e08373014221421b9c057034e03740a38373138105562e5815486e7266c1b98850805300a4115437387ce01b423283e90f6905560558a0b097210f20a3c9bd01bb0374442837281bb0dcc2b286a30c02069c06e8155070a0e4c0088381080a02ac0488146880b0a0c3d343818aca0f6424d8879063201e460482210a320d8c217834282ab0dcc06e805713b21d8a06ec60106e6159435183810c3a0e141c9801f06f6197c24e80dd080a12d40aa84868c3b015c1e0c5d502250e761618778870315941ec88790632191c03c861d09d20e021b9c373185e0e721b9c9c1034e26e402b870d052601bc523898101da26140e386ff0d1a08ac13d883b05be249427d887b09660dcc19a83c087d301bc30085cb0316226449285f5045615441f4489988ba2264656479d97421e723a4c5b70e91222602b888893b329942d38295052e273e4728ada873b015c1ce49c1834e268e02b89a2937b26e466a831d0b4a015c66e87629373015c0d388898baa22224d1cb2d0a6a1fea444c1f300ae14d42a186e685930a84444418d8592063452f82a8927704dc48ec60b12892466083850f05520c7c18688f090b301bc4cf879b81f6119454e83fb126d120e08181d7038e1b1a00cc87b0296120c00c41a78f36015c6178859034d040e15382ad020623c21cec2c30fb1069e3cd8c2f00ae17240d3839b0a521d8c1ce82a88fcb14ac2c381f910f510ee0ca819108751b1e47886c705511e6e3cd87e517f62f0c1878321039e240a3f2c79b00ae1f9458c8aa5032a30ac2e488590526318c4c08a470156261426184fa90b32c645528195034e0b94295826d19be32f2428c06f020211940a1813f030a069241dc293130228cc16646e1893e1b823f6c10119ad1f963cd87e51302291c1db8041123e279c52947e58f3616cc02b85c9034e14a41cd85a509de0a9c4de82a88f37015c5924775867a12ea3b2c465147d1d7643d85868e9316e42dd88588dcf0b0c3c340278c0215a401346dd95ee19c2313c393041515ae0ad8a508a1b12941648b048a170764109450781fe28ea282c5af0ad627e203bc077127510c60e88cc3005a1e7c153441f8b660a4c4c08a47038e075c076891f10750d0602b876282e306b4102405780ae212c02b8171063a11943f2856d17ae1c22189c565138104864ee86010b9a124420a8461001102f618e841e80af05c405e805709ce157c584875719f22f1427385af0b9a048414e85ab022e0ae45ec899315a504862af84e71239015e05e817117f2015a087c1210571037e01a817880e32e3c1134059941a17d202bc17101be02f402b81db039201640ea843080b317342b286010aea270c08b896905722a2c3808a5480af05c443c85cd00e202f408780570b4a037c0378aa7045207dc0fa84e90682273c08b8cb30b5e0b6c02c83130a0a141c034850b00222c9c072842d04bd142e075808f04bd141e26a8b2701d61c32189cb4506250d061c288e50ada0c4e14480a1018a285a02bc06f045207d44e781f7154e16bc67c85110b560c8402b82f3043e25ec26a8b26824b0c4c5ef406984fa01a4116404b85c6012a06fc341017a05c42e681fb09ca16bc3738c3b139102f60b881250b5e173405e829101be141c0f181cf0752077c4d886f10e19141e0f185070a1226e2127ca8d0f35049650780bc81bf02f40b88cfb024a037c16d839681bf037c2e68bda81bf05c405e829114de283c0f181cf0b9a037c4e140bd817a0b6c3b240bd817a049406840df81be0ae205ec6270a1a01140b885af09ca0c3c48c850b017a093c42840bd8c4e143402281710b5e0c3c47785cd145202f2286c17109ca17345ed850c8d8300f402081788c4f04941a080d0886710ac2558a72868305c42e685af09ca2b745ff8cf70bde15ac1a0830f123210cc16d86c111ca035c0718c0b0e1910ce0b885af09ca0d045ff830f123223bc0388433080e093e06f824e886717344a583a8824b05c4087c565134502f602a82b680e305c403880bd024a0c74087407182e202f45fc812502e201c405e44318faa14e43e8412582e202f430080030316277406ec9250f4e02aa05ec171024a02f406880dd0dba189c3f68748872f1d742a287e881bb049405e8a0f01a32fa43ba40bd824a17340b885650c02000c0c589dd0aea21ec055858d017a03740b8856513ba0494300800310f616340c580ab017a173406841258b9a05c42d784e5067e31a456681ff11ca2ffc007845d06bd01c62d7811f00de330422e8141184e043c190830f004a210c47088fb154e01c42848c68821f117408f8c2700de050466082bd074e0d8c19b80c307d621e44ec839705c6069206ec32101ba16bc09286f516f210cc08740d195b60d8c1ae85a508620342039c56b00e527761708cd2883f144428a85a509d2))))) (q (q (q (ReplayFast.packedGroup 6 0xb0c0328037058603262ea82c501921cc46618112819303e4314839c80cb16ec385403780ca17545be80370d860e8a032c5d501c62d9c0328b7d165a00dc161801901921a9c2ec8abd0b2216e43fd8b3907021fca071c0370586038c191849701ea0e8c07d8c5f00b632743308bdc81c700dc16185d5177a0d4c22480e286a700dc161801901921a9c2ec85b901c703a43f940c98d1219ec3fc83a309c22ad427f83010382038c38c40378b320b0c01b80c90e1624b439840c988e216ea01bc5d70b320b0c00c85d507461fdc1a98b7d0fde04a406487fb0d32195455e402d8b72175401b802d0e9103262ea8b7d019204a458f84b70ff5175e2cc82c317c603d638580f50e31166616180190b32175c305899b0e61182e39b87330e72045439a45d78586166407c85bb0c520b141ceca47073916ee61787d88b330b0c38c80190b3217545de87ef165a04545b345998baa21645be44d98912136217ec48f02a20bf22bdc4471191153e1f786ec88072a4457380e708051516180857a819303245be454384fe1b72032c5d5177a112c5b3404780ca011a29ec71f11921c720bcc19f01f205cc5368178869b0d3440d8449103914b607d851b01fd028605088748a370a7c11b851985a6224c27d4505804209fc4248569135d085e2ea8b7d0a3221640738b67088e0fbc309417981f212540cf817908ce085c09d85050069146624a819f08ce2fba10bc1df042e292c2d3829511ca0602006c4a10019145618288c081eb077c07a4315862a1452287c5250d8a230a18ac50f062a0762082c97d034103ce08280f30de9145651b81071262143a286c99516f1142e300894e88f3180423c44b78ae20eb2135c4b9096d082e135820a890b15c42be447390f61632238c217111d115e372867e8863235c11b86908653180444a40f58ada32d452d8515065203d21d1c3a30e110b5e14982d6885f09ac306441f88c21bca08ac44b02291056224863c872f168c1cb4411891e290a178c2f10b3110363008408873f007c36942e98c061052092c4e902490b1e16382e8872316cc28d43398ac6115a128c7fb1099076647b810281c7230c2a78c5e805b00b422181d901c61c344d88a6501f20a5c0378251126d07660e88629198633346768743088e07643a2402d803200b419c870d0fce142c4d882130fc61f640e085bb14710ce601685b300320a4c20f899b05ae26045238a6508e2008400a84ef0382039c389871109fe28e434085910b6a16e42dd865b075210343788856805b04a40e88629198610c44578ccd19da1d0c3a3874b01fa16a42d384fd0e8215bc016806f073e0c2c19c879f06ba0bfc1c8825e87d30b0c385439f80de119c19c830b06bd0dee17f85a10a59056e130825f04ee092a053c15b06f6029c52f86d6872f16a42868cf086830bcc021832a851b075c542425194ca07662d38bfc81e30b7c16e80aa81c70a4c16b84ef06722d1a016c8f105190066016825100ae17541f4802d0032038c3ea85450eb5038e00c802d03b209441cb87e9052626045238985181a23dc07881510dea0d04092830f01c50e5e02b8019005a076412885390a8a0e5c1498981148e261460688f701e2054437a830f024a1b9c071c0e306720e7c17f43e98d762df20ecc7150a8a1bea016c01900ae07645a481d9005a094402b85390ff604a41d1cc2f0f8907660ec82518032015c16183a30ffe0b0c00c83a304a20fa400c80570e790e8e16180570a7e1fe402b853f058615141d1878487d318a41f44403860211ca1d1c53f080618a41d144038a7e1d1c661871087d330bc3f443a3985e1f8a1cfc4e5181e26fc29542f789de0ce41858403112d0a36481801d0dfd07660ec82a70b4e0a5414b88e51825095612a828c81c7038c46c82f712b90d0629e875e85af1e94523402d805a015c16b85390ff500b61a0802d02521c221cdc237037d0e4e23286de87030c0454d43538fee112c3f8434d8896111c41442d780ae00645a4425180ae21742a1878a834f127c2d08a7283270c745a240718286034c0a0402d8032015c2ea8b1f0a7e2cb200cc019005a2464038402d805a0d0206ec451147900b606e802d00ae03244d14189863e0104210414b91ae119420d84650dfa03fa00cc0dd00e200641ec8b71005a22240a3c601022100b646a80dc8033052c0168019028e03720a5c0dd003201c40c4814a805b03740c4801904fe074401689b70449062600c8c1500e1052e0a581dd039629941b986c682970374153829517121b5419c808511e105260c981910bf100661a080dd00ae032416b8018819309fc2b4812903aa032200cc0dd04fe161c00c89a2819308944ac825a8033175c06e856904fe052406483d3003202ac0fc82510455006602b80dd0baa15a413f80710192070405281a7091e00640a5818902e6039c5968b670fde104459041a781ba15a413f8057019207040d34251869a003c295414987a60374038814904fe02ac0fc82330fca0e6c112833905a60534424414981ba01c4176827f02920e040c88195030e06841c98353112609444b5817486a716a42d388e906720bfc1a9835102810e4e03780dd04fe08b21c0c0710292037417682cf11ce0dce2d185a70672149a176c08507450b5e04e80a107ce180443e41478d762222038c05701ba051c2b4800b0c02) (ReplayFast.packedGroup 6 0xd4c010801f002a075a0bec7950f1e1e4c3c882ff0f19048e2af84e712aa076204ac5c9157e2ff42fb8527032a1dd203ec57106ce152a01bc3c1005216cc09186010a160a5403e856915d6225404a803700161e5c25e886310de2194434886d10e2172c29b86a0812b0f0407c807d02460de4154407d878205f414a83c10246142c07c85b3012a231c03e4295878211c409185650782142c2d986eb012a05f601b87ea812b05f404a417382e60f02091c02902460d620dac039042105ce014831482470f0407c802d02460aa407c849b052e24d42414123805a0f0407c80290246172427681b50a6211042ad88b7144a09c417285ef0b1d048e0b983c100520a5409181f3058a0b0c2434123933e00a43db82c50586048c1ee8780852b00b410ec3c10abe29941098295052e078c4e14173805a0f0407c85b3092a1bac0cf84fb0d6605cc2b1821c854b06ec46241b5836a16fc15244ef8582218226ec86710d6219443684ef10e2137443144ef8f2e21cc2a0886c89bb0fbc2228c1c897b21bc433887110da21ac432886307de111429b8c1c896f0f4426e44878efa1e0c3bd857d0f0d10ae32085a507a90de62d385a306f208d466743c180520f041ac43dd8efe1e2c3bd83c708290f0601483c0851b073c146417989b205e438342b1858a30e2057c4d9056202bc25e8cf086b31e5c160885485af1e8c3e087990f661ef43dc83570f590aae0de87b30f5a11143d1428d8dea273a105c60109ce2b4c443892b1952090a056c5670c020f642c4828513a212ec4f9826d142502562ae84ff0b3e333c2a9809513e60ef466d84bb00420294121407d8c0200a42ae807d09260f742c482850d5210ac05688bd192501f62ae8601005216cc27f859f00fa333c57c82aa817f0d641af83b5017d03d63ab80188053082c2e48029052616cc66182d714ca0a34523802109de12dc07a84868777126c4544029841600a42ff85c280530eec3148028895f014c1af44838ac2126c2d38297095e154c043837118c9012e2e6804a88af1a0c628402980521d32200c3970a25082e1058c150801106e62c87b48803082c3148ad1077700a43f5437b891e12c4403420b95a2082c1498ccd00521c5a105c20b0e190de6300837b0bbd0bd6200850c80ef12945e085a90b4601da13ec6390bed099e4b6858283a3180452c40778c0601dc67841c78486264c05280a90c5617f203ec0150b3e071c03e8555012a17ea0c6c5550aae13cc1bc4095932609c41728021116900a6014826703a200b415388af012a2bbc07e88f0812b00a40e882a70b52099c0168563083628942e48cd9012a18bc1dd867705ea2e4413e89db096a251c55f818d0bd2120220dc0290417099c0e882a7052a082a206c30b18bd082e037820a87d30ce401d83b086f727fc2fa402980522fe41bd439785e62b8a1bdc0290c8600b20e3ccdb0aa500a60e3802900660e5c0e341d78bb6255401141c787d200a4016841b175a075c0e385b309fe0dec206441b805200b44c088c7054d10362ae8601083613fc2c4859f1922333a1bdc59f06f6103466741d783ae0ddc1bd41d783ae071c481441b89fe25b420d444d8b9a0b8431a439793621c32083c5db0046162c2a94029805226c4014895b0e1a291c0768981052216cc377402987d2041c01685b3055a1c3427d80f90426067c146802885630e5c26c8707055605e62d080af19e1041e01683e9020e05e42268482855b17242768529054b13b42e489670c8a15542a88bda82f30fa43864107805a0fa43f681790932041c51b8457055201141524179805a05e40808455055a071c158417988ca04040378851013a05e2206c55d0c021b342c18c91004225b20bec6010b9610340be457d8a6a045227fc60102fb05f42fa448389061f843f187df022a1f7227dc56113f10fa61498a6507d112de27985c905f2149a243c98309f6091605282451125095612a874a89071fa429f87e2886f252411342558e8613fc3a34163828210dc1ad40a399260a22048c2f90146307a01ac16318c900a65118255012200d401442a5854a074414b8c65095e2fdc0b1c091013a058a058c4ef0162149a014c09f00510fae299857c817f02fc1f542f585ea120a226c483049313cc12483cc86f713cc25b425b89de0dea116c44d04b5030e06187b4841708b410582288837167c25b42ff8a7e0452158c2a90b4e16a420d82ff0bde0ac42a941f18902121c2f781f10b0513fe27e8740895f0a4c4788249095d12de2ae8552895f169c1e688f0883b02ac1e8833d06c10f361b78a06873b1144186833706bd0e3e1ba84ae86a7040c0e581dd0d8d0ac602282ef11e20ac217fcc81083902c62d082fe80c702c403142178bb615520bcc9ad02f107c61c78b8a82f3331409f40f58b660a4c1d440458086011415640e383e20eb2004c49305d217344ee800881931734383406585d2156449c83cd0e7e02aa016c02d05861cec01bc2c3005a00dc0328629058a1e2201bcb21005b03d416180370e16032435d802c806f03240168037092a05e2064c03705860064071402d806e0af410b82c3005a03243ed402d8586085c016803700320d4a1c0c3e30dbd0d4e1a980c90e150d4e0cf849501f2084c0b981c114da228c51c4217806e0b0c00c80e301eb0af401b40e38fe616e410b8718806f)) (q (ReplayFast.packedGroup 6 0x640138045179a03342b68b450302011c048859f12d21bd2066c06b0032033402280db97461f1200cc019004e05c42b6804500d62c24187832102e6036c048817d01f90066190830f004e05c42b68301008a01ac00c8b0902e6036c3b4809111de2bfc084876b149e176206dcb090ada01bc67b8a5b0b4a169c093815b070a036c4f441278b4e1694651812682fb23bc57f41738ada326c65485a50b4e167c47289e912d205344db8671049d05c60358b090745056617081f7043104de07d8136808f021407b80468123024412741278ada0e1414c832111ca1bd4048839a817b1dac224876c804f02f4013408f85b6129c378403b8076023a090c3f508aa18ea076c1f51149009e022806b02422c24093802702b203f45a2830f0642296c07682db09461bc20acc71b179e08bc39587290c921cb2096c71b00f7173416d8203179d009e0358121008a16bc654802713ba081403d871a824f2c240228121057a117409340ed8ada2d1419080ed045901ee30085cd05320b6c5e88b8715be11dc03d41278ada047c312849d0d6a1bc40938513168a169c2758977049e17cc57041278ada0c3c190822d11de26dc57082e1166504860358708821316e42db882c820f0b140de405180a2154a07ec769088e1daa07cc45f096d03ce2d280f31135029e2b58a51147e0bbc05340ed936e33dc52d89cb025d03262b68adc81630c841878900815f090447c403f867200fc1d840ad831e02aa04bc143027e06140934093895a04f2048ca8d03fa24ca047c22d011e027c125407b857e0b3a035c5d5001100665848018808b2c2401640398912120201bc55f15b9005e56986f7048602a45634009806e26c4004400f82e6319401e8034801300dc2e6802900120b6c5e88981148e1bc45e78b0b02b206b407e81071519002601b800f0c02002442580391632312c258801700d611e200bc017141d00e601b800900520322004c0370522002401c89ad01da03f415381cb020e00dc0078009007226b4080804508f21804035cb110939011623c8109163100e60078009006e081c00bc6d9052200a44a5898b0551002601b800f13ba1804148804b0b9a00a42d98009135a11e42b4810101da03f415381df02e2072c15d8091025a04ac00b80450072085407c4039806e1734148802913ba05c415d812b025a04042d9849d00720bc4179807a808b180401b85cd052216cc467834103b1005e081893f042d002601b800f13ba0a4402585cd00520024261820702e20adc04980ab0e0201ac3da4009808a003c01b85cd005216cc10383b7131e00240498097080e25fc0568016812f212c01b4093801e081c01b85cd052200a44ee8171015e0aea004c029131e0edc01b82910b9a16cc233800909fe01ec0908406808b00dc00780450b9a00a44ee817103c625a41464045801e00dc4ee8029008a00dc51780ed02020cc42b285cd052216cc049820b03de1bd40df83a8812700dc2e682910b660922022cca90409003e01b80450eaa011401b8207001e1c344d681cb03ba03b4083400f840e011401b85cd052216cc04b89ad020203b4058800f012605f41af8037052217341038097135a04040768045016208040be85b30126003c025835d11da00dc1038097135a040422181df042505f62d9805481f30d041af40b1806e26b407681dd0396173414885b3123e259407c4097806e0a4410380450b9a00a42d9809703fe05f408080ed01fa279c0e78517043a25ec17c80b0812f081c02280370b9a0a442d9817d020203f40e7897b05e2025c17c825a839f0a4453781e8820f087c1c84045806e00a402280c9990a283a029c8ed0749011601b85cd052200a42d98045040e1a6c0d6800f02e218b4054811700a6307c1af80af825a0aa2022c0370b9a0a4401485b312d20aec0be80fd025a04ac02287b7040e02bc0e58091095d02be01b85cd05220aec095812d01fa04040148287131e07a4108897b01920aac4a64045806e173414882bb02fa04ac09680fd020225a401485b30d760a1c12a80af040e073c10882ab020e011400c894c820f157c0834255806e173414882bb02fa04ac09680fd020225a42d98207039e0874048835e84931bd4200421d8a120e5a109c2550e99081e507803683d300a42d989fa83b30f8c1ad41b585c22c1201cc3d906b5005e014898f03d2005c01c89d682fb26b401bc037052629940854123943e10b409d411387d22922085c0290225040e300847281f303b407e802280ef0b3c08585f8808b0a1c1088760806f0f0403b850b006e00a4022808b192a03e4535850f03960774011836d08190116022817c80f725fc50d404580ee0f0401b85b30d6219f412480290246040c57c87fd008a2ac203bc077006e0f041d5807b17061174583407b806e0f0403b84b1178210242f383fd0b96123c2d9838f042625fc1bd86c111f617f413888bb0aa901de01483c1006e123c03d8479036a081c0ec80770439084e10983c0843b00b426e4077878203e401b848f0b66180c0cf80771446095c15341d983b201ea103c3c108e201ea0dac3c10f5200da03dc07b02fb00b43f541738a922fda03dc21d02e616cc1e08037091e074414a82ad00520a1c07c817d0426081c0da807a82fb05f416b4295878203e401b819f00ee136c5118953054d07661e080370ac6) (q (ReplayFast.packedGroup 6 0x1124089400f88ca000c02b85d5001e24f402980bc801f119400184f903ce01bc02a813f02862944355811b00f612645eb819d0312003c672830d185e05fc0fa8a15045501ee25680c30349015600184f903ce01bc232804103da00840d989d70b9a04ca029c01b01f612645eb8a9d0f52302c186831f0b4a16a41fd88d7006a07d40df80af185d000e0358002801716c421082b300a9000e00587550005002e02985690016000a029c05300061c14029807b0ed6000c02b85d5019207743a7876880a701ec02b876b0b7217543b684490bb21a9432e86a70c6e000c2e880910172041c3b480530a1e2dac53340b9892e1194229898907da0c940ff8427021a32ba048c07b00ae1dac2dc85d50eda11242ec86a70cf6000c108820b01da006a03dc003006f17440fd896918762124033400380060af401b876b000602440cf807b0c061aa203dc00308ce015c2ea80c903ba1da407d87a900f602e204dc2c50ee1024601b80030122124c085409188ce1dac02b85d509f2032400d81dd03b21da42488189029623bc041c1ad0b9a10cc17082b6806f000c012c4670b9a180c174810b0bde17b401283d1099a06d2012c06f083617d2002c4910295000e02b8005006e267c0938211000600dc02b8005133e049c10884f90106117401240838ade026c461808301220b1c57f412d832e00aa093c005035600da041c92f04320a6c12740038ade000c4ee818b0c0218243b74037800a187c10a400580ae00dc0028569024e020c10982108107049c19480058baa00dc3b6876b0892042402b84f9010615bc093808b02da03ec535850f038200143078b1b00f6059c06d4127806e04b2041c5d50bb21a9c33d8211010603b60768b1b187e2ad2076c56317ae2a7418f85a51162235a041c01b0382080a01bc03704fe03b41a6810900ae020c55381c11472031a067c5691155020e10b8037810603b41a6810900ae176435386ad0c2200dc2b7808b024e033c2a28592819f1ab430886a70cf6033a041c083028e03b402b8200842f09fc366408381da0d3408480570bb21a9c356867b0402080c0e0871b01061ca439684850e5503b607681ef985207ba076c0ed0036071419682158de21c6a012c11f03b20b9c01288ef0d362bfa109c08b02db0d342ea876b0eda1da42dc80898a9e1762029c5d10e360b641a680570ed61da42dc85d90d4e18dc56b83010ade1bc45e782db05ee123411984a70112014a083c1070ade17540e0805709f200143b5876d0ed216e430783ef0bb22c6c0b6808b0dd905b638d829905b205b40ae86f88417175402b820b001208462ea80c90eda04543b4420b909617540e080570ed61db42dc860f08922c6c2ec84ed0d4e19ec5188503187e1c6a103c5d308b2047c4b084a9087906ae660802b01ee065e0cb819d08ba047c0d58c27015506ae4218337109d049e41e88310a9e2092067c8251042151429740378212015c1a685d90d5a184435386370cf60abc09380371192164c40688130da21b3c18383030e060fbc26f8a690d4e16540d580cf051d068e174860307ae124c2b784670d52135c0d184ab0d2a099446e8978840b1734014871b05b62c2a101ca690e510806084834d0a7907be0378bd708ca2a7418f830d0b4a16a41fd88f5109207d40df822308622a0c0f740ed862e1d942b78497062e01bc23281c3083203f407785a50b520c9442481f501da088c1378b76821f02ac171810e83fb12540cf89e283ef00440a780eb17ed07be23280fb128907a624d8087165d075e24d808711bd03360f688b9019903562d285db029e190204dc08b0ac2126c28788c30a4a29ac0ba823504722d0406a828b153e026c1d2416786e2158450c8167085619f40a7823903ad078e2478bc1100d077e1ed832682d705ac0ecc02116e505fe0ec8900806f00dc44f880a824f20a440e817f101d020e2b0823b076202240418127122203c41b5855683b309044884185848214620b6c37102da222c2d282ca80a317540048b24807f1694028401b807e283c01480190baa006c0f941038132040a01fc01b00321c9a017c1f515fd006e00d802f141e1c72017c01b141e00ba01dc03b139900be00d80570e3611d4395803f0e4216e40ee802f0e4a112426785d906021a9c3328bd1028a11bc0ec402f8e36180c017403f88ea006c38d82990e12015c00c81df0e4a06141fa8a8108a22f445e7803f07162d3411b830d152e13da0efc01b11a21c6a0eec5b90af5044e34e8abc8217180c2e680cb8866027c17485cd0bea2b1425589b4812f0c1420740778b620fdc260832c807f0b6c2e68299144228f42f4807680371754085802d0226175438487630e36158c1d883e90dc60ce44cb8277007e287c05b8011163e1c7c29f84fd022a110c5de8097027e050c00d80cb13da134419d818082271c7438781130e81076639187650e3d073e16187f2837b0b742fd41858e3e045438e4181943e01741ad417d80de119c20e417389ea18fa0b8c4670701056e2d88be4824f13cc1e640fd87f20c42079c01506fd036e24d8934819b07a44f040c98ece2062023c29b105d01162ae87ae806f00dc40b403f84760ce401f83e90022198451885a716f61be201bc83d022a2092013c3750341006600c80c9008a01ac06d803700330064013804701e61442023c31d0033) (ReplayFast.packedGroup 6 0x5dc0a783190775028e11b8241185d02860018251014200a43de40a1800613ba04dc00303e502460018b66811f000c59640898006073c419406580ca211a043c9d502ed01de001876280e7000c5be406b927e1612020c5650c0201044f983bd0eae160c2c28ac7096a244a020c56516b60102033c00300af00245be4041980e27ca01ec0b5172d00560d780150ace0f640f480570c8e139c134401580ce015c020803d00e6104400a806b00d3180403488be80e724fc3668c8e80cf06bc0358757061e2394039895307ce0f4c033823f0162053443d88e3032a05d45e085e900d21bda033c073035e01ac3ab88e500ce1bdc2f481f712dd01ce2b28baa80e3000c128406b985e323a034c55d04cd019e49f8c8f0aba161202bc1af03da00a457c40558b3a0b4a027c57107d5012e04f809d05c900e617c8058806f132c1238038804b0304145401b848a05744c140038016006c001856d0b5e012c01280030036223c00f801114b600da025c5d109ca2b7455789c7134e012c1a38afa8097045c40240378b9a23bc01b404794b6008c0f08072806f008c08b896919060ae2017c56d09d607342894003804a000c59b8066804b009415e801b008e00dc0128003005e0154393404780360094025811f0ada07541c2845d00de01a455380470569012e00188470bc2009201bc1d5006d0096012809b003500de43c8018804b006c012856d03aa171c3618385003233e408b80371965011e038813f030e03ac0d2403785b62022012c01b008e00dc0124047800621142e3804b00ee006c0018037008e20ac001806b108216f402780570bb22044041c6ad0c22227a035c79d088a21fa025c01b03de171c03b801b00062114415883900961d4c4088835078e015c20a404b8eca0cb418f804b00d501de00d81a3003600dc2b7800300ee022c614882b108220e42de806700ae0d34044881e80ef000c393404d8c0607f2015c49101f1006e616802b0035011e0018838805700ac30089dd0b9a01dc041402b808e020c2d7802f023e0564015845d1982135455381db0a3a013436d833711b6272436f87d318d1011e04180470745020e00187ce80ef15942ba8405070a1a8c08740478b5e17343ab8b0909ce157c19081c9070a011c1d481170b562b4c5ec81c680cf2b44027c003108d00d606b8bf680172b44004400395a20024568800b000600d4397400b95a2002c00184f9009e178c3bb8537109a23543eb404f809e020c4ee85cd0ad2177c17180670316040a033c5cd0bbe0b8c4ee856900ce130c08140678b9a177c17186010bea15a425d83b91755013e5688003107e013c03b80670ca62f444668837028a20cc03d8a8908dd019e5688003107e214c4cf80fb00ce20cc0018ad110a620fc2bf869f0cea131c26284430942294441b407780062b444044067878e3102027c00315a21cba025c29b009d003e18d80871561002e025800b09f2003c15e802480cb214c299884c801f119c03780770052174410380370d7a019c007842f19d20c6c0be80650ee60332025c00b0052000c0258a610fae1cbc413827f05da00dc553812d109a070426f809106020c14047881881231404048409b84fe033a047c11107b217a44fa8343162d012e001809b01460c0404780290b8e1f5c397803718be016c42683650786137c299804b053202bc0508870815f0a6414e8c5f01162ac41b788eb01b5012e025844d11d9028e01485c710a502862b8854a8137171c005802900061f5c3978853006e21341a786810cb606ac048c82700f62b5c419408f801600a400185c70102000c2e3808f006e00a4429884d0a660d3c33d8697107e227c40c408f8052020e00185c70fad01ee41f8b1d104d01de08d89728017002c0018465135600a4397406b88ca0cb40538021011d017e0dd822c80a70a6416d899c809f0714453400b83de30a42e680fb0932014c54e83fb08ca01bc0058143009e067416d893a80a701bc54e8bd704520fec1fc831f1251001602081ec8007001400184f900a60a04014861680a7000c00d805300061c2202ac11f0ba6330422e80eb01ee008c28e8337087d00be14d802e80a706ac002c06b0009006e162875a800b001416280030eb5001600285cd0036124c30180ca803700145d680030746015c001805300360d3408485d90d4e19ec02a80050f92164c180806f0ac2017c0fa8aef0e121f343e287cb0a9e0b6c08e405f8ac207040018223040a077c50a812f0145015653487d08037000c00d405380061c24614800580d6000c0028708801f05c40378c490d7a0f942178288800b001400780358c061a54291400f80d6003c00180570422006e5cc87c4801f0424001834d00ae1f2446487c6800b003c0018035003612442308189000a0a6c04140358922067c07d80df083d003e425800309f2003c232803503ce01bc02980a10e12119407d849917ae24ec0c487d3061a30bc0578cce80a7000c2e8807700be0e8a01ac003001e006c07d849917ae2a743d4831f13420fec0198034801f003c2ea800300ae13e403b80530036019c07d849917ae2a743b6876b06020c7c4d085a907f6235c2dc8449099e00d40ff81731635014e23285d10b62079c03781fb18761af44b4842f051213540628412801f17540018057001e070400d805317ae1db43b5809b0602)))) (q (q (ReplayFast.packedGroup 6 0x167c67c85c100161f5a056c00b0b821f5c30080b50ad215ca034c5c1001601a2053c59f1461027e2e0800b006d01ae2e585c1001601ea034c0c900e501560258582808718042c285f7099217d2020c0270c0202ac2c2826d0bed00ee00586010119009e30087b11595005600a86f7177628141918069091600ea00ac4e715b6002c37b8bbb15a6139c30080a700aa010c584801513a6272406c8b2300d61b3404f80d30c82009c49282210282061c02040558dee2eec02a86f709ce18045848adb192e027c03586cd13920e341da82c9124a064402040a789ce2b6c1a8810c80ab002c02a409f95b625bc64b409983c22cac00c40938016024202bc2c1001608340018093100211ac02b4093841a01da03fc3b31631017e300811c80bb17540058108802f072427387570d6e005a026c00b15a20422025c3b9015900be00588530e5e00bc32c864f07121a1c1e1804d107d00f65b483ac807716bc0e8402f95ce20da012c6f90542232a011c00312b1003e2ea800300a200b40058023006e003c044899f0122045422581110c32042401286af172a300c038402580061754028899f0122112c32d866b01821f0a007c00b00ee175403780370006008c0168051084616e422485d90d4e1abc31b86650cea1e6c0488ad7022a0fbc18081110ac20034084800f06e203542a94023800600b400585d50a6a14fc08988d3018900460478846800f114407483f50b62267c2e78011089e288406e876519ba17bc0778023000e0094025805d024200bc28d803d0b9600ea01ec33302d6287c0b7803d02c501762f7833701660764130816f00fe0602025c06f073a008c0088a21133e01bc2f7802501ba03bc3b281211092146c0a94025802200941c983f5002228842f48cdd08b601ca012c0250676004451085e907ea337422780e9150e06e4025402580220e9c228801101ba0094095835e804b0fd4008845119ba10fc2e28072800f303c220837d06b604ac003402387ea004466e80230c0a0094025c27f00e50096008802312d62882011c01108a20fd401188b30c75008e008844f08a203a419b80dd115a02fc60b401187ea173c4cf830d00220094248848b082e22cc02e804b00462c9c2568975024e186a02ec1190045012e22889771916056a012c011061a22cc283401180960c341fa85cf002204041b440118b9611441fa8025133e03a4008804b0b9e16c41d7843f087a06ec0db8349045a179c0dc8073097210da012c99f01d2004402583f50b9e16c42e581bb036e08b42f385ef147604ac0dc822900e5004618683f5138a0c34283804b00220c341fa85cf133e114407485ef082e08b402f811900ba024c012405d8bde2734125809f0731009608c83f50b9e267c074822d08a2239c11980e50246098409e894901320092025c011061a0c741fa85cf133e11442d8804b11ce23a42538b4d024a2a5c17a404b861a0fd42e784510b62012c4bf802301fe0464093813e8097267c22880a7009604640778cb9111a057c0038183069204ea025c5c5061a0fd42e780231092072c03940118016004418e83f50b9e16c42e5897f03d601bc186861b109100464cf80e908a20e2c186831d07ea173c00185b1025a0cec19f8011009601740aa826d04e20962008c5cb05be00440ae812e825b267c07484510716172c18683f50b9e10fc08c8b4d025a04be01188e919f904b62e583f508a210e42f9843b133e03a400185b1054a012c53c8814824b0494011405f81ba0c7c011403b8076004c02f412786920d545a140b389d20ffa03fc07f01661274228835a824b06c40d78b7b130d00761808c20802300740088995122d047e47085f681e303c4166411d84f21612065c1510195029e1fb8453014d02e629d80b88237125435a40018002200a02bc00300ad045e00181ce804f0ef4013411380061fea088c0030fdd043e00187f4821b15745d5410b803a1412084c0030869038e29d80e2820f0754023801880d701ac584410589c62a52081c6370cca030207ccc310baa00de0018bbc8013002423384d88013002401b816519e2168438340378912129400489410c0603e42fa81790b4200da07cc489094a180c38385a108fe33c407c84d7037a0baa07cc1350013000c15e87070b4233c45368489094a2cfc00480f901f701bc03940f981f2134c09f40f98c06188a076c419084216a41fc818501fd037e41b80df106503ae318885281bf037c40c40018002041206fc951018d0336568806680f3000c411406b8aba01ac56940018c02000202ac91500e50006246856700f20f24000820f03420db4214805480030f64000408d8bba01ca000c0790792159c0008c2f091a0e8202ac0550be101e603c8371091a159c066808c81b7249403940cd88fa17c42d981a0811b159c000807906e22d6411e836d091a02342b384b50c12160a046cb3503e101e62b38b310ace1eac2cd848d02ae02341e783e10c4201e205bc5ad0b6601ca046c59b18ae00042468567011a02dc03c40018ace123430085f1000201e2065c85b05a503260ea81290006150a062c003163d030e14289d10c4103061f8840280cb02ec03240bd83f214aa02bc69300ad02e62b881e4816b170403340b18412172432540618352018203dc34d00f502be0018b6700520ac2023c89d024a126c045804701d6) (ReplayFast.packedGroup 6 0xc2025c043001a01cc00d89590c02168c04082cd05ba21ea021c00d003615a402f80430b42168c2e6806102161a32021c56900850036025800d05be01fc067404b97620034041804b0d9a029430080811466089c0334083801a0b7c03fc9f30b02010c2d18a928097003416f809d014a01fc2c0804313e6168c02582d500de030a03fc60112e201fa040c2df014a0b440c78b0e80ff003436682df014a1804168818f161e0294519822500cd003602b887b0152318c16e85cb13e612ec00682dd133209ec033400d98c6015c00682dd04ea08f4196403182ba257c070803080ef0d9c03c4031932a00c201bc03704f901d6568806b801601aa039c01b12b21804667859f09ea09f202cc01b0aca2f14313401b80b2006c552807f0b0e1d741398cdf0179006e5ce88d3175a1b6446a8aa516320e54005807f00ae180403b80950b4e13c40398925077e1d4403a8a7906ba0d84617801b08ca27ba03bc00b163201fc25980da80b32e74033405788d2002c3d7856900a100be2b7805880530b7c0068040802b015c00a8029018d003e007802e80e3003c06f406d801e0282035c00f1011018e007880080a3003c3eb402d801e1cba00bc00f0eed00563df800f800600b400785d50022297400b400f80c6000c007802d00a2180c00a406985fa1a12031c00b00061f0a008c09b0052004200cc39f05fa271a00ac0190029018600c80b08073006401c405d80321baa02cc01913f1013e00c83a8807f006453d4037803206da01ac0190be100c600c85aa8003000423189a9156d000600081c3020230a438d402382d208fc4618b0104b90006614800b16ea0c5c24b84650386106407e85a10b5214b4018800100e6008c4dd8b770bce0f7c28c8a3305122644112403196ea125c18b846501d9000600089f080470c5c03683db06c5006600c85ad0b6603ea00cc023003217942f585848047008c00c890c804700c400c8023121215e44874023804600642d685b3154e01ca011c023006a00644834035868a2ecc05b8003003208ac0d68034804702dc18085ad0b66008c1eb8037003208ac0d685ad0b6616c40488003003200d454d8bb301120d2c222890a806b165c2f2827c804716bc2d685b10b66004400fc091060a01e200cc0b70032165c2f2801f007e16c400b801f0b2e179401183bd0be9008e037801f0b5a00d443b83b9176602840278bb3041a228449189271242246c031851f0c2a23f4319821b004623cc0308904809f16bc2d685b300c900fe19e833500b1007e00f84670f421dcc03785ed0bca00fc4a4819b18de224201fc5970bca28542fb40358b2e17942fa40318b5a16cc062401f8b5a16bc2d9801f0b5a00c44a485b30fad00c62cb859d0bca16b42d885b30062005c2fc8a93101100c62d785ad0b66004400782df101100662d680310b2e17942d9808d08ba01bc25f801912921f5a018c5b1002d007e007801080331d646564017809e000c016801700ba003c005889d011d005e0358003005a00c42af8017003e0e1200bc04500ba000c0168017001e00d400c8069006216bc273806b03b6157c4e488e901ae16ac5fb85e9007d006602e800f001600640474069800600b400b814d00d600c42af8384806b00b40058c5d011d009611d856300d2097c0e980250476158c034825f03a600d2034c085004a00d60a688ca802f002c02e800f011e005c001802d09ce157c334804500ba000c00b8069005a157c27385af091e00642a9837700d627240ed814f006901ae005807680d300b427385af091e002c0238107013200640e681e3075212c41518ad30dee098c06b8086802f002c00b8031020e01da00bc05d001e002c0478003005a002c2ea8073002e2c22018c05d001e00c202ec003008a013c02e802d0ac612543018009033e10cc35480a9046a063202ec00b0f8a013c301804507be1254219404f80060142022c5970b9a0034301804f00d2011400a8050808b00340278597008a157c00586eb0e110116034800d0016017402780930b92172c02287cf0f8e07743e540458016011405d4069801617040278809014e1f5a02ec597001a13ec027c5cd005a013c00680090b82172405086030016165c02e8577108e20dc06380eb00ca1f5c4b180811182206202ec5c10b9a00b4006800b018a2204397404f8b820034301800b0fae046c3974015892a0e1a006c5c1009e02bc005804f001e023c00585c10b9201ac027801500ba00342e6859f01f201a404187ee80d315dc068853919f21f4200ac04f001e173401685c100160054018c00b011d0036027800f0016023c02785cd001a00b42e0800b002b03140348014801b1734027802d0ac202d4007806b001617042e485cb013e017435386af0c6e199433a80311106102c180804d105600343934031801617042e4806b009e017435386370b9a00b405a803106022b9c087405d96ae01c2018c09f0b9a013c01680b50706151c007806b0016172c2da80f50bb21a9c31b8665022e1c0c56b803100ba10544ab83c50611017602e804e81271704049404f8b8201ac00580f9104e02b406280b3009e1f5a05ac59f07a9013e2e085c90142172c0058833108e02d418083571032202402783c300b6002c397404f801617042e480a10b3e013c33984c6809f013c51880c6816b148456b40b3816a)) (q (ReplayFast.packedGroup 5 0x3c221802d008e126c0458011003203cc00d805b06020c2c0b08a57002e0bec33c817b04bd006e24d856f01e6181c045804707960f6c01f85a9053e10e4011826a8033317c098830b06360f2c1ed88ff11d2028c07840178cda00541b2860715562d4c5fe806c801f00b402680070122000c01780f9000a031400681030cde003c3748130801f013400a80470022040c337808b093615bc1b284c707e20f0c1d2830115ce2ce432c857908ad00260038091000600bc07c808900f600b4081866f19d5001e0008003801a005400280c500f2000c008800901f20f1c00b8019009a0d9c007800701121b24250844304620c0409b802c801f01e400a804d06ce03141e38091003e0fc4197800f18420224221864d0cc61b84236401980321afc01640198032022400480f90006004403c8005018a006c048801f065d006e00b800d005a0fdc2e48c5700d22c341b98c068033005c2e48079001a00541b28367009a00b417e885f18ae2c5424780cb0be616a401a8253046e013c07b8410802f00140628079001203e41e3800d002a000c00884e100da01942b8824d00fa152c00f804d06ca2a3c01640098006004403c800d002a00140628009009a0d9c00b806d00ca15c408285150d161a3c04883010cd6001c03881a71459005e00680030022006c2f7855900f200240268603057a10945b0808905ba0b7c24f83f3015601c4333802d0cae066402480e70056025c0484003800601b409480668007003400a8079000a03142b88003002e15b400d80f9078e0074026801900590076082868f0ca200745a2401b80ba00b2001c003008a0014062800d002a14ec00d80b900c5006e2b882db179e17dc11786030a9a00f407c4003800a031400680150ae2138c2b686b901f2064c00b80e3000500360168053004a2df2001c00300c5001603a80050c0200345dc4005800a1704009c00b00a1001601d806f0c02003401080270b1a047c01d8601001a00842c68283003600cc00985a9006e0a8414f810d185e08a4002813902920102002c00b000a0c4c58140218c021774300800d021a004c14f8269010200ec00d80330b5200dc2c3800d021a00542b3800b003601b44928acb09660ef41df804d00ee1eea009c03b001a0434009801b185e00844c182450062130c492858680430034086801304d2318c02b86010aca0c4c52a8283159600a402a82d48027033400985651789004e0068587019a318c006801b0c020a0c565826b0072010c037802100260d74195846506c1010e4d9800d8006010c006801b0c022564039804b18c609f401b8209053e0164617801b0c02020416985f508f6) (q (ReplayFast.packedGroup 1 0xc01780050002024407c856f148a1afc073808900f6299c31b89a50cde127c26386cb0786075a002c0030ade003400a8005018a013400380450012) (ReplayFast.packedGroup 0 0x15a201ac009800b005a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18703 : (runProg 6 (evenMask 217) (s18703,get4 s18703 0) p18703).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h46 h54 h64 h69 h76 h94 h96 h100 h116 h119 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u31 := (R u32 (R u30 (R u28 Z1607 28) 30) 32)
  have u24 := (R u32 (R u30 (R u28 Z1617 28) 30) 32)
  have u16 := (R u32 (R u30 (R u28 Z1618 28) 30) 32)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u63 := (R u127 Z3211 127)
  have u29 := (R u62 (R u32 (R u30 Z1504 30) 32) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have u14 := (R u62 (R u32 (R u30 Z1516 30) 32) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s18703 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5325 u26 26),(R u1 Z4 1),(R u1 Z4 1)⟩,Z961,(R u121 Z2125 121),(R u127 (R u126 Z3292 126) 127)⟩,⟨⟨Z288,Z5781,Z288,Z288⟩,Z1224,(R Z2344 u125 125),Z3782⟩,⟨⟨(R u76 Z482 76),Z6474,(R u76 Z482 76),(R u76 Z482 76)⟩,Z1712,(R (R Z2585 u54 54) u58 58),(R Z4915 u14 14)⟩,⟨(R u7 Z723 7),(R Z1923 u69 69),Z2920,Z5094⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5377 u26 26),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1008,Z2188,Z3382⟩,⟨⟨(R u71 Z322 71),(R Z6022 u116 116),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u121 Z1280 121),Z2402,Z3835⟩,⟨⟨Z531,(R Z6666 u116 116),Z531,Z531⟩,(R u100 Z1754 100),Z2635,(R (R Z4943 u14 14) u26 26)⟩,⟨Z799,Z1974,(R u121 Z2956 121),Z5152⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5403 u26 26),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1067,Z2240,Z3645⟩,⟨⟨(R u71 Z368 71),(R Z6174 u16 16),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u32 (R u28 Z1399 28) 32),(R (R Z2475 u46 46) u64 64),(R Z4114 u14 14)⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z7612,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,Z1805,Z2679,(R (R Z4968 u14 14) u29 29)⟩,⟨Z864,(R Z2024 u119 119),(R u127 (R u121 Z3045 121) 127),Z5190⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z5501,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,(R Z1128 u94 94),(R u76 Z2281 76),Z3729⟩,⟨⟨(R u65 Z430 65),(R (R Z6342 u16 16) u116 116),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u127 Z1597 127),(R u57 Z2512 57),Z4554⟩,⟨(R Z650 u69 69),(R (R u100 Z1869 100) u116 116),(R u126 Z2806 126),(R Z5071 u22 22)⟩,⟨Z909,Z2072,(R (R Z3121 u92 92) u116 116),(R (R Z5228 u22 22) u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5338 u26 26) u29 29),(R u1 Z15 1),(R u1 Z15 1)⟩,Z968,Z2151,(R u126 Z3304 126)⟩,⟨⟨Z292,Z5805,Z292,Z292⟩,(R Z1232 u96 96),(R u126 Z2377 126),Z3803⟩,⟨⟨Z486,(R Z6514 u24 24),Z486,Z486⟩,(R Z1735 u36 36),Z2596,(R (R (R Z4921 u14 14) u22 22) u26 26)⟩,⟨(R u71 Z740 71),(R (R Z1945 u46 46) u54 54),(R Z2928 u119 119),Z5098⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5383 u26 26),(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1020 u92 92) u116 116),Z2212,Z3422⟩,⟨⟨(R u71 Z332 71),Z6070,(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R Z1337 u92 92) u94 94),(R u127 Z2433 127),Z3860⟩,⟨⟨(R u76 Z573 76),(R Z6807 u24 24),(R u76 Z573 76),(R u76 Z573 76)⟩,Z1758,(R (R Z2661 u116 116) u119 119),(R (R Z4947 u14 14) u26 26)⟩,⟨(R u1 Z817 1),(R u7 Z1984 7),(R u121 Z2963 121),Z5160⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5408 u26 26),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1074 u69 69),Z2248,Z3665⟩,⟨⟨Z387,(R Z6234 u16 16),Z387,Z387⟩,Z1485,Z2482,(R Z4235 u22 22)⟩,⟨⟨Z628,(R (R Z7716 u24 24) u116 116),Z628,Z628⟩,(R u100 Z1848 100),Z2735,(R (R Z4974 u14 14) u29 29)⟩,⟨Z894,(R Z2052 u36 36),(R u127 (R u121 Z3055 121) 127),(R (R Z5198 u22 22) u26 26)⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z5564 u29 29),(R u76 Z184 76),(R u76 Z184 76)⟩,(R u71 Z1158 71),(R u76 Z2287 76),Z3738⟩,⟨⟨(R (R (R Z461 u12 12) u14 14) u26 26),(R Z6366 u31 31),(R (R (R Z461 u12 12) u14 14) u26 26),(R (R (R Z461 u12 12) u14 14) u26 26)⟩,(R u1 Z1666 1),(R u121 Z2541 121),Z4603⟩,⟨Z683,Z1894,(R u126 Z2813 126),(R Z5078 u26 26)⟩,⟨Z913,Z2076,(R u126 Z3202 126),(R (R Z5232 u22 22) u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5367 u26 26),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u28 Z978 28),(R (R Z2162 u46 46) u58 58),Z3335⟩,⟨⟨(R Z296 u69 69),Z5840,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u121 Z1265 121),(R u126 Z2386 126),Z3823⟩,⟨⟨(R Z515 u12 12),(R (R Z6594 u31 31) u116 116),(R Z515 u12 12),(R Z515 u12 12)⟩,Z1743,(R Z2610 u116 116),(R (R Z4931 u14 14) u22 22)⟩,⟨(R u71 Z748 71),Z1954,(R u57 Z2940 57),(R Z5108 u29 29)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5387 u26 26),(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1046 u22 22),Z2224,Z3493⟩,⟨⟨(R u7 Z341 7),Z6086,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1378,(R u127 Z2439 127),Z3866⟩,⟨⟨(R u76 Z579 76),(R (R Z7200 u16 16) u116 116),(R u76 Z579 76),(R u76 Z579 76)⟩,(R Z1788 u36 36),(R Z2665 u119 119),(R (R Z4952 u14 14) u29 29)⟩,⟨(R u65 Z845 65),(R u7 Z1996 7),(R u126 (R u121 Z2997 121) 126),Z5173⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5413 u26 26),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1108,(R u100 Z2270 100),Z3677⟩,⟨⟨(R u1 Z398 1),(R Z6298 u16 16),(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z1497 u94 94) u125 125),Z2495,(R Z4271 u26 26)⟩,⟨⟨Z635,(R Z7821 u116 116),Z635,Z635⟩,(R u100 Z1855 100),Z2764,(R Z5044 u14 14)⟩,⟨Z901,(R u100 Z2061 100),(R u121 Z3059 121),(R (R Z5203 u22 22) u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5582 u29 29),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u71 Z1169 71),(R (R Z2319 u46 46) u61 61),Z3760⟩,⟨⟨Z472,Z6386,Z472,Z472⟩,(R u65 Z1694 65),(R u121 Z2548 121),Z4675⟩,⟨(R Z699 u94 94),Z1905,Z2826,(R Z5083 u26 26)⟩,⟨Z926,(R u57 Z2089 57),(R u126 (R (R Z3210 u94 94) u125 125) 126),(R Z5317 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5371 u26 26),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u28 Z990 28),Z2183,Z3353⟩,⟨⟨(R u7 Z317 7),Z5860,(R u7 Z317 7),(R u7 Z317 7)⟩,(R u121 Z1274 121),(R u126 Z2393 126),Z3828⟩,⟨⟨(R u76 Z523 76),(R Z6622 u116 116),(R u76 Z523 76),(R u76 Z523 76)⟩,(R u100 Z1750 100),Z2619,(R (R Z4937 u14 14) u26 26)⟩,⟨Z788,Z1968,(R u121 Z2951 121),Z5146⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5397 u26 26),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1056,Z2236,Z3559⟩,⟨⟨(R u71 Z364 71),(R Z6110 u16 16),(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1390 u92 92),(R u127 Z2446 127),(R (R Z4058 u14 14) u26 26)⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R (R Z7481 u16 16) u116 116),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,(R u100 Z1794 100),Z2671,(R Z4960 u14 14)⟩,⟨(R u65 Z853 65),(R u71 Z2012 71),(R u57 Z3021 57),Z5181⟩⟩,⟨⟨⟨Z141,Z5476,Z141,Z141⟩,(R Z1123 u94 94),(R u76 Z2275 76),Z3712⟩,⟨⟨(R u65 Z422 65),(R Z6326 u16 16),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1591,Z2503,Z4351⟩,⟨Z644,(R (R u100 Z1865 100) u116 116),(R Z2770 u125 125),(R Z5054 u14 14)⟩,⟨Z905,(R u100 Z2068 100),(R (R Z3092 u58 58) u64 64),(R (R Z5208 u22 22) u29 29)⟩⟩,⟨⟨⟨(R (R Z268 u14 14) u22 22),Z5759,(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,Z1212,Z2332,Z3775⟩,⟨⟨(R u76 Z478 76),Z6422,(R u76 Z478 76),(R u76 Z478 76)⟩,(R u65 Z1701 65),Z2560,Z4703⟩,⟨(R Z704 u94 94),(R Z1919 u69 69),Z2884,(R Z5088 u29 29)⟩,⟨Z950,(R u121 Z2117 121),(R u127 (R Z3260 u125 125) 127),(R Z5321 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5334 u26 26) u29 29),(R u1 Z6 1),(R u1 Z6 1)⟩,Z964,(R u121 Z2126 121),(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨Z289,Z5790,Z289,Z289⟩,Z1227,(R Z2345 u125 125),Z3784⟩,⟨⟨Z483,Z6478,Z483,Z483⟩,Z1720,(R (R Z2586 u54 54) u58 58),(R Z4916 u14 14)⟩,⟨(R u71 Z733 71),Z1924,(R (R Z2925 u116 116) u119 119),Z5095⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z5378 u26 26),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1017 u92 92),Z2189,Z3385⟩,⟨⟨(R u71 Z329 71),(R Z6042 u16 16),(R u71 Z329 71),(R u71 Z329 71)⟩,Z1282,Z2428,Z3854⟩,⟨⟨Z532,(R Z6682 u116 116),Z532,Z532⟩,Z1755,Z2655,(R (R Z4944 u14 14) u26 26)⟩,⟨(R u76 Z802 76),Z1975,(R u121 Z2957 121),Z5155⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5404 u26 26),(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1070 u69 69),Z2242,Z3647⟩,⟨⟨(R u71 Z369 71),Z6178,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u32 (R u28 Z1401 28) 32),(R (R (R Z2477 u16 16) u46 46) u64 64),(R Z4126 u26 26)⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R Z7621 u116 116),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,Z1817,Z2681,(R (R Z4969 u14 14) u29 29)⟩,⟨(R (R Z885 u22 22) u26 26),Z2030,(R u121 Z3046 121),(R (R Z5193 u22 22) u26 26)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R Z5540 u29 29),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,Z1129,(R u100 Z2282 100),Z3733⟩,⟨⟨(R u65 Z431 65),(R (R Z6346 u16 16) u119 119),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u127 Z1598 127),(R u57 Z2518 57),Z4562⟩,⟨(R Z651 u69 69),(R (R u100 Z1870 100) u116 116),(R u126 Z2807 126),(R Z5073 u26 26)⟩,⟨Z910,(R u100 Z2073 100),(R (R Z3123 u92 92) u116 116),(R (R Z5229 u22 22) u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5363 u26 26),(R u1 Z17 1),(R u1 Z17 1)⟩,Z969,(R (R Z2157 u46 46) u58 58),Z3318⟩,⟨⟨Z293,Z5809,Z293,Z293⟩,(R Z1233 u96 96),(R u126 Z2380 126),Z3805⟩,⟨⟨Z491,(R Z6518 u24 24),Z491,Z491⟩,(R u100 Z1739 100),Z2605,(R (R Z4922 u14 14) u22 22)⟩,⟨(R u71 Z742 71),(R (R Z1948 u46 46) u54 54),(R (R Z2929 u116 116) u119 119),Z5099⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5384 u26 26),(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1021 u92 92) u116 116),Z2213,Z3427⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z6074,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1339 u94 94),(R u127 Z2435 127),Z3861⟩,⟨⟨(R u76 Z574 76),(R (R Z6837 u24 24) u116 116),(R u76 Z574 76),(R u76 Z574 76)⟩,Z1763,(R (R Z2662 u116 116) u119 119),(R (R Z4948 u14 14) u26 26)⟩,⟨(R u1 Z819 1),(R u7 Z1990 7),(R (R u121 Z2964 121) u125 125),Z5162⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5409 u26 26),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1075 u69 69),Z2254,Z3668⟩,⟨⟨(R u1 Z389 1),Z6278,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1487,Z2487,(R Z4254 u26 26)⟩,⟨⟨Z629,(R (R Z7721 u24 24) u116 116),Z629,Z629⟩,(R u100 Z1849 100),(R (R Z2740 u54 54) u61 61),(R (R Z4976 u14 14) u29 29)⟩,⟨Z895,(R u100 Z2057 100),(R u127 (R u121 Z3056 121) 127),(R (R Z5199 u22 22) u26 26)⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),(R Z5570 u29 29),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,(R u71 Z1161 71),(R u100 (R u76 Z2288 76) 100),Z3739⟩,⟨⟨(R u76 Z467 76),Z6370,(R u76 Z467 76),(R u76 Z467 76)⟩,(R u1 Z1672 1),(R u121 Z2542 121),Z4614⟩,⟨Z685,Z1900,(R u126 Z2815 126),(R Z5079 u26 26)⟩,⟨Z914,Z2080,(R u126 Z3204 126),(R (R Z5233 u22 22) u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5368 u26 26),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u28 Z979 28),Z2171,Z3337⟩,⟨⟨(R u7 Z305 7),Z5845,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u121 Z1268 121),(R u126 Z2388 126),Z3824⟩,⟨⟨(R Z517 u12 12),Z6602,(R Z517 u12 12),(R Z517 u12 12)⟩,Z1744,Z2611,(R (R Z4933 u14 14) u22 22)⟩,⟨(R u71 Z749 71),Z1963,(R u57 Z2945 57),(R Z5109 u29 29)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5388 u26 26),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1051,Z2230,Z3498⟩,⟨⟨(R u71 Z361 71),Z6090,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1381,(R u127 Z2441 127),Z3868⟩,⟨⟨(R u76 Z583 76),(R (R Z7246 u24 24) u116 116),(R u76 Z583 76),(R u76 Z583 76)⟩,(R Z1790 u36 36),Z2667,(R Z4955 u14 14)⟩,⟨(R u65 Z847 65),(R u7 Z1997 7),(R u126 (R u121 Z2998 121) 126),Z5176⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5415 u26 26),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1112,Z2271,Z3691⟩,⟨⟨(R u65 Z415 65),(R Z6302 u16 16),(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R Z1498 u94 94) u125 125),Z2498,(R Z4295 u26 26)⟩,⟨⟨Z637,(R Z7822 u119 119),Z637,Z637⟩,(R u100 Z1857 100),(R (R Z2766 u119 119) u125 125),(R Z5045 u14 14)⟩,⟨Z902,(R u100 Z2062 100),(R u121 Z3060 121),(R (R Z5204 u22 22) u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5584 u29 29),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u71 Z1172 71),(R (R Z2320 u46 46) u61 61),Z3761⟩,⟨⟨Z473,(R Z6394 u116 116),Z473,Z473⟩,(R u65 Z1695 65),(R u121 Z2550 121),Z4694⟩,⟨(R Z701 u94 94),Z1908,Z2848,(R Z5084 u26 26)⟩,⟨Z940,(R u57 Z2095 57),(R u127 Z3247 127),(R Z5318 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5373 u26 26),(R u65 Z27 65),(R u65 Z27 65)⟩,Z997,Z2185,Z3355⟩,⟨⟨(R u71 Z319 71),Z5866,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u121 Z1276 121),(R u126 Z2394 126),Z3829⟩,⟨⟨(R u76 Z525 76),(R Z6646 u116 116),(R u76 Z525 76),(R u76 Z525 76)⟩,(R u100 Z1751 100),Z2620,(R (R (R Z4938 u14 14) u26 26) u29 29)⟩,⟨(R u76 Z791 76),Z1971,(R u121 Z2952 121),Z5148⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5399 u26 26),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1058,Z2237,Z3613⟩,⟨⟨(R u71 Z365 71),Z6122,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1391 u92 92),Z2449,(R Z4062 u14 14)⟩,⟨⟨(R u76 Z594 76),(R (R Z7484 u16 16) u116 116),(R u76 Z594 76),(R u76 Z594 76)⟩,(R u100 Z1796 100),Z2673,(R Z4962 u14 14)⟩,⟨(R u65 Z854 65),(R u71 Z2016 71),(R u57 Z3022 57),Z5184⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5479,(R Z162 u12 12),(R Z162 u12 12)⟩,(R Z1124 u94 94),(R u100 Z2276 100),Z3713⟩,⟨⟨(R u65 Z424 65),(R Z6330 u16 16),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u127 Z1592 127),Z2504,(R Z4403 u29 29)⟩,⟨(R Z646 u69 69),(R u100 Z1866 100),(R (R Z2771 u119 119) u125 125),(R (R Z5057 u22 22) u26 26)⟩,⟨Z906,(R u100 Z2069 100),(R Z3118 u116 116),(R Z5216 u22 22)⟩⟩,⟨⟨⟨(R Z270 u22 22),Z5768,(R Z270 u22 22),(R Z270 u22 22)⟩,Z1215,Z2334,Z3776⟩,⟨⟨(R u76 Z479 76),Z6434,(R u76 Z479 76),(R u76 Z479 76)⟩,(R u65 Z1703 65),Z2576,(R (R Z4904 u14 14) u22 22)⟩,⟨Z705,(R Z1920 u69 69),(R (R Z2899 u54 54) u64 64),Z5091⟩,⟨Z952,(R u121 Z2119 121),(R u127 (R (R Z3261 u119 119) u125 125) 127),(R Z5322 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5335 u26 26) u29 29),(R u1 Z7 1),(R u1 Z7 1)⟩,Z966,(R u121 Z2128 121),(R u126 Z3301 126)⟩,⟨⟨Z290,Z5796,Z290,Z290⟩,(R Z1229 u96 96),(R Z2346 u125 125),Z3787⟩,⟨⟨Z484,(R Z6486 u116 116),Z484,Z484⟩,Z1729,Z2592,(R Z4918 u14 14)⟩,⟨(R u71 Z736 71),Z1931,(R (R Z2926 u116 116) u119 119),Z5096⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5379 u26 26),(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z1018 u92 92) u116 116),Z2198,Z3413⟩,⟨⟨(R u71 Z330 71),Z6046,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1322,(R u127 Z2430 127),Z3858⟩,⟨⟨Z535,(R Z6702 u116 116),Z535,Z535⟩,Z1756,Z2659,(R (R Z4945 u14 14) u26 26)⟩,⟨(R Z808 u96 96),Z1976,(R u121 Z2961 121),Z5158⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5405 u26 26),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1072 u69 69),Z2243,Z3649⟩,⟨⟨(R u71 Z370 71),Z6202,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u32 (R u28 Z1412 28) 32),(R (R (R Z2478 u16 16) u46 46) u64 64),Z4130⟩,⟨⟨Z599,(R Z7622 u119 119),Z599,Z599⟩,(R u100 Z1845 100),Z2684,(R (R Z4970 u14 14) u29 29)⟩,⟨Z891,Z2038,(R u121 Z3047 121),(R (R (R Z5194 u22 22) u26 26) u29 29)⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),(R Z5549 u29 29),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,(R u7 Z1145 7),(R u100 (R u76 Z2283 76) 100),Z3735⟩,⟨⟨Z436,Z6350,Z436,Z436⟩,(R Z1600 u96 96),(R u121 Z2535 121),Z4571⟩,⟨Z679,Z1871,(R u126 Z2809 126),(R (R Z5074 u26 26) u29 29)⟩,⟨Z911,(R u100 Z2074 100),(R u126 Z3200 126),(R (R Z5230 u22 22) u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5364 u26 26),(R u1 Z18 1),(R u1 Z18 1)⟩,Z970,(R (R Z2159 u46 46) u58 58),Z3323⟩,⟨⟨(R Z294 u69 69),Z5814,(R Z294 u69 69),(R Z294 u69 69)⟩,(R Z1234 u96 96),(R u126 Z2382 126),Z3806⟩,⟨⟨Z493,(R (R Z6526 u24 24) u116 116),Z493,Z493⟩,(R u100 Z1740 100),(R Z2607 u116 116),(R (R (R Z4923 u14 14) u22 22) u29 29)⟩,⟨(R u71 Z745 71),Z1951,(R Z2930 u116 116),(R Z5104 u29 29)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5385 u26 26),(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z1022 u92 92) u116 116),Z2219,Z3430⟩,⟨⟨(R u7 Z335 7),Z6078,(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R Z1340 u92 92) u94 94),(R u127 Z2437 127),Z3862⟩,⟨⟨(R u76 Z576 76),(R Z6980 u116 116),(R u76 Z576 76),(R u76 Z576 76)⟩,Z1765,(R Z2663 u116 116),(R (R Z4949 u14 14) u26 26)⟩,⟨(R u65 Z840 65),(R u7 Z1993 7),(R u126 (R u121 Z2992 121) 126),Z5163⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5410 u26 26),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1103,(R (R Z2264 u12 12) u36 36),Z3671⟩,⟨⟨(R u1 Z392 1),(R Z6286 u116 116),(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R Z1495 u94 94) u125 125),Z2488,(R (R Z4258 u26 26) u29 29)⟩,⟨⟨Z631,(R (R Z7728 u24 24) u116 116),Z631,Z631⟩,(R u100 Z1851 100),(R (R Z2741 u54 54) u61 61),(R (R Z4977 u14 14) u29 29)⟩,⟨Z897,Z2058,(R u127 (R u121 Z3057 121) 127),(R (R Z5201 u22 22) u26 26)⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z5575 u29 29),(R u100 Z186 100),(R u100 Z186 100)⟩,(R u71 Z1163 71),(R (R Z2316 u46 46) u61 61),Z3756⟩,⟨⟨(R u76 Z469 76),Z6374,(R u76 Z469 76),(R u76 Z469 76)⟩,(R u65 Z1689 65),(R u121 Z2544 121),Z4631⟩,⟨Z689,Z1902,(R u126 Z2816 126),(R Z5081 u26 26)⟩,⟨Z915,Z2083,(R u126 Z3205 126),(R Z5304 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5369 u26 26),(R u65 Z23 65),(R u65 Z23 65)⟩,Z980,Z2177,Z3351⟩,⟨⟨(R u7 Z306 7),Z5854,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u121 Z1270 121),(R u126 Z2390 126),Z3826⟩,⟨⟨(R u76 Z520 76),Z6610,(R u76 Z520 76),(R u76 Z520 76)⟩,Z1746,(R Z2612 u116 116),(R (R Z4934 u14 14) u22 22)⟩,⟨(R u71 Z751 71),Z1965,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5112 u29 29)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5391 u26 26),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1053,Z2233,Z3505⟩,⟨⟨(R u71 Z362 71),(R Z6094 u116 116),(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1388 u92 92),(R u127 Z2443 127),Z3875⟩,⟨⟨(R u76 Z585 76),(R (R (R Z7442 u16 16) u24 24) u116 116),(R u76 Z585 76),(R u76 Z585 76)⟩,(R u100 Z1792 100),Z2668,(R Z4956 u14 14)⟩,⟨(R u65 Z849 65),(R u71 Z2007 71),Z3018,Z5178⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5429 u29 29),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1114,(R u76 Z2272 76),Z3708⟩,⟨⟨(R u65 Z418 65),(R Z6318 u16 16),(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1499 u125 125),Z2500,(R Z4298 u26 26)⟩,⟨⟨Z638,(R (R Z7842 u116 116) u119 119),Z638,Z638⟩,(R u100 Z1859 100),(R (R Z2767 u119 119) u125 125),(R Z5048 u14 14)⟩,⟨Z903,Z2064,Z3071,(R (R Z5205 u22 22) u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5720,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R Z1177 u119 119),Z2323,Z3762⟩,⟨⟨Z476,(R Z6398 u119 119),Z476,Z476⟩,(R u65 Z1698 65),(R u121 Z2551 121),Z4695⟩,⟨(R Z702 u94 94),Z1911,(R Z2850 u63 63),(R Z5085 u26 26)⟩,⟨Z945,(R u121 Z2112 121),(R u127 (R (R Z3258 u119 119) u125 125) 127),(R Z5319 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5375 u26 26),(R u65 Z31 65),(R u65 Z31 65)⟩,Z999,Z2186,Z3372⟩,⟨⟨(R u71 Z320 71),(R Z5970 u16 16),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u121 Z1277 121),Z2396,Z3830⟩,⟨⟨(R u76 Z526 76),(R Z6650 u119 119),(R u76 Z526 76),(R u76 Z526 76)⟩,(R u100 Z1752 100),Z2623,(R (R Z4941 u14 14) u26 26)⟩,⟨(R u76 Z795 76),Z1972,(R u121 Z2953 121),Z5150⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5400 u26 26),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1060,Z2238,Z3635⟩,⟨⟨(R u71 Z366 71),Z6150,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1392 u92 92),Z2454,(R Z4086 u14 14)⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R Z7562 u116 116),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,(R u100 Z1797 100),Z2675,(R Z4963 u14 14)⟩,⟨(R u65 Z856 65),(R u71 Z2018 71),(R u57 Z3032 57),Z5185⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z5496,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R Z1126 u94 94),(R u100 (R u76 Z2277 76) 100),Z3716⟩,⟨⟨(R u65 Z427 65),(R Z6334 u16 16),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u127 Z1594 127),Z2506,(R Z4414 u29 29)⟩,⟨(R Z647 u69 69),(R (R u100 Z1867 100) u116 116),(R u126 Z2800 126),(R (R Z5059 u22 22) u29 29)⟩,⟨Z907,Z2070,(R (R Z3119 u92 92) u116 116),(R (R Z5224 u22 22) u29 29)⟩⟩,⟨⟨⟨Z284,Z5774,Z284,Z284⟩,Z1220,Z2336,Z3778⟩,⟨⟨(R u76 Z480 76),(R Z6442 u116 116),(R u76 Z480 76),(R u76 Z480 76)⟩,(R u65 Z1704 65),(R (R Z2581 u54 54) u58 58),(R (R Z4905 u14 14) u26 26)⟩,⟨(R u7 Z716 7),(R Z1921 u69 69),(R (R (R Z2900 u24 24) u54 54) u64 64),Z5092⟩,⟨Z954,(R u121 Z2121 121),(R u127 (R (R Z3263 u119 119) u125 125) 127),(R Z5323 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5336 u26 26) u29 29),(R u1 Z14 1),(R u1 Z14 1)⟩,Z967,Z2131,(R u126 Z3302 126)⟩,⟨⟨Z291,Z5804,Z291,Z291⟩,(R Z1230 u96 96),(R Z2347 u125 125),Z3801⟩,⟨⟨Z485,(R Z6502 u24 24),Z485,Z485⟩,Z1732,Z2593,(R Z4919 u14 14)⟩,⟨(R u71 Z739 71),Z1937,(R (R Z2927 u116 116) u119 119),Z5097⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5380 u26 26),(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1019 u116 116),Z2210,Z3417⟩,⟨⟨(R u71 Z331 71),Z6054,(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R Z1336 u92 92) u94 94),Z2432,Z3859⟩,⟨⟨Z545,(R (R Z6710 u116 116) u119 119),Z545,Z545⟩,Z1757,(R (R Z2660 u116 116) u119 119),(R (R Z4946 u14 14) u26 26)⟩,⟨(R u1 Z814 1),Z1977,(R u121 Z2962 121),Z5159⟩⟩,⟨⟨⟨Z87,(R Z5406 u26 26),Z87,Z87⟩,(R Z1073 u69 69),Z2245,Z3651⟩,⟨⟨Z386,(R Z6226 u116 116),Z386,Z386⟩,Z1484,(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z4194 u22 22)⟩,⟨⟨Z626,(R (R (R Z7703 u24 24) u31 31) u116 116),Z626,Z626⟩,(R u100 Z1846 100),Z2719,(R (R Z4973 u14 14) u29 29)⟩,⟨Z892,Z2044,(R u121 Z3048 121),(R (R Z5197 u22 22) u26 26)⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z5557 u29 29),(R u100 Z183 100),(R u100 Z183 100)⟩,(R u7 Z1148 7),(R u100 (R u76 Z2286 76) 100),Z3737⟩,⟨⟨Z440,Z6354,Z440,Z440⟩,(R u1 Z1663 1),(R u121 Z2538 121),Z4594⟩,⟨Z680,Z1879,(R u126 Z2812 126),(R Z5077 u26 26)⟩,⟨Z912,(R u100 Z2075 100),(R u126 Z3201 126),(R (R Z5231 u22 22) u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5366 u26 26),(R u65 Z19 65),(R u65 Z19 65)⟩,Z974,(R (R Z2161 u46 46) u58 58),Z3326⟩,⟨⟨(R Z295 u69 69),Z5838,(R Z295 u69 69),(R Z295 u69 69)⟩,(R (R Z1256 u26 26) u29 29),(R u126 Z2384 126),Z3808⟩,⟨⟨(R Z514 u12 12),(R (R Z6530 u24 24) u119 119),(R Z514 u12 12),(R Z514 u12 12)⟩,(R u100 Z1741 100),(R Z2608 u116 116),(R (R Z4926 u14 14) u22 22)⟩,⟨(R u71 Z746 71),Z1952,(R u57 Z2939 57),(R Z5105 u29 29)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5386 u26 26),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1023,Z2220,Z3489⟩,⟨⟨(R u7 Z338 7),Z6082,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1341,Z2438,Z3863⟩,⟨⟨(R u76 Z577 76),(R (R Z6990 u24 24) u116 116),(R u76 Z577 76),(R u76 Z577 76)⟩,(R Z1787 u36 36),(R (R Z2664 u116 116) u119 119),(R (R Z4950 u14 14) u26 26)⟩,⟨(R u65 Z843 65),(R u7 Z1995 7),(R u126 (R u121 Z2996 121) 126),Z5172⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5412 u26 26),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1105,Z2269,Z3675⟩,⟨⟨(R u1 Z395 1),(R Z6294 u16 16),(R u1 Z395 1),(R u1 Z395 1)⟩,(R (R Z1496 u94 94) u125 125),Z2489,(R Z4269 u26 26)⟩,⟨⟨Z632,(R (R Z7792 u31 31) u116 116),Z632,Z632⟩,(R u100 Z1853 100),(R (R Z2744 u54 54) u61 61),(R Z5042 u14 14)⟩,⟨Z899,Z2059,(R u121 Z3058 121),(R (R Z5202 u22 22) u26 26)⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),(R Z5579 u29 29),(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,(R u71 Z1167 71),(R (R Z2318 u46 46) u61 61),Z3759⟩,⟨⟨(R u76 Z470 76),Z6382,(R u76 Z470 76),(R u76 Z470 76)⟩,(R u65 Z1692 65),(R u121 Z2547 121),Z4655⟩,⟨Z696,Z1903,(R u126 Z2818 126),(R Z5082 u26 26)⟩,⟨Z916,(R u57 Z2086 57),(R u126 Z3207 126),(R Z5316 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5370 u26 26),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u28 Z984 28),Z2180,Z3352⟩,⟨⟨(R u7 Z315 7),Z5855,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u121 Z1271 121),(R u126 Z2391 126),Z3827⟩,⟨⟨(R u76 Z522 76),Z6614,(R u76 Z522 76),(R u76 Z522 76)⟩,(R u100 Z1749 100),Z2613,(R (R Z4935 u14 14) u22 22)⟩,⟨(R u76 Z785 76),Z1966,(R u121 Z2949 121),(R Z5113 u29 29)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5395 u26 26),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1054,Z2235,Z3517⟩,⟨⟨(R u71 Z363 71),(R Z6098 u119 119),(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1389 u92 92),(R u127 Z2444 127),Z3881⟩,⟨⟨(R u76 Z587 76),(R (R Z7472 u16 16) u116 116),(R u76 Z587 76),(R u76 Z587 76)⟩,(R u100 Z1793 100),Z2670,(R Z4959 u14 14)⟩,⟨(R u65 Z851 65),(R u71 Z2010 71),(R u57 Z3020 57),Z5180⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5464,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1121,(R u100 Z2273 100),Z3710⟩,⟨⟨(R u65 Z421 65),(R Z6322 u16 16),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1590,Z2501,(R Z4306 u26 26)⟩,⟨Z641,(R u100 Z1862 100),(R (R Z2769 u119 119) u125 125),(R Z5049 u14 14)⟩,⟨Z904,(R u100 Z2067 100),(R u28 Z3091 28),(R (R Z5206 u22 22) u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5755,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1209,Z2325,Z3763⟩,⟨⟨(R u76 Z477 76),Z6418,(R u76 Z477 76),(R u76 Z477 76)⟩,(R u65 Z1700 65),Z2556,Z4699⟩,⟨(R Z703 u94 94),Z1914,Z2878,(R Z5086 u26 26)⟩,⟨Z948,(R u121 Z2115 121),(R u127 (R (R Z3259 u119 119) u125 125) 127),(R Z5320 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5376 u26 26),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1002,Z2187,Z3375⟩,⟨⟨(R u71 Z321 71),Z6010,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u121 Z1279 121),Z2401,Z3831⟩,⟨⟨(R u76 Z529 76),Z6654,(R u76 Z529 76),(R u76 Z529 76)⟩,(R u100 Z1753 100),Z2632,(R (R Z4942 u14 14) u26 26)⟩,⟨(R u76 Z797 76),Z1973,(R u121 Z2955 121),Z5151⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5401 u26 26),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1064,Z2239,Z3642⟩,⟨⟨(R u71 Z367 71),Z6154,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1393,Z2459,(R Z4103 u14 14)⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R (R Z7586 u24 24) u116 116),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,(R u100 Z1799 100),Z2677,(R Z4964 u14 14)⟩,⟨Z859,(R u71 Z2021 71),(R u57 Z3033 57),Z5188⟩⟩,⟨⟨⟨(R Z164 u36 36),Z5497,(R Z164 u36 36),(R Z164 u36 36)⟩,(R Z1127 u94 94),(R u100 Z2279 100),Z3719⟩,⟨⟨(R u65 Z428 65),(R Z6338 u16 16),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u127 Z1595 127),(R u57 Z2509 57),Z4535⟩,⟨(R Z649 u69 69),(R (R u100 Z1868 100) u116 116),(R u126 Z2803 126),(R Z5070 u22 22)⟩,⟨Z908,Z2071,(R Z3120 u92 92),(R (R Z5225 u22 22) u29 29)⟩⟩,⟨⟨⟨Z287,Z5777,Z287,Z287⟩,Z1221,(R Z2342 u125 125),Z3780⟩,⟨⟨(R u76 Z481 76),(R Z6446 u119 119),(R u76 Z481 76),(R u76 Z481 76)⟩,Z1706,(R (R Z2582 u54 54) u58 58),(R Z4906 u14 14)⟩,⟨(R u7 Z720 7),(R Z1922 u69 69),(R (R (R Z2904 u24 24) u54 54) u64 64),Z5093⟩,⟨Z958,(R u121 Z2123 121),(R u127 (R u126 Z3291 126) 127),(R Z5324 u26 26)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18703 ok18703)
