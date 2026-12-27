import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s32062 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539321) (lf 57349) (lf 57349)) (node (lf 1351717) (lf 1117009263874277460) (lf 1351717) (lf 1351717)) (node (lf 118211393151171) (lf 6124994647185017716744) (lf 118211393151171) (lf 118211393151171)) (lf 66527500755017)) (node (node (lf 1155085) (lf 85769021292572) (lf 1155085) (lf 1155085)) (node (lf 11611185293) (lf 1103469878763061256) (lf 11611185293) (lf 11611185293)) (node (lf 1062962225558880396) (lf 7969714092754625363980) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 2056437)) (node (node (lf 14161207443) (lf 7822230229749414133804) (lf 14161207443) (lf 14161207443)) (node (lf 9002857884217955877012) (lf 1130512368188047382) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 52232641372183) (lf 828744801788035094) (lf 52232641372183) (lf 52232641372183)) (lf 3350935)) (node (node (lf 102265185853586) (lf 1116994970223116346) (lf 102265185853586) (lf 102265185853586)) (node (lf 12819243169) (lf 1130525563401519142) (lf 12819243169) (lf 12819243169)) (node (lf 105785658228184424395685918) (lf 828759095439196208) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3195205))) (node (node (node (lf 1204359) (lf 136347495694343) (lf 1204359) (lf 1204359)) (node (lf 1026915284114751620) (lf 1117010363788755030) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57730333745223) (lf 747672311913824264) (lf 57730333745223) (lf 57730333745223)) (lf 108807751488355205353373736)) (node (node (lf 918828892453707908) (lf 94564442800168) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12819243183) (lf 134699302060040) (lf 12819243183) (lf 12819243183)) (node (lf 14966972619) (lf 8191029990041315360788) (lf 14966972619) (lf 14966972619)) (lf 2007253)) (node (node (lf 810733704834072708) (lf 9150611975841031946284) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 16577257623) (lf 1130514567479771162) (lf 16577257623) (lf 16577257623)) (node (lf 9076798002144061571222) (lf 720660608143589402) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3260687)) (node (node (lf 121506840682637) (lf 954873078608461896) (lf 121506840682637) (lf 121506840682637)) (node (lf 15235326147) (lf 1130525564609478712) (lf 15235326147) (lf 15235326147)) (node (lf 6913040483) (lf 972878680488017976) (lf 6913040483) (lf 6913040483)) (lf 3211601))) (node (node (node (lf 4630814725) (lf 1035913683047612444) (lf 4630814725) (lf 4630814725)) (node (lf 31339370061863) (lf 1035953265466703968) (lf 31339370061863) (lf 31339370061863)) (node (lf 119310502109321) (lf 909801896888844296) (lf 119310502109321) (lf 119310502109321)) (lf 69826438324327)) (node (node (lf 1433759) (lf 109959619084328) (lf 1433759) (lf 1433759)) (node (lf 11879702701) (lf 1130525561656688652) (lf 11879702701) (lf 11879702701)) (node (lf 5839167571) (lf 7969822183543728963604) (lf 5839167571) (lf 5839167571)) (lf 13872496543862660726840)) (node (node (lf 2214780937) (lf 1116991671688183860) (lf 2214780937) (lf 2214780937)) (node (lf 1531963) (lf 1130525562998865952) (lf 1531963) (lf 1531963)) (node (lf 66526426865737) (lf 972865486348484640) (lf 66526426865737) (lf 66526426865737)) (lf 3522845)) (node (node (lf 4228112407) (lf 9150611991234194735176) (lf 4228112407) (lf 4228112407)) (node (lf 125907571876035) (lf 1103500669249847366) (lf 125907571876035) (lf 125907571876035)) (node (lf 130307497435301) (lf 108858631127110) (lf 130307497435301) (lf 130307497435301)) (lf 3162463))) (node (node (node (lf 1237127) (lf 900805695837372444) (lf 1237127) (lf 1237127)) (node (lf 89464347826477860678565896) (lf 1080989263351119972) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 13826089154) (lf 7453151215494289850380) (lf 13826089154) (lf 13826089154)) (lf 62129856716849)) (node (node (lf 10805715085) (lf 136347495694376) (lf 10805715085) (lf 10805715085)) (node (lf 1466515) (lf 1130514567077117972) (lf 1466515) (lf 1466515)) (node (lf 119311307530389) (lf 6493974572352735019030) (lf 119311307530389) (lf 119311307530389)) (lf 1126034063100707004)) (node (node (lf 1269787) (lf 7822338323837052616762) (lf 1269787) (lf 1269787)) (node (lf 12685058205) (lf 137999715794980) (lf 12685058205) (lf 12685058205)) (node (lf 136354006204616) (lf 6789194543922755797030) (lf 136354006204616) (lf 136354006204616)) (lf 3244337)) (node (node (lf 6509830173) (lf 1035940071327137868) (lf 6509830173) (lf 6509830173)) (node (lf 8412670170696942895236) (lf 138003608305758) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 135805726941351) (lf 3359083)))) (node (node (node (node (lf 548869) (lf 3383707) (lf 548869) (lf 548869)) (node (lf 55528894341157) (lf 1080980467258097748) (lf 55528894341157) (lf 55528894341157)) (node (lf 7896134315035445444742) (lf 5903651732698609958920) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 62129454227529)) (node (node (lf 81000834017446539126980612) (lf 1026906484061798428) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304007577741) (lf 1130494775062216712) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695823) (lf 7231952416195958210572) (lf 1695823) (lf 1695823)) (lf 2023651)) (node (node (lf 1220629) (lf 9150422824656682041388) (lf 1220629) (lf 1220629)) (node (lf 12416606359) (lf 1130525562327777302) (lf 12416606359) (lf 12416606359)) (node (lf 122610110881991) (lf 8191210135125922136086) (lf 122610110881991) (lf 122610110881991)) (lf 3260681)) (node (node (lf 15944730714125) (lf 8855473085556978401338) (lf 15944730714125) (lf 15944730714125)) (node (lf 104466222612656) (lf 1130507971886301232) (lf 104466222612656) (lf 104466222612656)) (node (lf 14967029918) (lf 8191327243009885143088) (lf 14967029918) (lf 14967029918)) (lf 3211591))) (node (node (node (lf 1597587) (lf 8456503307) (lf 1597587) (lf 1597587)) (node (lf 10846892702916925472774) (lf 131948912312410) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 57729796874309) (lf 7305739390291907379208) (lf 57729796874309) (lf 57729796874309)) (lf 1630363545429098570)) (node (node (lf 385031) (lf 1026919677798285352) (lf 385031) (lf 385031)) (node (lf 1958063) (lf 1130484879725854732) (lf 1958063) (lf 1958063)) (node (lf 16040845519) (lf 7969687075554907602964) (lf 16040845519) (lf 16040845519)) (lf 8523800679)) (node (node (lf 954862087519248516) (lf 8855274923874838855732) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1107986675349635222) (lf 137999044902938) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 53332287348821) (lf 6789149501329412243482) (lf 53332287348821) (lf 53332287348821)) (lf 3211543)) (node (node (lf 8117414157133615939732) (lf 963880277863219272) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14161633475) (lf 1130511271360757822) (lf 14161633475) (lf 14161633475)) (node (lf 15369789635) (lf 1071957873766760504) (lf 15369789635) (lf 15369789635)) (lf 3342673))) (node (node (node (lf 13221568645) (lf 6641602571436743295004) (lf 13221568645) (lf 13221568645)) (node (lf 57728185999399) (lf 1080990361923141728) (lf 57728185999399) (lf 57728185999399)) (node (lf 118760746303624) (lf 8191327221019652587528) (lf 118760746303624) (lf 118760746303624)) (lf 110621361578709332299202606)) (node (node (lf 1187857) (lf 112158642372648) (lf 1187857) (lf 1187857)) (node (lf 16174686381) (lf 1103466581033435156) (lf 16174686381) (lf 16174686381)) (node (lf 14295916739) (lf 909808493958610964) (lf 14295916739) (lf 14295916739)) (lf 1121531563521802424)) (node (node (lf 5972877321) (lf 98964503003188) (lf 5972877321) (lf 5972877321)) (node (lf 12819325107) (lf 1103473179177041956) (lf 12819325107) (lf 12819325107)) (node (lf 6510288969) (lf 6494001601647080685604) (lf 6510288969) (lf 6510288969)) (lf 3227941)) (node (node (lf 10805829783) (lf 9150620998433449492552) (lf 10805829783) (lf 10805829783)) (node (lf 117111747322053) (lf 138002265931850) (lf 117111747322053) (lf 117111747322053)) (node (lf 9003074083391570215076) (lf 118754235842640) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3514795))) (node (node (node (lf 4899282953) (lf 954848890023739420) (lf 4899282953) (lf 4899282953)) (node (lf 12483674284) (lf 1080990362862747750) (lf 12483674284) (lf 12483674284)) (node (lf 42336231399437) (lf 666609717644263436) (lf 42336231399437) (lf 42336231399437)) (lf 16175186156)) (node (node (lf 11879587985) (lf 1117018059967332392) (lf 11879587985) (lf 11879587985)) (node (lf 31339638464533) (lf 137998642249748) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510599237781) (lf 7453205264187376533526) (lf 121510599237781) (lf 121510599237781)) (lf 1040505)) (node (node (lf 50029859659795) (lf 8855355991966666555450) (lf 50029859659795) (lf 50029859659795)) (node (lf 69823216705567) (lf 134701181108260) (lf 69823216705567) (lf 69823216705567)) (node (lf 1558295504352788506) (lf 7305739406784581795878) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3391797)) (node (node (lf 88521290514576) (lf 112158642618444) (lf 88521290514576) (lf 88521290514576)) (node (lf 56630687899719) (lf 5460866824533992112136) (lf 56630687899719) (lf 56630687899719)) (lf 1108016365720846502) (lf 3162479)))) (node (node (node (node (lf 286739) (lf 131948911853575) (lf 286739) (lf 286739)) (node (lf 125905692565667) (lf 117656200626262) (lf 125905692565667) (lf 125905692565667)) (node (lf 1646665) (lf 6125057697579801018376) (lf 1646665) (lf 1646665)) (lf 57731139051561)) (node (node (lf 112711552868493) (lf 8855473069064303984668) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719399) (lf 1130507969201946632) (lf 3288719399) (lf 3288719399)) (node (lf 7449747535) (lf 76972793921548) (lf 7449747535) (lf 7449747535)) (lf 2056403)) (node (node (lf 46732801187861) (lf 9150503889449974857772) (lf 46732801187861) (lf 46732801187861)) (node (lf 16577405095) (lf 1130491477735243802) (lf 16577405095) (lf 16577405095)) (node (lf 135804250415255) (lf 909809595080851478) (lf 135804250415255) (lf 135804250415255)) (lf 3195149)) (node (node (lf 88521223397525) (lf 1116994970223198266) (lf 88521223397525) (lf 88521223397525)) (node (lf 103366442483872) (lf 1130522265537675312) (lf 103366442483872) (lf 103366442483872)) (node (lf 53332690018385) (lf 882806689014251576) (lf 53332690018385) (lf 53332690018385)) (lf 3342663))) (node (node (node (lf 872488965) (lf 774704900767809564) (lf 872488965) (lf 872488965)) (node (lf 10847144907794593103878) (lf 125352782102618) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729259970569) (lf 828737105206640648) (lf 57729259970569) (lf 57729259970569)) (lf 15906676941)) (node (node (lf 81605370723245044590002182) (lf 1116994970222805032) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1450033) (lf 1130493675819008012) (lf 1450033) (lf 1450033)) (node (lf 62128917192781) (lf 720657309608706068) (lf 62128917192781) (lf 62128917192781)) (lf 16712130775)) (node (node (lf 10671546515) (lf 900818889976905780) (lf 10671546515) (lf 10671546515)) (node (lf 3825639465) (lf 1130494776672829472) (lf 3825639465) (lf 3825639465)) (node (lf 66526963769431) (lf 7453313356075991760928) (lf 66526963769431) (lf 66526963769431)) (lf 3326231)) (node (node (lf 1302559) (lf 1117002666804461640) (lf 1302559) (lf 1302559)) (node (lf 46734412161093) (lf 1130525565012131902) (lf 46734412161093) (lf 46734412161093)) (node (lf 1035953273856082082) (lf 891820485338775620) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3490133))) (node (node (node (lf 11074183301) (lf 9150395794262824747036) (lf 11074183301) (lf 11074183301)) (node (lf 57727649128485) (lf 8456585312) (lf 57727649128485) (lf 57727649128485)) (node (lf 58829979623499) (lf 5903624713299868942348) (lf 58829979623499) (lf 58829979623499)) (lf 131957436235950)) (node (node (lf 5435957261) (lf 6443188264) (lf 5435957261) (lf 5435957261)) (node (lf 1466419) (lf 1103472078591655956) (lf 1466419) (lf 1466419)) (node (lf 963886882651390098) (lf 81370840432660) (lf 963886882651390098) (lf 963886882651390098)) (lf 2056413)) (node (node (lf 5972959253) (lf 1116991671688314932) (lf 5972959253) (lf 5972959253)) (node (lf 1548475) (lf 1130504672546062372) (lf 1548475) (lf 1548475)) (node (lf 136903762043093) (lf 8191147092427720228900) (lf 136903762043093) (lf 136903762043093)) (lf 3309863)) (node (node (lf 12819095707) (lf 9150666034429723279432) (lf 12819095707) (lf 12819095707)) (node (lf 125907571875973) (lf 16442523728) (lf 125907571875973) (lf 125907571875973)) (lf 61029942616103) (lf 3457381))) (node (node (node (lf 900799099506311300) (lf 963856088607408156) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26941055082509) (lf 136347898544234) (lf 26941055082509) (lf 26941055082509)) (node (lf 1495237412451287052) (lf 7969669056758351577100) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 16175169712)) (node (node (lf 1812111379) (lf 1117019159478976552) (lf 1812111379) (lf 1812111379)) (node (lf 1387137825643986964) (lf 1130491477466808342) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9003002018649834406036) (lf 720658410730946582) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 991329)) (node (node (lf 85232590831888008332066826) (lf 954865381624414266) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819325103) (lf 1103483074916057126) (lf 12819325103) (lf 12819325103)) (node (lf 121510263619740) (lf 8191183122324250886182) (lf 121510263619740) (lf 121510263619740)) (lf 3522869)) (node (node (lf 1351843) (lf 963886874932985940) (lf 1351843) (lf 1351843)) (node (lf 98531217821732469624815622) (lf 5903624711100845686792) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 9076870067985174806694) (lf 3342703)))) (node (node (node (node (lf 1106053) (lf 126452897726554) (lf 1106053) (lf 1106053)) (node (lf 125905692565637) (lf 117656200675414) (lf 125905692565637) (lf 125905692565637)) (node (lf 40136939708425) (lf 738665112659066888) (lf 40136939708425) (lf 40136939708425)) (lf 66527500509225)) (node (node (lf 774704907479523460) (lf 85770363551772) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 7449468967) (lf 137997836746760) (lf 7449468967) (lf 7449468967)) (node (lf 6375989319) (lf 6789077440436839301140) (lf 6375989319) (lf 6375989319)) (lf 1728691)) (node (node (lf 99516339626117) (lf 1026915279752134700) (lf 99516339626117) (lf 99516339626117)) (node (lf 12013854871) (lf 1130504671874973722) (lf 12013854871) (lf 12013854871)) (node (lf 122609976533143) (lf 972859989864153110) (lf 122609976533143) (lf 122609976533143)) (lf 3326221)) (node (node (lf 121506572230797) (lf 1116994970625966138) (lf 121506572230797) (lf 121506572230797)) (node (lf 5033746499) (lf 1130512370469748792) (lf 5033746499) (lf 5033746499)) (node (lf 53332287299617) (lf 8781541992974418231352) (lf 53332287299617) (lf 53332287299617)) (lf 3375437))) (node (node (node (lf 1409392645) (lf 918820090991149084) (lf 1409392645) (lf 1409392645)) (node (lf 26940786663461) (lf 131948912394330) (lf 26940786663461) (lf 26940786663461)) (node (lf 57730333745161) (lf 882780300735184904) (lf 57730333745161) (lf 57730333745161)) (lf 62129856929895)) (node (node (lf 1695889) (lf 1026930672914726952) (lf 1695889) (lf 1695889)) (node (lf 91882494582086001678942224) (lf 1130507969470382092) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 101553901283135817486237712) (lf 6493992585651732906004) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 2023639)) (node (node (lf 2214780949) (lf 8855392017465150701620) (lf 2214780949) (lf 2214780949)) (node (lf 1515701) (lf 1130507970812559392) (lf 1515701) (lf 1515701)) (node (lf 8120901719) (lf 891800692518862880) (lf 8120901719) (lf 8120901719)) (lf 3326235)) (node (node (lf 6375612447) (lf 1117002666804510792) (lf 6375612447) (lf 6375612447)) (node (lf 97926090784102505085681668) (lf 1130525565414785092) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1603338648727339044) (lf 972885278631592004) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3391835))) (node (node (node (lf 188423) (lf 837755301054070812) (lf 188423) (lf 188423)) (node (lf 31339370061833) (lf 8855473108646722584676) (lf 31339370061833) (lf 31339370061833)) (node (lf 113263389532354) (lf 6789068428839538032652) (lf 113263389532354) (lf 113263389532354)) (lf 1974385)) (node (node (lf 3288604689) (lf 125351037239336) (lf 3288604689) (lf 3288604689)) (node (lf 12148170915) (lf 1103483073708097556) (lf 12148170915) (lf 12148170915)) (node (lf 1531272257522515988) (lf 6493947550754970746902) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 2007229)) (node (node (lf 3825475593) (lf 1116991672091082804) (lf 3825475593) (lf 3825475593)) (node (lf 1548469) (lf 1103490771363348516) (lf 1548469) (lf 1548469)) (node (lf 119311374647496) (lf 909817291662245924) (lf 119311374647496) (lf 119311374647496)) (lf 3391789)) (node (node (lf 14966841503) (lf 963882478899740748) (lf 14966841503) (lf 14966841503)) (node (lf 125908377182341) (lf 134704670769240) (lf 125908377182341) (lf 125908377182341)) (lf 131407143526599) (lf 3178857))) (node (node (node (lf 109960827576452) (lf 1035913683048022044) (lf 109960827576452) (lf 109960827576452)) (node (lf 11879686309) (lf 1130484879457419272) (lf 11879686309) (lf 11879686309)) (node (lf 121509793800333) (lf 693631313797922828) (lf 121509793800333) (lf 121509793800333)) (lf 811059)) (node (node (lf 12013707411) (lf 8456585256) (lf 12013707411) (lf 12013707411)) (node (lf 101716973625493) (lf 1130500273559961622) (lf 101716973625493) (lf 101716973625493)) (node (lf 1761367) (lf 8191147084731138834454) (lf 1761367) (lf 1761367)) (lf 3195139)) (node (node (lf 837756402579759250) (lf 963872580879171642) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12819341497) (lf 1130512369261789222) (lf 12819341497) (lf 12819341497)) (node (lf 69825498701855) (lf 909818391173873702) (lf 69825498701855) (lf 69825498701855)) (lf 3309887)) (node (node (lf 12013854883) (lf 116554675732564) (lf 12013854883) (lf 12013854883)) (node (lf 127007083520195) (lf 6789068426640514777096) (lf 127007083520195) (lf 127007083520195)) (lf 57731273498665) (lf 3408249))))) (node (node (node (node (node (lf 90117) (lf 3187075) (lf 90117) (lf 90117)) (node (lf 29140078370853) (lf 116556689047636) (lf 29140078370853) (lf 29140078370853)) (node (lf 127007486173379) (lf 6789077433839769534472) (lf 127007486173379) (lf 127007486173379)) (lf 66527500754985)) (node (node (lf 42334217805837) (lf 1080949679992864796) (lf 42334217805837) (lf 42334217805837)) (node (lf 15906218125) (lf 1130491476527284232) (lf 15906218125) (lf 15906218125)) (node (lf 1062970472097464460) (lf 720652913172807692) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 2007267)) (node (node (lf 12013756563) (lf 810742497369554988) (lf 12013756563) (lf 12013756563)) (node (lf 9002857885867424645268) (lf 1130514567211335702) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038939215151174) (lf 7305766419586253045782) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3178761)) (node (node (lf 1286173) (lf 102263037886522) (lf 1286173) (lf 1286173)) (node (lf 12685090993) (lf 137999850209318) (lf 12685090993) (lf 12685090993)) (node (lf 105785658223678075989245982) (lf 7969885249331675054128) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3227973))) (node (node (node (lf 1335431) (lf 136348502524000) (lf 1335431) (lf 1335431)) (node (lf 1026919682161262724) (lf 125351037239386) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 48933166964745) (lf 6789194527430081380360) (lf 48933166964745) (lf 48933166964745)) (lf 1630363545429098570)) (node (node (lf 253969) (lf 1116987273641295912) (lf 253969) (lf 253969)) (node (lf 16040468655) (lf 137997836943368) (lf 16040468655) (lf 16040468655)) (node (lf 16040714443) (lf 675621314945531924) (lf 16040714443) (lf 16040714443)) (lf 2007221)) (node (node (lf 954848892909928580) (lf 1116987273641803820) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 855785096216887446) (lf 137999044706330) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 9076770979996205891734) (lf 7969714100451206758426) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3293455)) (node (node (lf 103914386137229) (lf 9150539933640156676168) (lf 103914386137229) (lf 103914386137229)) (node (lf 13624729795) (lf 134702523285560) (lf 13624729795) (lf 13624729795)) (node (lf 7181475939) (lf 101162049732664) (lf 7181475939) (lf 7181475939)) (lf 3244369))) (node (node (node (lf 9463472261) (lf 1080949679992406044) (lf 9463472261) (lf 9463472261)) (node (lf 26940786663433) (lf 1117018059967332448) (lf 26940786663433) (lf 26940786663433)) (node (lf 118760746303684) (lf 7969903241739952013320) (lf 118760746303684) (lf 118760746303684)) (lf 61030076833839)) (node (node (lf 1695903) (lf 954875276826345512) (lf 1695903) (lf 1695903)) (node (lf 132503030849709) (lf 1130534357749841932) (lf 132503030849709) (lf 132503030849709)) (node (lf 6107603027) (lf 8191183112428646236180) (lf 6107603027) (lf 6107603027)) (lf 136905708437720)) (node (node (lf 3825475607) (lf 1026919677798645812) (lf 3825475607) (lf 3825475607)) (node (lf 172627486793778) (lf 134700912672800) (lf 172627486793778) (lf 172627486793778)) (node (lf 5973385289) (lf 87967910199328) (lf 5973385289) (lf 5973385289)) (lf 3277089)) (node (node (lf 6375596055) (lf 1026930674659786824) (lf 6375596055) (lf 6375596055)) (node (lf 117111747289283) (lf 1130525565549002822) (lf 117111747289283) (lf 117111747289283)) (node (lf 1099008066820260036) (lf 972886378143219782) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3277151))) (node (node (node (lf 1368199) (lf 918820093004709916) (lf 1368199) (lf 1368199)) (node (lf 12550774947) (lf 1117018060370149476) (lf 12550774947) (lf 12550774947)) (node (lf 1679437) (lf 666609716033650700) (lf 1679437) (lf 1679437)) (lf 7584161873)) (node (node (lf 11879456909) (lf 8456503336) (lf 11879456909) (lf 11879456909)) (node (lf 12550824099) (lf 137998642053140) (lf 12550824099) (lf 12550824099)) (node (lf 121510330785989) (lf 6789122477532624715798) (lf 121510330785989) (lf 121510330785989)) (lf 8523735135)) (node (node (lf 50029859676187) (lf 7896125300132025040954) (lf 50029859676187) (lf 50029859676187)) (node (lf 12684992669) (lf 1103500666968145956) (lf 12684992669) (lf 12684992669)) (node (lf 52232909840411) (lf 792724800862027814) (lf 52232909840411) (lf 52232909840411)) (lf 3309873)) (node (node (lf 10625756950164884652048) (lf 1117004865827766348) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 8412670172895966150788) (lf 1130534363252768862) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 131407143297191) (lf 3391851)))) (node (node (node (node (lf 155659) (lf 6442778631) (lf 155659) (lf 155659)) (node (lf 88253503491431971867082756) (lf 1117009264277127252) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486430125394151096454) (lf 6789122469836043321352) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 62129454227497)) (node (node (lf 81000834017453136398098442) (lf 9150611967044938924060) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 130303739076749) (lf 1130500272620437512) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465227) (lf 7453313345080875483148) (lf 5436465227) (lf 5436465227)) (lf 2023635)) (node (node (lf 3557007381) (lf 837764097147093036) (lf 3557007381) (lf 3557007381)) (node (lf 12819308711) (lf 134700241584150) (lf 12819308711) (lf 12819308711)) (node (lf 122610110881943) (lf 855766399552307222) (lf 122610110881943) (lf 122610110881943)) (lf 3293449)) (node (node (lf 18143888187405) (lf 9150620990736868098106) (lf 18143888187405) (lf 18143888187405)) (node (lf 104466222612640) (lf 1130512369932877872) (lf 104466222612640) (lf 104466222612640)) (node (lf 14966964382) (lf 972874283515314224) (lf 14966964382) (lf 14966964382)) (lf 3227975))) (node (node (node (lf 1597603) (lf 126452293746699) (lf 1597603) (lf 1597603)) (node (lf 88859811084653856798556166) (lf 136347495694426) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535120437257) (lf 7453313342881852227592) (lf 44535120437257) (lf 44535120437257)) (lf 16175177957)) (node (node (lf 385055) (lf 1080962874132037672) (lf 385055) (lf 385055)) (node (lf 12819226791) (lf 1130485979237498892) (lf 12819226791) (lf 12819226791)) (node (lf 1071978770998051014) (lf 6789122476433113088020) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 8523800663)) (node (node (lf 1237015) (lf 9150422829054728552500) (lf 1237015) (lf 1237015)) (node (lf 1107989974287171734) (lf 1130534358689366042) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 48934106603593) (lf 84669375315994) (lf 48934106603593) (lf 48934106603593)) (lf 3227927)) (node (node (lf 8117414157133615939724) (lf 9150548940839411433544) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15235375299) (lf 1130512370872401982) (lf 15235375299) (lf 15235375299)) (node (lf 15369789603) (lf 8191264200311683235902) (lf 15369789603) (lf 15369789603)) (lf 3391829))) (node (node (node (lf 10000375941) (lf 7822194192156302082076) (lf 10000375941) (lf 10000375941)) (node (lf 57727112241161) (lf 1117019159478976608) (lf 57727112241161) (lf 57727112241161)) (node (lf 118760746287240) (lf 972852293282758664) (lf 118760746287240) (lf 118760746287240)) (lf 132507192058063)) (node (node (lf 1140957193) (lf 1026937269984591912) (lf 1140957193) (lf 1140957193)) (node (lf 132503030833297) (lf 1130488178797658132) (lf 132503030833297) (lf 132503030833297)) (node (lf 14295916691) (lf 8191264177221939052564) (lf 14295916691) (lf 14295916691)) (lf 136905573990584)) (node (node (lf 5973155863) (lf 1026919678201331764) (lf 5973155863) (lf 5973155863)) (node (lf 12819325083) (lf 1130494776941264932) (lf 12819325083) (lf 12819325083)) (node (lf 8120967257) (lf 6789149506826970382372) (lf 8120967257) (lf 8120967257)) (lf 3162407)) (node (node (lf 12819112095) (lf 1035937873914544200) (lf 12819112095) (lf 12819112095)) (node (lf 125907840344261) (lf 1130525565817438282) (lf 125907840344261) (lf 125907840344261)) (node (lf 1099008066820014244) (lf 130849266532432) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3375461))) (node (node (node (lf 79791760605864921497911300) (lf 8855392004271011168284) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12483657890) (lf 1117019159881777254) (lf 12483657890) (lf 12483657890)) (node (lf 44535388872717) (lf 8781316788803793485836) (lf 44535388872717) (lf 44535388872717)) (lf 132507124990128)) (node (node (lf 792721505079361672) (lf 125352782102568) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1387139475112869924) (lf 1130534358286712852) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 119311307415701) (lf 720658409120333846) (lf 119311307415701) (lf 119311307415701)) (lf 1040497)) (node (node (lf 50031738740763) (lf 9150503897146556252218) (lf 50031738740763) (lf 50031738740763)) (node (lf 1432179320012783646) (lf 137999715991588) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 14832804045) (lf 7453313359374526644262) (lf 14832804045) (lf 14832804045)) (lf 3424565)) (node (node (lf 1335331) (lf 9150666036628746534988) (lf 1335331) (lf 1335331)) (node (lf 56630687883331) (lf 5682227753418909384712) (lf 56630687883331) (lf 56630687883331)) (lf 1071983720075411622) (lf 3260783)))) (node (node (node (node (lf 548883) (lf 131948911853579) (lf 548883) (lf 548883)) (node (lf 125906229436579) (lf 1026938369496318038) (lf 125906229436579) (lf 125906229436579)) (node (lf 44535120453701) (lf 6493992579054663139336) (lf 44535120453701) (lf 44535120453701)) (lf 66528037642313)) (node (node (lf 112710479093893) (lf 1035913684658733084) (lf 112710479093893) (lf 112710479093893)) (node (lf 4228259887) (lf 1130511267736879112) (lf 4228259887) (lf 4228259887)) (node (lf 5302214727) (lf 5682272796012252938260) (lf 5302214727) (lf 5302214727)) (lf 2056371)) (node (node (lf 99516339626131) (lf 8855392013067104190508) (lf 99516339626131) (lf 99516339626131)) (node (lf 16577405079) (lf 1130493676758532122) (lf 16577405079) (lf 16577405079)) (node (lf 122609976631495) (lf 972859988790345750) (lf 122609976631495) (lf 122609976631495)) (lf 3244301)) (node (node (lf 88521223397517) (lf 102263037968442) (lf 88521223397517) (lf 88521223397517)) (node (lf 1597507) (lf 1130525564072607792) (lf 1597507) (lf 1597507)) (node (lf 53332690018337) (lf 891813886658396216) (lf 53332690018337) (lf 53332690018337)) (lf 3162443))) (node (node (node (lf 1409359877) (lf 810733698323644444) (lf 1409359877) (lf 1409359877)) (node (lf 15503515811) (lf 126450951569498) (lf 15503515811) (lf 15503515811)) (node (lf 57730333810761) (lf 7305793433487435923464) (lf 57730333810761) (lf 57730333810761)) (lf 15906676909)) (node (node (lf 1187975) (lf 918844280247222312) (lf 1187975) (lf 1187975)) (node (lf 26941189365801) (lf 1130494775330652172) (lf 26941189365801) (lf 26941189365801)) (node (lf 62128917192777) (lf 7969714097152671875092) (lf 62128917192777) (lf 62128917192777)) (lf 2040055)) (node (node (lf 14429642899) (lf 9150503893848021368884) (lf 14429642899) (lf 14429642899)) (node (lf 66524279119913) (lf 1130500274231050272) (lf 66524279119913) (lf 66524279119913)) (node (lf 6510288983) (lf 7969822190140798730272) (lf 6510288983) (lf 6510288983)) (lf 3195163)) (node (node (lf 2214846491) (lf 109959619231816) (lf 2214846491) (lf 2214846491)) (node (lf 55530505183301) (lf 138001460822078) (lf 55530505183301) (lf 55530505183301)) (node (lf 1876069) (lf 909834882237677636) (lf 1876069) (lf 1876069)) (lf 3539285))) (node (node (node (lf 13221666949) (lf 7379535384781250838556) (lf 13221666949) (lf 13221666949)) (node (lf 31338833158153) (lf 1117024657037197408) (lf 31338833158153) (lf 31338833158153)) (node (lf 99739700883462732043010058) (lf 6051198665889813790732) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 131957436039342)) (node (node (lf 2214731785) (lf 131948912263208) (lf 2214731785) (lf 2214731785)) (node (lf 3959857203) (lf 1130493676355878932) (lf 3959857203) (lf 3959857203)) (node (lf 1744981) (lf 972858890352525332) (lf 1744981) (lf 1744981)) (lf 2056381)) (node (node (lf 3825377289) (lf 98964503085108) (lf 3825377289) (lf 3825377289)) (node (lf 12685107381) (lf 1103486373316771876) (lf 12685107381) (lf 12685107381)) (node (lf 136903762043081) (lf 792723701350400036) (lf 136903762043081) (lf 136903762043081)) (lf 3326247)) (node (node (lf 14966579355) (lf 1080973870188331080) (lf 14966579355) (lf 14966579355)) (node (lf 125908377247941) (lf 16845176912) (lf 125908377247941) (lf 125908377247941)) (lf 57731273252903) (lf 3506533))) (node (node (node (lf 900799099506311300) (lf 8855401011470265925660) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 164929965760548) (lf 1117024657439916144) (lf 164929965760548) (lf 164929965760548)) (node (lf 121509793849541) (lf 675616916899020812) (lf 121509793849541) (lf 121509793849541)) (lf 974931)) (node (node (lf 1812127763) (lf 126452293746728) (lf 1812127763) (lf 1812127763)) (node (lf 1387139475112755220) (lf 1103472078725873686) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 9002984002601856041108) (lf 6789149499130388987926) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 925793)) (node (node (lf 85232590957989897410068490) (lf 8855392020763685584954) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12819325087) (lf 1130504672680280102) (lf 12819325087) (lf 12819325087)) (node (lf 53332690034775) (lf 828753597881057318) (lf 53332690034775) (lf 53332690034775)) (lf 3359035)) (node (node (lf 12013838499) (lf 8855401042256591503444) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821735768226848774) (lf 6051198663690790535176) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 62129454243941) (lf 3482023)))) (node (node (node (node (lf 1204357) (lf 8456454151) (lf 1204357) (lf 1204357)) (node (lf 125906229436549) (lf 1026938371241181270) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933703852103) (lf 6494001586253917896712) (lf 48933703852103) (lf 48933703852103)) (lf 108807456308923179341512744)) (node (node (lf 918820095555379332) (lf 9150666010240467468316) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 7449600047) (lf 1103500665089097736) (lf 7449600047) (lf 7449600047)) (node (lf 7449731143) (lf 7010438369321756573716) (lf 7449731143) (lf 7449731143)) (lf 9224480056518695862450)) (node (node (lf 117108525670533) (lf 1035922479141093420) (lf 117108525670533) (lf 117108525670533)) (node (lf 12819161239) (lf 1130507970409906202) (lf 12819161239) (lf 12819161239)) (node (lf 135804653068439) (lf 1071939182069088278) (lf 135804653068439) (lf 135804653068439)) (lf 3162383)) (node (node (lf 88521223348365) (lf 8412634141893413404744) (lf 88521223348365) (lf 88521223348365)) (node (lf 13356277955) (lf 1130514569493037112) (lf 13356277955) (lf 13356277955)) (node (lf 6510223393) (lf 909828285167910968) (lf 6510223393) (lf 6510223393)) (lf 3457357))) (node (node (node (lf 2483134469) (lf 85767947091996) (lf 2483134469) (lf 2483134469)) (node (lf 31338833174565) (lf 8456585306) (lf 31338833174565) (lf 31338833174565)) (node (lf 119310502125765) (lf 891787498379329544) (lf 119310502125765) (lf 119310502125765)) (lf 69826572574827)) (node (node (lf 1302663) (lf 1035937872303685672) (lf 1302663) (lf 1302663)) (node (lf 11216124826914795126800) (lf 1130512367516958732) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 101553901350691461298487312) (lf 6789140490831622602772) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 2039929)) (node (node (lf 1543675913) (lf 9150539922645040398388) (lf 1543675913) (lf 1543675913)) (node (lf 16711622837) (lf 1130512368859136032) (lf 16711622837) (lf 16711622837)) (node (lf 53332287332425) (lf 891800694129475616) (lf 53332287332425) (lf 53332287332425)) (lf 3375389)) (node (node (lf 2080595991) (lf 109959619280968) (lf 2080595991) (lf 2080595991)) (node (lf 97926681079912863791333380) (lf 1130534361507938372) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1603336999258325028) (lf 909835983359918150) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3440987))) (node (node (node (lf 319495) (lf 900805693421453340) (lf 319495) (lf 319495)) (node (lf 57728186064937) (lf 9150621013826612281444) (lf 57728186064937) (lf 57728186064937)) (node (lf 113263389532354) (lf 7010429357724455305228) (lf 113263389532354) (lf 113263389532354)) (lf 62129856913489)) (node (node (lf 5436088337) (lf 126450683084840) (lf 5436088337) (lf 5436088337)) (node (lf 12148170899) (lf 1130504671472320532) (lf 12148170899) (lf 12148170899)) (node (lf 12544182333624451366932) (lf 7010456384819777716246) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 1941725)) (node (node (lf 5972959241) (lf 7822320309438543102010) (lf 5972959241) (lf 5972959241)) (node (lf 1548461) (lf 1130512369127571492) (lf 1548461) (lf 1548461)) (node (lf 136354006221012) (lf 90166933454884) (lf 136354006221012) (lf 136354006221012)) (lf 3457325)) (node (node (lf 1318945) (lf 112156629221452) (lf 1318945) (lf 1318945)) (node (lf 8412670172896167502018) (lf 138003205652568) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 131407143526567) (lf 3228009))) (node (node (node (lf 106507) (lf 1080949679992815644) (lf 106507) (lf 106507)) (node (lf 11879686285) (lf 1103464381204840456) (lf 11879686285) (lf 11879686285)) (node (lf 130305886822541) (lf 7969687071156861091852) (lf 130305886822541) (lf 130305886822541)) (lf 679987)) (node (node (lf 14161191059) (lf 1117024657037197352) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759972) (lf 1103483073842315286) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52232775721031) (lf 792716004769005590) (lf 52232775721031) (lf 52232775721031)) (lf 3227907)) (node (node (lf 86871888846994) (lf 8855401027962940342330) (lf 86871888846994) (lf 86871888846994)) (node (lf 12819341473) (lf 1130514568285077542) (lf 12819341473) (lf 12819341473)) (node (lf 69825364451415) (lf 8781559997477323096102) (lf 69825364451415) (lf 69825364451415)) (lf 3350935)) (node (node (lf 15235080355) (lf 1080980466318393428) (lf 15235080355) (lf 15235080355)) (node (lf 118211393167559) (lf 7969660047360073564168) (lf 118211393167559) (lf 118211393167559)) (lf 66528037642343) (lf 3424633))))) (node (node (node (node (node (lf 155653) (lf 3219847) (lf 155653) (lf 155653)) (node (lf 55528357437477) (lf 9150611997831264501844) (lf 55528357437477) (lf 55528357437477)) (node (lf 127008023044291) (lf 7969669054559328321544) (lf 127008023044291) (lf 127008023044291)) (lf 57731273269289)) (node (node (lf 80999653353768227677749252) (lf 1116978477548699676) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390243469) (lf 1103472077786349576) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854107422429315212) (lf 6789140486433576091660) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2007219)) (node (node (lf 14161240211) (lf 9150395803058917769260) (lf 14161240211) (lf 14161240211)) (node (lf 12819308723) (lf 137998776270870) (lf 12819308723) (lf 12819308723)) (node (lf 119311441748167) (lf 7453340372176197894166) (lf 119311441748167) (lf 119311441748167)) (lf 3211529)) (node (node (lf 18143888236565) (lf 9150611983537613340730) (lf 18143888236565) (lf 18143888236565)) (node (lf 12685025441) (lf 1130534359494672422) (lf 12685025441) (lf 12685025441)) (node (lf 14967029966) (lf 7969903263730184568880) (lf 14967029966) (lf 14967029966)) (lf 3342661))) (node (node (node (lf 1597575) (lf 136347495694347) (lf 1597575) (lf 1597575)) (node (lf 1026919682631049348) (lf 126450683084890) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 57729259986953) (lf 792708308187611144) (lf 57729259986953) (lf 57729259986953)) (lf 199018987479138)) (node (node (lf 647185) (lf 94566456066088) (lf 647185) (lf 647185)) (node (lf 1433767) (lf 1130534357481406472) (lf 1433767) (lf 1433767)) (node (lf 14966972615) (lf 7305604288900155785236) (lf 14966972615) (lf 14966972615)) (lf 8121147495)) (node (node (lf 954862087519248530) (lf 94566456573996) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1107989974287270054) (lf 1130525562596212762) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 9076798001593970114710) (lf 8191075029336124031002) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3326223)) (node (node (lf 121506572181645) (lf 954873080621727816) (lf 121506572181645) (lf 121506572181645)) (node (lf 14161600707) (lf 138001058168888) (lf 14161600707) (lf 14161600707)) (node (lf 7181492323) (lf 8191327247407931654200) (lf 7181492323) (lf 7181492323)) (lf 3260753))) (node (node (node (lf 10000343173) (lf 1116978477548240924) (lf 10000343173) (lf 10000343173)) (node (lf 57727649128487) (lf 125352782102624) (lf 57727649128487) (lf 57727649128487)) (node (lf 972888033719779464) (lf 972852292208951304) (lf 972888033719779464) (lf 972888033719779464)) (lf 69826438291503)) (node (node (lf 1695919) (lf 1026932871938015272) (lf 1695919) (lf 1695919)) (node (lf 16174686383) (lf 1103464382010146836) (lf 16174686383) (lf 16174686383)) (node (lf 6107619411) (lf 828743702276407316) (lf 6107619411) (lf 6107619411)) (lf 136905708437688)) (node (node (lf 5972959255) (lf 98963160825908) (lf 5972959255) (lf 5972959255)) (node (lf 172627285393434) (lf 137999447556128) (lf 172627285393434) (lf 172627285393434)) (node (lf 8120901717) (lf 972865487422292000) (lf 8120901717) (lf 8120901717)) (lf 3326241)) (node (node (lf 6375858207) (lf 1035937872572366920) (lf 6375858207) (lf 6375858207)) (node (lf 125907840311491) (lf 134703462809670) (lf 125907840311491) (lf 125907840311491)) (node (lf 1099008066820260004) (lf 111057654382666) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3318163))) (node (node (node (lf 1630343) (lf 9150503880653881835548) (lf 1630343) (lf 1630343)) (node (lf 102266259734690) (lf 1117019159479009382) (lf 102266259734690) (lf 102266259734690)) (node (lf 44535388921925) (lf 7969660049559096819724) (lf 44535388921925) (lf 44535388921925)) (lf 62129454063665)) (node (node (lf 10805715081) (lf 1035953265466703912) (lf 10805715081) (lf 10805715081)) (node (lf 12550824083) (lf 1103500665894404116) (lf 12550824083) (lf 12550824083)) (node (lf 117112149942421) (lf 7010483406417541988374) (lf 117112149942421) (lf 117112149942421)) (lf 8523735103)) (node (node (lf 50029725442067) (lf 8486421110491804434490) (lf 50029725442067) (lf 50029725442067)) (node (lf 1564735) (lf 1103503965503078436) (lf 1564735) (lf 1564735)) (node (lf 1558297154224275530) (lf 7010591501604692099110) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3326257)) (node (node (lf 10805829789) (lf 112158642536524) (lf 10805829789) (lf 10805829789)) (node (lf 8412670172896167501956) (lf 134706147213416) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 135805189808295) (lf 3441003)))) (node (node (node (node (lf 286731) (lf 126452897726504) (lf 286731) (lf 286731)) (node (lf 88255274378863047984037892) (lf 1026938369496268886) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486466154191170060422) (lf 7969714090555602108424) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 66527500738633)) (node (node (lf 95118293082253) (lf 1026906485403975708) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707709976289488437388) (lf 1103483072902791176) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436465223) (lf 828739302619283468) (lf 5436465223) (lf 5436465223)) (lf 2023603)) (node (node (lf 5704491029) (lf 7822320301741961707564) (lf 5704491029) (lf 5704491029)) (node (lf 12819308695) (lf 137998776467478) (lf 12819308695) (lf 12819308695)) (node (lf 135804250415303) (lf 891795196571336726) (lf 135804250415303) (lf 135804250415303)) (lf 3326217)) (node (node (lf 1279039888305635348) (lf 1035930177333149754) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 104466222547104) (lf 1130514568956166192) (lf 104466222547104) (lf 104466222547104)) (node (lf 122609909481630) (lf 7453367412465659838520) (lf 122609909481630) (lf 122609909481630)) (lf 3260743))) (node (node (node (lf 873787397950718084) (lf 136348502573176) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10847144904496058220550) (lf 8456503386) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 57730333745221) (lf 828737103596027912) (lf 57730333745221) (lf 57730333745221)) (lf 16175177933)) (node (node (lf 647199) (lf 1116991671687872552) (lf 647199) (lf 647199)) (node (lf 16040452263) (lf 1130488178260787212) (lf 16040452263) (lf 16040452263)) (node (lf 53331750395977) (lf 7305631310497920057364) (lf 53331750395977) (lf 53331750395977)) (lf 7986798679)) (node (node (lf 5838725143) (lf 837768495193604148) (lf 5838725143) (lf 5838725143)) (node (lf 1107989973884518550) (lf 1103472079396962336) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 66526426882133) (lf 6789149504627947126816) (lf 66526426882133) (lf 66526426882133)) (lf 3277079)) (node (node (lf 8117414155484147122316) (lf 963880279876485192) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8338874188302428700867) (lf 1130514569895690302) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504007363) (lf 891820483728162884) (lf 15504007363) (lf 15504007363)) (lf 3424597))) (node (node (node (lf 11074117765) (lf 810733701947621404) (lf 11074117765) (lf 11074117765)) (node (lf 31339370061861) (lf 126452293746784) (lf 31339370061861) (lf 31339370061861)) (node (lf 1663051) (lf 5534689831825006821388) (lf 1663051) (lf 1663051)) (lf 132507192058031)) (node (node (lf 2214731789) (lf 1117009263874179112) (lf 2214731789) (lf 2214731789)) (node (lf 16174686353) (lf 1103469879568367636) (lf 16174686353) (lf 16174686353)) (node (lf 14430134467) (lf 909808495569223700) (lf 14430134467) (lf 14430134467)) (lf 2056379)) (node (node (lf 2214764553) (lf 8855464075059188760628) (lf 2214764553) (lf 2214764553)) (node (lf 12550824091) (lf 1130500274499485732) (lf 12550824091) (lf 12550824091)) (node (lf 8120901705) (lf 747687705076613156) (lf 8120901705) (lf 8120901705)) (lf 3227943)) (node (node (lf 14966595743) (lf 1080973869248757832) (lf 14966595743) (lf 14966595743)) (node (lf 125908377215173) (lf 1130534361910591562) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892455) (lf 999917871512141912) (lf 1892455) (lf 1892455)) (lf 3391845))) (node (node (node (lf 110510650499205) (lf 9150539909450900865052) (lf 110510650499205) (lf 110510650499205)) (node (lf 12483674274) (lf 1117024657037197418) (lf 12483674274) (lf 12483674274)) (node (lf 1495239061920104516) (lf 6493929530858903093260) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 132507124990128)) (node (node (lf 1204243) (lf 126450951569448) (lf 1204243) (lf 1204243)) (node (lf 1387139475112869908) (lf 1130488178931875862) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 121510330671253) (lf 7969714098252183502870) (lf 121510330671253) (lf 121510330671253)) (lf 1040481)) (node (node (lf 50031738707987) (lf 918836587021303866) (lf 50031738707987) (lf 50031738707987)) (node (lf 1432213954964602910) (lf 1130534359360454692) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 14832803997) (lf 828753596270444582) (lf 14832803997) (lf 14832803997)) (lf 3473717)) (node (node (lf 2617548835) (lf 1117004866230616140) (lf 2617548835) (lf 2617548835)) (node (lf 98530627489893313900199942) (lf 5903588682303826657288) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1108012517094375590) (lf 3285391)))) (node (node (node (node (lf 548899) (lf 109957605818375) (lf 548899) (lf 548899)) (node (lf 99517413499013) (lf 1080981565830070358) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933166964805) (lf 6789140484234552836104) (lf 48933166964805) (lf 48933166964805)) (lf 66528037642281)) (node (node (lf 112711552835717) (lf 1080949679992946716) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449485359) (lf 1130512367248523272) (lf 7449485359) (lf 7449485359)) (node (lf 6375989323) (lf 5903633724897170210836) (lf 6375989323) (lf 6375989323)) (lf 1859795)) (node (node (lf 117108525670547) (lf 9150539918246993887276) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819259559) (lf 1130494776270176282) (lf 12819259559) (lf 12819259559)) (node (lf 122609976631447) (lf 82470352060438) (lf 122609976631447) (lf 122609976631447)) (lf 3260685)) (node (node (lf 121506840682651) (lf 9150666026733141884986) (lf 121506840682651) (lf 121506840682651)) (node (lf 4765294659) (lf 138000521297968) (lf 4765294659) (lf 4765294659)) (node (lf 6510338129) (lf 7969885253729721565240) (lf 6510338129) (lf 6510338129)) (lf 3195211))) (node (node (node (lf 2483101701) (lf 837755296490520604) (lf 2483101701) (lf 2483101701)) (node (lf 15503581351) (lf 1080990361923141722) (lf 15503581351) (lf 15503581351)) (node (lf 48933703852041) (lf 882780299124572168) (lf 48933703852041) (lf 48933703852041)) (lf 15906480301)) (node (node (lf 1302673) (lf 954873077803057192) (lf 1302673) (lf 1302673)) (node (lf 62125695672361) (lf 1130500272888872972) (lf 62125695672361) (lf 62125695672361)) (node (lf 101553901350691461298487368) (lf 720657311219318804) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 16577781975)) (node (node (lf 14429708439) (lf 918833288486420532) (lf 14429708439) (lf 14429708439)) (node (lf 8120639541) (lf 1103483074513403936) (lf 8120639541) (lf 8120639541)) (node (lf 66526426882121) (lf 855771897110446112) (lf 66526426882121) (lf 66526426882121)) (lf 3244315)) (node (node (lf 2214846487) (lf 1026930672914923592) (lf 2214846487) (lf 2214846487)) (node (lf 55531042054213) (lf 1130534361105285182) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731139018789) (lf 972885277557784644) (lf 57731139018789) (lf 57731139018789)) (lf 3424599))) (node (node (node (lf 13221798021) (lf 7527109337371195686940) (lf 13221798021) (lf 13221798021)) (node (lf 57728185999397) (lf 131949851967584) (lf 57728185999397) (lf 57728185999397)) (node (lf 99740291179273090748661770) (lf 6124985642184786214924) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1080995317645164718)) (node (node (lf 3288473609) (lf 136347495645224) (lf 3288473609) (lf 3288473609)) (node (lf 1482931) (lf 1130494775867523092) (lf 1482931) (lf 1482931)) (node (lf 48933972254741) (lf 1071938082557460500) (lf 48933972254741) (lf 48933972254741)) (lf 2007277)) (node (node (lf 5972860937) (lf 9150666023434607001652) (lf 5972860937) (lf 5972860937)) (node (lf 12685107373) (lf 1130507971080994852) (lf 12685107373) (lf 12685107373)) (node (lf 136903762026697) (lf 828752498369429540) (lf 136903762026697) (lf 136903762026697)) (lf 3457321)) (node (node (lf 12819095703) (lf 1117002667207360584) (lf 12819095703) (lf 12819095703)) (node (lf 117111747289221) (lf 138004682096720) (lf 117111747289221) (lf 117111747289221)) (lf 61029808136231) (lf 3539301))) (node (node (node (lf 109960357789828) (lf 963856090620674076) (lf 109960357789828) (lf 109960357789828)) (node (lf 164929764360204) (lf 1130480481410842632) (lf 164929764360204) (lf 164929764360204)) (node (lf 112713566560397) (lf 6051225687487578062860) (lf 112713566560397) (lf 112713566560397)) (lf 974899)) (node (node (lf 10134659219) (lf 131948912394280) (lf 10134659219) (lf 10134659219)) (node (lf 101716973740197) (lf 1130493676490096662) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002017000365523092) (lf 7969741119849947774998) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3162371)) (node (node (lf 102815008792731) (lf 9150539925943575281722) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564847) (lf 1130507971215212582) (lf 1564847) (lf 1564847)) (node (lf 69825498701915) (lf 8781478932684030279718) (lf 69825498701915) (lf 69825498701915)) (lf 3162431)) (node (node (lf 15235063971) (lf 9150548947436481200212) (lf 15235063971) (lf 15235063971)) (node (lf 98531217821735768159698950) (lf 6124985639985762959368) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 66527500755045) (lf 3424627)))) (node (node (node (node (lf 1335429) (lf 9060728922) (lf 1335429) (lf 1335429)) (node (lf 810742502000967812) (lf 117656200757334) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 57729796874311) (lf 6789149491433807593480) (lf 57729796874311) (lf 57729796874311)) (lf 108807751456828358694338600)) (node (node (lf 918828891648401540) (lf 1080949680932519964) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1450159) (lf 1130522262853320712) (lf 1450159) (lf 1450159)) (node (lf 7449862223) (lf 675621313334919188) (lf 7449862223) (lf 7449862223)) (lf 2040053)) (node (node (lf 117110136348821) (lf 1116987273641721900) (lf 117110136348821) (lf 117110136348821)) (node (lf 16577454247) (lf 1130511268944838682) (lf 16577454247) (lf 16577454247)) (node (lf 135804116066455) (lf 7010483408616565243930) (lf 135804116066455) (lf 135804116066455)) (lf 3211535)) (node (node (lf 121506840682645) (lf 8855355999663247949896) (lf 121506840682645) (lf 121506840682645)) (node (lf 13624713411) (lf 138001057972280) (lf 13624713411) (lf 13624713411)) (node (lf 12986944728738332016672) (lf 7969903268128231079992) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3490125))) (node (node (node (lf 4630618117) (lf 85768349745180) (lf 4630618117) (lf 4630618117)) (node (lf 22542605918217) (lf 131949851967578) (lf 22542605918217) (lf 22542605918217)) (node (lf 110514274869385) (lf 7969885227341442498568) (lf 110514274869385) (lf 110514274869385)) (lf 69826572574823)) (node (node (lf 1433735) (lf 1080973869248479272) (lf 1433735) (lf 1433735)) (node (lf 11216124826914795094032) (lf 1130514566540247052) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 101553901350691461298454544) (lf 6494001592850987663380) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 8121032761)) (node (node (lf 3825393685) (lf 954862085505450036) (lf 3825393685) (lf 3825393685)) (node (lf 2039993) (lf 1130514567882424352) (lf 2039993) (lf 2039993)) (node (lf 66526963769429) (lf 909815091028377632) (lf 66526963769429) (lf 66526963769429)) (lf 3440925)) (node (node (lf 4228112411) (lf 8486529204579442917448) (lf 4228112411) (lf 4228112411)) (node (lf 97926681115943860034904068) (lf 1130514570432561222) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1603338648727093284) (lf 8781560015069509140550) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3473755))) (node (node (node (lf 581639) (lf 900805693824106524) (lf 581639) (lf 581639)) (node (lf 57727649128457) (lf 1117018059967381604) (lf 57727649128457) (lf 57727649128457)) (node (lf 13826097355) (lf 7231790286609372577804) (lf 13826097355) (lf 13826097355)) (lf 62129856913457)) (node (node (lf 5436219409) (lf 7114326056) (lf 5436219409) (lf 5436219409)) (node (lf 1532083) (lf 1130507970007253012) (lf 1532083) (lf 1532083)) (node (lf 1531270608053633044) (lf 7969687076654419230742) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 1941693)) (node (node (lf 5973155873) (lf 7896107285733515526202) (lf 5973155873) (lf 5973155873)) (node (lf 1548445) (lf 1130514568150859812) (lf 1548445) (lf 1548445)) (node (lf 1117012018962530504) (lf 999889284209819684) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3522861)) (node (node (lf 2214846493) (lf 1117004865827717196) (lf 2214846493) (lf 2214846493)) (node (lf 7822338331541218279556) (lf 1130534362850115672) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 127008828350631) (lf 3309929))) (node (node (node (lf 221195) (lf 1116978477548650524) (lf 221195) (lf 221195)) (node (lf 15906250925) (lf 1130485978969063432) (lf 15906250925) (lf 15906250925)) (node (lf 1062970472097464516) (lf 7305631306099873546252) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 1666396739890462770)) (node (node (lf 10403111059) (lf 131949851967528) (lf 10403111059) (lf 10403111059)) (node (lf 9002857885867424759956) (lf 1130504671606538262) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 52232775720983) (lf 7453313350578433622038) (lf 52232775720983) (lf 52232775720983)) (lf 3252619)) (node (node (lf 102265185861787) (lf 1080966172667232314) (lf 102265185861787) (lf 102265185861787)) (node (lf 12819308721) (lf 137999850012710) (lf 12819308721) (lf 12819308721)) (node (lf 105784551419033653416149022) (lf 91266445082662) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3547567)) (node (node (lf 1466531) (lf 1117009263874228308) (lf 1466531) (lf 1466531)) (node (lf 127007486189767) (lf 666607518621007880) (lf 127007486189767) (lf 127007486189767)) (lf 62129454243913) (lf 3449251))))) (node (node (node (node (node (lf 286725) (lf 3416479) (lf 286725) (lf 286725)) (node (lf 55528894308389) (lf 9150666041026793046100) (lf 55528894308389) (lf 55528894308389)) (node (lf 127008023109831) (lf 675614717875765256) (lf 127008023109831) (lf 127008023109831)) (lf 66528037642341)) (node (node (lf 81000833945388945089052676) (lf 85770363469852) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130304007577765) (lf 1130493675550572552) (lf 130304007577765) (lf 130304007577765)) (node (lf 1062970472097415308) (lf 6789149493632830849036) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 2056439)) (node (node (lf 7748434236364146507923) (lf 810742499382820908) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416606375) (lf 1130522263792844822) (lf 12416606375) (lf 12416606375)) (node (lf 119311441748119) (lf 7969849206241004863510) (lf 119311441748119) (lf 119311441748119)) (lf 3227913)) (node (node (lf 18143888236557) (lf 1035930175990972474) (lf 18143888236557) (lf 18143888236557)) (node (lf 12416589985) (lf 1130504673351368752) (lf 12416589985) (lf 12416589985)) (node (lf 122609909481630) (lf 96764003221552) (lf 122609909481630) (lf 122609909481630)) (lf 3162439))) (node (node (node (lf 1335443) (lf 9060728928) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 7114326106) (lf 1368103) (lf 1368103)) (node (lf 48933703852101) (lf 7231952413996934955016) (lf 48933703852101) (lf 48933703852101)) (lf 199018786078794)) (node (node (lf 385035) (lf 98962489376808) (lf 385035) (lf 385035)) (node (lf 1564847) (lf 1103463281961631756) (lf 1564847) (lf 1564847)) (node (lf 16040714439) (lf 693635711844433940) (lf 16040714439) (lf 16040714439)) (lf 8121147479)) (node (node (lf 954862087049461892) (lf 1116987274044571692) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1107989974287270038) (lf 134700510019610) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1777753) (lf 720660609754202138) (lf 1777753) (lf 1777753)) (lf 3162391)) (node (node (lf 6936696433977169445004) (lf 963880277460566088) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 15235342531) (lf 1130534360702631992) (lf 15235342531) (lf 15235342531)) (node (lf 15504023779) (lf 972878681561825336) (lf 15504023779) (lf 15504023779)) (lf 3293521))) (node (node (node (lf 11074084997) (lf 85770363011100) (lf 11074084997) (lf 11074084997)) (node (lf 31338833174537) (lf 126450951569504) (lf 31338833174537) (lf 31338833174537)) (node (lf 110514207752328) (lf 74773770665992) (lf 110514207752328) (lf 110514207752328)) (lf 110621361578709332567834702)) (node (node (lf 927837191354318982) (lf 1117004865827602472) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879686289) (lf 1130485979774369812) (lf 11879686289) (lf 11879686289)) (node (lf 14430150867) (lf 891794097059708948) (lf 14430150867) (lf 14430150867)) (lf 1121531563521802424)) (node (node (lf 3825393673) (lf 1116991671688233012) (lf 3825393673) (lf 3825393673)) (node (lf 12819341499) (lf 1130534359092019232) (lf 12819341499) (lf 12819341499)) (node (lf 66526963769417) (lf 1071944679627227168) (lf 66526963769417) (lf 66526963769417)) (lf 3178789)) (node (node (lf 10805829787) (lf 8855473093253559795784) (lf 10805829787) (lf 10805829787)) (node (lf 125908377182403) (lf 1130534361642156102) (lf 125908377182403) (lf 125908377182403)) (node (lf 1099004218327990436) (lf 1071967769371410506) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3408225))) (node (node (node (lf 1122313) (lf 918820094346887196) (lf 1122313) (lf 1122313)) (node (lf 11678351522) (lf 9150666050922397696102) (lf 11678351522) (lf 11678351522)) (node (lf 44535388921869) (lf 8191020978444014092300) (lf 44535388921869) (lf 44535388921869)) (lf 132507192107185)) (node (node (lf 11879456905) (lf 1080989262411497512) (lf 11879456905) (lf 11879456905)) (node (lf 1482805) (lf 134700107366420) (lf 1482805) (lf 1482805)) (node (lf 121510599237829) (lf 7305631311597431685142) (lf 121510599237829) (lf 121510599237829)) (lf 69826438225983)) (node (node (lf 50031738724379) (lf 918836585679126586) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823216705583) (lf 1130525563267301412) (lf 69823216705583) (lf 69823216705583)) (node (lf 1558297154224275482) (lf 7231952430489609371686) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3375413)) (node (node (lf 10805813393) (lf 9150611993433217990732) (lf 10805813393) (lf 10805813393)) (node (lf 1630279) (lf 138004682096744) (lf 1630279) (lf 1630279)) (lf 1108016365720846534) (lf 3457387)))) (node (node (node (node (lf 548875) (lf 126450682626059) (lf 548875) (lf 548875)) (node (lf 99517413499043) (lf 1117010363385856086) (lf 99517413499043) (lf 99517413499043)) (node (lf 8486466157489704943750) (lf 720650714149552136) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 66527500738601)) (node (node (lf 112710479126669) (lf 1035913683316555804) (lf 112710479126669) (lf 112710479126669)) (node (lf 1433647) (lf 1130504670667014152) (lf 1433647) (lf 1433647)) (node (lf 6376005711) (lf 8191264172823892541452) (lf 6376005711) (lf 6376005711)) (lf 2056419)) (node (node (lf 5704687637) (lf 918828888426643500) (lf 5704687637) (lf 5704687637)) (node (lf 12416508055) (lf 1130534358420930582) (lf 12416508055) (lf 12416508055)) (node (lf 119311441649815) (lf 7969903249436533407766) (lf 119311441649815) (lf 119311441649815)) (lf 3178765)) (node (node (lf 1279039888305586188) (lf 1080966172667363386) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 104465954111648) (lf 138000521101360) (lf 104465954111648) (lf 104465954111648)) (node (lf 122609909481630) (lf 882806687403638840) (lf 122609909481630) (lf 122609909481630)) (lf 3293511))) (node (node (node (lf 1089541) (lf 136347898544139) (lf 1089541) (lf 1089541)) (node (lf 10847144907794660253702) (lf 1117018059967332442) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 48933166948361) (lf 7969822176946659196936) (lf 48933166948361) (lf 48933166948361)) (lf 16175177901)) (node (node (lf 647215) (lf 98964502642728) (lf 647215) (lf 647215)) (node (lf 16040583343) (lf 1130491476795719692) (lf 16040583343) (lf 16040583343)) (node (lf 62127843418185) (lf 7453205263087864905748) (lf 62127843418185) (lf 62127843418185)) (lf 16712130791)) (node (node (lf 10256777031044682629126) (lf 9150485879449511854132) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1515577) (lf 1130493677161185312) (lf 1515577) (lf 1515577)) (node (lf 5973401685) (lf 792721502327144480) (lf 5973401685) (lf 5973401685)) (lf 3293463)) (node (node (lf 8117414157133615890572) (lf 109957605965896) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1613893) (lf 138001460625470) (lf 1613893) (lf 1613893)) (node (lf 15504007331) (lf 7969885260326791331908) (lf 15504007331) (lf 15504007331)) (lf 3473749))) (node (node (node (lf 13221601413) (lf 8855247889082935050268) (lf 13221601413) (lf 13221601413)) (node (lf 26940786647049) (lf 136347495776352) (lf 26940786647049) (lf 26940786647049)) (node (lf 50032947060803) (lf 5682263784414951669772) (lf 50032947060803) (lf 50032947060803)) (lf 131957436235982)) (node (node (lf 3288473613) (lf 1117010363385823272) (lf 3288473613) (lf 3288473613)) (node (lf 1080961229026328720) (lf 1130491477332590612) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14430134419) (lf 972858889278717972) (lf 14430134419) (lf 14430134419)) (lf 2056429)) (node (node (lf 3825475605) (lf 9150611980239078457396) (lf 3825475605) (lf 3825475605)) (node (lf 9224227824150620029082) (lf 1103483074781839396) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 119311441764553) (lf 6789194542823244169252) (lf 119311441764553) (lf 119311441764553)) (lf 3260711)) (node (node (lf 10671579287) (lf 109959619362888) (lf 10671579287) (lf 10671579287)) (node (lf 117111478853765) (lf 138003608223824) (lf 117111478853765) (lf 117111478853765)) (node (lf 61029942616135) (lf 1071975465952804952) (lf 61029942616135) (lf 61029942616135)) (lf 3424613))) (node (node (node (lf 79174032212100) (lf 963856088204754972) (lf 79174032212100) (lf 79174032212100)) (node (lf 1417261) (lf 131949851967594) (lf 1417261) (lf 1417261)) (node (lf 1495239061920104460) (lf 7010438364923710062604) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 16175186096)) (node (node (lf 1543675923) (lf 1080990361923141672) (lf 1543675923) (lf 1543675923)) (node (lf 11363446580124630417428) (lf 1103469879702585366) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 9003002018649834406084) (lf 8191075027137100775446) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 991345)) (node (node (lf 85231410240267290920763402) (lf 7896161328929044070458) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564859) (lf 1130500274633703462) (lf 1564859) (lf 1564859)) (node (lf 14832738461) (lf 7969822193439333613606) (lf 14832738461) (lf 14832738461)) (lf 3506485)) (node (node (lf 11208532131) (lf 963886874530332756) (lf 11208532131) (lf 11208532131)) (node (lf 98531217785703672605851654) (lf 5534689829625983565832) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1108016365720617126) (lf 3309935)))) (node (node (node (node (lf 77978150488493595035746308) (lf 117654187327495) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229502117) (lf 1117010363385905238) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259987013) (lf 8191093033839028895752) (lf 57729259987013) (lf 57729259987013)) (lf 62129453998121)) (node (node (lf 112711552966797) (lf 1116978477548781596) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228243495) (lf 1130514566271811592) (lf 4228243495) (lf 4228243495)) (node (lf 7449731147) (lf 6493929535256949604372) (lf 7449731147) (lf 7449731147)) (lf 1859763)) (node (node (lf 117110136283283) (lf 8855401020266358947884) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819259543) (lf 1130500273828397082) (lf 12819259543) (lf 12819259543)) (node (lf 118211661586583) (lf 8191327228716233981974) (lf 118211661586583) (lf 118211661586583)) (lf 3293453)) (node (node (lf 86322065875085) (lf 1080966173606936634) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033730115) (lf 1130534360165761072) (lf 5033730115) (lf 5033730115)) (node (lf 53332689952801) (lf 891813888269008952) (lf 53332689952801) (lf 53332689952801)) (lf 3342667))) (node (node (node (lf 4630585349) (lf 900805692213231644) (lf 4630585349) (lf 4630585349)) (node (lf 1035923583015338118) (lf 126452293746778) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729796874249) (lf 7969876220142187741192) (lf 57729796874249) (lf 57729796874249)) (lf 1957999)) (node (node (lf 1433745) (lf 109957605818408) (lf 1433745) (lf 1433745)) (node (lf 11215841098488869093392) (lf 1130504670935449612) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 101553310987325458780586000) (lf 6125057704176870785044) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2023655)) (node (node (lf 963857191810515078) (lf 954862084163272756) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8120639529) (lf 1130504672277626912) (lf 8120639529) (lf 8120639529)) (node (lf 5973401673) (lf 882793493264105504) (lf 5973401673) (lf 5973401673)) (lf 3277083)) (node (node (lf 4228128799) (lf 1080973869248675912) (lf 4228128799) (lf 4228128799)) (node (lf 55531042086981) (lf 1103500669115629636) (lf 55531042086981) (lf 55531042086981)) (node (lf 1603338648727339076) (lf 107759119499332) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3359067))) (node (node (node (lf 73735) (lf 8855274910680699322396) (lf 73735) (lf 73735)) (node (lf 57727112224777) (lf 136347898544224) (lf 57727112224777) (lf 57727112224777)) (node (lf 99740291233317385788735498) (lf 6493920523659648335884) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 131407076245678)) (node (node (lf 5435957257) (lf 8456454184) (lf 5435957257) (lf 5435957257)) (node (lf 12550840499) (lf 1130500273425743892) (lf 12550840499) (lf 12550840499)) (node (lf 1531272257522516036) (lf 5903651740395191353366) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 2007261)) (node (node (lf 5973155861) (lf 1080962875072053300) (lf 5973155861) (lf 5973155861)) (node (lf 12685107357) (lf 1103489671851704356) (lf 12685107357) (lf 12685107357)) (node (lf 1117012018962530504) (lf 891802893152731172) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3375405)) (node (node (lf 14966579351) (lf 9150539935839179931724) (lf 14966579351) (lf 14966579351)) (node (lf 125907840311429) (lf 1130525566756962392) (lf 125907840311429) (lf 125907840311429)) (lf 108203214782563847118798918) (lf 3359079))) (node (node (node (lf 109960827576454) (lf 85768350154780) (lf 109960827576454) (lf 109960827576454)) (node (lf 1351106279510409228) (lf 1103463281693196296) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 121509793849485) (lf 7305604284502109274124) (lf 121509793849485) (lf 121509793849485)) (lf 811091)) (node (node (lf 10403094675) (lf 136347495776296) (lf 10403094675) (lf 10403094675)) (node (lf 99517816152213) (lf 1130494776001740822) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002018649834291348) (lf 7453277321781414592534) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3187075)) (node (node (lf 102814874558611) (lf 954865384040333370) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564831) (lf 1130511269750145062) (lf 1564831) (lf 1564831)) (node (lf 69825498701911) (lf 7453376409769309945894) (lf 69825498701911) (lf 69825498701911)) (lf 3277119)) (node (node (lf 1368227) (lf 963886876946251860) (lf 1368227) (lf 1368227)) (node (lf 118210990497987) (lf 6493920521460625080328) (lf 118210990497987) (lf 118210990497987)) (lf 57731273498697) (lf 3252619)))) (node (node (node (node (lf 1597573) (lf 126450683084811) (lf 1597573) (lf 1597573)) (node (lf 1026919682631049378) (lf 9150666042126304673878) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 44535120453641) (lf 7969741112153366380552) (lf 44535120453641) (lf 44535120453641)) (lf 108807751488355205487591464)) (node (node (lf 918828892453732493) (lf 1116978477951549468) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11879702695) (lf 1130525561388253192) (lf 11879702695) (lf 11879702695)) (node (lf 13893198023) (lf 7969669061156398088212) (lf 13893198023) (lf 13893198023)) (lf 2007269)) (node (node (lf 117110136283269) (lf 94566456492076) (lf 117110136283269) (lf 117110136283269)) (node (lf 16577454231) (lf 1130512368456482842) (lf 16577454231) (lf 16577454231)) (node (lf 9076798002144061571270) (lf 7305631313796454940698) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3244303)) (node (node (lf 103914654638221) (lf 9150503904843137646664) (lf 103914654638221) (lf 103914654638221)) (node (lf 14161584323) (lf 1103500668310323256) (lf 14161584323) (lf 14161584323)) (node (lf 1859683) (lf 909828286778523704) (lf 1859683) (lf 1859683)) (lf 3178833))) (node (node (node (lf 4630683653) (lf 1026906483658653724) (lf 4630683653) (lf 4630683653)) (node (lf 57727112241189) (lf 136347898544218) (lf 57727112241189) (lf 57727112241189)) (node (lf 119310502125705) (lf 891787499989942280) (lf 119310502125705) (lf 119310502125705)) (lf 62129856897071)) (node (node (lf 1695879) (lf 1117002666804314152) (lf 1695879) (lf 1695879)) (node (lf 11216124826914660876304) (lf 137998105182220) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 101553901350691461164236816) (lf 6789149498030877360148) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 66527500640313)) (node (node (lf 5972877333) (lf 1080962874132348980) (lf 5972877333) (lf 5972877333)) (node (lf 16711622837) (lf 137999447359520) (lf 16711622837) (lf 16711622837)) (node (lf 6510288981) (lf 909815092638990368) (lf 6510288981) (lf 6510288981)) (lf 3490077)) (node (node (lf 6375596059) (lf 8855464086054305038408) (lf 6375596059) (lf 6375596059)) (node (lf 117111478853827) (lf 138001997496390) (lf 117111478853827) (lf 117111478853827)) (node (lf 125909316706469) (lf 972886377069412422) (lf 125909316706469) (lf 125909316706469)) (lf 3539291))) (node (node (node (lf 1122439) (lf 9150485866255372320796) (lf 1122439) (lf 1122439)) (node (lf 57728185999369) (lf 9150666049822886068324) (lf 57728185999369) (lf 57728185999369)) (node (lf 13691871426) (lf 7305577262904345001996) (lf 13691871426) (lf 13691871426)) (lf 7584210993)) (node (node (lf 9731940489) (lf 131948912312360) (lf 9731940489) (lf 9731940489)) (node (lf 1466531) (lf 1130512368053829652) (lf 1466531) (lf 1466531)) (node (lf 1531272257522401300) (lf 693636812966674454) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 1810621)) (node (node (lf 5973155849) (lf 9150485882748046737466) (lf 5973155849) (lf 5973155849)) (node (lf 12685058221) (lf 134701180911652) (lf 12685058221) (lf 12685058221)) (node (lf 136354006221000) (lf 1071946878650482724) (lf 136354006221000) (lf 136354006221000)) (lf 3178801)) (node (node (lf 2214830097) (lf 112158642487372) (lf 2214830097) (lf 2214830097)) (node (lf 8412634141899923931268) (lf 134705073422430) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 135805726941383) (lf 3342697))) (node (node (node (lf 614411) (lf 85770363420700) (lf 614411) (lf 614411)) (node (lf 12684992677) (lf 1130488177992351752) (lf 12684992677) (lf 12684992677)) (node (lf 990904631520952460) (lf 720652911562194956) (lf 990904631520952460) (lf 990904631520952460)) (lf 2023669)) (node (node (lf 12013723795) (lf 136347898544168) (lf 12013723795) (lf 12013723795)) (node (lf 9002839869819446395028) (lf 1130507970141470742) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106488855) (lf 7969822184643240591382) (lf 48934106488855) (lf 48934106488855)) (lf 3318163)) (node (node (lf 102265051635858) (lf 1116994970223067194) (lf 102265051635858) (lf 102265051635858)) (node (lf 12819308705) (lf 1130522264866586662) (lf 12819308705) (lf 12819308705)) (node (lf 105785658228184424664121374) (lf 972868785957175334) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3178821)) (node (node (lf 1859747) (lf 1080980466318442580) (lf 1859747) (lf 1859747)) (node (lf 127008023060679) (lf 5903633718300100444168) (lf 127008023060679) (lf 127008023060679)) (lf 62129454243881) (lf 3473785))))))
set_option maxRecDepth 524288 in
private def p32062 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a46366807d162a074477346fd81920354544805f1d2101d67608af700b23aac78c829501621c7c37e878b00ea3c561bf8b3080eb016478c8141027205145448ad516fe017c0228075087e11046f58b7916ee02d405c8b83072a3c542e783f49e33125c24d8f1796f638745bc472b80b202c4395812e9d2303540678a891d222aca78ac4f90a02163c5c0477390121dca789ce1d177d3c4606c80d515053c3e0da81bb16213c36349868706fe0ca2785cb7b0baa2ef2388c8050e210ae674182b89e132c5459085d51c3a2c7a783cbbf1e022f3a782c63d0c7228ea781c04d01313b36766874c9e0312947084eff8c7628da77ec71b10061c3a77dc0430131261e366898d0c76261a448c6cd146a26240b388908def00c437f806b04561c0c00a86f70f0e0fba77cc49709362ef2762c7910e0302c438087248dff1d2c3a886f70dfe1c0c3c78ec49def1c7c0584ef581621c6c38f86f70dfa1c0c3c58ec59d8a01aa779c7f70f153bc614082689ddf016c02e8b789ddb12842c74eeb83d609b2774c3990a020fd2773ce651dcb0a9c771c02704d93b8602d86cd045207ac76fc2a704d93b7675b8b329db738745e14ed99d623a5a76bcb1f1c3a2c82763cec701613b2e7658ed589222a62769c4f90b093b46022806e9d9f0114038472b8e563b363fb871e9d970a547618a991d9302c43308ec78e460aec3b1c6ff0ec53b1600483ee9d87037406a8a989d830aac7444ebf962e06ec57c4e7d833639f2393c8030e4d1cde3f68736970f3afc5458253170d3afe127824d151d3aee36980e107213a263668e889d571b3441982ab1d1307dc13648339d762db44198eab170a3a2411e8ec09d133aec5b68b8503da016c74b826f1d7e028c0558e89168e0e0470a8b969d7f20cc74b8ebf04f62e5a760caa5008637aa75fcb851d2e09bc36682a704da009c74d8b2b00fa3afc75e80dd17a93afe36682a704da008c75584891cf6031c0ec8be29d7b0a4402d8e849d7720cc1408e969d333a643a54eb985560ca275bc1931d413ad61378e149d671d2c37b875f056d385615b8e1504512e9e401874a95d7201439948339d2e3ac415086cd04f209b400e802703ee2e1474d8b6d1d2e3ac41c086d30d261a041be8ba705f608ec5618b470da61b4459581ab030e20cc174812115d53ac636986cf0d9a0a341538eac9d573a5c36986cf0d9a02dc1638eab1d5f0a34756c1f104d93aae74b82c7172e02e413786d30122038406f845d17aa2d1c1c88aa5179a3a24185805700fe2e1414882431cfd3aa62318e1d08ea2f1c5dd8bd5072a104c7528ea317c53a9e40187869d4b123402e81bf01621c6c38f86f70dfa1e7c3c584b70ae60fb2751c4a10b153a5674a87229ce31b4c7384ea18d9a05f274fc6930d0e018403183289d3b037c0374e9b83a23992396c72d0fda1d3a74cc8030e053a5e36682249d2b08a4749c6ff0ea13a46021806e8fc7201c3f14e8f8ea202c437f87229d1b1b347434225854e09a210fc21f003a0892745c4411ced3a260d886cd036606d45958b0f1d0f03f40c04e85856e3a0e0588e818ebe200c38d4e7f81ba0adc3af86f70e3602c4245848d1cf139f602580989cf7126424a8e79978e38745e64e7780be01d273ac4eb024d39ce03182ab03de08da738c0e7072139be367868f0d02011c02485c89cdb01941cd8e5a9cd7007c015821c9ccf1b4434886811ccd39a6072806e9ccf0f342774e658d9a0602731c5211cc3148c72fc1d91cbb12942c54e5b8d221a1c205840d094a148272cc6a1079215ac27741f983f207ec34d408f86ba15bc0474e578d3a1554361418d82ce063272ac7f90ed3201c3b44e538d46394a281c6ad07d2140a729c2d505f939463598e469c9f37fc01647f5809a08823dbc4c309b119f63fa867c8e7b1cf43d6c7fd0f591cee3db88090e75393634e86c49c9701441104e4990121eda723c69d0d853916366834f05c6099a721c73d0ed71ff43b54e41859a0b140634e3f804e00a42d8408f83ce023c0d54e3d8d1e1a0c6eb4e3b86ba1b8271cc2a704c938de15282669c6b15ac31883d308f938ce34f85c30db613ba718c52b1c5f130426b4e2d803600a41ee4e2b869e38a60f88e27854e099a712c1f104fe0992711c05f01ce01ba710c6df03d2072c1c44e1f85ee03e409044598746116270ec49f0746118270dc0f5024110862108c45083a30f2210ce0b188e108461d4e198242009c1114e17857238563a588030ebd384e05a80b90b15384628c85868eeb200c3ba4e0f86b61b82706c0b9018607a2705c433083630fa704c06508161ad4204407180be03940384e078f1a38163f6872c9c070d4c16b82fa9c0302fc0164dff83e607d434d4dfd80ca127c2044dfb894211826fcc2f9024137de25480c69beb03ec2684df38d121a542904df1839a161a364c6af0d9137be0e481e89bdb03946f5c05f00dd37a6072805f088201c23e0c8030f81379e07a81228d971a743654de580be039c0394de3896e37863c38ddf90061e7a6eec2a30ca9116624f84589bb72a5c2b18a9e8b1307340f445858b12030c2c24dd98436084c0164dd786ba37562b786e0942b0aa413449ff83ee09923e6c8070f9927ce22885688a6314c44ff852d142914c6298853d13e5374e26484cb005937462b984c50ac912ce25784b313c5) (ReplayFast.packedGroup 6 0x17445864aab96663d9c57687171612030c36680c104da00ac2308b030ac62bdc0f88af5047a3ab47ba807d0362015c32b85cd15563a3c14b8aff1e1a2bc4582859711a13a3e747822a9557035c58247179666075c57b871704962c3238bcb3303ae2bdc7ba8f6715da01f40ec8aff052e073457880d30362030c06080570e2e08ac2e68f790cae2be458785d516023874581849701621c6c401870f15553de636982b107191c5e0ec81cd0da60e3459987510f8a1c5c555cf6703ae2bb403e81cd15e2034c06086cd04d23d4c1378f6d15552cce349868702562ccc1b2832c968f3cf45a84b33966604ac7bb4b33818204ac0a08f891efe3de40618f0d1ef63e14148829916662d1c74b82c90ca53e167b38f8516213e260e681d916713e1e205841100d53e1602b8f83167a125403e81b11ec61d443e287231ede02c27c1c0c301821b347c0c461005609b27bfcbb11e1a2d027bec24b17c13dee1258b449ef30504598812b1e1a3dde3498687065937e60288df89eeb03043668eea9edb00c47b64f738b9a195a7b6c18701093dae79e8b6c9ecf071c7b38f6b15963db27b8c0d31edf035c59f4f6d82822cc27b5ce8d1ece2b2c57b4f698b2e12f27afc1b11ebd3d9e0e88e8d0d261a1c113832c9ecb1b4c1c64f6381821b3477582289ec3127473d4ecd9d9a08ba7afc6e706d93d763f68776965f3cf45974f5b84962eca7accf5315553ab624a8499160638745804b4d8d9a3ab45a64f578546195a79ec1f11e793d5603081d70a1604da3c1c7f70f051e463bd87909ea71b3413d82689cab395479c4f519dfa02c27a6c04d05023d260f8821c9bbf02c425e8ddf0e353cf6366827904d53ca602881ef04393c4e09d8ada9d6f3a4438949238de226ea46ec4c50ae6159a426c5731489077646e81dd109a3a343498687038e3adc7a18922959f192c367866891bb077474688dd159e2bd442686cd038e05f40c8813b15a52b3e0ee86cd159e3c4c10e884d038e05f40c88f4e9e273a343498687004e07bc74d832c958f05540a48ac6959f1b4c36886cd00360144026817f12a306040e381ae92472b2c19648dd83ba237436986810d261b341008923109a071c0be8e651d6e064401383011e06254c101892492471ba446e820103ba3a3403386d30d021a4c366884d038e05f47328eb70322009c1808acf12a2080c781833d12453c0e36986cf0d9a3a261468e6f853a09b24a8c33d12a12b3e3498687064e0e045c34acb8d9a24da426c1dd1d1a1a4c343884d01820744744832c912b123c24a84991e262cf2426c1dd10631b4c366817d0da2399407b81af01023a345678ac7029a2bc20eec8dd0da6213458b8e6f03ba29fc12c824316322c54362c30b071907767378b11109a2c5c3628acb0da61b44367805f008a01bc74e80b703563ca45918b2b0cda198444a81dd072220c41c64e6f8d8a2b2c7378a7f1cd3017c0228e689cdf213458b8f4d11b921363628acb109a23e602f8f3c909b237453f884d06fa23e2426c6930d0e21345768327070e0504588484d91ba213446e830f11f1252e3d4877b0e3123e658c825f1651222607182851e0521a61c08b168e031c043d4484d962a092c59446c5821223747a786c5067a21a44a8884d12962ca2434c86914fe1b1408488dd0216213458982071e92017c36986d1070e039c0d4806f1cde2222426c86914fe1b140848f4f11f2213249bc1f7054a09b2426c6d3109a37b4711838c90d31b1446e813b029a2bb4588830f070e2c541218b16909b042436986d10d021a4402a804d09ea06b44348937021a2132434c10b021e21a2362c1091e9e237458c8331163223743408687066e1b144a84f4f8da61a04349833905f91d563f987549e673ccc5384f4d84ba2ca27a5c0b501763b4203ac07516dd3d2658b82511651251637689448f73201c3dc494b8d021a3c367860f0b8a252a47ccacb06fe2c4409c830d15d9237646e88f88ff71ff43fd4f478e4602c27a2cb1b1d1a2bfa7a1c3811d613d065768f27158d2bf657e8e8d16311eae40387aa91bb1bb446e4f3f85a60bb279ec0e71da13cee32c865094df1bbc5374f3985a60baa79bc6cd04d609a401380c11cc93cd60f5826a9e671bc45284f319cfa0e42746c1cf1d193cbe36680f7032e05fa73ec0e11cf92b3e0a0813b159e3adc5544e7181ca39c26edcddb14fd3cb6254858a9e570e6400b4f29808a3c9278bc499092a3c5a77dc0df1df53c9e07b8e9a9e4b017c367806f01723c8e33886529e43194432b865909123b1a78fc2f904393c3e7878aed03662bc2773c2b1106320c477380431db13b9e418805f1dcd3b560ec858a906320c47558075061a3c7c76a8eab00ea0c344188f1f01b21b34153826904da09bc7588281004e3c5474d8ebd00fa29fa78fc0d90d9a090c153826d004e00ac74d8f1f1e3a01f40a08aec9e3f1224248849708c22f22418c0751d563b04347868710620dfc7888a8304863c7c59e8e1d0be22cec407c49b0baa203c78e4f1f80fe125c78ec2a70d9a09a41378ebc9e371fdc3a64f1981aa033c53a4f158472090c543483186fe017c4188ee780de037c76c48318da61b4400d8043008e011474d8eb1155e06ac5978acf16220624138823910613a463fb87068dfb2a5c70e8a9480eb0c347608e910dfa2bdc03a81b51e29)) (q (ReplayFast.packedGroup 6 0x58c70e84a308ba11845e1846307260e745dc803708322f3c03e805701ae12340b4828f05460ab41578b9317022ec412181bd1ee105a624680d70ca6195c32c85cd0972378441a416385523a945e58bcf091605a40b1416d8916015c1cc816c906b015c0b6c41f07dd058e32986591d4a2f3c06b816d00fa1c5c02b86d30d9e1b34565826904da2e04137802303e2031c5b382cb047a2e4c1468291057202340b1883482d33a945e58bcf094e2f0c1cc841f1f2205a45d846f59efa19420b4c6cd179e035c03e8057159609b45c081eb03e22d9c11e803500d61c0c40186f5002e05a40b288389f233a942538bc3083e122c06b807d037a3de602b86cd159609b45c081f1052e3de45b34ab581aa032c55a4f719ee202c27c7c79f09713e1e20c8b829e57090c7474ea585523a9275dce4106fa3a7a752c16d1d4a158c0df807d0e2e1b3c75d86531e5611840128e410ce13cae3668bad1792035c2478acb04d22dec1648b8d04863c7275dc07d02c21b4c36886cd0912128c5d68bc901ae2b2c1368b7b03e22d7411e8f1d171a3d4c1c08abd167a06ac0c388349d4b158c0df807d1f061b345e4848f159609b47bd81eb03e23e1a0b6c16b02da3aec7528b091e562ec40a08b4106fe051c5d04f7d8cb20af27b6c025018d3a967be807d1eda128c22e846108c60e4c7c7828f055e2ebc7528f169f1f1b3c7b684a308ba1b44230839d090e00947c74f6d9efa158c75d8f6d175a050459e837f028e2e6a7bec6cd1efa3af601180bd04d93aee0b6816702d6018475e8f2b17620c3418d8b811742091c38b82af0da21b3c5e780d710723aec5e54839979e122c226807d02c21b4c36886cf1e3a2e4c7a983811582120c0d5846710713cae03e86cd15960aa47c1826d17022f2c0f581f1052e2d9c11e8035179e015c06b848b1d1e02c42e6871d0cae201425386f91e562f0a75dc4a308ba11840638653073a0b3475d84869d7b01847be856302ce05ac75e848f1f062f227c7c7170ca6031c7c6c0e30ce13af67c18ebc9f17038c75d4ebd80fa058436986d10d9e1b345d68bc9054e2b2c134830d01ae2dec1378b9b048e3af45c68f5305920e040d58483108620f425888389efb158c0b5807d0d9a3df456582a904da07ac0f88f871f071b347c14f89894611827c3c057177a2f245bd8b5d094e035c2478297047a195c2e68e8e9efb05ac7be84990ac601f438b86d10d9e3dec251845d08c20e7424380e10552031a7bdc0570d9a2f2456582a901ae3dea7c2c5ed0cad3df624c856300fa1b347be8f83894611840158f7f855209b2752c0d7083e3a927bec0570d9a2cf45e480d315960aa47bdc26d083e2dec0f8829716ba3de6058823d006a3dc638f8e9100d53dbe5f18501161d1c9639280b09edb2c242b18b029ecf122c5ea4f1797562ec470e856317593be627585608e2f2b2c38b4ef58dce158c43f4eeb8b2e377a76bcf891762072c5a04e819d221e8a5c1c0571de91dde05887210fda1ddc1b6436b81621c843f6877706d52dae70e8bca96673be45e3849317992bc65d881d715fd2aae38d80b0912b3a0405847179556072444a8b3101a63d9c58a807d166606c402b871717023c5c058871b10061e7c06180c115e2194c32c8b8316fa165c21b84bc912b2ccc06180c115e2195c2e68aab03921c5c7b38057112a2c945a0807d01a63b5c5b580c30182195c34786870bda2f3c70e848b17953b5e44a87171ef92dae0d880c10d9a3bac74748959666030c0608af10cae173455581c91ece06c402b86cd16d6225458880d31dae09b401581eb08c23a3c03f8b209daf125424c8ed6912b2dac59980c301822bc432b85cd155607240d8805700fa3db47ba8f6f112a3a3a7b6c07d16d62ccc06180c115e2195c2e681b100ae1a3c34386cd01a617b470e8eeb1ed93b3676680b09edb3a3c2478f63892a2f22740ce8105792dae121823d04962e5479e8b6a9667030455581c903aa1c5c5998f670da61b447b1829705223d1459c8bb117123d4c5d981ab15722ebc1258eac9ec7030455581c903aa1c5c7b386d30da22c545988b7517020a4c5b78f531e7a2e0c0d58ab316962df412b8ead830e165c41e4af1955607545788e7b9cf60a6414d8b749cf72e1414b8bb495e32bc438b8f670362030402b86cd1d5a2e145958be31cf601f4058871b10061c0c3a3826d04d207ac0f8826f16da08f401a8e8f00d608342fb8be69d5b2bc438b8ead1ec62e0276dcedb17953d8e7b38b2500fa06c406180c10176015c366826d005607ac0f8846116ce2f2c11e8035092e3a3c05885cd0baa1c6c5e188031eb13ab655581c903aa1b4c1c6849d15e23d9c7568b151ece06c406180c10176015c366826d1ea63cf401581eb155a2c4c03d8031047a02c4747871b0b9a17544018b1f1eb31c0c7c34ead893a2bc455581c90362015c03e80b10e3e1fdc3a68ead16622cbc11e8f629d5b127457881b100ae01f40588f830e421fb43e1871b10061c3c55581d501821b347ac86e71d5a158c1348f5304de3db455e4f5980fa030436682691ea609bc7b68ab89d5b2aac0e481b10afe3d9c06086d30da23d4c0d581e110fd2bc655581c91ee12aae38b8b331ece06c406080570d9a2bb457b8b0900fa3dd4756826d03e22bd411e8aab161e0a645788e8f01aa032c7ac8af895e3) (ReplayFast.packedGroup 6 0x596565816309521b3c0b2866d16ee2ed425084a50912031434786870d9a17c4134826f12ce05ac4b685d502d22dba4b6c6cd130e26224b3c96500fa015c5588b8d16f6090c33082b892cb0a5414c8b6e82cb2b2c5bb816309522ed425084a5018a1a3c34385f11da6259c4b2889516ee2ae40b2838103662aba4b2c6d10d9e0204233848312c9259e3668f0b04d2261c164898892cb1b344b3896d0c822592769c163091201f40b581671f3a3b4c44a816596ee058c2548bb5094212240b28ab29f3b2ddc0b184a9176a12842448b7b02cb0a640b24ed380620e6423380870e261fdc3c58ed29f3712945df4f9980c60a7c0634f858d1e1a1c7c24b7796ee3e5e06b80cb01aa2e3c55fc895157d3e561568f229f2710ac25b4f918d1e1a1c15186571cba17b27c3c7170912162a32fc1bd00fa197a7c2c2a31f093db62548bd49da7015c7694b7782c62ddc7a9c7171d452dde0b187171d5a2ddc72e8b3296ef2b2c5bb4f2b8e2e162a769c41f1ceb3b4c1f64b779ea60a6c0de816302ca2ddc0b181bd00fa39d45bfc71716f23c042528af70b1e14240a48b7e9ceb0a6c02b80b10e36200c3af87170d9a39d4062858f1e563c042848b9104863db415bc26b04de0ada7b6c71f0fee1d3402b8f6c97232e440a48af89e571c7c3fb874d0e36200c3af829b00ae1b345c582431e5609bc1358f6d83d608a2795c29b056d39d638b86cd04d209bc72e871b10061d7c14d8b8b04860ada5bbc29b00fa06f402b80b10e3e1fdc3a683e715622dec7858b8d048608ba558c07d00ae02c438b8399089e2dbc55880c50b152ac638e88050df21c6c40187470e0601f402b86cd04d209b4137801d004e07ac0f88b4b006a093c00b820b00d603c4173842308322b545bf8e7516ed113e1cc805701621c7c3fb878b0e2e1b342ea816d07ea13e42c780c504da2e3c0f58f2a82cb01f402b80b102c61c5c366829d1e7a2254134826d04de07ac0b28e5d177a1c7440286f90e36200c387807d00ae2d6c55d8035089d059603e805701621c7440286f90e36200c3878ab1006a3dac5bd8ab3073205927b5c0570baa08f47474ab18e3a201437c871b10061c3c03e805716ba2ac41cc803102cb05940424f5382c63ab45e68f6715962e141b28e7b037a01f438b805701621c6c38f88030fee1c0c3c58f17172e090c7788bc71e021294587858f01e613e43954ef187323bc420f8bd49de31c5c02b86cd07da01ac27c8031006a163c5618b6d018a3bc278bc71f0fee1d345658b8506ca39ec02b8f6b047a07b41144ead8e2e3cb2754cea9177a122c5df4ea9892612345e44ba185260a5c5b74b678d9e0aa4791498f80ae1b345bc8b8b055209b412181eb0455197e079872a82d31b3c36686610cda265c320898e82c7058c0b48be30cbe38745e1849b00fa2b2c5c082990baa2d9c3a58bb1037a2e825b3c16916cd2e865658b81174238745e18ea91706090c5c94ba19c3a2e845e14ea99c3a2f0c14e8f791743107c5e7465f82d2197c5b3c0d7179d225614e8f528cbf058c0b48be31796125c32f874b17611d465d0815916811d2e03e80570d9a2b2c1538e97170209b4137829903d607c45b3823d04521d443a587c510061c8c3af80b1056e06cc5c983811681197e56581691702058c5f1849700fa06f402b829b01623aa45c982430cbe0a6c44a4ea98e3a201437c871b10061c3c0b4807d00ae1b3414e8f5304d209b4560826f03d600c4227cf59010a113c0b2c165002d3a565d7837d1d2a05645ce4ea581a6035406b8baf171e3a561c08b3e97732eac1c0837d167626360ac8b9891232cc40ac8b72911f3db423041699596058c5dc8bb502d23d840df807d111e031414782a7053a118478b8b7517120e742ea80d504863e1c5d4488f82c62ee45da816902c21b4c36886cd1d5209b40f8888f1cf60a5414c8b6f16962df41be8f5307022dcc55981ab1662094c756488f8d9a09b4015845f08c607c4134826f0d0e387434785f11ec206fc03e80570d9e02c438d88030e1e1e7c7ac8e9508ea3d4c04b866d131a15d4447889109762df42ea8bbe911f18ec31e898702ce223a5daceab17692ee6565816917720314230802b051e1b3414e826b1d4a035406b8b8e9d4b058c34381691c3a1a3c2f88461073a11747b081bf00fa015c058871b10061c0c7be86e7131b1b4436786cd090e19b404b8ea502ce264c4c68639132d3df602b8b85178e2e5c5dd8243006e10640354bb99d522b2c5dc4ea981aa032c06b8b8f1ea62afa5dcc16306ca39ec34381691c3a1a3c2f88f61037e01f402b86cf0d9a02c438d88030e1e2ee4373826904da09bc01581f108be118c75481671326263431c89970cda3d4c74a8f5980620222754c46304de015c058871b10061c3c343868f0be21b3c0458e951ea6025c3368ea5913a226431c88929d2b2afc5598abb1562107c2ea823d17052ee603e87170d9a09a4136826f005607c422f8b6d08c63aa401a8089158505a60b1856302d23d8403e81bf1792035c02b828f01621c6c401875f179a2b2c14e8b7b171a198412182bc9073015c3668acb04da2dec011802b03d607c414c8b5d016208f401a871b1d1e200c2e68f591e1505a62b18bc901ae058c2b18bcd1ec206fc03e80570d9a2b2c1368b7b03d607c414c8b5d016208f474a41639d4a))) (q (q (ReplayFast.packedGroup 6 0x276e0328717144a058436986d101c603a455f8b3f0356061c77a498780ca1a3c3438393103317a4207474782c61c5c34786870be2207478b85d5103228cc51b863b17c228d2105c1bd002601f402b86cd018a261c73d80b10e36200c387874716fa2afc79e826d04d200c45b0801d004e07ac137823d04160214173810b030604845714987837a004c03e80570946129c5e48b7d177e0e6414b80b10e3e1fdc3c5802507de10945e940258ba62f4a009c0131f0e00945ba80130e2e162c0b1807d094a12a42508bab176a2eb42ea839915ea05b222bc78907d720143ca402580261c5c0128489091a12442458f911cf100960098717004a162a0b4c057083e2dda012c1bd002601f402b84a50952128473d80b10e3e1fdc3c5802516f205a45bd402580fa06f402b80b10e3a20143ca871b10061c3c25084a5018a058c3668025083e261c5de402580fa06f402b80b10e3a20143ca871b10061c0c25484a50942058c0128bbd08ae0fac229402580fa06f402b80b10e3e1fdc3c58f170baa3cf45c1816d047a2d72009c16300fa015c01289db16b6004c5d88b75175606fc0328e1d175a39d473d80b10e361c7440188050e061e545588393002a2acc2088ac09ceb1c5c1518be79576194a5adc48f09163b6a009c1bd13b600940b1807d0e2e015c5eb8e7b01621c843f687c3103a01940098b81170a1b9c2bf859716620a7407480c68027387403e81bd00ae02c40098be70e421fb43e1871d100a1e540de816300fa2d6c78b4be78822019403e81bd00ae0e4c00a8ac1881617340348e8e8027004c70e80650e421fb43e1871d100a1e540de816300fa1c5c78b8ac10dce15fc14e88391576114c2588a3c80271c7440287330e36200c3cf8703037a004a40ec68f0d0e2f0c5e385f10dce28dc51d881d0c7228f45f0c29d15752f5e38b8f8505462ee6329806515752d1e02b80b10e36200c381806b000e3a3a55dc6cd04d20b2e16580c6957303a40f449db804a058c03e8057018a12244ed8bb1175606fc70e84a7175a39ec058871b0e3a200c402870f0f2a2ac400486cd112a09a455c826f08ce0222559c05700123d6c03549db891200940b1807d00ae06f45598e7b01621c7439088050fda1e543e18abb1c3a2d1c78b89db16b71b443678ac10dce15fc25689df112a120a560cbcb08a622542338ac093b7009402b81631566122403e81bd1cf602c478b8abb0e2e1c843f687c316b62d1c21a84110e3e1fdc3a680bf072600544ed84f9081a173411849db837a122406280bf0d9a197c2c18b0917ae09b428789da96b706f42448b8116b62e125a3c7210fda1f0c0de848902c63c5c5a38b5b8dce16542bf4b47837a1224062807d1ef1160e37385828027058c03e80570012004c0358171048e08f45a38f17070e2cbc0f08a2d144e18ec25e4abb82c62f0c5bc8bc70dce3cf45ad823d11ad2ace0de8489018a01f436684a3094e2ef45bc829701621c6c38e8803100a1c3c3ca898788ae114c004889504d22aec137808888af119c44a8aba87d7015c004806b047a3cf45ad402582c601f402b868f0d0e0f9c246841f130e3e1473d85f1004a2ec45ba8bb5037e17540588a3714661c6c38f863b10061fdc3cf878b097a15dc5bb402587ce261c7c28e7b083e123403e871700ae06f4058871f0fee1e2c5bb845701d20fac2308025144b0a7406343eb8e3e1fdc3c5871d100a1e5434383e70d1e17c4246816300fa0fac41a8a251e1617542298467112a2aca512c71f0fee1e2c24681630d0e0f9c34785f107d620d45c285d317cd0fae1cc83eb17962f343738a3688af015c246841f07ce3e1438f87f70f162ddc38e88050f2a1ccc38d88030f3e06f4343868f0be2058c78b845708ba1184231839309723c1441a4457883e12341f3816300fa289441a8f0b0baa115c5c08b310c723da2512c16300fa004c1cc83eb02e22cf40f08a2496ef0f9c1f683f307260e642308f0b1799261e20f848d07ce058c03e80570d1e1a1c4c38bb116ea06fc5bb8bb51cf617c42ea80b1146e28cc38d871f0c76200c3fb879f0f1612f42bb83f296ef12340b1807d09462eb41cc8af502da174c5d94af58f1220143ca8ab188a6119c4c4c8951571261e20f848d07ce01f402b81bd131239ec25580b1156213e457a80bf0e2e261a57ac07d037a03143668f6f1ef23cf4136850115ea07ac7b58af695631c7c3fb878b0e3a2014399871b10061e7c0de80b9083e12340b1807d0e2e015c1f683f30726004c22f817108c6060c25b8f1703c217540f48b3093b7009c09b498993121a4c34383870649262625181bd091a058c03e80570da21b3c4c480b1052e3dec5c08b31112a165c2418ab308ce276a4c4c4a3017e107c246871700ae1c7c3fb878b11ea0fb441a84f9130e26242e98b810a022bda4c4cbe10a022c324c3c137018a1b3477148f5837a01f41cc8f7a82c72ddc752816291db1b3c336868f0d0e2de45c585f104861984476416b8d9e05961578f2282c7058c38b858b16ee058c34786870d9e12942548bb502ca2eac7cd816b171619b4760866116f217c412188ed91de23d432088fc82d72ddc0b184a5177205965bb816309522ed4252868f0d0e1b3c0b28baf02d62e3c3368ec116fa17c42ea824311da23bc31d88f282d72ddc0b28e9482d3107c02b83991ce9) (ReplayFast.packedGroup 6 0x259412185cd05723a3c1378f348b07059473d807d00ae02c438d88030ebe05ac00986cf0cda02fc0b187330cc2160c15e824316fe2e02399c1651cf601f402b80b10e36200c3818163017e004c367866d02d615fc03288d11cf22e14121873300d6104421a842b17ba2eec1cd840909f2143c32f8b0e8e6701f402b80b10e3a20143ca873302c600bc00480050062114c0b887511586118c0c1826f01412346565816b00261b3c0b2866d017e058c2bf84a50e9605940b58e7b018a01f402b86cd11a22ed45ba866104860ae44b3c26f04d123460b180bf02ca004c367866d0afe129406286cd04d209bc3a88b850b062e023a8c07d0e47015c1218e848b0719843738a3c8aff1a3c3438bc70be225920b5c0130d9e059433680bf02c62e245c58b971c3a2b2c5c687510b062e4c373816b0afd160e38b858f0a3214245c8457f837a01f402b829b01621c8c3e287ef0e421fb43e1871d100a1e540b281630b061b9c27c857f0c9212c44c384528ea3004c5658b6f053606f40b1807d00ae1b3406284a504da2d345c981eb047a1b9c747816b947618e451e4165817e004c0b2816b09560c2c18d875082d7004c468816b00fa12a42538b791786090c0df8f1c91a32e2c253816a82cb2b2c0b246f59c222bfa0b2c0130d9e19c405f81650dea224615486528deb004c03e8057018a12a4253874b16f22eac14b824301621c6c38f88030fee1d7c3a6898f0b9a1bd20b2c0131716129c5b340bf8026058c34786870d9e0f9c0b2866d017e3b0441985f112ca23d45b785d502d33bfc51940bf9596004c36781650cda02fc1f3816300fa015c34786871cf617c40b480b1037a2ed44b28b8882d30f9c343868f0be239ec367866d083e1c5c38d871f10061fdc381878b0e9a05a427c858f112223444b2c66111e9234602b8b85048601ac003822891230f9c343868f0be22e245b78b971726082e37385d5146d059605f80130d9e059400980bf09561c5c105858b0e9512ae3678f948417004c255820b17420a445ba420b817e01f402b80b11f060aa47b9820a8957004c5c48f8305523ab44488b92817f2b2c20f83e70026058c34786870d9e02fc33685f10f0e12ac0de8bb511ea19844688b8891eb28f451c864114692346062805716de2d3447a85d5047a1bfa255c013017e12ac3c3ce7b12ca20ca255c6cf0da6004c06286cd017e09a413681f1051a09bc01583e700fa015c058871b0e3e200c3fb87030f3e1e2c3c388d10956259c5c28bcd04863bc2468c41f07ce117c2318475097219847be478796de2d345cb81ed1ed502fe0098057095202fc05581bf17022e4c12180c50d9a09b4134870783d63ad205fc4a9002601f446880bf17022e4c148898c817f1b3406288d10946107c009807d00ae09b4134802703e209bc4c680bf05222dec5a58035049e01ac381870710061fdc3c3876102da0afc4edc5cd1e7502fe06280bf00261c5c02b8b6f171a2d341cc8035047a01ac38188030f0e0fb427c8501026e2be24c6c0c50d9a09a413784a300ae02c438f87f70f161d3447a8f211d0a1734121816d16f523d60628b6f169a08f477048d18952031420f807d11a23de45d848d18946031420f801300fa015c366826d03e222445ba8b8916aa0a4412180351ee1224620f801300fa015c5d080b10e36082c40185cd0f3e194432c88398b2a12f240ec4a9179d1d462538b01028e2e62009cacb00251d2e0de81bf1761082e38f87f70f1605b441a88f51759004e38b86930d0e004c1be8329041612243a587511f0a3c0441c47519d563d8424d8f068e971224246858b16b5082e3a58b7d0e96004c1c088d10026082c3a5881d1d560df403e8750903b0a8438b881c8ea322445ce474b8416004c15087170702058c2c5874b16622e042cb8a2d144e3aec3298a290c763aaa3a5c3810ea20a8438b83650e962ed440ecebb0ca5082e0098381103a082c468c1b3167d082e40e801304163aac1be807d173a2df4448c057053202c438f87f70e9a05644ed481d80261c5c1c0881d112206cc3a88e5d1675224640e801304163aac1be838111221c5c1be807d00ae0a64058871f0fee1d344ed874b1cba26323a5c29900fa015c058871f0fee1d344ed88d10e95276e1be838100ae2cdc123822903da2cba468c07d00ae0a64058871b10061e7c0b18597145a289c320863b1d9a01a47b4481d8026082c755837d0702015c20f881d015606cc5988b370baa091c37f822e903b082c0098eab06fa0e04448801306fa01f402b82990baa3b3412582471749082e009837d0702058c0b086d30da2082c5ce8b7d167e091c55f8081030e06ac41d420b80260e0425484a706fa058c1058bc316f22cec4688b988ea306fc0d98b408417004c1c0837d112212a4009837d07021d44009838109460a841be8163103a082c59e8b9b11a3165c12388d084170e64105816c903b1b342e687470ca1082e1be838102c601f43c488050f2a114c2338895155e056455b401380262ebc00981630e2e082c244858b091220e47b08be30936125c5b5881c907312247c28e1d1ec62f3a105c20b00263cac0b1868f0d0e1b3406284a509523db47cd8b7d0be217545198a370c7628d43a3c2c904d1082e0098b7d037a01f402b801304162f5c73d80b10e8e2f5470e81bd00fa2f3c4ed829d1071)) (q (ReplayFast.packedGroup 6 0x1c1c136436989523e121b3c0251f2e3b041b4836703ba387401280130d1e1a1c58a8b1f162e090c7c18eab0be2203a1b3c02506ce113c79380250616163c0a38f128b1f009418d830b00263d040a98afc889f00941b3831b0616004c58c814715d90d9e01286930d0e0d9c2278e8d0dea160e1be8328889f03540698025002621a4588436786ce0da638b8e8d004a3c34418436783ba004c58b8b21162a0d9c24484951e562c921b3c24300262c8403f8f1d0049077601280130d261a1c1c0837d065204ac7468afd02b22c42012c01311da2b2c01241638cc212e2012c163002600940b584a10ea100960b18e1d00261c5c3668833004a058c349868711a22e847c1844d0026015c5958b17162a3c2424d80d504860774230839d163a10645a386ff001a08aa0eec0131656126c2268f090f162c520b1cacb06d2058c01280130e2e1b3473d81dd1d1a060407b8367038205ac58084a50b1e14245638b0686cf00940b183691cf607743668717030203dc746873302c639ec012836903ba0d9c24b8f6686cf3cdc3668717030203dc37a8e8d0b060d9c03f844e8b072be409d8ad683bb004c38b8b2b162e2c8458f8b1500fe125c0ee81c102d63c0457641dd8486035400981dd00ae1b34058871f0fee1d3476682290c7207ac2c143699596058c0128e7b0dee0da2227c26f0e450da61f386870d1e17c459980130d9e2cac58b8b21162a1754227866d164625b4330836914d1113e2ea807f00262c5c12180d5089e2c9437388f28f17015c36680c504da07ac11586ff083e1e520b1c02502c62d9a3c3c6cf1e451d4600987170b1605aa37ac71701a6035476e8ab486cf2bdc09d8ad482c7009436680c50e2e1bd400984a902d63e5c25384890172031402b8b1716422c8c58f829300fe058c05f846308ca119c2e68b1d155a013c04e826f1e41009600987170d9a009458d88d31e890096565836700261c5c3668787004a38742308b1f00520602012c787004a39ec1b387170f160a743a8478b8026077438b8057163e2cac58a8b2100ca01fc24b8f3d112a0a7455d8e5d16262ab40b58b2503da08f406586e71d1e18e447e478786ce1c5c2c58687004a1a3c1f385f11cf60d9c009871700ae05ac3c3844d08c200a41c9839d1cca2c745958b251e12106424d86e707de20ac3c587f70e3e3e5c05847878d0e1a4c40e88d10f0d2076012801302d639ec3498687103a2346746832c903b035c1f38b3300262cac58a8b210baa02fa3a8c6d30da21b343a8478780262c8a1b3c01306ce03143c34795818a004c3c3c7170d9a1bd459143679596004c1b3878702d6009473d87948f0f031438b8e5d0f0d1e5606287170d9a1bd406b8489018a004c02b86cd163e38745908f3d112a09a403f8b13155a09bc058803508ce3bf404443678d261a1c01283671d1a1c5c193838710611cce3ca8b028def3a347bb43679596004c595829b083e035c2448b150baa004c02b8f3d112a2c4c556823d0ded009647a80250e660a8c1b386528e670a8c01286530e2e3e140328e4086cf018c38b8e40804b00947cb80130e2e1a1c36686910912128c25484a702d623443998b23103a2f24746818100fe2c1429280ed0a0228444bc83670e55234600984a711a11cce56584a305461ccc15187170d9a1bd400984a902d612247cb8b15052e02fc2e98b28804b009447ac01311db3d1458d86cd0e2e234e0c080f702762b723a8cea10302008407b8751018d234638b86cd10672c7c7468181160203dc09d8ade8f2b04ec5704025959600923a8c0e301d206ba2bfcea70e0500961518717004a2ee47c240258afe0a8c00984a30952129c3a887870e6605ac14b80248aff032c06b8abe804b01fc24482a30026015c058871f0fee1e2c2bf8b23103a00947468ee916091e1e00987170d9a1bd458f475180261c5c36686f516291cce00987170d9a2c8437acee3030115fe00981dd08a2058a0b5c1c1038a2c247468b2482c701fc20f8057017e02c42e6871b0ca2200c32c8f8e817f015c03f8ec502d901d6575878880273e5c0098075017e058c5c740bf82d602fc244807500261c5c3498687095615fc5df8e1d17921254783832c8aff02fc03a849309322f247a98bce82d702fc7b080751f0e2f3a0b4c48916cd059670e85f0817f02fc0b2807502c70a9c366805715963a5c1368b7d04de07ac12182911c2902fe5658075175e05a40b5801302c61b3c2bf8b8516fe02fc5c0457f80ea15fc03e805702d639ec0b2801302c6090c367866d17aa0adc2e68f0511e90ade058871b10061d7c3668e8f03d60ada0b4c07502d6004c0b181688b0709ac13782b882d31a1c34783e70be21b3c5be866d17aa17540b48a348aff06f45d7416b82ca01d43668b7d175e0a5c1548269037a09bc3a8416580ea004c5c740bf8dce19ac51d868f0d0e28f431c85e9146d01d603a848d0922122c5ad8ead1cf101d600981630d9e0594336816b1d8220cc05f866111a60964121807516e502fe05f801302ca05ac760883311da1e1c03e81610e2e015c5b7857f016206fc75f8f01172515fe02b86cd0e3e1fdc3a682a704da2d340f5823d045105ae56588d102d6004c36781650cda02fc0b187170afe160c0de81bb0dea1d2a2c1c1651cf605ac00986cf0cda058c03e80570d9a160c5da8b750cc2) (q (ReplayFast.packedGroup 6 0x200c555479390061fa23bec8030f251dc63be87708ebb1df43ae47418efa1d023d8c7c90f611e763e4879c8e7f1f2439f47e18fe61f9a3cdc7f30f351f463f987d08fbf20243f047d790121f5a3bdc77b0fe11f763bd87de8f531dec3d447858ef61e123e2c7c50fdd1f0e3e287dc8f031fb43e147438fda1d0a37cc8050df11bee4028780802f1bec00b46f98df2005a364c69d0d91218e0288e1e8b8b1a7c2e242ff8d460bfa180c6a3060108de0318236869f1b341a744f18d4213c2205c065081501de02f8076826f018409b45c38d3e170a2e5c69f0b95171e34f85c68b931a7c2e444f78d4213da279c6a109e513be35084ee89eb1a8427a407380be01ca17ec6a305f90c0e351830285f71a8c17d46c78d3a1b1a206c06508191026032840884171134105416b837a05aa37ec0130df920ee3518e0290670e8c6fe4831808e379240ec0491bd1206e0098aa49033004c54f480f80262a723cbc01315311e560098a968f17004c54a478780262a4a3bcc013151d1dde0098a8a8eb7004c544475180262a1a3a6c01315051d2e0098a7c8e8f004c53c4733802629d2391c01314fd1c860098a908e3f004c551471d84ea1c6e3b687f30eb51c1e0c181e88def18c437041a786ba069a361c5530d621b0a2c1c63508f9103e032840e86cf1f143bc420b80461a4c343820b1d1a160a105c6f71d3e1c1c073836704151c5e3bd87968e0f008c15086870d261bdc19481d51d3e0e0400986d30da229fc5478a8315123cf444a8e97150e06ac53a870705920b1c11d8187018e211c41d88431bb618ec2548aa48e0f008c1c08013150629fc36986d10d9e06ac53a81871532120c23388628def0df401142b780f6033c138803b0109008e565802284171b3473740238dee008a05ec05900b62bda011cacb004502c60e480c6815707bc110406f87fe148a011c0230156004c0378a7e8047008c055801300de2a42051c2a90cad009602f804700e5008e03e80a3037a2e8401180ab004a2dec5c68bcd1792016c24880dd0cc202c438d88030ebe2e340098a97057a02ec11c8b5c804b028c01180ab017a2e840de807d0416125c38b82b700be009405d80e500be1b4c36786cd0e650ade00986cd15123b0c54c805b01621984765871b04de200c135875f03e23c5415e420b839a004c5528b97170a2f5405d848b0e0e0adc561406f81ca017c36680bb0e3a01ba05ec0ab0046028c5d081bd00fa004c05e8a9716f62e345e5805f0176016c7b08b5d04721c8c0128abc817b028c36983890156008c009871f04162a245c0805f0ac61b9c40d80250179082e38f871700b602f410580131bb62a7c373833911ae3d3478a40bd892e1c5c5d081bd00fa1b4c36786cd02d202f405b872101761cce146836704d51c8e13880cf1d091c860098a9f1e321b9c3bb471f8e2e2e840de807d00262a945f1805f01763d84383802515851c1e5b680cf04e21c1a38bc0130d9a2a2c07280bb0e2e1c7600e80431e0609aa38bc0131bd62a2a383cb8516da016c11c8e84856f162c02d86cd018a3db4134826f050239fc11c8b6c82d31b4c36786cd1d5e09a2011c02301460aa4061878680471b3c36980a305521b34134826d03e20a3405580e1004600745d081bd00fa05a406384a71dde1c1c74e86cd055209b40f8826904de004c5448ec31e2a0adc4ed82b88e0f004c74e8a8a8deb1c84058420b808637b20eec04300be3a7205dc0471bd902ae7b280a38d9a028c06081b101762c6c5908b1500fe016c14b81dd16563cf444a8269092e2c4c556826f0076082c05580d11645082e2338b2283bb2c5414b805b164201fc0d880c301821b3432b8b29164617342458f3d112a09b45898aad03d608fc0688e8e8177082c5ba8bad00262a440ee80a3016a030405d86d10d021a3c36786cd175e2ecc79e889504da26245aa85c509060074233823f00e6231421e85b51751163e0238e22889f010c711420b8d261a1c19680a303ae072410581dd0b1e030c05a80bb026a113a2c7c013154a376c54f8a9915061b9c2cb8a2c889f1a3c343806f003e2062105c0a30186030432986cd0e8d077603e80a30362030c7778f85166639ec0ee8bad16ea2ed45d58f75073217541058aff01e6262479e8b550076005c37c88050e3a1e240588ee9019a3b5a105cb7501863e145da8bab0baa1a1c34785f10da61b4409581c915e22ce42b18989112a061c0d5887883bb1a1c349832d0146030c7c280c10d9a075c227820a8147028c009858f14fd028e05180130b1e2a42051c07d01461b3414e826904de225479e81bd0b1e004c0ee8a968b1f1b3414e844f889e09b20eec013154a125c544805b03b9113e073836884171a1c34785f100262a245528a951bb6082c54f40a38d9a0a741368013089e02e4051836914fd028e22784a701721b3414e826d0026028c1b48a90889f1b3414e826d00462f9a051c07d01460a74366826904de225479e8eef1d52113c7c280b90d9a0a741b4826c889f004c0ee8a9686d3008c1b3c01d00dd07760098a8915322a1c53a82970076119c06880ab9ea20222051c0ab163607040b580a315d902ae0de81bb0e962bfc051cf0106d101e60248078804b010c74e40139596009438b86cd00263b940c0401383ba0d9c05180ab004a004c02b86cd162a2c5c1218e97054e) (ReplayFast.packedGroup 6 0x3cc0974efd87561a6a77ac05307be0f8c27584488253065c0944ef1838204ba774c0df00e53b9625183ab08b53b8e3f087bc9dc31f7c3b34edd826e0cb276dc061018d3b5e36683510dc13b4e2638ed18d721a6a766c0451ced39662aa8e589c2b168c2db46758ce619d470a4ecb83962e5a762c6dd0db606ac0d4804b01393b0e2d385c29d7f11b43ce87d29d771ae428f4eb585b6045c1804eaf87820f440164ead809e0282755cc1d1ace10646b44ea58b4616e45bbcb770fa93a8608482ee95772aec0354c93821a324a74fc2050b793a762a98dfc9d331abc7264e95859e0e42747c6b11c993a163d884d69d0318ac3704e7f8ade120a73dc5b91cf31f443b6406f8d6a01ba73ac6490f8a3d1a737c2051ccb168c2dc4e5b8c66088a723c4510c4538ae22885649c43154470fc6b11c8d324e6498c4d030e325270cc4c10a5e136270bc4c30a7e043c70ac4d905da38463b887b29c1708145c04aff89262bfa5a6c6a31699380e2ba85669bfb1ac43634c798316061463c4c81831232026fbc2a51bd307dc11b44e381d2232c0f786b7053e0884167821d0c56169c2e18381070a0b5455b869b05fa0c9c271819d1bcd232e14f8dda9187013c04e48b59196230c1d988b49bcb07f40ff869a9bb707bc11b4be78baa0fca5f1c07f092a1f225f0c25d177e35ca5ebc04b17ad2f762c8858097af038c13d809c97ab07441a5817897a703a40e580c6979f03a40e680c6979b0a741334bc9853a09e45e3c1f104c92f0e0148b8f1ba6048a5dfcbbf184a091c6b14bbf84b6090412c8c2094d31ba45344bbd8c1a181c4e34a698dde29a25ddc5fb0c0217d44df4bb98dde1ba44e94bb587ee00b25d8c5a30b752ebe233846518b92eb6632814918992eae0708c628aff123420f857f07e52ea60188ba188ce021a5cec56308a52e6e028812697333a0425c4b97854e031a5c9c0ef01e6313a5c8c05500592e3e2d68b8d8d6e1a6a5c5c49b0b9e0fba5c4c2d506c20bf25c2c34b1c712e0e071809c92ab0e2c0ce86e0929b15bc04b81ae915722ac4a688ad0c16253a4a6c6150c0e22a2455c9551156183c4a64b818b4216e25bfc4c10a5213623ebc7d70f9520ae3598e4c825303dc0bc41258252006c09244f7879213da40fc82b0dda207a5bec7cf0fc92dee315867087cb16ac10885c487b70f6c00f83e496f3013c23a839d07b92dde3b882ea96eb1a5c2e44b6f8f561f342db867709ad2db635c852496d71ae41934b67879a2d8626384f296bb1f843134b5b8d2a17142e18055073e0f725aac4c709e12d361ac86e085ff0b5417f4b4b86b20bf23abc7df0ead2d061e985c8967f0f347194b3d8b5600b259dc3bb16731bec3d04b37823613d2599c5ab0b5200b2165c2c305952cc61aa86e0965f04741804b2985920e32592c79b0f792c8e164866c963b0aa458dc1f104cd1fee3fd87e49633168c3134569898615a258bc05b0f1e3bcc7498ef7001a08aa589c07f092e1f22588c0e1018d2c3e00d821c96131b7436f847c960f0e6c21d8408960b013c04d4b0385f201441114b018e221e2257fc399084a2bf61f7857f8afe01aa57cc0590a02201c703812e95ef00dc06a825d086201aa1b5c29306d52bd60e780fd02f1121631a848495e30154110821f005604741f14aed817202dc3294a9585422a541674ae381ee071c0c88178950f0e6c28c8a8695c3034401e846b01112b7e21986bf0c3d2b7627e812e8bbf17642ef869a95af16c434d4289870a0e1c0748e7d0336012c144828501362a8c2b586a1156d2b562b686e0958f15bc04e4ac3874e0e9434d4ac18f220fb255fc123157b0d8417d4abb9d3208aa55bc3850dc12ad633e87bb0ac92ace74c822895630b5417d4aaf894a103a556c48f0f910e0e1c186e095571c343d484bc954b006c6f540b180c202c2544c1d915112a8e091812901f20bea54fc54f098e396254ec599096d2a661ca83ec952f13e409b4a958c5a1b82549c13700521022548c96507c12a3e115801507dd2a2e18f83170d352a261578df6950f12942044a8388d6021a53fc02b07bd29e63e487250e061e4453c4a7d9bfe088253cc06b00120fb253ac69d0dc128f614885d10cba385c1154a398a0204ba51bc7c91f1d28d61cd840e82df0d040b74a338ad61b82514ce9100d5289e33082bc93b7174c4c7c39507dd263625380c693133c6c3d149878f3e12da4bcc3cb0c6238f42e1496d87360f824b2c3a1073e1a6a47ac1bf0f9123b60228dea91af0cac09b48d3808e37aa468c0f51bf10cae35c832486470c8c346832a912b016c747487980b63b3205fc493017d1bfe02e86fe90d3035c7c94835891e3da2404c2930579197e14b865e900f1254774480580ca396a401c56f1c411ff60288e188fef1b3471547f3891a20d23f8c07b1eb11fbe0098dda8fdb014478f47e9886a382a035c05700d505be03e816e8453016c114408980f602220b8c07d02e105ce03e817287e301741f843ef80ba0fba042c07b0109115603f845487db01741f643f580ba0fd21f9c05d07e508b602d822c8463016c118422b80b608aa117c05b045d04be02c812e88a701fc229408780f6021a045c07b01151b0e34e86c28fcf0184768467d8ffa19f23dac7fd0f691f3e3fe87ce8eb3201c3ac40178fee005a3edc7f70fb51d263fb87488f93))))) (q (q (q (ReplayFast.packedGroup 6 0xac4311875704ed40de71b8fc28d7b044422686e90de229142d1891f041219a431b86230fca1dac3e782f30d7a16e281ac20311b140ce2938442a0630cbc726502f809a0282816c6bb1fa53bf61d48efca057249c376891c9143081c4505029894619a27cdc02b003e3e6a7e4c6f11f91220637688809fa31bc47e8502793c61bb44f650258946031a4a9ca630dda290a4a2c94512a5408e1a8902185ba0dbc1a7501f939a099a7cdc3ab073a3e6a80ec7d30faa1dc43d882f10cf6137280dc6370cd13f4e7e990198dda1bc45055017875616c2809d01314e240563768a4ea0271bc43748a50a023227c3768884a01f256437689469703081c5c0500d8d6a179a805c44300921122804c1ff04d92ca61ad8b2896631b34598500781721182802c6190c022392506c57714192cde2b583d5166d282650486eb0dd2281a504ca090dde282a801cfe31e7640067fd8fff9ffa1bac3748a529ffb3fec52a86ef14ad3fee37686f30de229ca7fcc027005209b406284609f0303040618f809fef00a400f81269feb1f8458c4ff3803e088a7f8c4cd00593fbe0b085689fdb0eac23046b18d62147a33ec5a50d5219f27f5c7b10fa507fe0ff81f10b893fa61e58ec29fcf073c07e817a85db1fe43b487ab05da19ec26c473b8e76063a4e3c63b0c82271a4f7c5750aee27ba3f4c4cf0d35108621087e88f671ecc26e4fe5899e04cc5b64a3781ba28da5aecb5d0f793f8e16486709fab128c33649cd853a3f5233ec67d0c5316943208628938b27144e64fe1879617227efc3d71fbb08642e44fdb8796111a537ca6f0dd61ba45364a6f94de29c233ec67d0fc93f66163828c9faf1ac42ac4fd5855219aa294c53b0a7a14a44d54fd394021ba45014fd18dd2221a7e4c6e9129128a606b8a2897c3019c5f04f7b81ba289a5eec48f17b915fe06b857e95f3070c57c4a3d848a28f205fc0d7017d3dde01d8f7a9e57091c7954f69884a3da2413cf77104d05ce0df81729da71a847694add83862b725f3c49b17cd2ef62fa8bbc950703445414bd385422f4a7d3c62d0ce120d606d883490130364404480780ba201a78ac48b1f4d2cae0e98ea2819b00e40664b21839204da58fc0fd1e291fc606587f0962b01f403f8b211c3a2c7c5658b151f062cac34786871f913f3e366817f005205f4061846103a2008a75ec6cd1d7938961538e2493ff0a944ff4fcd84ce0aa414e866e9f97175437f4fc98baa17c440f4fc7894a14245834fc5841209d27e1c2dd06493f062a784ee9c1717e47054fbf804e006c1114afd8f92003c1f6422d95fa08b27dec6970bd93eee06a86fe9a470b5c1a9834e8dff2bf437f4c8189523b5263dc3b71761185e63d8c811a45055e0ab8bee8c13182430b46138d721adc20645fd8c1217f43098a5a9f73107c7b74fb7938a272c31c89ce938b18f431d89c49ed71adc2d385e688433dac2104f7584f21fda3f4cf6b188e1fa46254f6b9eea3daa5fecc0f180e04e45fe4fb58c2e270430a88b88c2f185c30988e891670edc1da88b29f6717cc304860713912eee4e08bbb13793ec60228de69f5f07c41104fad80d223fa7d5c69b12ca3ea62d7802c9f4f0e5c23284529c6f07dc71b4651808210a42da83ba8c9f193c06286509bbf0a4c06e86651bbd3e965fd8147193d3e8e213846b007a034424683951f463c4c3c48ef30df61e8c1dc853f096d3e8e213846b007a0344297853307722ce425b4ac78a5e14cc29c8a008e93007c2044019816600645638098841b1c4c3a4820c9f4315ac27a4f9f8986135a7cec37d0ce13c760f68f1c9c4b0d1c7124f9b843a17227cbc4191b6d3e56268869a98f7062c0c28c7a9f271a542f64f6f9ede10ac2188dc09f231c4404240cd831603340434f8f8d720cb27c3c56d16a93e1634a84f49efb15ac26384f49ed310747b44f7b84e202227b7cf6f1b591c063158ec289771c0425d47b38f661dc41794f798d321a342924da1883e36826d8c4351b25209e4138daf087236c2413c42f104d3dde20c8425084636e22dec20905e639e42de4f758846109420f8dc89edb3db461e4f1d84723c727b9c20b0f293dbe21b8db09edb30dc20b8c4a904f10c46e148239e76208c37488269ed73dac21a84371b853dae6df84391b813da620b8c349a3f169c2e24c7d8d2a1a242914c25984a30822f7c6ed10590de61bc86e08bd717bc34485ea98ef06d46264c099812347c0c48c7c9813062c0c28c7697db0e642294beb97d62fb40c48c0897d7062c0c28bea95fb00540038afc9ecf18ac2e14f6586b60b241c84f638662330a7b0c7031d4e0fb2580cb01010d3cee3598f3a9eb718cc3704b7796ee2e027accbff0296302a7a9c14317dd3d1609c8c02995732ac0ac8141029a3262655cf451956051c64a4f458276054c6714f4184621cb40974f3d89d21b8279dc33d1c99309611c8c24929b0d8c4a64c13848a304a79ac351071938660878f3f0ede1ec470c4f2b848608f46a74f238c66172a790c5a70bd93c7e0f6878f1d2608b278ec29111291bfe37f822a9e2f09b413382dd06ab0d541a74f15839e143c09b4f13872a10541f64f0d83da0a641154f0b824e0484784c56d09dd28a625b8a290f453ba60218ee89d1701247454f07894e102a782c0b9016e195a780c39d08b537561ab8dd482e7158c0b94eff8376) (ReplayFast.packedGroup 6 0x247c7cf84c30ade082433f859b0cfe18b41b78e37043e238c1968b630c1e142c59e83af0101166e8118e370b35392672486e9206d410e80e802ca06f15a483189489ff7183c4714ee1878613d2724c5692076418c4a34b5f80aa0f7c01582208ad31bc42b4459b82ea3b722b4c5690d9a14ac2cd8b5f098e0dbc35c8ed3206e167c19786ed0a5615b4350903b12b229c44528c7b0fca189c7fd84511f3e409a63dc7cf0ed60bcc17581090cf2429427a4b5f8b3640ec82e90231c6e05840ba8edd0d6e1bb4510892714d623743dd87cf1c1623fa2cdc6ed207628fa2b4c59b0ad118962a78b548b370d5c08e833905f915a6378852ba0763ff44a9903b0ad2247429589470412293c52b90431ffa3ffc81181611c920dbc48e89470412293c33f9037065e087c5a9810f0dca0bcc77086248ad340ec81590430a5640ec7999013041240e481181610b36409c63d85688b37408c81d8ffb1e663ff47cf821f0b36043c0c88ad08b373e7c596859b16bd1eb61ff84428a5740ec82183570d46404c2d190a71ffe3e7c4f183b7212a114429581610f5a41b2853d03b20261a8c82186ed1ff628fc7cf90a713d939267cf89e320da31ee7248c7aa16718b4243506385ae417483150b1899a2e3a831c36f067238dc81b86b920c51fde4a584b68f5b3fd43de452b85ae268452787f70602189c08487e50f5a14aa857c77d0e1d3e7e31686e29407280c52848a5841222925d8c55513652c9673c8bb088db2c94236457d8dea1e042be4a03945a27947cf8a02a0bb0d5c013905ca15b15445aa48a5914a241a855c6b321530cec72650a78a7e3e7a852c3af0b7518962d18624a1471d743ea50a184123a9284fc0e5035d42762518efd08c13b8e7718622931b01944c64f9f88a20edc7cf8ff50f5d426e4b283de9c9339243e550998ce2163c22350979586103a84aca2d0dd240e272ec5211cba148a849c1a90356424602581269ffb40ec7fe508f8b86015410e49a38a92268a846c4cd1bb1422e2548586a113128422e5087899a1a6a842c11904360c027ebce4d1fae1b2a841ce03009e06b230ec7c30c39420675785c2a0ff0f442e3507d8942116a718c3b11c6141ee2d3900ca0d340e437486f114593ff67fe869f20f641a47fd507b8d3e295c375906914a53ff6374869f1ffa41a631590691dad41be35a906ea0d30d5c811836f20d141e61ff8448a0ef07c45e650758b4e171a806c3ff201941ce3158d1ea0e318ac2e5506f87fe17b23cdc4c308a214ec1d884ad09ae11b43cd87aea0db278c4d08a2b13e6293a701c1a9035a038404e45699c0615a44f6845114e141ae00e802b07b941a60ff819520cf2f341c64b8d8d3e169c5c64e038986380a4d2ce1d0a3d150e29f85431371151e5018547134941962a58a02934328ac2618a008a57137450045298a5614a42a58ac713e914ae4d090650a5526864f88a010a6a2682832c52d0a8226a2295c9b90a56285a660ccff185e04ec6604081810211f2831d02306de05d4830c1370645417e171834ea0bb05dc713505b8a7215344d442e58172161a171c2e305ca00b282cc0c501720b3a82bc69f1d01415616882ea9dbb0dbc16e8edca0a717b42f49051894e10227f4c6311fd1413e6ff821ca09b0dbc81b504b873a117a358c4c70d613fbe3668fee941b15d450648a18412228273dc2091cf51ac62a886b0a08f0a7c335503994561bb451f50338052007c090501d8d6e16bc34d50158af615d450b4f9b8d2a1a2c7cd40938ad6024c1ea84869c4f389c1a7500f8102400c22f802b08ba0314251888104cd400e350862d0ad63b5a7f7c2dd1da53e6e11985f0942715ec5094e858d6a1a6a73dd0391761375673d82f2939b015402884f48d7b18ac7cd40819baa02043168669139a128c35e84609bab020431690028103020422f83a90756375270ac62b0cd1375634e86cd05ba1acc34d4b238c56117422f84a316463e6a040c0811fa52cf670a8e850fa52206317866881030204317862d08ba031422f86bd8056099a040c081167a1a7435e8fef1baa22027f7c69d113237563719046967b404c040c081200640ea371c6cd1ba9020635e80810d3e400c7cd845f1dae15bc3ab40818d7a400c3ab8357208e15bc040459593aa1bb44dc40818d9a1b848238f33089a1b8c31b866d043e0204815895304122d942ca8b5e81030b1436686e1089a1ba43788a45145a238c48f8209066602045a787cb06fa39247f78e448dc71b8c8158b3d12a51b8e37486f1148a2cf448f45958b2a1b8c52b4f339f92403a5b7c3b716dd1af6801903b0d7a3ccc37490149e673ccc35ed003209a400c35e904b209e3874226903b0dda044481589531456168c10484c3203a0ebc1da89b90cd218dc31187e50f5a40cc26c504fa0061af4825903b1c3a40ac4a98209203a0ebc1da89d50cd219c422384a3059a118400f8dea8d7b412c80186bd209b3e6c8148460a0973f24801903b201d412608684d8a08f40a422e50458cfe1a0c2f35043a0763f4a820c50118cd40fe3e1878ea07b1bc4522501d822240745d848a5840e229281dc2dd06de1acc19e8e3706492df649a86e912652cf62d182090c462df404043d78b9617141eb8b3ca07339e41794f579eae19c2808c6b706511d5e7e890108103168c5d883af090e19a433880810c6e)) (q (ReplayFast.packedGroup 6 0xf1c26484f48fd31ad43f4479b9e0a19ba390c6190c0223ca35ec0491ced06560e7813682d718ac2e2401986ba006431586590d3e06542b68ed70dc21af413782c9017a3ac410c821100462b2c1368f831ff239dc2268e1d1f023f54777828f103606043bb87210dfa162c24d8b151e3205ac76346bd8d3e18ac1ae856d0dc21a443cd81e703ca223c74b802321923f541e9846109ea047435e488f8c560b141c08023111e19a2541c03d15051e6e34f835d0dc21a3c76b879b1c2a1722754c1f104d538561ae81ab035e435c79387ed07152de613682a911010656315867116f22f240ca4cc19f3e251a64fc15319812fee3748542970f1a5c0f9908e96f318ac7f18080967b0b5c17e41539f4a054c09e8c04961f162c75d4a2d8de20cdc47149a183a20602486c027161d06561ae80190c561a7c05e81951dae1b8434785c90f36079c2b08077101e1ccc3a8890d04e21ddc16282688f373af40d581af21ae03dc793805300460ba61ce802c832b18ac1ae879b033a065418086970b8906563cd819503ce15bc1744543866a0cdc45742e98c56347c8118b230a7601dc17485610a851e6e00c879a8a8728b42a1479b8c560d7405e80810f363852174c6ed0dd2293c4c089471342278c5258a2b05a60ba22a1ca0b0a86295a3cdc62b1a3e15bc2e285cb0ce216a471682c507ba195c0618053206d06663cd8cb317f6050464f40bd85920a3200cc35d017a0064315869f0ada047437086910d2613d4842830107a6085c7c6809c803302f41ae8ee90c561a7c0cc8019033606847a786e08033085c026835d0c561a7c00c86e10e9a15844078b3d02ba1de259ec69f0c560d7437082f902a21d1a00cc35d0ade006404e80b501720ce42b44199833202f45c3835d0c561a7c3708b790d262cf25c3c0bd06ba069416a8300833302f41ae862b0d3e0b5c76b81a503320bf47ce8d228f3719f4602814d19d919f609c813b181902f605e862b0d3e3b5c0cc90228a8729c44ea89ed0f3628fa174c4510cf902f634f862b06ba150c2b686e10d1e3d345a08b2300463ba43a880bd06fe0e040cd8779170e1d1c17488af0dd222b205ec69f0c560d742b686e10d1e17240278b41017a3d947c5809c817b1a7c315835d0ada1b84774879500fe008c34785c9078e347c32c837d0eee3c44112826f1d3637dc86b830d0eb6436478780bd100a0a447548ec6a1b31d3434386910ada1c8c0d481b309d60c342af8ee70e02433c64084a70a49150e1ae862b21b20cbc86d85430ade06847b2839101c6230c2e54a2d8de228b286ec69f0dc21a3c2e250dba1b20cbc1ae804d0a8615bc0d08f6517060e422a1c69f0c560d7437090d91dd2158440785430d7e1c7a86cc62b1e9a2de42b79071009e0f742d485c49d370b24736cedf071914ee29d86e90a852de63158d1f06ba3ba434f86e10d1e1de42e48b7900460dfc74d81a9061a1a1c3488ef9101e14a473685229d372de40118e9b21ae38b404b826aa1af00ac01381811d36030c621c461004528b647189bb145a01a462150d58752116a869c329064a075409b508d8d3e3b4434f90bd21190b9605a82e49e570d8479550d1855608da867c2af0cad4336252840a9da30b5476848d791ae0c8a865cf070cdd43267ea845c916f1bb445b4f2b9bb20b6c79550c78d6e42d434d4f2b82260bf24e5c9cb0c062302611cc23182a3cac6a5505b8a96416a862c2031e71430e19490c182021a6a85fc41d086e30a285ec6b90fd142ee2e2869705f542e6089802c85b70b6416d802ca16b0b7c85a50b79e0a19b2853c5110a0e1a6a486c90d0a85308e8538c22a16b0b840164a018cae19ba4fcc2ad046d19ce33984d693df15dc50749a393de27e22a1c5431346280275aceb506020b640164a2d94a226464f284511459262e4c886411315429e12782391839429608e8302a12b30c46c082431ae5151e35c84cf05c21a6a29ec56d1ba600b408a84f08a7714ec29e85469f1f32042c5858503ae3e3a73fc0971cfd41b675d86b90d320c9229dc9d5141614ec52b453d8a8214f44dd495d8a8225724fcc9f10af627e2611cd611e56308a831c13516d925c64b7857b12e12efe5df825f04b6092460d503b8d6640ea82ec0f901f61a6a81dc2e10649287e50f8d610496308a242c56f090940de0c081a6932f1ba44cb4a1f848a097460e452f940e14bc50f490d8a8a15344864fff8412081c4514ffd87361032447c4a3111d3ea62fb8a669c9318343078607117931ee3fc86c096bb1adc2f44b3d865e0bea592c3eb0f4127ce26184c513e902060408ffd13e640ec52186e914891fd60f887f493e71bc4040903b1ffa254a3f2cb2505d515a672083908acf10142f3408185ba020481d9012810302042b68e490ad240ec2d185670dd227cc2638fff212a247c19a9003041231ec4f287e508a2189a4f9c5670dd2168c2b480812076408c0b08fff1432425480184c513ca11445ae89f28acf168c040856d1c9215a481d891d145608242b384c71ffe400c4f18451167a31ec7cfc33111c12cf63f286268acf15a481d80811456285c262902302c2295c7ff90152006159c4f187bd08a23fd2501c6b50d36166e2d68fa88a5718b41e4847c810340ec809852b207602042a28fd2810314ac72482e70ad2417481d8ffd0dd23f4c7ff90951406) (ReplayFast.packedGroup 6 0x454632d8c629d8b18b4762514fa29e30dc20f8db4a29f104c20c8c44a29b0bec729914b80a2048a783c4c71e0d3d667e98d339e6604443ab450d8a1a141434d4ce399d616446774c0d99c63034699814719d9338e7ac814902be338a64ac14902aa056c64a510ba0561ba484ac6f1123d240685a8b6a90971ae429048499202212c08788489203042c08689009a9b13142b24cab995633242348c62995711ac2328c60984b1a7c35181ef044530862468599083612f246cc6f111b1306e232910a982b0a641258b469827252c25c496d809e25b2608cc111aaa35cc11e8c3098233044125823f182930466a582571839094e1298d4d04be3042129c25304aa30825dfcbbf143e4252605c1d302f930266128c0b1812304a605cc2504a2095c11f8c1a829f2d341ae8124827b32ac605814f17e204f45ff5149828234528a3c41f082630e28a2c0e700f1450e0738076a283014c07a81269c8f16947235049898e3a12451c4c32091185e30b88a29dc70f34656456588a23b8c2b24f6f8d1a1a5c2f34d49884a3dba604c24b04ba095c6a4471b8e3609ca2fdcc090bf53ef63468fbca27f314c2da8c5c9827304c608513d89d60f82403cef307dd01d6403807502e50f5e31883d689ef155427b513b8c62170a53ac62f14e93e162b583d31f0a2d027eec63307b23f7289cc5ab04222d02851c69f0d4644e213bc277214616ea81ac58f0721250e25380b092333e642f44903914e250c10289029143228481a8918a2730a1410f51378d3a400289ac291045544ce753877ea263378c87750ed81a243bc2338b0092db1a7c350896c90db21b408788508cd71934335403f807e43b2741c0dd1d05440e35b832c9e0f1494290854f1e0d0d1616983449fab071c55c4ad58d420d8c56a4fcb8a1220ca7e0d05d00593e363508325065207548618ed3026d0d0e1b2834294ff007453f40a1809602827c0c633042e347a759c6330b8938ae07281e89ac73e340164d5389523f52612cd53184a30626a9cd63048608f46a94d639a9a093c6b14dc7837606cc0df8cee9b7b165c0f14dbb83de2c0a6c0c56d220535ee0218f809af3310c1ce80229aef014c2774d4f898a38aa067c271019e3aca67fc6310b9532ce2b684f4995b131c7e04ca98d460bf4369869a994b0a5c1174c2389363f2a4a7c5270d7e1b2c463424d819601aa120c24d129e09046c082391ae5253e4a78251047e35824a7cd4f048a352a126c24d04b609541248d48849b090411d824d1ac523965df8c228483354c6a682411aa916de1d985b6915b22b46bc8dbb0baa371a456c8ad1aee173c6bd48ad8ba617446de45fb8bf6317a451cc651952061c65945fb995a061c65245f38bf633fc47488fb0be623c230ac8e9115a08244514607840608144a745fb8c2a181c47385fb11c9181e2fa860711dd1856301860f0c2a2962827c047209d33fe67f8a5f0bfe296a67fc5f90c16299a106c61114bd00ee01d8271041a3dda157c2af0ca5301667f8c05028a050c6174c0599fe300c0ae8c0499ff056c0ac814119fd44be4868120a25b08dc18881f8a257379413251298282328a893c0c1059d336e0db8cdaa24b3f3c3915121867e1b2a7a9c01b2241053e0a781db19563d4c605512386360c3c1c74e83852a3a0c7bd512180520f7a88fc139028631623c2c7850e3144760238223043a217631985c290b7218442e857510b5446e0239119816e37aa0cac0fd0329445e0228126a22b127c1d1840ea227087c05582d506720d6402882fc8fbb174478687530fba186a4aac5d312aa0fba888cb1707de443e007801511292a7620d8a9ca21b0e7483e510b891612e2884c233043924461a98300921f2444378890ea20f16b420285ec971304745c44e158d463852882c56b090d440e6e984eea2031b7c27850fb86b243ea87fc4cf0a4543f619c8e52a1f70ce455849a59bf6269282fc05505d13eee030905f01fa00b2722c2911f751b8e1ab834f0d0a1b8c31a8e44a1f3071c0bc416381ba058a0cbc19702f53dc602b8f70a1ef119432850f5860e0c4484b50f3891a13fc78950f1854a031a877c49307320fb21bdc37b0dc128e60e18a38a1db0e5420a84d5077143ae06a806aa1d30f343198ec2a1cf1e0c1dd50e586ae0d3a2f7c8230de217ba871c3cd1ecd17be4118f3b0bdd438609d8139181d437e7c285c8a1b718ac86cc3cd1d85435e1548de51e2d423e2f189f89ef70a547bd4485812e1212295c56b0a553f7e31a8fde968318c45a04f77819e3dda1f2c63307c92cf61a98b3c9ebf03d45904bc380562f0a78fc29b1ebd255612a8f1e89030d744aa436b836e0daa23fc4810db611fa843c2c70582031a842c04500e540de1af86e09ff3014c1ee4fd9831a390c79f473d8986043426c873d03193f561518bce9eaf3d5c3344f6d811a3f62413c8271ed93e960998523219a14827cfc13306513e3685a90bc9f171a2c34681069f03037c04e4f4f8b520f1c2e14f4d8702008a7a2c6970d120c9a795c5e10d353c6635b85ec9e1f39dc3bc4eef838e060276bc1af035603dc5cd4a2b80a6049a4f7d01513de28aa763c5ab02d505de016817720bd0eb626683ac9d7b1ae484342c3851a0b0c1364e9784363caa70ac2d5171d0c4e189869a981732ac6058f4517f123ce1f48a2090031dc440086c0911f))) (q (q (ReplayFast.packedGroup 6 0x1f7606b8f708fb7129c207422d884a092c2e9822c8df71284633436981ce37ac6268c69003e00bc0238049227e31746348c630852187407380770fb610fc62f848d072a0da43c486fb0776118c22f8caa8fb745cc628479381ce0a7c4aa478186be394a397d03f04be1b1e1878c588c8f03a4058461b891a00d421b903f0e1a1ea438587c30e061e4c75380d70d8e31ac32d85cf171612f425c861b0afe05b41ca8c6108e212843cc8c670fbe15dc58c86468d8f123401a8437207e1c343d480d70952319c331883889a3018c18c869b12ca04046e984d08d7f196c634425584aa31a2310c39907dd1876310861d0e5e317a310cc690c42316412a91908c431afc634461d98d2187431086bf8176314c1288651870e315a310c61d0ca201c43108c6901ca017c62c825504b6314c62b8047119600942f2832707f242d2328c07118d202ec1878c5304aa316230ec07118d203943c081c90c3a317435f8c571f3219441c3849f18ca316423f8cab129d1afe158878100e20c3c62c878100e231a43288ded18ca0c8400e86bf0d8e423c631866f18d6196c47d478180e2017c072878118ce073425290f08f031f6c3c085cd1bee01c23edc07103ee423a3c0cc6b093a01c43108c5b0dce0a6c62681c118d2194463284fd18c6196c3c0461d903a319402480e500e610f48b28c5e80e3315463480e500e231ac30e8c570b1e01dc6f58c530822012411f913f22a21f7230ec7db18be31a432e824501ca01dc05d8411087a314c89f87dc80e3315430e8c570fb601c462f47db98d20914397c65122ca3192328cc6901ca01dc05d8c63087e314c3288c5e8c3b31a4072872f00ee318c21f861d18bd1cbe15180e5070e0e04191894300be0c8c0e48ded0036354c83681368c4318846f646518ca245948af462198d2012462e804718a60c2c62c862104aa317c3288c628c43017c07281cb0556031c63184a718d6196c24f8c61094a319c244838118ae19bc12d80dd0c42319440e843f18ba11fc5d784291339188635f84330b2212f43d187db0c422b7c2e68ddb227e10f44db4071894e039402f8ecb0552316c06380b1052e07340e38c4d18ce313c5c980710e5e3a4c8c881ed045208fc63440719dfe2b7427c8c65087e01c400f9050a32302ec629518f8cba31a23f5cc6b0cc2124406e85cd051e031427c83ff0fd6313400882a518a900460e080591e823bdc3958f1b002208c27a0c00b001a3d023f5c4050fd51cb6118872d1dfd28de3308a36a31306d48c4518da30e31328c5c66518c5430607f90c0a31331340db91878636316a8c2c58d18cd460e5f4918181d245fe0a08c50a2fb2aa45538103217a009c15585db046d45ee18d830b189a051c62c51798a32319a775c48f1dd545de072917598a210fc8b9c14518c945c62e88c68a2df450c62b507d80be039c06350158dd24052052c0a5015a1234245848f0922317c6308c6718d644546a9907d18ad45b612f8c68972325945c8516b82be45728b4c30b18b10da61f78b8b0b9a174c6358c5506d227e28b3c0dd08261e8c60d866518d145767aa8c64a2b70c6c62a50f783ae04da712c41318ba0124712504187de2ce62e98c6892ab0da411b4651872a4584246915b0c3a16d462b80dd0cca22a42e98c55055a19441f689550946318460d8b3921ed2556072805f0162031c62681cd208119462da8041072a1e2437d90f70ca2318423187910e1a1e3c3e19161207e2fa48ad861d0946315c33289550c3540fe06b806a92ab173c63585d318aa0ab403187910e1a3bcc246805d01ba2bdc8ae8be901ca031c0d881cb1dee0a4c62d48a9a07e0fba30ed15b22ca319440e8c5d072a03948b0848d0b1e314c89f838718b209544aa8c551bd60bfc00e89f90b9a41d41f788a90f1e0cd430e515ba2ca319440e8c5d072a31ac15d865b18ae163c629915b04aa0e1c62c516581ca0f9c2939165088601da8b2c0491bd9458e06e86650979458620f841b08262fa48afcc65103a31728aec07f18c20aec63584a308b9456e2e78c5d227e105c5c5903fa07e186a84bc6990d162aa455385cd0b9e425c62f4e39848a31a2712c4111ced308e06e82990486107c6114b8581b206e415c4a3d894a076402f8b970696039462881b51d0e31324b3c49118c50ae632e85d1048a0ae403e800d189e28f41a582a712cd0ae6148805b112a3c7415c81eb18a609bc7128b851c720d247134c158ba22aec60a515798c60aec70e8c5e994b318c2e682911576019c1588aa9154e2d1c2468491091e317c6358c6700ca41f462880eb1512316c0a08c4d03ae146465288329577000c0068abaa0fb17340e684a500ca178c62a8c690522091415480c718c603945f4843722b2318483e9156a2b301fc2458b46994b0fe41ff82450bb217340328ca5174e1c0c035802f026e04048635157894a073403282a9018e03945f48fcb106614645d6507d839a12941ff858c9ef731a415dd07d1ef6091462a866101ba0a5415d915584de38da83ec5cf083a0a5433080dd091a1d843af87651de61e4c3d48b8b07e619240b184bd07260e642bb846318c241f46335153891a318a5eecc69047e163c62944b58536124437385910c921e4c3cf84b508c6116c65547eb85361244204840b09f2146428785cd18ce319437381c50f0319245ee87810fd5) (ReplayFast.packedGroup 6 0xd5471b4017851e0084013807118aa0a641488c6b18ae005c13382cb0ca5005e62a828f004e09b414c8c6b094631842538c5f073212a4633802118c60a4462b829718b602bc05480a701da00a400d834105c60d2c1a38c4f02e61cd47798f7518a607b400b803517d238948204be780e204da3bdc1b91dd515e62e88299049608ac3a987a90ef615e25c9d07d2306031a5c5c2df1f36407256fc05900b6456c6264add89220a6c77b49db848643aa35fcc5f0d7e173c63446bf98be0e54246841107de3bcc3d186bf1069255603884a1088e017c44ac0e714491d263c88c5d047e01c45548aa70e92317c2468c2121e63c4c54e8661189a13e42318c6b1dca057409b8c5906270b8408083129083458c63447498822166411f8c690cca12fc23184588d8f08fc6308cab091612da331c4a700e212d6151907c84ab01c4147829520fa315a038c25517d201c4208884084ab01c463181fb886e31a2038cc6300e2123c63381fb0cc62fa20fdcc6300e2122c630848f18ce12d462f81fb18ca10fc7e541fb98c601c42478c6703ae31340e681df828a3142038c89500e231443a48be903be316c0ea8c4d12aa318c11f84b518be07ec62a81b1016a0514632843f004a450c6298f1d18ad077e44a874917d201c462884b518be030c05a86c7189a077c21f850f04a9077e63281d703be319a363c1fb18aa318c11f8297096a317c00884f90d8e45ca4aacc63047e12d462f81fb18aa030c03f807d014e318462783a3039e07440e98c4d18b6319c00884f909fa102421f8c648e9301c4628874900fa313c0e7874e8e93318c11f889503f631540d88c6904961d245a3407198c608fc44a81fb18aa06c403881c703962fa46278c5b00fa0a5c4a78b46847f035c06d823e912b17340fd8c550186030463485d10cae31aa25ac1fb18aa225462681d518b60a5c63181c918a2036c25a8be9083e12344aa86ff129f092c63444b5896a2102454c413153112d6631848d112a31340e78c4f00fa06c40fd8c5500b6072462880db03aa316c14b8ef71de6075c63380c3018210447758659133a319427d83f317ce173432a8c6a83bf077c25a8c6a912b318c24681fb18aa016c0d8889518ca22a462880db129e140463381d903a6316c627829700fa3bdc779814117d221044cec411088231a44ed8c5c929f318c4548c5101b612340fd8c5500b606c405a814117d2253c62d81d1189e01f44aa899d1dee3bcc1f9841100ed26764aa8c63115231444a78c5b03b2319c2cb848d01b607ec62a80c305320a446358c57133a10441f98ef30f4612f432c8890933b22a4628814122862fa24aac1fb167231524a7cc631152314424680db03f6315414b8b39002122a6631848d03f6315403881c7039a072c5f48c4f18ce316c06b85010cbd2256631848d03f6315427f814518a201c40e381cb17d2313c62d80d70cbd210605a80768e930a5c3a48c5a903b092c14c8c148eeb3794136466383ae0734331474983960754331c74f18a1194636d867081ab036406a823f98a218745f441fb847e02d406081fb039231443288be9026a0c3c62c8deb003a08dc2e680b51bd6012462e80770822011c0ae8c650d8e318c62f8c69091a0e5489f86631151194632881fb83f61d24635823f016a31a43ba8c5f0b9e20723bacc690c3a31443a48c6b189a03040fb823706d21adc2ee8c570cba447c63582950c3a314411f81b115522a9c185830718b61a6c404875f0eea0db43738c670a2616120fdc74918d607ec5f4483f887231a23a4cc4d047e02d406081f7046e423c2e68c5f103a2fa40a08c51038e07345c98c670e9228e240ecc691bd60da403b80470092315c2088c5d227e0e546318665091a22a23a7c14118991d26398879103ee08dc84785cd18be31a424c84250a191b1e06180b5087e09563a48072847f08fc62680b50d8e2fa46f5804718a60c3c12a8c588d8f08fc6268651839231440ac86c6847f03043288be903f605040348c6b18a208fc0e381cd03de376c5c98c67211e173462f8a390a021264398879107e5194605a812b18d20da462b825111a6314a2c9c38718a108fe629825718d1077e632865117d21874628814502ba313462c81df061e31520efcc650ca22fa430e8c51028a31340e78c4f00fa069c05a8deb008e314c02481b1052e07b4634913f047e164c44a81df107e41d442045938ca22fa405a8c650c3a31440a28c4d039e313c14b8c6900b601f403b84110b2606c406185cd18c6036c6ef8eeb18ae19646ee44b5816a075c63381c918a2075462d8c6902b62fa406180c100ee37ac208801d003e012462e8c630cb612d42e685d1046e3152328cc65175a056c0e48c5083f731a43288c51039231340a381fa8ca305640fdcc5912ce194462a81fb061e3132328c5d104960a640d88651189a072462880d3103a3052328c299028231440e681cb18ce316c117874f1eba3c7a0fdc14118a2051c62c812b175a01640fd80d718c5143628083f283f7072c62d829b039a319c24e81c7189e01f40d887250ef631a40e58c5b0536073463386e7093a07ec324865d0ca107ee06180c115522a9c2e685cf046e0c1c8968c5f03f6143484b4943801e0fd42e68df6907301945cb481d886e318a2bcc29904961224252849f0c92319c6318c61086e035c8ac85790979)) (q (ReplayFast.packedGroup 6 0xaec62b499d895237c24b3c4a11be1250e2e682368e6304bc62f80ed02e6313451c87310f22259c62a81c30a02005c70389430e55259e0978c5f12ce31ac2ea8173189a070c280801701da381c7a0872a92cf05cc62681c3025e317c280801701da381c3e2872a903b0e0462d47c5805201fc7c48c608e9331944ce8e768e132ce437acb17221e0fd2363c12f18be454c03e86c718aa05cc62681bb0dea315c06a87090b9a005c71c88788deb1bd46358173189a008403882a31c0e2e4c37a8c6b02e631340dd807d025e317c02c80170912128c254872518c2319c63187910e911c2637a8c6b02e631340dd807d025e317c02c801718ae03543e287250f221c2425184a918c2319c63187498732140432b83ec8e1301c437a8c6b0e1200843a447c58e121bd4635802100e212243a4cf05018d1c2623986f59c0e04bc62f849b02e631340dd801700fa016439287911e8e3a4c3638c550baa21e4118c2311c7200540f68c5707de314c208806910622fa2363c2a500ea04bc62f915302e604bc0b086c71c0e31340dd807d18be016400b80ed00e21bd47028a391dfe319c27c908a8d8f3e2c7b785e70d2a041a324c103020a17920efc37f22fd04be0b98c4d00b2005c0768029025e1224252849f094e319c6308c6318d6070c03f823f0e4a1cac3d484f909fa31940ef840d082210ec62e8c690cb6306a0efc12f094a319c0b98c4d0912070c631823f01da005c24f8c6100fe1cac02c87250f523d1c3e284a718d602e400d85cd07fa01cc5f48c69086e196c25e85770c9104be6318029025e10240b98c4d0d8e319c2848c6503be259c5f441df8c3a077a363c23f005204bc20585cd0812133c27c8173189a005c0768aa9154e070c247872b00fa3d046278c5502061792097c173025e381438486c717d2207462b8bad08760ae615c8c5c8d8f04bc39887a90822187421e843f18a2318c62e8c650b321b1c3a4881d18ad2626003806a881f090c4ed8007800e08a2097c173189a04bc0e181b518ce314430e8be9081e259e0b988398a122eb2207c0710b1904be4c48c5b082205cc626801701da00a4010812f09f220e42078be90b9a05040a38c5118b2318c634823f014a259c1858c54931310440b98c4d002e03b4014802103823bc427c840f0b9a20e45f48bad02822c1c6288c5d18c631a40528037047e20744b38c5718aa199412e85e31ee219bc409496784962aec43c48398c3a45d240ec29d02e6313401080711725125e5f482b995ee31a20b9c173057211ce1548c6a857305cc15c829d18ad0ae60b980c5020203fc0148aa9154e0ae462a847318be1794099840e88e703f4627847300fa125c5f48057093620747418c62903b0974634449782e602dc55242b99c720354239817301fa313c03e80170572319c24e849717d21874628805b01aa3d1c3b182a71312316a24bc47301fa313c03e8017107211cc0b980c500e2125c2088a9318d2143c21c8c64892f207463442b992ce016c06a847301fa313c03e80171e8e1d8c15c8c5b092e2fa430e8c511313463c404449788e603f4627807d002e05cc0628029092e20e662f85d510f1125e28c840f081217342088b468573035415c8c6888e705cc06280b701fa313c01081bf036606f46338c5118b62a2430e8bd3055631ac5f48c5718aa08bc62f82e39846318a117c071107105ce0b9822f18d6125c63082e318a2191c62b915718d10b8e1178c6b12ce03f462781b305c631541178c6b22e20b8c62a80fd189e01f400b802100e205cc06380c908e621e224bc1331312317c1178c6b092e11cc010807102e6031c06482e318aa03f462780170052103c2e68ddd230926261178c6b05c631542ea8f1c845f11cc010807102e6031c0648ee518b60b8c62a810101fe005c0148aa9154e433c32985cd0bbe196462f8c691e3a318422d846318c6123420e84b9131208ba78ec473004201c40b980c701920b8c62a80fd189e005c2498f1d0366314430e8bab22c21bfc5f44f1d80fa21e26eec07d037e21e2239c17305c631541a3cf1318d105ce70384891dca316c1718c5501fa313c00b8173037e06cc6338c510952129430e8c6b18be318c5f485d522c21bfc123830d18b105ce2448ee518b60b8c62a805b01fa313c03e801700362aa455386f51dee1cdc7798ddd18d605cc24f8c5f18c6175478e839518ba00a4013826d04ce0d1c22f863508e61b8278ec48901720fbc3f98f1c82e703f4627807d002e12241718c5500b61bd439b8ddd18d63bdc77980b901da006c0138c6104da0d040b98c67094a317c63185d5073205b41f78f1d97d210440394ddd81da009c25484a318ce31846ee81729e2701c4122824b18ae41f45f44eeb891e318a772c0fd06ca03fc0138ecb84da0d5413342e385c624da703c23f18c517962ee85e50d3537761a0826c80eb009c11b4017802e01d4635893705360dbc62d4c159bba04ba03ac0ed00ea129c25484a318c6317c6338c610cae305462685011472377670390ee982b005c5548aa701fa0404190831b21ad195e20f8e2517d10b8e17080fd0636029a165caf9189901d6147802704da0a3c01080170052006c0138aa9154e0b8c03a80af846e02a62ed8f2a80eb00a41a08017051e03b40388101020a133c6268461189e318432b85cd0bc6317c03a9184814f) (q (ReplayFast.packedGroup 6 0x319c23982931902316a239c1b5083a123402e84731d4e1f2400783ee88e7199420e87d90de2187a122c1eb18be31a4631841d091a039c62b80c9017202dc0db85cd0c3a31447898291048a1bd20dbc1eb18be31a430e8c511bee31542e981b7016e02e406480e71e26315c63186f50522123420e82458baa31dc88841b783d6317c6348df718aa174c02d8c6b0c3a314402f807108e6008462b82a3096a318c0638c61091a1074254839918ce0fbc6f08834804331540f58c6900be01c412281b7018e0084631447383d6317c6348df718aa174c13b918b18ad09de0f58c5f00b631ac634861d18a2017c03882a3096a318c0638c61047e123420e84a90732319c1f785971de61e8c25b8baf040b01246f541eb80b631ac0f5820518aa07dc4fc420598d2016c635866318ae318c3328291048a08143d387630e6108160f58c6900b631ac3318c57040a318c33280d5094e1874628827708161f6c2089177106a09568bc8c4c83d731a402d8c6b0cc6315c631866501aa017c00885cd0bc63154148824504aa1d843b28f1b0f5208ac0f581ed18a6011c016827787360e8c62e8c610852306a12ac05b18d6198c62b8c690bc63154122829118c61994398420580b631ac253805f00e2031c0dbc47300b731a402d85cd0ba201e66fb8c5480b7318c02d8c5f18d20aec62b914300f2319402d8c5f18d20aec62b841d0cb608fc30e8c51088231741b486bf1de6319c3d18955036d01e603c881f00b6317c634841d0cb608fc24d805d0c3a314461087a30f523bcc1f783f3073213e427d8c6118ce195c25082550e4901e602d8c5f18d20aec62b80e7083a196c11f849b0c6e187462880710bd63e6403c820518ba11046328c210f463bcc1f783f3073213ec37d8c60840b016c62f86370bd601e463480710576315c0738f99083a196c11f861d18a20da435f8ef318ce1e8c25081b79836318203ccc69057645ba02dcc6900b602e424f8c6318c206dc62b820507fa20c403c8c5d08fe2ebc83a913f0852266a102c05b18d2318c32d861d18a2129463385971492016c63181b718ae197430e8c51094a319c2cb849f203618bc315862d123629044f08a47040a168c65582768cbb187462884a518ce318c2cb88db093e318463180b918d20ff44188079227e11fc5d79075118906de02d849f18c201fc30e8c51094a319c0dc8c630b2e31a432d823f091202e431b82b1052a19bc0db88ef10220ff425d8079175d06de05c80c518d209141288c5518a637a41fe802480b731a402f801115522a9c02d81b718ae0914128825b18aa314c62c804703de00b41cd83a5074e447417a85e50d361ae487a41b780b601c40738f9917ba315202dc07100b631540db8c5701ce3e620dbc05b18aa1874628874918b606dc631849118d21974158863718c619bc40988111d051d26634865d056218dc30e8c5118c619bc8c48adf0922204c741405b98d2095430e8c510e9e319c0dc87c518b61d2462b80d50cba016c40447c5893a31a430e8c5100e22e1462b82a120f91d3e30e8c510e9e06dc0d98c5b147a313a3a7cc6904aa1d2462b80d50cba1cc402dc05b00be00443b0875f1e362c4c1158f0d18c207ac62983a3008e00b23a4c05f00e22252398c0d505791bd6148848d083a174c8b187a31de63c6c54744b5894612d2363c01117cd195e628807103723bb463345d58c3a314400885970b324574633458d808e39da1b4c48d0826263a1a3c61d18a212342548c671c4a165c420402198be3154148823f09123dec63584a309523184633865700422ce488840218372070c6288c4d0c3a00845f490ef0f1e1e44749870d13110b8e0dc8c508463070c0e2918c82e703a4628812f82b23164187874e825b149c0af8c59061e2eb205fc0350192056c0358c51049e03a462b40af85223a4478d840e80eb090c14880d50b9a45646308ca518d100860088071152d005e0dc8be2802304bc62f86c7189e004424c849318ce2cac630401198c6004400b8c50802304bc62f807518aa4584010801118d61cc46338d5318ae02bc30e8be916723912057c01118d601d462a873118ce008400b8c510c3a354c5f4824318ad005e0088c6b0f8a381c03a8c55025e317c0b98c4d00b2005c00d81b502823bdc5f481451de61d22008c173189a006c05f8c57002231440a08e2317d1004605f8c57015e05cc626807518aa381c00b812f18be1754008881c817f04bc62f807518aa175470380af02e6313400b8e390dea06d4628861d05c62fa2057ce07025e317c0b98c4d09f201d462a873118ce02bc0da81c118a2316c30e899d17d231ac6318c230702315a057c12f18be13e403a8c550e62319c05780bf18d61f142548b39002e01d462a834710f102fe057807518aa04bc62f8173189a016400b85d5017e3bdc43c8ef31e3608c205fc73118ce0084038807f18c2128417280c6815f1cc46338071018a161a03ac2a50e62319c3638c4f02e6313400b80ed00e2381c057807518d61f14254872b0382316c8be858c80eb02bc631812f18be05cc62680ed06d22fa420f80750b9a0fcc3c68e051de2316c0a39168815f318c3988c67025e317c0b98c4d002e009c27c812d015e31ac1b48be9028231444b38c61128602fa057c6c7189e0414081802715522a9c0574369825e317c0b98c6906d2) (ReplayFast.packedGroup 6 0x259c63340bf80422fa41278005019207ec03540af80ca3134002802117d202bc8c08c56815f0194626800500422fa40568005019200845f480af0e161d8c634825d0cca0af2057c021092d01e60328c4d03820014064802117d2015c3e4870318c6003403c82b918ad02b65d5917e80f3019462681c100422fa400280c9016600445548aa7001a315c0a38c59060e0c440388c53006a093c0fd8f7080e307bc5c8400d800a00845f4806523023132003c065189a316c0e08005019202e40108be9175a05046288bab01d2315c1218071045231745838c5f083e001c001800d1566276a038c02117d200140328c4d028231441138c5b0192004403884f90d72197c1968c4f05ba079c0bc40758b2e1602032c00500422fa4032807502e6315203ac02117d2253c002806501d2314463186c709f200845f4815b18ca143c2858c5f18ce12340dc807902b20a5c62c830d18b50196363806518be143c632802117d220fc363806518be1464633850f18ca00845f48c5700ea315405787a318c6123c2c8884080cb315c03a8c55052200845f482430d8e13e405687031d4e2e9c0328b39045600541f84065815a1c0c62b807518aa0a4436384f900422fa42118c651672142c0328c66815b00845f48c5700ea315412186c709f2001406480b300222aa455386b901aa319c28a850b18ca108c05f806b18a600dc0568dff1722317206ac29100422fa41218005093201e40dc8c511756458402d840f00122b043a94079800a0324384407598ae1b1c27c8005019200845f4805700220c6c1878c5b18b20a4c12c807518be01e4381916b025e319c628849904622eac8b08a790006016a03cc07518be00845f48c5700220c6c62d82930d8e13e400280c900ae3a9c6348425025a31947aa8c67093208c457e407580422fa4363850f025a3192032c4991d4e0014064802117d2015c1f983f5083e003c5d582e30f9101862e683f2800b0044038807918be035403084a518ce070c626813701aa01e462f8061094a319c0e180051899018606a807918be01940388061189a07045cb8c5a80c31b1c0f58c5b00f208bc62f400598c601d403c8c5f00c23154002802117d2143c28c8c6518ce10d42c880af0f4621020f5c0d500f2317c0e081c504a903566318075000a018462a829100422fa412180d503d63174114c037085606dc7b88703001a2e9c11441eb98c601d403c8c5f00ca00140308c55052200845f4824301aa015c038839b03d63bdc03f8c61093e2e5c0638c5b055231ac11685cd0fd62aec2088832845b018462a9171103d07ae631807918be0194002807103d608b42058b97018e102462d82a90fd508b60108be900ae001406a806118aa0a4403c8c5f093e318412184a518ce2f8c3af8c63094e289c63541eb80422fa4002806118aa104405741b7806e10ac81f40ad80422fa40af830918b101d60108be903d62eb40db807918be3f1c2848c5d18c600845f480ad00f2317c002806118aa122c2158c6100ea44520f5c07918be004403881370a3206de7758c6680f3318c002806118aa0a440108be90486035420f848d16721bfa003c0571dee3dc478d800680c30a94631806300e2031c6f4802117d231a421b80050cca0974158806118be178c1fe866f117901862e6802117d20014332825d01aa0aec63584a318c205b43c7876322aa0afa002cc57000a31a202dc41f207d00be21a8591155640fa002c0050b9a01e400280710ba2174c6358c5f05462632002c02117d200140318c5504962034002806500c601847de86b7065201846268021036e2fa2002c02117d20014125825f18aa31640978592800b00146358071005e016c62a402f83d6001463580711f3200bc62f8f6f18c600845f4842500222aa4553822d18a607bc35b8b9118ba0da401b87910e1a40fa017c48900221294201840707fa319c11f802f0466380211fc02117d2318c21b865b047e40fc385870d0f861ea430f84bd0d7616442af8c6483d707ac03c41f983f208da116c02117d2186c63141eb800a31ac038805b944a0a640108be90912381c02d8c5f094a127c6318c6718c2196c21b91590af206fc0e28c4f18b60d2c5e481ed18a5016e21286fe800b00845f480710546318c063823f0912129c2518c5f18c205b43c78e93000a07ac57f803518a6232c02d8c5483d700845f4824b04ae31544658c52800b318c0108be9094631842538c5f02da1e44386878f1d2612a46338489086e08fc02d8c550bc20014035872f22da313462c81b7870e45fa002c02117d200445548aa7000a00dc01a8c5d18a607bc5c883190595016e010822d17d100860db85cd048a008413b8c568043318c12281b70b9a07ac62f805b18d631a402f8071091a107401082ad018e128c1a38c610f460e644034245836e17340f58c5f00b631ac634805f00222aa455380e718ae318c246841d048a31542f0847304a2096c6298c59008e07bc183802d01522e441c983a918ba0fbc6308ef322cd11ce1228c5518d2039c62b8c630cca07ac62f841d091a18746288473189a17548b187a70ec620248c34473848a315463480e718ae318c0f58c5f083a12340db85cd00be004423991630f463bcc1f7836907323174630804903ee0ba2239c1b700b631ac63180e718ae03242e681eb18be31a430e8c510b2e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d9a05ec62f017907ae0cd81ea8323064413a4357839e3a1a0bbc35702ed1e6617090c28f1f0d6c74442c38c5e0b0a3c2c4a91f1d0dae06c836a8ecb0b9c452476185622f8233ec13f0cf91d7e3518ed0817b0d6c05e475985be4072306c60d20090e961cd83a509e91d4e4d389b30aee26ba241c83309051d3e0288e4e80f30a1403c4749892a11942cb8f15164a21a23a0c04f073a11d41ef46e7806a095c81f41c5838a1b9c73a44158c960ff47b541f783ee453c211841b082a30d20fbc1f70e8210bc2138c3a8e8336b421a8c3283ef07dc6d74739823604542cd47378c5e2b52398c2cd16f51cbe317825301791c9e2b68cac8e2f0d8c53a461f846a187a38ac3ff0d6a131c28f47098c6a2cc231ec3d30e0107de0fb8dbe83f70d6c0fd44df8222137a31dc63b14ce1904536463b8c7618f453246ff94d629cc31c8a7082070b7408190f8819f08e406746fb8d6a148a37ac5af04d91b1e1e58f668d7f15144fb466780a644f2331c5a71d090aae1938329055607e232fcd2d19e6050460e465d85aa423232bc48d097118de01e83b90f0a021a313c0af0bd1094e0f882228477094c11d46238a16065230fc4a90ca5187647d861b8dd223f2300c6eb11fd17f635d90008bab12a486745b78cce1b822cec69705c20b7c7578f668b2740cc2d88e3f003a04822c0c3cb19fd12be2fa8b768943212c75d8133176909462508250892f125c25788c48af303440188b0102d9159e56184088a07009c015906b07ae0f82257c8b5092e0ec445c449f85f22e6a24bc8b311691226070809e88e7118423f4471892a2e72236c05b091a3d8220cc0fb1fe10fd616a8e1520850cf607b817a84eb03dc0e3817a83d7038404dc04b013505862b5827502c20cf41fa81eb08a228fc2a88a1083d715ac13a833d07ea07ac27384e91e7628844168a570a9e275425684191c1a11746648db302160ecc4ac8a6302e616347d68c408833295c0f089d508da106422e446d94ae078469e4419818602e470e845f0052007c6588d371a7205ec04d807308322faa1fac9ed0aa2276219ec27503d613a42b584f90b0a11b44ef89ed13ca15cc36f83f5126a042c19e8cc306622322236c4f90b0a058413a81eb09d21b7c236847108a211cc52b85731ba21efc0f08741200243f4799810b031a332c807899888e715544dd857307ea0cf449888c102163d8a238cbb1147d11b627c841108073cec2af43f58676394a0b0c27503d615ac2938a5113d228ec53885550aa2273c50e84ad03c215cc2ce87c70f7223740b081672046264a13ac6bb202615ac13a86f1132109d635d81eb09ce13a42b586db04ea1bc480089bb07ea100c4a48335021611b452288e308df081c3078dd488db43645918a4d199a103e30188e288071b7c87e43f58b3e168c7b38a4484eb15ac13a83f18de2279213ac4e709d2149c37886db07e212bc52a8275148a168c30683b30b6e1f2c3e987df0f3a188c2388637010619b4164891e84eb0fc42578a5510461c0452686a50c02169413a891f07ea252444088e30c6e0ccc31187fb0d8109d636f808311c609d487e894884eb1a9419982030d821fe43ac827487e31aec80083f1148a1c0452684030b4a247c041846f0f321f7c313440387e2291441183f512921c0452686a50c02169420187f90d820ccc47144038fc6189a1fac21702e507ae44c87570ad6219c43f8451110e139c29385550aa2218443a84ad098a15cc6e881eb0de61eec1d9889d0f6a2234380850311250fc630683b30b463afc2db41738db61b7c0b98b7506010fbe35182db18861a6a1eac9ef14ad094e608824904a5001600285fd07aa18343008a5887ab17f41ea8a5e847730441298247047630621eac5b30bfa3ea21d4c62f1d890d1e013801b04410b8e59985c68597408c1b780fd1bee0cb215ec62f1fc50aee1ea8fa08573169c83f42ad86b243ec02890fc85530b5417d8b6b042a04cc01642998b5a159a13bc5c50dba2ac212fc30704660c2c6bc90bd172109661038ea484ab0ffc7904251873a1182122c245021a043c427424590d6042c49c4231958e08c42a2854b13e1018e03182ad204908fe36e838884632b1c50b8ac70a7e27d2117c351071508b60e38e2a8457074c0c040ad993e02b41158c9902aa300a115c149027e2fe2114c68b0d320c9a113c69f1eb507ee164838883ef453c2158c3c83d711442368d4e83bf018c0384197980a30320b9c3c707b213b475a41578d4640da0a9c361165d04be800835d1d0104b62c7867081d73fec52240d58036044c70140bf842a047c18040b38c6a39fa057c6970d120c92056c1530296057c0ab40a5891e07143e4407981c6013404e8dd71111019623a904a804303dc0cb4011891e0344233856302e21ce439b87170e2a114c0048086801b036c556400b86b243f2002cbbb177a3ecc4e8400380ca31340108be922fe00140108be901d2315c001829318b60a448bd8c5480070194626800500422fa48c0800318c6123c633915318be019400280b300422fa407588390149001e16b89108007000c0108be900ca31340a381df18b1000e0328c4d18b600140108be9000e315403c80af18ba02b400881f700fe318400280b320be314c005800300ca313405c802117d2003462b80eb175a02fc38187271de213e45838c5f1472) (ReplayFast.packedGroup 6 0x1c431080471bd602dc6ed805f03de134421e80d906223dac2e080471bd604b457640d981b2011c6f580b71bb60c7413f812b0d6e309402f81ef09a210f42c7878100e2032405c80b503ba02ec22084110616097c0d381e30376309412f858683c7011c6f580b71bb6309435b805f03de134421e858f0f02259480341bb861606ec6848c9b19ca340c6838d0518de13f401c818b21d906ee18580ed184a06ec0548105112a0dac12d834103c6185c66e8c711a1e004468b434198da33e467b8cd90682325a0f1c59903c6054465041e3852620d43d387a506ce1d0c1b681e31926268a12dcce119ce33b46748cef19ae0a4c02e8ce309f615f20ddc1ef1ed606ea0d3c04703de0f340dd412b808e37ac05b8ddb0d6e017c0f784d1087a163c3c086f50256169c0dd412b808e37ac05b8ddb087a036402f81ef09a2163c35b87810dea09fc612807101da02ec2f3869b0a8e12ac26581050fda229417281a7025606d46e381c31a49069e22080471bd60b9436481dd0b9a163c21e841104b6069c1188d831b0a2be46c4425b8c2e17842fd41a78cca07740d380471bd6096c398888284b7110433286c90b8207740d3812d10e621ec421852f0ae6096c6d248a58b1e011c6f580b700be07bc2688ddb0d6e309421e878100e21a6c08280471bd602dc18581ef1e2d178609f85e08fdb07bc023831106163b2a3c0cdeb016e1a3c79285e68deb011c6f580b71bb61adc612805f00e2188682e80f720461bd22f0c4ff028a305465744d185c20b54757822286d7199466c866519f2325c6708c6d19ee0d060c28010862307bc055822306be0bf213fc44101760c4418e8341027209fa12fc6b70df631f412f82288683344c0a88cea863b011c6f580b90d6e30940f7805f06360c3c18c8d7900e204045c680ab0f02088a188c0bb0b1e32c4188912319390c460a28cce84ff04fc6a041bb8016088a06cc441008e03640dd8cd11b9237b40a88d4283770c4406c8441008e07bc0dd80ab044609fc05d8e53061e328c68c815119e106ee0dd81ef13f2176c2e685e10b1e0d04208843d08820364188836b091a011c612805f07962b2c7578547063a13446518d1119f6337c31080dd0f121c443f68c73050235ea3f6c03903122e82298cf910f110d0625581bb83de011c0dd834089570e74023805f03de30944fc85e1094612ac85a909c86d7011c6e18cc71bda054469d43658922198425e4341a23208da188c31101b2110405d8cb5027e351218ec3c11d5e041486343118882036445441bb8d6e0364220843d008e3dac1a085e701561b6c31a86950b5a13c41f1415d8272334206cc441037603640ae802901f6011c61281ef00be050c0a28deb1b4e2f6c05b8b030fda376c18886330a61057606c81bb088205740a28bda82bb011c6f58047184a07bc02f80b7114a0daa06cc047184a07bc02f80d902ba03d4190858f172a0daa0aec58f19f503660dd843d008e30940f7805f01b205741b28b0d1a2a3434685848d00ba434418e8315116603dc07d8cdf171a02a403e81b30156346c13782951d9122ce5868b9086cb011c612805f063603d418c8321176601c20aec047184a017c1b2815d0fce03d418c8321017235e4038415d808e30940f7805f161a057488d8b031bb60c4418385a720ba01c20aec1bb08820572452c6b71bb5227607a8f4b026d057668c815d1a0106ee21e8e691a76350c24684411a8a2d140238c2503de017c2c78deb03ba34bc05b80c91906376c03d86b706d603b417080f501ee03ec6788d27015213fc0dd8d47052a1caa1b5cb911d5e0bdc1114341913a10f422088a50d6e179c2d6868f0d2a07bc023822305aa02ac1af8411184a017c05d8e530b1e37ac0ee830b061e02e47d5893701da0d04230836b1a6a34ec6a28cf11a7e070427f8c1486d722a468a8d0d1a1633ec639849100ba01ec1b548a98272051466948a5808e02ac0f7822306be229466a80bb1ca6351c18781391a3522966e78e691b76351c0ae8da8913b3dac21e8ec2903b0d6c1c845319a3e169c40e452f8a6214ba44cc4eb0249225644a81bb036a070468e4895912a06cc0de8ce4912b336c66b489393fe0894192488d8946116a43cc07d11e9005e24580db002e261a436ca13148921ae2ba85731359219e72a86c090c31a84519481f903e37ca42cc05f008a3f02427c89f0dd6226a420c491146d14fe505853f14ad20fe0ea81c907151bfe1ab81a68c7726840d3453389f2416c29989b8892718ec37f44578926115c8774839a0b626ac2a48a1689fb13ec27e8d028acf159c2f8473d83c214fc39e482d82fe05f47f381050052030c20585249003200479f4823828a2fba083c133020d207e8668c7c903b41743a7481387ca4202406d0b5101920464968859022225da2bec07d0ac612542be480d8d723ae4480410d90da0434085893a901332d48708cf084b30b4c12c48078d2e0b8484047fb92e6215c08889288feb23fc3f5c6ed11c10bc670882f08fc71a3434286930d321dd23ecc9ef147d05862b6816085970b84165450d893214323e3c41d228d1f16350904882c712440b147c386ba3db23b0c2430ec1124e2498bec8dcf10dc37347bf891a22a214cc6b505311ee614087f4817f0d7c05f47b58ad63b8227bc56b09ed0936018824c8f3b1ad488342758a9e)) (q (ReplayFast.packedGroup 6 0x10543158ec30e622d3433583771af10db6075829906da18ac76183d1082a41cc398866b06ee07945948f4886db03ac14c862b1d860f4420a90730d6e436c35d83f50b3a1cc43358377057a087427d836d04aa08c227dc62b1d861cc458290db024a0f4483986b7043a0db4790910307fe10ec27d8def0c2e3f42363c43d06223c821fac6c70b521a242c08fe90b3a18ac4c783f510851e6e04c88890f350fd619c800b01ea0fd24c7c6c70d121a3c34a85811fd218ac34f82bd0cd23d5c82784a71fb5207e3ed86688e431ae47d246fb8d2e1a241fa45a5908616a432e447388e640a423f43f586520c9c1b690d087bb16a440f429985321ba439089ca853303ac35d870120e601542d386b70b9a18ac14c85a507ba3d3c8298233062225a4016858520962b3c6bc879501da2064204831b0f162be43a543dd8b4a1c0483980550d6e18ac34f83dd16b638b42ab852907363c84188880f171a0fd418a830703f62e1a2d2c70120e601542d386b70d3e0f4c1e285570a52414c1198311005a203c82e800b057a087214cc70120e601542d386b70c561a7c4c785a505323d3c26388bb1af20ddc423867085331adc1ee8b5b0ac21e7414c84050df6147a2d2c70120e60f4c2b0853b0b4a163440745a58e0241cc02a83c5113a1a7c2d386b70c562e342a381df0d7e0ca47ce91028acb16942b249a19c7e151a29ec3bf0a792676015801f0441266e3788a4c9327131c292486d90da288a4c8cf5f0645183622d802b04c9180e0f2838a8beb18342fa860d0c05263e32584070bcd26364a583288cd7211c33580c686831bc41a0472f86b61cba4c4c6b7064a0c9c11a81311db503ae37480ea930f1a8434d86d109e125de7b98ed881d71bc407549698d4220e445d405f80be111a4b3cef5088d255634c83190a49254636a867090ef007c43b494f8892402c6f5494b85aa0c3409b80f505f9189e08f8626814f0b747e1881d014d177634a85dd0a491bee2f186fb026a3cb24a4cd7709e11afe34a85171e3114e629c86be8a9714e42a58a1892870ce45c44627822e00b2117c36f045d0a8635b82a10546189a49dc195065924e61198f18926f03d419447998f32434a498c377018d232626688c88b2b1654491c6e9124524b63a985750af626a2494c3631237025c2b781aa92231bb44da49039bca09aa480cfe70659200608588008c07180c4de48f58e6e0202478c4c7119123be16990a088af158c22b48dd91ba23bc2338465191123be6c6846b1915239e6ff822291bb32346cd84691b1d236e4a881ac8acf1a5434c85668bdf15745ec409f81c6027a0d3c5ef034d04ae2f7812a825b17bc096474f8bde1d3a406c5ef1019204e2f78812900f17bc40347398bde1ce2171c5ef05c516762f7859c8a0717bc28142a98bde0aa220cc5ef0831166e2f7859a919317bc50144a18bde12820b9c5ef02e50fbe2f783ee87eb17bc1fa48c58bde2e4245ec5ef20bd22ee2f790c6917317bc59948b58bde3602459c5ef210d22a62f78d5282ef17bc0bb42e98bde0ba2452c5ef1d2d19762f7865c8a7b17bc29e42db8bde0b6a450c5ef1d6922762f790b48ad317bc2b443d78bde0f5a44ac5ef1f55220e2f78eae90ef17bc5e148738bde2f3a438c5ef17a521662f78b10908f17bc72048438bde3762063c5ef018d00b62f7802c907317bc6e9481d832a0c9a3f6c8330be11f1e5b78c7a84e7399413987d48beb183c2fa88ba8c07180c45c45338a6620e20a7c6dd029d1e9e1a5817c8f0317bc08c90b88deb08cc5ae464981ea04da310d0c1026d0ee61ca83b88c37085c31990ba8c3318b4430457d8afa0c020a9c11d02a61a646594609823a054c34c84f08bf718b45a645f7828204e453b423d997a2fdc11e8cb88bc3048c18045db833a3d922c3c48d07d9136e26084da8afb1a6427a452f823a0d8465984fd8d320bf20abc62f02ad13ee57a80fd039e3b721a6c69b069a44aa26fc6e902c1134626884df14b618444e444df8c0a17e44e044d1917e23a42fb88f08937126c6238f971b81132e377861a89570a9c3f1449b9f721f1c61f4105820a380a1f9c6890d16155459f436d8b5607bc2e2436b88ce1fc21b3c6e920790d0645089028007000c0c481871961000e001818518fd0c7643b88710af6221a0aec15d1a8509ce3ae8272841b08347248fb5137e1864473420d863a274410688fa863b18247da860b117d0bc626f811105e10c4602f858c84ff11ac01e8413072a0da489983ba802f165c00b425f8dd2211a12dc49b07e504ae35c852318fa1a4434c812a83c7122c23384b7129602220ddcec30d9e2e320d3cdd309e904ae75e8d6281b3298c3758a5e80e31bbc4b4405f81b20c6418780471bd602dc6ed86b70b1e01c461281ef00be069c09580f5113a00b41ff8781216103660238deb016e376c35b807103de036485481a7808e069a06cc0471bd602dc6ed807103de03640d3c2230b4e447206cc33901b104b61fc8649005903660238deb016e376c2c78071184a07bc02f80d90bc63c942ed8443223a0b540548dd3025610642ad40d981b2011c6f580b71bb61adc0388c2503de017c2ee83f9223a42d41938ec110b204ae18882fd0dba3b0a06cc0471bd602dc6ed8f6b0156163c05d881c80e3011c61281ef00be10f42c78deb016e376c35b84d10f02) (ReplayFast.packedGroup 6 0x2fe1ac8303017d10860ca83228837106c4e9441f86b23934365868d09d60bf2201c41f18390bde73988cb0711065e4448f30817f43ec2018359032e42ac2af8533101e186405f82f716be415c276800a85ef100c1ac81972156157c05f84fd05ee047c38080ab044226740fa90530d1613bc36d88270cd1100e20181971382256c1ac82f700aa3ff429b836508410bde1ac84fd05ee047c10982991465270620186ca92b7065c05f835912b601544e0853784260f1c16d45338a6e14ca4adc95b017e065c1ac84fd023e27ac10985a7146720e471949eb832e0d6427e811f138302ac4c6495b9d32157a05fd0fb017e256c164862f1eca07ec0e5896fa16e07a24adc0bf042e100c89082f706ca3ff4210c4210a66193c357cdcf0bc327044ad42f7a2420d9451985330ea616146e642db85b627aa05fc2bd146e1abc1078217032e1784364820d00161c7c107821705ee25bc35b80be92df0f0c31346af946e083c0cb85e1042e1b24106871f06b213f417b8117042a083c35188390b3517860cb83590abe17843578389144638340e588591e8625bc76f4a37841e085c1648e99041a1c7c51b4a33946614de82d853689fb13f42794a37832e1a8c00582d510ee189a0a5cc1f183a052c600415f82be35bc0a48cf282bf057c0a38cf481971f747b880cb1919173e2e785d10ba636622e7cd690b9e35d24e9cd951b4230ba4e3c4cb0c01107e6b4841f1ad917861ac833f0721065e0cb90fa87c3351451b8c4a85eb36e46da8437186d0b16162826685b3014c1f041978b1a274c1ac81971482156489082d905ea0e1c3378b7b0bc2209e82884210b29138e413859485b3065c52085592242274c1ac84e30c560d1c16c82210b2a007c51f842089c7271c0cb8a410ab24484294880f13a60d6435186710cd20e04522821b09c60c8a522c34705b208842ca801f20a21082520c2bd13a528fe7068408832f002c17c89c70ab2065a51ec14119e5270e0288dff0d361d3c2d482209183230437488be922324444e14a3b890e117251cc029003e048a519cc4b146636e251bc1411a3128ce2158dc8922f38bc48b4a23816e03040f449c786b20b544e746018c0223ea4ddc27920ed26361ac82d50d6e0c941bb82d50d6e2632496d12703d121ae1ac83028ea724b43a9886b137527067db89c68937270424d4a1d9db20e224e2c7970f0e104c3c545f5938a17d421b8429184d17d6618842b1b21152627583c30be914de2a48537142d106e50e8c2d083630a250ec4231b610c0e766858d060527860628a1c936f27844db4a1d8172383474a496f8d4625ba4dfc9bf1862368c20f8d9692df0b5c59e896f0b5b1a5c2d685af13d7189c17e48d5918e114446a49d3867240042ac86ca938f271c4e944ad895a27aa4f0c6ed13a5273e17d82fd00a2379a4e2cda3185a10c46c7496f89c21a6a4adc9c5139d223e45c889d1da5069e7c283d30ad618c44478487009a069c89c80990172118471a459b971e166c45d402f891e00ba33bc67709b9228636f86dd21bd15f6447857d07b2228229ac95b0a6a25ba2fac5f505f91f162d387c4914b14bc1e388a492ab01dc7748ecd213d254e08d8115117117d634c89e087bb169c1ee42a1853e0a822eec6890bb91346346895486cb17d426840dd81ba0d9203ac48f00e9053e369814e8f6b036c51147a781b628721ebc3c507ad1bd61b3895281f7139407d46098b5e1bd20e8c1d10f4d12ae2b68608878b16a41e24349869212aa237c4c90f690d7e0ce84e90249033e14880ce85530d7c1544333866611ba097c69f025d289e16a914c805f035c0174841852a21022bcc35b1d3511b620f846c8a07119c2bc4361803a140a006c1b9001901d60dc807481ab0d8406a4011837e0042512c29f2259288e2468a9c943b06e46de48a5914a0462509c11d1f0d284604a8053090d0f8e4b2805307c502fe35180bf2135283634d896509ca3fe2505c3612149280e09d8d1884a3008c70e82510a49278616c862705760b6a05dc0bb2069041636d86cf0d36417408249cb8ada27820a9c11d02a632cc10d89ca850b0a145c147158a9e1c524ffc54f16c127de1e6907091eb1b3447a486d941a21b2207c55b081d186e1af861a93eb1a4437049f182163f624f6c521087614924f4c8831ecd278608e862493bf3874223479b809a1e6a2f0c02b0052007c11085e08d6b18ac34f8e3a82330d8455e830302320b6a24ec3610f020b6c17e41c5893a07121a3c2fb05fa0d1c8a542558d6a09524edc083190927660928cba9397084c41c48618c6a2182478c6a111e127066a48f69186610a461d49bfa17e30b42128d92916f22dc46042f185a60bc24dec6e90de2238a4dac0f521ed0f161e2913a935f417409149ab8b4e3c841cd9052934f133c390466b878e19aa4d1c3d3227503ee07d8a2a81d703ac2fe4969805625a2409c6331025263e06080b5059d0a6634486970d1e1a5434f82ab01ea04dc06081d5053125a6014801f1cd618cc2b8481f816e2c1202fc05f0b8d19ae2d383d912d1185e4bb80228b3b153c7314571910622e42e1440f903e253a075c0eb0dd21bc42078a4c89f708dc4fc904687eb220c223436d82660cb214cc5ab046e02ba075c0eb053218ac761907307820db410983f50f02002a1fac0eb05320fd41b690db0ae2))) (q (q (ReplayFast.packedGroup 6 0x254c65940af914a0b140ff80af06de150c1be83810bfa18ac39890711d8e1714461888301ea1bfa057c543058a43ec2fe862b02d61cc48388ec7015e020427d86970d12230c1c3832d22821bfa162c6bb20020b141b783750c5640222a1c6bb16f64002162c1ff0fd607fc35d82c50a4e150c83987210461150e2fe82c50d7608c435c81ff0c5605ac8388ec709f61a5c1e8832d0266176a162c8090d76400487d80eb0c56213476380bd0a860b1442440af8c5605ac76384fb015d1c8683d907905722bb46f54361898e0f1c390824483ff07fc2a68922848b0f641e3888e83ff1aec37d8809048a0d840ff86330582172c1ec8eb307ca1a2413682cb117107fe0ff85fc8b8f0b741a8836f1c6e10820ffc1ff0489150e37485430b8e1a944cd45c78d761ba43788f331fa220044c141ff8c5607fc1624361848a0d8431982c11bee3acc80486970d120dbc1aa456783920c8a1b0c245179a41ac2d585c6848b202412242258d6e089471b826b04d2285448181fd018a2e2c88185170acd09161b086bb048a21ac800436186c21aec800862b10922854336478f898e2d544a4878e90930d441b79023071a071c4b7478fa0661c8409042458d76091437dc019200109161b082448baf0dbc76f43618df623343448eb2848b0d8412282dd06a20dbc8118df7032a0cb434485c720d6175a1b0c8d506c21bee31985cb07ca1e3a2e2c6fb0b890d8646a8245a1f603ac35d8561024a0d843158d8b19a6091442482b509950d862e5836104d5235635c88c9119b0dbc16e8df706a9232635c902306de0b7471b8900914b1aec44dc2bd200121ae4fb8018909b1cc4582907085db044433a82ed0d8120f6073828c904f1ae434d8523103f0c34011409b813602dc136435592020d523c7c78f103e09b2404d0730bf91fae4fb85fc8fd3259439947d98d4629f2305c60b11351f5e2ad894e8baf175c133473d93ce28bc2288a5c8e6737fc56b4717919a28143058a06850b013414246cb9116290c517873d14091afe45889950c162612357c4c3098221ba31dce692069177610985db917227a22ebca230719148608f88f0890f23cc4ea441994fe25942d84099805a106407a852080b7121c025809908fa02e47f64035806a016a2d6c9651f291086210834e8afb389c2ac833c8abf18b41e491048ab30304133454b877e189a04ec8db013a02d40c0454993162662259c5a10bae1f5c2dc43b5816e02e432a43b3876628141d883b513cd0ece1d983b513ad12ae25984aa8a6f2134518453393220e3a276c839135d125e81386e907e10f563768a4a83ef1774217415986e6348a0abc9ef07aa1f642b98a2082571ba42a54007867221ac003812b06722e240ab8f3b09d9055e09581f702ae42ac00c4157867204ac00581f702b2176c0ab41598256002c08980070d720b5415690fb06721a8c0ac8dfd0156270c123c5070651056600386b903ee0ab416a812b06722e243518a910016044c87d853b0ac202ac4e183290d7e0d940ac8d7f1896369c6dc819d048e17ec24b41f7855a0b5400386b902560ce45c486a321f614cc10b8a91023242c45618f3b03ed14ce095800b0226001c87d85a5055a0b5400386b902560ce45c486a31522002c08990fb138602ac34a8329214e145c7288f1903ef193c29d8561000a07dc35744ed8ac213b208cc119041e085424e412b867204ac3438e4d067204ac299853705923d940fd8eb101c20ddc0f445378d9a0d643498ea905f514ce1ac833902561a4c17d82fd09e2085c3bc819713c21ccc3cb853306ee162c40c85371db20e043a64537a24a061c2cb8885066e20f2299c6d10d9e008c6bc8a3a8a5f26f43fa412b8672001c747812b200113f62f08da8825704ac19c8e8f000d04ae19c800706b21a8c09582c921f6002c15682d50d7213f42b089cf068e0f744d744fd8d720b5435184c7022e270a095c3590672001c351812b0ac2131c87d800b055a0b5435c8ed31bfe045c27485ad117216c40ab899c82570d6419c83890722072c70680070d4643ec00582ad05aa1ae40958de702660c6c2638f8d0e9e0e9c587412b8d720ca40f7812b08322b0c2f290ca836b06cc0da87231d1a1d2a278c20d0e3d13b6509853b101d138e6698a031895107e20f8bfc885b235447b441f9012053489442f5883e0bd421c842d086630d221ac6e90fd510be3f488c90059097e12f8844884f2fcc11c8bf4883f0bd420f842f084e311a20fcc39086a36da19fcc4719a204ec68a417382e615f2181c8d911d102fe62391491a85001e18180bf06b216347668e7700ee3ba4003801b03ce039c31d838c860702fc181833f09c6156420f852e89c7448418142998b4e0a62181c303200105666258da702b23512258c3392226263217ac2f5096210a42158c4a896331142188dc8895727444cf84b113710c0e05f83030abe0cfc25588a51fad12ae27180bf0606157c2ac84ab067e0d6408e8a0b0a920bf45af86930e2d0c0e8908302895715b42b783da8607138c05f835909da006427e811d09560c0c27844fd817e0064271852907b6203c2fd44ed89c602fc2b6856f00320f6a271c4e3017e157c19f852f0ab1138e05f912100320ce415e90fb09c6444c4ce898d0819138e05f8339224214bc29484e2817f0ce405f43038d22132402a861907bd) (ReplayFast.packedGroup 6 0x77441e807684ef15640bd8e26841f20e427941bba066048444e8936832f02741e98cfe82333e1404e40d98d1612b2053cd69093235c2047c42101b2023c053832f0da62ac42668213000e1b3c7f483ff20f63b0c82588830a42008a053c08f01b2108419780a70b4e197413b40a7811e036435c842121f60ab400383ff014e1f648898f92814f108404780d905aa002c142832f1d3243ec35190b1041e0464154836f014e0c0c19b86cb1309023e197842101b2023c0dd8196849339c46f541bb85aa1ae430d86cd1125065e1978421011e036487d8143855a084c400865c811f0364210832f011e1b4c55886910d720b543478ca9014e001c74e82f70c761d6c089819d01d6092447441138be61c7a047c42101b20cbc0a188770d720b5435190fb055a001c1ac832302260ca44378197057a023c3ec414381b21ae421082d50d46029c19790fb055a001c1ac800b1d3a0bdc2b3832910de044c513808f0ebe37fc53e874f0742405c1d3864f090a1cf4374833711d5023e28b850706ae023c1f18442811f023c6f5844882271ae435184c71bfe0b6a06cc4210016001c15690fb081e0b5419781a5046a036419185dd0e62105449886fe81b3103c197842105aa002c0d2823321f60c44003814302261e041fc83f501b1050e207832f08420b5400581a5046643ec188800706b21adc06c8f8105323fa41a3902f0d221b3c0dd90d9143a412c4e78f4d0e96050c3a640d9865e103c74c80a701b20cdc18140d9814e0cbc2078e9901b1088616a800b034a08cc74c83590441103e42288ad11b6108445384cd043623bc31587310bba00a420748ad88421334453887711de086c46d81171159236e0038420915b177480048a7a1f6108243bc42105aa0cbc5a5473d94b61cf445644cd814e3cec37a43ad899a0eb47518524903b3d948004335879a150c2e14003800634840018c79194d0cc61988334900f23c41c548018d3e1a5434785a903c515d62ba880087af0f94016821907ad078e35c889d03c600b237bc1330ace203411b46f38c6608641ec85ca82bb057468a46278c6616ac10885c88ad31a547ee8838866b0cd466043318dda1bc419845678d72236a083c2e1020d0cc647f833112b10cd619a88068a971adc380907313560154884452199023f921a7c2dd103a0d3a276c56f0ded0fee2b3838a875301cc11d43478d460b5434d82ad09da002a142c1170a41088655882d5034a0c4435186270b0a055c40c8876834b1adc2a540a788420b5435185b3065e43ec156800706b2002c4228323014e1ae4379819710de0ca419280bb057a044c11081f503020d1c0cd81a50ad20e4405c83fb050a2a541d4909908ea3dca1a3c99d114e2bc422f8977068d229e2b78fa7070206aa191c2bd2225067635c800b05aa1a8c192819706463d94317819b033a3d0c1bd4323800e0b5435c8325065243ec1ac80bb00160ab4110899d03ea0c8c578845f068e3dcc4bb819b07210d1e16a86a30ebe429c28b8444864715bc316871f1699065e16a86b906520c9487d83590176002c00382ad139e153c2638a9f05b60af43ec80a10056229a0a3c3231ebe0e2a053c32f108a108487d83590176002c4778887014e2e2408986030ab608c409b858502ae31240a38d16814f43ec0cb820f014e2de20cbd0fb06b2002c00382d50b6626741a381970abe1d5c81590270106404c81c858502ae117c2288c8e908b23bc800460b8c162112375c8ff0bf229aa210c4210dd523c655c83888dd723bc799442191de221c19887f4814f0d6c16e80a706de1adc6fb842085f71bac17d48ef8d6640c2379c377026a0c8a2b3c567115d1bae37986eb11c5171e82686b90b8d237e799810f1fa5236e1708f9e845304d40e6822916d9236677e845e91ab0a340f885d6919b1b741c848b58a9e14f408d83cf196522be81d90608c070d741bb8602895b1a5434c8798895712ac52984ad13a10f561ea8a6a890f121c53542ff85aa2afc17f48a7934a25da403c337114d152e80880f521a5128616e859a820f133c08342fb900e23f216dc54f098e0b5417d805105b6152c25083f71c2637ac22248878dd228b2053c36f014d21be1b78fc28a7b14f445a45458a8a4192435c8490e9d21363168e3c909300ac7f948098b66087c1b348078dda237a307c60f137920062bb886e8fd7220410f409b81363a223e3c57b1a9913761db84dc8ef70d9c87d8bfa8ecb00a44d3475d83aa252a0a7c6df029d0fce1f98e568e43387472f80228dff0b844c4459d898e16721a6cf370699071614d81c48ce7036c3bd45db85be201a03cd0a300f116f6512832c8a83156c1188da68a6b156c5cf452d8a820bb21f8c6a70d810d9e35d9001057a1ba41f886e906ce14d487d852d01d61aec84a86f1200216f447a898311de29422dec53506ce03ac37490950de2221c04185bd0faa1d747e245bd8d761d9473290128a6b43ec7e4452d87e214b40759095205a0edc08785bc8a5b03ac457893d120e24d41db8e9f0fa61ec42a283b70ce61f1a1b3c09d06cd0b1629a852d12b907fe35c8133099e39720f1c1330555041616e893b069d03ee06881e2815f1a3c2e4409da1f607fc16280af0b4e41d415c8d1f1d66020436d86cf07821adc2d3835d0d3e22ec44e80fb020a027484140af83fe1fac05745438d2a)) (q (ReplayFast.packedGroup 6 0x35d40078d6101ce30740748d2d00ba104c6b680b5014603f441a87a30f3e02943e0864500ea197c0a684f9094d03f60078d6101d234b40738c1d1ada123c20980c9017218fc1818d67014a1e8c25b80dd88c63c02052c413016a3bcc12d850d09f233cc0a684a6814734b46ba807b1ada104c339865b1ae5003e03d805d1ada123c20980c901722dc45b982b1052a198406e86730f461e843cf8d2d1d221c443e480a510f2039401a81c31aca34a460e806d19e600c46b580fd09da118c2358d67063e43546ff88bc801b00046b4805d1ae2104c6b680e301c23584696800d1ad601fc0078d75052a1984339400f801e35c2048c6651ae5003e6b580e301be30746b680b7001e00d41408b1a806b307447280351a95003e6b6848f08260324381870d1d4e1ea40b684bd0b9a19641da400d81c635846b6848f0826032400687030e1a3a9c3d4800f096e03741c98463111a35d2006c0e31ac235b42478413001a12ea007c4131ada038c6b080dd1aea123c06484bd0cb2037c60e87f30b9a0ed2006c0e11a5a037c02e8d6d091e104c06487a30f3e3bcc048800d10f2003c32f8d2907da13e40ca409181c6358406f8c1d1ada02e414a8d750122116c1c987f30b9a028a048c0e31ac20a546ba80df183a35b40488475163a359c47281b6800335c400083d71c3a35aa29fc15b1add10ce0c38d2887af35b424780b508661e8c3d08e9107d61c441eb8d6101c603a40738c871a5a307423380cd197e056c32f8d6f0a1e19221ebc4131ada2dc45b98293052a35946ba853f190e119c7bb8d4b03e216f46b380550ab23074072857b07ae34b22decf151506158c0c181d11a5115ee05c839b087a00b42058e090bb241722acc761049914fe6b680df183a35cc3738d4b050238a2219c4131ada032425b8467190e038c25d8d60800335b46b8848f0826000464380df01c603846b084bb183a015c6968d6d091e03243cf887902b6197c6948b1f1add0f9620984bb1ad900066b68d71091e104c064807b000233cc02c81c3086500066b68d71091e104c06480b9016e000469680e50c8e30746b0803107ca01ac386851d8f5212ee8b18d7287cb0f9460e406d983a00c402b807b1ada123c20980c9016e119c07d84b7145209bc3cf88e510f202945e38d2906963592000c07b1ada35c42478413016e01b427c84bb001a015c0008c1d01ce358428e8d6b01f609c613782711636352a28ec057183a20cc88a843f1ae61b2407588208977104c6b680c901721e7c25b846b08ce359c6b58b07106635bc21e815b183901b66b881b900f635b42478413019201b4219c7c90f3e14dc25b406d88262dc45b98057183a039c40a843f087a01b4405881704821eb41fb851d0a2e37fc0f144139ada104c6b784331ae510a62998cbe882710446b680b916e22dcc2098d73086e10a460e8d6701ce037c072804907362c1c7e38d61190e34b4205850f0a0a35c43328597037233cc02c84bb052a35d42ec88ba897735b4247807b019212ec29bc46308ce11646b54413882235b42018d6908261af46b345338306061c19ec33d1a5114863248cf289e7197c0a6850b136a32fa276c08703062f52253c649197d0f963b08d6087af033465f434395d22b9c37042f184120bc42dc432b8e363ce2178ce791e7109ce16982091cca09cc75287cb05620cbc3b983430711085e2f485ed094e22420b4c89d065501963478fdf02ee3f3c3668633078a3acc4d185c30402085c1d783cb02d222240328ee916f61ddc3cb871f0cca26dc20e84330f16203c7e387ef13f625f443d82f1127d05a61eb8073228a02dc0b443d78d1e1a1c38f82a7089a387423086fd0f2e128c20e86690bce178440d42a7804625dc185808f0ef106d60da874c82ef15bc1b1863321ba0f141b183d702ee253407b891a82ef025c1e2821907ca15bc34f83630c6609e40bb80c5054e310c27641778d3e05a4804837b02ed13962dd87b10ced1386005833921f637dc4dd8532872f0e5c2348471215e021a266c4eb145511563218454898b196c25c44ad843e2da4250c6150942181c7ff8904894323a43038920885b0d9c2164499898a15ec55a448b821607847ec4443935a1bb44d444218432084401644158d121a5c2de8f44881f151429f43e388ca306c1cb8b3a85ff0bfc515423981ce0e3a067c1ed019e08e489a43a7835e06ac07b911684a71b1c761408d8c1e1adc046409380aa013c744408d811a002c049808f0b660e9c1b3805504a50e9e1d383630c5e02342b686a113ea13d21d3c093011e2022046c0930b660e9c272811502360474350808d07c50e9e08e8093011e15b42d983a709de1a441b38737043d0e9e04985b3074e0f8e08e808f0fd60d9a1d3c6a102360454270811d012616cc046c64d0c9602321b4c6cd094102360478367043e21ac424872f188602344984165810209a2049c84d01262cdc31681650ada024c59b86a111760f0c23790b3034618620b2c71f1c4619c2049c62d0d421a4434c8093107208cc0b2852b06d1059684e816486d31a4435080b301020892154c2a910da286a1a3c1450292303a19bc3cb0031054e1e68152864718c47f042f785ee2c9478a430388d6378c1b442f78916119443442db8826195a154c86d0a6d06660cc8c95055219f40a88bfe855332544118bf0850b) (q (ReplayFast.packedGroup 6 0x3d45b88b730c420c5c16e82df05aa05a427c850f1aca04a409383931ad2029c69484eb00fa3aac1f68ef31dee0a6c7bf8d7480030004346800d1a5a003c64380df183a00240c1814d197e0b5402581ba8013003c64380e31ac200246b8800d1a5a35b42cb848f0826005c28e8744802f00246b8800d1a5a1e9c6b6400f801235c40068d2d1ada165c24784130192033425b87a50e861e9c0078cbf001a34b405a8532801f35b40048d71001a34b42cb848f0826032401c818b007e359c00787f7010d003e6b680b908c6119c7808d6a801b00246b88001017202d405b8859190e029465f800d0e6a003c13780171a5206fc0fe8265031203c40b7400f801a1c4c05a80b70172216464380e5183a00c46b680c915c20dac0448d6701ba35aa006c0a5197e02d405b80b910b2321c0728c1d001235c400084131de604ec0aa8cf31ade03fc590806d09f235a400690ef001d029607280e9001235c40c88d29037e2efc00080b5016e02e442c8c8700f6039460e803101d235846b680091ae2123c20980cb05260d246b2406d81fe143c590400f801e35aa01fc46b0fee2a0a004c00905c9005e00086970d1a1a6405b8b7104de0d32004c01701ca34b40048d690a1214646b7814519e500260048d6701be321c01e8d6d08d613e43df87890e2201b200bc0091ace35b460e80351ad200fc2858d6f1f46005c643403f89f200246b38d6d183a00d46b487bf0f121c4401b839508da02e405a80b70cbe2164643846b052900d6284851902bd00266b68009091a35a47e38519006a00fc07380e5071d00d66b68009091a35a428c8fc71ade00d401fc15f183900260048d6f0a1633cc7458001183a028c09d8cbf01f2014c27581e70245002600480010a4e00d460e831702bd00d629380010d1a1a6402480350a460e6c44e4035862e0002004c001017202dc6b28017190e002469680e510e630746b08293006a35bc01f81bd1a52055465f82dd15c500fe60e80311ac201ec20980c90ec23dc201acd65017202dc0048d2d10e635841498017190e039460e803100ae01ec27c800108260324284850b1ad233cc0e087251ee204ec3c888e5197e43bc0f980f9117a35aa004c1db001208e460e401781be038460e8d2d0013029429f4001802e35bc0048c1d0002321c070815b1a5900060048c1d002e35bc0008d6d016a00d46b3815f02aa3e8c65f8d690a32192201ac0cd0172000405b803f1a5a21cc0048c1d002e35bc6b680b516e22dcc0af8155197e192407a851b0a3214544b2874f006a35a2066c0011ada118c0db403f8012307400b853e801302d406f80e5190e34b400481830316061c19e8cbe8013037c6438d6d0012359c23580171ade0394696859901ce358420980c915061c643d48091097d00260048d6901ce358400084131ada02e45b88b73073610f486684090a2635cc2ef866504e1002606f8c87002e35bc0008d6d007e359c004846308ce44346b540099ada12340728d2d01be321c00b8d6f082602d43da87a30f423bcc38880cd197e01b400483ed09f213fc290406d81be321c07280fd1a5900fe0728d2d01be321c2098d6d019211ac01e87b50f461e8477987830e2243cc1dc803f010e33cc2698cbf03063ec200bcd6d0192005c6b480fb190e01b407380e51ac234b40b68d6708d600f46b9866505b61e8438880fc84e319bc4db416d9d1601b607d8c871ada005c6b4848d000202e405b8c1d02da34b44398d6104e201b214ac0b9016e21cc6b08d6d01921fc415a82db0f463bcc6f884f90f7d00d66b08d4b006a3adc7bb427188c6000407d8c871ada06de2338d6b08d644346b3416d83b6028a07ec0c9016a0334214808681f7000406f80e1014502962858a3c814734b42798c1c802f0004284801680eb1244262401785ca00066b680b9016a02dc6b8848f0002165c69680e510b203a460e8c871ac2005c036c4131ada03246b985590cca2e6200bc001001a35a405a80b7017235b46b885971a5a216429b8c86801b02d405b80b91ada35c42cb8d2d10b2321c0068d6b00ea02d405b80b91ada165c6968859190e03a46b08271016a02dc05c8d6d0b2e34b442c8c8701ca30740748d6108261fc40458712801b35b42cb8d2d01d2358405a80b70172216464380e5183a123c209839908ce00341b587130e1e3bcc3be90ef0ae6114a006c0b704e100066b68d71091e104c0008d69001a321c00b8d2d01ca03a460e8d610062003c6b5846700da03ec1598a28801f039460e803101d2003c6b6848f0826032405184b714521e8447287110fe209bc58e40a39ada02e403ac46308d601d2045ce910ab1005e03d805d1ada123c20980c90372022c3398ef7002e307407380911ac1022e0078d6d091e104c0518c1d01ce35841498d6507ca1e8c3d08ef307d61c440458d6b0732119c87784710a0234a4679834b06ad022e6b680c9016e02947bb8d4b03e22c6c7bf826f069610cc04540a588c611ac446839d1acd028e6b6848f0826032405c80170f4612dc231846708d635ac03acf011acd005e03381db082635b405a8b7116e63bcc0ad865f029a35bc65f80f50c9213e435c85070f7e161c6b3839300a613ac3a782fe801f01746b6848f082603246ba800f1ac203a40738d2d183a01d46b5839908ce12dc00b87a30f4202941f5845480eb) (ReplayFast.packedGroup 6 0x6546948189005e07240068039000235cc07580151ad600f42e785eb07aa0e04457401588ce140c00a85ff004100460048d2d00623d7c65f8c87032a34a40c481c9026e03b40078d67002210ec21e80431add004654388331ae200446b54031805e00246968381190e003c6b3802f006200ec0c18cbf0072159c27c80091a5a072446b82df007e0e6c03681691ade0124021c155183900fe6b980011ad210748768d6b05d222f4024823b183a15fc2e7803d8546128c058403b801234b40e48ab88063003c6b380530ace00bc64380091a5a2dcc6b980eb006200ac1cf83a1073a0e6c3af8d6b1ad200d470d8a2b08ce10746fe853d0786267a018c053070205a2017c001001e359c1028c1d005e10dc6b9402f805e060c6438001001e359c1028c1d0062358401d8d4b11ca0adc75b903e807700bc0c18c870002003c6b38205183a00c46b080d100aa00f46b5839d0ab21c14388808504de00ea01ec0091a5a00f467981c9190e00040078d67040a30742338bbf002900f60178183190e00040078d67040a30740188d6101a204ec65f80531ae62efc21b903f0e0a1c4415b8ba9010a352c6b5826f073a00ee0f8849d1e9100be6b08091005d00d607a84cc805f35cc000800f1ace081460e8d61190e03440048d2d143e00bc21b8559106e1c2c38687630f5216246b8848f0972020c15f402f882235840078d67190e01ec0048d2d0002307450f8031005e162421d80a703d206c40e580cb05263592017cc1d001234b46b7815f089205540178cbf1ae200d47af402181a2304c0434015806240fc382871101a21c1c043400f8002003c208842b00ee3072007cc87001e005460e802104de2b843898e91049a09e411d4021801234b4006846b01a20004010818315061c643d484b90cb20a741674021801234b40068c1d08d6034400080210f461e843d48e910e22093454180091a5a0e145b883811aca307402b807b16e62ae47ea81b10392263c694872502be062414d8cbf1aea16dc11d8ea902b20d7a010c4b90cb224b200ac00f183a3584643808b08d61c4c3d187f11eee058c1378d4b163a35d2007cc8708d600f400b801b008e01146a58cbf1ae616d400780211ac209047bb803b0e260054873402188d600f4010803f1ad21e0c21f83bd09aa35ba01fc0091a5a1c4c5418183031208b4694402188d600f40048d2d07ce0e5413f83bb0b9e1dfc4548ea71ae21efc28084f9164233ca006c491091e35d44548d70801300040048c1d001a33cc09c88ed197d005e0008dea801b35cc0068009183a008400b8d6c8043002460e80011ade05443f38cbe802f036c0ca84f9039e2c7c74586231ad2359c6b880a7082e1efc2cb8ef30f46458c41a84b71ac2196c2328d75096a35aa006c009183a00040068cbf02a235bc5528e8b1ace34a465f8185036601f47aa8d71001e104421f8d6d1ae635a405380db0b2e017401f8c870086005c09b81d51aca377c6b0858f1a960b8c2da82a8802f061427c87bf0f1a1d0c3d3400f800201da006c009183a00043f3400983b6019c0a6815b0cbe32fc6b780f5014635c4004800d0a1e04dc0ca81a5018634a451a91151ace35ac2b187491ad90036004806703b6056c6b780a3029a32fc32f80f501a635a400b8d29001a003c01084d309d6359c755839500d604840258c87030e18dc2358d6c80d70d6441f4021824a053c4e7400f83aa0304010811d001e156c35983248043075487280c101ea019c2668d671d56003c19286b30ab635a41ca80370306030c0608d291ae2034c0ed84d309d2008464381ab072e18dc1b18d6b08c61832010c1a3107d003e5b88b730a0e14446f28eca801b005c03381db02b635bc05180a71ad200240a68cbf0cbe03d4069800116e22dcc09b86b909f2141c853800d190e012c45c800f00424244266854f1ace3aac01b8a990f221c34035886b075100863dc8abc801f053465f81db00ce197c0ad8d6f0146002400b800d190e012c07a81370d7206ec091854f000d00365b98b7101ea04dc85385070d7234a40538d691ae2034c0188187001e003469480211579003e07a813709f2003a010cb7116e637fc3a788c50756359c1cb8d6a801b03d4033800d00420ab409140219ae213ac2a78eab10b500366b480f5099a003409081251ace0144269854f0d620e5431b885f08c61dea00bc06703b6056c6b780a3014e00240a68cbf0cbe034c0e78021190e005c0c18fe6802f065428384f9039e35a407a80670062005c6b58089099a00346b390ef08d22c02044c4f90d7235a45b88b73011237fc02885a5118a29f46b38eab04de14c454c4017832a141c35c81cf01ea2dc45b98efd0e9e005c044cabd107605e200bc19509f203d4007c4cd001a359c54c87890e222a0c6b6400980ce076c0ad8d6f014635c40dc814d197e197c07a80d300ae2dc45b9868d0d2e0024643807b00620c5c16e82df05aa13346b3800d001e35a40538089002e0d5c69440179ae206e40698187002d0226060828f0c423bdc27c8ef31531005e6b2803100ae01ec1328f7f04de35d4042829b1ea1003e28781951a52061c1cb8d6b222a3dfc2f4400d81ea13346b3842b1ad9002603381db02b635bc0518d710372053465f865f01a6015c00481d501820b7416f81db04ca09ec1c7400980961a5c34680a30cbe))))) (q (q (q (ReplayFast.packedGroup 6 0x39dc267813305c200a435c808f0d3e055440685670ef2010c0fc41558d3e006c09982e10052009c35c8155024a22641e990ff01320f743908a0c82ab006c267813305c200a401386b902aa43fc04c87650e422e320aac33b1df105461e883c1113a1a7c1ff85a701be10ba0a7c6c50721052e56c8adb0dc103f627c831d0aee03f20a1c12503ba39a41d3413f980e056c678412985922dea091c207076e0bbc3b6876f0fa2139208ec0b701720b3450041159f7e127a07fc93313ba27c44b540fd8ae621fa07cc027022a03e42be40fb847a109c1278243196d03c602a8a7c81db1bc404840e58dda0242071c2531a3d03860e5822881bf16bc49c40678d4a019a06ec3cd06c1036e605882c81b3086c2ee40d382be052a051c2d5064a0c9c0f780a31f7503461238a7c819b14b401840cb9f923cec4a340c987823b0a058c4c71169029e1b781fb0b8d02961b7807481470b5c1a986cd0d4637dc18d832121620d3a048c0851e762602042c6e9130500ee2aa90390aaa40042a78555007615ac2af8091010a251c0ee81570b0a20642fd40858a9e155401d80910a56293c04282e7142e113452b85850d56126480780a28123157c2b585550122023c79985fb067207743bc40918dda14ac226855f0a9e15541738a210b0a023c6e8900f0f76266447f81dd1c3a1dac7ed8f39040e298a01dc5550076404a045c10b110900ee2a785550076278c042808b0121028e16989808123251c2288a1714ae055c2c286ab09321f1c16986e513020dbc8078daa8117285c52b87c70672250c320822107a902162aa859f0b46438c521403b8a9e15543768a210a9e155404285730dda3ccc8138d4f0f761f3c87d8339128600ec100822114c61bac73240858ae61bb42aa808b204e1d5c2288d4f010a1ef47fa8a62811715cc37681e1021615540459027124e020c39d8d4e8117153c2aa86a10c5e0b241ad90c9204e16140b0845117961b82044c117023e17744fb408796820272042c62b066901f644b887d08a2219203dc051225d01d616e835480db2514320895880d71a9c43340678d521ab4510406186e63cd202ec3d5119e0fa445f40438d3e198a01fc1f1203d00f62508b4e8077001c00583390532438a01ccac30a3d00ce2c6828480633cec7e9402f8c16222a010c341094100460108567002e0044047877904aa050c4b484210d7207c41358e291f85008634f8df70b4e005c0f78011011e1de42a383ff07e9005e00a907102d641cc31583d1002e171409988b8802f005c00a816b0b5641cc0088021181227e43374021802a05ac83883d111720054839816b0d2a1a3c34f8a250d2e1a24099837d0659005e3618581013a1fd2008c015002241c41e887311bd5005636190008023011c6f586c30e624002007c0b705462462006c34b1dbd00265bd883102d500066b6800d03ba003c6b480091a5a000400881e9039233cc0e68d710a02071c694807d039635940d88e0d1446123402e800d16e6307420180d7027632fc0f58e7d0512118c0fd8d6110820a4c6ba8ef70caa3bcc0304011801e35a4246805d001a00246968b7116e6060c0cd81930342067c65f8d2901e2004460e840301ae04ec0aa803319e635bc0e48021002a359c1ca80171ae200bc6b2803107da13e406c83fb09ea156a018c07d0f123bcc5758ef715ba05c41478d750ac621642518d6a805f00cc1c0802f09f22efc236402f888e1d4a010c1bf1ae2005e2858584802b307403e8b7116e600541bd8ab71aca35841498bbf0fb90056000847b0506230a008c1dd0019003e00681dd001a00246968011197e066c0008def001a00246968011197e07ac73e8635183a003c0008b7116e6057c00a84771c1d005673e804b033607ac584858309d2200c4448aa2802330740078d670856035c0048d2d027605546798d6f0a1e2c840ca80291a5235cc0088aaf222a1f6c6b88d6b1aea158c2328f15164a01d2008c0091a5a307409d8cf3039205546b7850f001e359c0368b21002235cc0758b7116e6036400083fd0dfe177c4388d750cde2efc32d882b11f500460ca8d29085620cc54984431ad612946b88563136615dc17b400f801a00246968b7116e60e6c0078cbf027605546798d6f0a1e10ec7e381951066184c6b88d291ad6158c6b980eb086e39344d8400f83d639f423c847b1c1d00360048d2d16e22dcc0078d67002233cc00680c30396005c60e815f027632fc02984eb002a0e6c21d8b0705b2382420585050b4e0fbc82e84cc802b321c0048d2d001a071c69481cd1ae235a400b8403002233cc28080151ad6003c6b38c1d02be04ec65f84eb0186079451c8460802f003c6b38001040900562338456801b0044679802f001e359c64380091a5a00546b7815f027e307465f8ecf1ae6104421e800d07023592006cd6909fe003402c80d100f6070400b8d71115235d42e78add1de6096a00bcd6901a201ec2c88017096a35ac2339130802f35d42e7865b0389005601780091a5a00446798b710002003c6b38e8b183a04ec65f838116e607a4240829d04fa0592008c02f0062005c60e80210022100c6b480091a5a3d7c65f8c87032a34a40c481c9001a00e40008d7301d600546b5803d0b9e17ac41589c8802f002469681c9026e006c00b4021882200446b480091a5a00c47af8cbf190e) (ReplayFast.packedGroup 6 0x1d436686d109de143c049801d1422026a049c68f011e05843bc871f061e3c641b2407580ca1ae41ad84c70d4201d4430807f9bca026a03ac065026a04cc1ad807515620484025828d157208ba03ac6b9061e0c3403a406586b6023c08d816100ca2b5403ec81f0ef101961ad8161098e3c24287804300061ae43508065012e23644e287510f0e044c38f40658ada04cc02186b9011e0d6c26386a1051a01947f7836904c6405a032c29d06ae1dd40d583870ef1010e03280430c6601f409982450b9501f61ad800300ca3b4c03f83dd00fa139c113407d9e46010e00180651da601fc2d484c70086024c03e84210d720b2c06d8106812716fc2a1407d80fa01fc00180651da60d6c46883dd09d2089a03fc07d0006019476984c700861ae41ad86a104ea0f342a7872700fe234472e859d1096073420a838c80ff0f343938275153e000c0328ed30b56131c02186330d720d6c6fb80a5013501f600180651da616ac26380430b521a8437981e280cb01f43688ee30d1e3f7403286cd1c42000c27c8e7700fe117c22e802b018a09b203fc6cd004601fc77c86271dbd01fe047877900460c2c3ad879504161ddc148830d0e9601fc3a380ef06fe06d4788872b1dce12543c2881880fb1b44771868f1fba0194001808f098e1a8427783c72096008c03e8f0f104e0c342038ed5109501f604784c70d423c3c011868f104e0c34402407381320482002cde50b61000e00280030d2e2172002c00500060b8416f82dd05aa01f4039854f13fe1c9c070812080fb001400182e105be0b7416a84c70aa203847858b6080e7001400182e105aa1a4c35c808f098e1a8403e8cb310d60d9c049800500fa1a4c1ad856d12aa01cc0af82df05ba0c242bc820d095602fa049c00500fa0b5403982df05c2131c0018cb3023600b435086930d7221ac16e808f080a0d941b385790956124c3278dca800b000c17082df05ba0b54049800480fb0b7c16e82d5098e01f411180e1139a137c03e82d505ba16343fe800300e6023c09f85f506120c14594820d0956057203ec2dd05c2000c16a817f00e60b7c1ad84c70ef6025427a81212066026c025845f0c5e08342558d431b8a34ac648818700f9025616e82df06b61b6c744827b00e60b7c16e835b1cd9024e04a8f7d005a04841d18484800b000c03982e105be0b7416a84c7012a3df409081631251000e03982e105be1a4c0498003005a09141e1839b077e3ba471082df05ba0b5404788490af20d9c00284ab041a0c2405f415f8e6e001604789bf011e05b400240038d72000c263809305be0b84016839b0a460c2418c82d5077e057c047816f109239dc472841b116d05be35c8003098e024c16f82e1005a0e6c291830906320b541df815f011e21248a1841b047622da0afc2e10d260912001c6a10d260d6c27380930a9e154403984eb035e0b7c17082dd02fe000c37082df05aa396a001ce89058618d43bd8002812701cc17082df05ba0d6c04a805300aa0f3c027809301c20b0c36d8551035e1dec0bf80038956000c427407380e618bc0b7407385ba0b7c039815f012b0d6c2638635012a0aec0288e8882db3ef47b7861f09a1057e03982dd05be03842a8900081c30d6c26389490db615b40498b6110c6026a002c0050c9e13f2039c69305ba01cc56a8a230fc501ce0b882df05c200b416a835b0db601cc0908e0d02be0e94070858b1ef101ce317817102da3884349835b10c20b7c04780b100e60a1c1b38157841a055a039c2df0db6079c05880730d260d6c0f281711c420b8401682dd0d2e1ae404784c70d420e24545831506ea031c7778e5d08020eb427581ad051630244df88c082e30b54710816d05be0b84016869306b621840478307070e37b4424836702de18bc604860082df0b7434986b9098e1a8456a8a230ee905b631982e105be3d3c01641698d421b8427482f482cb2ee409f416385c20b74115906303010586774883d00e5057e09a83170612201a07fc0ff10c905661df89fe82af12ac6d1415586ce0b248a184ab188e33446d18387029a350a09fc9b1125e257c4dc848b10bd044e2da8910802b026408381d30b16026408381d3002a3f3c17080270d72031425484a502fa07fc79d82cb0ac2099c3e2904509ce1c247a940158d72133c09989ed002a154c04c810703a60b84013817d06de0cb4152889b04cd005604c86b9099e04cc87f806f087a00541ba8133004e08dc2b3837f0331005635c84cf026601bc87f82e1004e0cb48478237053e19bc00a4099813204cc35c813f21fe10f400d8027099e01bc170811302aa04941e6822282ab023c35182f902ad044e87d809902661ae409f90ff087a133c03789ed024a1a841e681330d7243fc70f815513421b3c338811282af1de41554155899e04cc014801b004e1c842a381e306fa105209fc0990a9e049487d80990a9e0494351855308821ae4267813313da0b84014801b011e0be4406856716d61de40088ddb0152076453e813f0cde400209fcab91039026609980290036009c35c815505b23d4c33390ff01321c8400d8e770d4204cc35c90ff022e15ac3c78157099e0b842f2832d06fe04cc35c82e10d4243fc267856b0f1e179419685df003639dc0ab837d0cde04fc70f820c827f0f841a3813e82af133c170808f0ace1de42f241558036)) (q (ReplayFast.packedGroup 6 0x10442d9808f1b4e10ec21f8d911862116c01b80d71b3e1bbc1f1408d90ba38da044c6b905aa1a8c05580d0810b4404180407f876e081c04781230cf219ec2dd8feb09b901f64a08a0f12fe38644fe4075a1260492037c0eb021901ae1ad80bb03ba0d6c03582c71bd600742eb838a80d70d6c466828c80cb0c8c04e406186ba03041b9817500c206a40d586e317ad016602c83cd00ca084c10d803b041d0196450817280b3022480040558bf22e02028c93310a2020c482404980921ba402486f11051013e4dd80251635012e101871c80933cec41786ed104900e61a990fb055a0ce41b784e10d72028a019c0390d761d5c04780490dd200cc35d86f12002023452640498066250c7e4826f041212bc37882d301020242019c6e9007209bc35d803301021d5a019c0330a720124075808f0d761bc4799808514320824035404984de16cc87d82ad1f5d00ce13785b30d7603ac02480332001012601c86bb0eae09bc040835d01d61aec7e486f1010a09cc80940398de21ba4075808f04de16cc35d88e32002294473787d10ffe00e4019804182560fc450c40398de21ba447180eb14a239bc3ea87710b461aec800808f04de16cc065821f218a0ccc3bd80910222400c7e94033a1f60ce4889819c804b0dc45118f34802b331409d8d00800b279437489e28007131c0018043000a005454f854f004a0efc019845f00461ae401c8e6113d900e602a86b9011e01d418682488067001435080030086005401286b9098e37fc2a787e900de04cc02a83bf1c021c5409a858a804b153c35c84c70d4232b44ff86d100a237fc012873307ee00e470988d3088900962a784c70d4201bc38a8b8f026604d4700858a802b00140218e210d72131c3508015004a15b44e680070066239a012c015000a010c7108007004a00ce1b2802a804b001402180030d72131c3508ed30fd2164c012402b8b1a1c7a012c0050086000c35c84c70d4213d436888490e6500560028e2100061ae4047835b098e1a8400a8dff004a00ac00d821500aa014402389cd009a2d8465986db014a05fc01981650bea126c287832d06fa2352019c2c911aa2ca45118f168057001c26386a1002a010c35c88e700090096263801500061a840548e211102400200ac00500861ae404784c70d1e1b4400a858d0ef200ac2f680251b7613d2015c08f000a131c36880430b1a1de40158dbb061635e427a402b800a0054021803300561a3c36686b91efe17c2019c4c7008200cc012c68f0d72023c05c80250ef217b4185830f04a10106368868f0d72023c26384f5006602e484287791b7617b2019c6b9011e310c2308ed51326163403e4015800a023c20284071c3a310c2c6877906160a0430b4005802a010c00186b9098e1a8401980411da601240ac800480931a8402086b9002a000c263803300863b4c87d85931bca02c2020d0fb002a153c54f80030d72023c26386cf0d1e1b444c384ef1292412c03980230f860ddc72e87e700e900ce00a854f153e000c35c808f098e1a8403783ff0e2a00cc34789872112209c03e8e710fcd00ce00a854f098e01bc0998a9f00061ae41ad86a1171e1d6401980b10b363f9c4a490230db601fa019c9ff079e00b200ac0431c42000c26386a10082012400a8cb31efa13d436d86d10ef6023c01982bd02ad00ce3ac86b911b21dec047835b0066012c0528b79041a12ac0aa8dc5181210b2025c0a9061e220410684ab067d0056024804100863884001808f098e1a8435e804b046600541b3804f0152220410684ab067e0c3c6d1404f8d9a2de427840158092012c11986bd06b6000c02083010086388426386a10ad618d415d846f005a04cc02c804f06161d0404b8023002a07da02cc08f06b61de4430404b80921af42e680431c42000c02086b9011e131c350879d009615ac15d80590ef2159c44a40598c6a1ae415e84f106f20db444a404f8e5e0a34278838280970d9c1ef804f017a083425581551afa356c6c380cf1921003635c8133020e0034196404986b6012c430804100863884024404b80823884263805909ea1b44025859480b301040218e2100060164024c3650091016635c86a108323b4a024c35b098e1b3c368871f09ea01240b0404b8086000c35c84c70d423b4c20c804b15860012025c0031da6010402186b906b6131c35084f509361b6c0b0801f000901060208e210c5e4002020c04300061ae41ad84c70d420194020801d003e012c7448f031fde16c402c85e50bae0cb202cc041003a0d6c0258f0300ca1ae402c4041808201941ad8161012638842ca835b02d1016626386a11e7a148a020c06506b6058404980431c42131c27c86cd0da21d443c3874b09de010402c809500560e4c7448f2f162a1c8c77f80f30e521be40f68acb0eb502560478779098e025404c8dfb00460c2c2ea8f730cda13c204cc74b011e1de435c84c70a4a3c1c40c8e1d0386008c773830b1ee61dda04ac74b011e1de435c84f90b9a02542928e1d00460c2c793875b1ee61c8c0f6877705221cb204ac68f0d7214246fd8023061632042f8409380061ae426384eb0a46212c1cd84a5219a024c76a8c428127131c3508ed30b361ce404c406586b6000c35c808f098e1a84099806509d6014c0b0807512ca3794016407580fa0e744d24065808638841ad84c700ca) (ReplayFast.packedGroup 6 0x4164167808b001e17ca016c0550059018e34f86a31166087a016c0630cfe029409a802d0d061a74350906f0bda101c287853b17b2211c04640a580c600b433f868506520df4881409b8d3e026c53d8a81150a36ec2fb409b8d3e02545778b2d027636ec56640958d3e1a84351814d02822b1408a8af280af015c57d406380c60e1c18780951686026658580978dae1b6436a814102722a8447c8342812b018c18783870d3e1a7435180eb226e0b2410f84a1165a2bcc0a08139150a23e45684063805a1b5c34f86830db21a7435086d50d462e8c075803d05920b1c455820d0e2e0ffc806810f029604947fb860300c602cc0a18966807b1a7c34e86a3043e00f2049ca7702822b32046c69f0d061a74837820c80df2e6c087814a806b1a7435086a3161601bc562402d805a1a7c34e85f3006a00b403d408b8d3e1a7435184ac80f71a74327849317c9015e54681411669015634e86a3066100d601680eb0c9e2f94534869f0d3a1a8c01a86410c7229844ab80410ff21f3402a861c806b1a74537402d805a0b24711801d1f9900b634e86a306621a7c164821f00f6196436b867f0d0a1a8404583d509422a145a48b4f00ae0e1c1be8b2d065a2d4c0a6815b02660a5c5688b63006a4244285850f16ae42cc5b28b59076600b42e98bd081170b24351869f043e03ac5b482c90d3e1a8c1a0407b8f26232c14f86a10d4608dc047801d004e049c03d8a8d061e0e1c53d85f7150101ee04580eb00f5022e04782c90d3e1a7435184a1169e2b440a6813b070e0c3c577407b811e2e8c1878387083d01c679d859480cb022c065405b834e01ec31880870ad604641e9805a80933ce4048402b81fa0c742ba88748047032c48e832b0121004e01186b7009a004a011c1290bf9004e02486bb002614a401586310b4e023404780410ff21da40768f39040217241d7804905ce008c0bb854b00261eac03286ef122e244a032c203099500ae009808d00821fe43d58769011e02741008f39005625844b18e2f075e02741008f390e0201c2015c08d011e01043fc8769013a080479c8023002601243d586bb00321bbc4b9897b1c6226da011c0130092023402087f90f561da4075808f004602741008f39058a00ac175867b205a0bb426b83b110a500ae4b082ed10a9008e00980490d7614a435d8023040241cc0158013141100ae31885a7004608042e483af011a01043fc87ab01d6023c17686af09ad008e0098049011a023c02087f90ed23ce416282e70f5603ac35d82eb05e619ec37787fb0e0220442ab8585075e373426b89708027012404682e70b4e021c00980230a9601043fc87690402023c1798f390dde042c42b4023811a023c02087f90ed2169c04382010d3e1adc108856900461b4482a869a8047169c04382110402012404680410ff21da4075856900560192009c56d0d76012404980190b4e021c108808d011e01043fc876904021adc3ff875501d615a4032801300460ac413082fa8047169c04a8eb11596008c7c187ec812b3ba438f40658b4e1a7c35b808f0cd6019434d409380920234173854b0b4e021c04780410ff21da41008f390dde265a032c69905a23a8427a4049811a169c02087f90ed2023c024806504023ce407640498d6e0124026c36f06a20132024c12b01d61adc31980e30e3e169c064804921d2005434f88bb102637d418980eb0d76156c271408d9f92017e00383390029013671b8104809308647ef809c80831aec80080410d72012437482bd009a149c35d86f1123e00cc37a869f0a9a103c2ca84c71cce240a026c6bb0de203ac04786e9057a247c01986f500921b043528a4d1d5241ca020c6f101d6023c374804080931bc437786e914aa1ba4024812b0d76023c2a685450b2a000c54f88f5009e0d9a024c6f101d6023c37486bb0d821a9c3528a19149a029c19c80cb0092000c01888df0ce9012637886bb123e0204019804f20e61bd201bc6e9121500b60248672802b00dc2d3808d10ba024c2e18e990dba1b6c3678f67002a03ac7f4869f0d6e023c04a8233046a0c4402f83fd07f211640168097062a0c6c1bb80c7009a210c794813d03ce076c46e80fe809b417417e890c805b0fe4026902f005a04b406a821c812f1b7411f838b131e03a47cc405f8b4e017a04ac5a7011a3d9c2e186b71e4217a41fe82af0ca60a8411f40938b4e023435b885d2099023635b8e4d07820f4444e86b70d3e169c04680df006e023c363877902a22e342e0857101260f342ad408d811e1adc01b86c70ef20f041e8889d171a05442d3869f0876024c0ef8798806f169c34f86b702d641d468f82b907821b3c45d8037087610f404988830466085a01bc5a71d6638dc78c40158b4e00dc78c80151d6638da00ac5a7002a00de0478037011a3fa422c8d9f1b46178c1fe85a7012a10ec21f8f671b22119474c88c7012e2efa04ac095011e0f346d386c907fe08c204bc2a10ca50256047808d0bc60ffc1fc8ba50b4e1a7c35b90750896011c44e8798811b023c35b8f6b0c120fe42d385e9011a10ec21e8094811b169c04640958b4e2e9434f844b07a222ec4418093820241740564037806e169c03280159e32017c04783111862170400885db079a023c5d285a70d3e1adc5c685ad011e2e94080905d002900de008808f1fd20ff41fc8da30256))) (q (q (ReplayFast.packedGroup 6 0x14e0168053195900b604784c7215a13d437a83af010e035c065802d0b3e3ccc10485bb0faa1dc404980650dda00da065c0cb1e661bd404780d481af021c85684c709ea0ebc37a808f00aa032c79980d58dda082400480d481971bd404780cb0122082416980d58fca404a043d0ad010b000c885400f8d72000c26382d5000e18942a789ff0da2003c0424017802e006202ac89b010101260c6818f0092020c02a404196fa042c05440378082042c01b406b810e1bb4035407180e20bea068cd9d1856056c0a48d311ebe33f2067d01500ae15cc02d402d8d7200b2038c60500e101ce308807080c7018c005405380a601ca066c659200103260478258806b0d4401a40c7811e431202cc3f300b1011e0238248818b001c2a540c38b4e1adc01640c180aa2df448785a105e102fe228802e8073029401c848b04bd02c62fc852e80c302f432080b100da0964051400980120182015c0090055008e004802280cb002403240518012014202cc00900b100ee004803a80db0024036405d8012017205ec00907a902e60048486816b002437540b3801212aa058c0090a9102b600489f28157002450b40a980122192053c0091255029600488e08147002447f409d8012245204dc009123902660048926810f0024529406b801229ca02fc0091331016e0048a2080af002452b4055801225aa024c0091211010e0048974808300244ac4039801222c201bc009113d00ce047848a805b1b3416e806a80530d6487d800b2226051a009c24b185d00260758033005200b42d38013010e010c02f890d0bfa1c0486d80090e3e0912016c887006600a40168055032e080402087f90ed201240198029005a15b435d86cd025d00b6016803700821fe43b48033110e00e404e8201009100e6452802900b600ca016c6bb113600b201bc0290066001c19c800b0bfa438c0088298805b00a4019803905ba0d44811836f1c6e3f9c1968689010e24340f8827680531aec01690008037009c00d80290ded00b601980eb110e1aec0168007067200442a0402d80660af402087f90ed226f44438fc9006e4314016808101d900b615e80eb110e00b201bcfc900660af40758887006e00b604c802d00ad026615e80410ff21da4443809d0402013c024c6f1009100de15e80410ff21da444386bb003202044bc809d04023ce401b40338d7600cc37a40498092032a019c5fd057a00ca01ad0fb055a00d2019c6e9013200cc492409980821fe43e680eb0b66399410090fb0681025e08d8cb280af015c038406980d201c204ac62d00dd024e10482f2801f003c078408d801e0892045c00f06f101f6007890280f7003c53e4079801e379203ac00f1bfd01be00786e080d7003c34d406192b20b4c4cc4045808a01841e489df0a550116022900080c301140ee855f200101161e484f71cb21324030804503ba37ac803847e80c70b5419c81a480c30f242aa844a80af1aec79980cd1fa101560a98006807b0f1c1ec889c806b0ce401c836f0d6e028a017cf3b20d100b631585811fd20f2c1e2879b08e500ae02c8006801f44dc4a8802b001e1a7c34e86a322862a8410680eb0592087c2508a84805700b4007802b10661b5c36a8035005e120a01ac00f0d3e1a841ed80348057003c038802d0d3a1a840158bc5084617ba015c6a1001e01c4016869d087210940154035801e01c4016869d0d4214a42ae8bb708622f62017c96d08f900ae2ae8bc0801f003c1c3869d0d460cc401686a1046214d2007c02b001e03ac5a18099005a1b5c36c86d5026e192400d83431c460534550402b8d42003c351802d0dae1b6436a802f01d62d0c01a8125068602640e781d7164e2f7c0c2802a806b1a8c0758b430dae1b6435080352126073c04c403581d62d0c0988098805f030c060867f0d0a00ba007c67f0d0a00d406080c3001e00be1c383810c8e0c9a007c0350d3a1a8c19886d70d3e1b64350800f0592087c01e84a1005e2a142278143074e0434568402f965a1a8c36b86d90d42053404a8ad1039e04c403a400f806a01bc34e80630d460cc436c800f005e01ac1c581d500ad00be34f869d0d421c5c35188ab021e17cc01686d70d0a1b641be802f220601e40a181250136018402a8f3f0ede1ec403d8aef1502095c0a4807c80f71a7408780551e7e1dbc3d8869f00f629ec12b815b00fb23a446785b509b501ee34e86a1028a05042ad8a9a80f31a7c34e86a10e2e1a8c455810f005a2b3456281450ab62b92017c69d0d461a7c35087171156043c36b867f0db20c3c0e78131020a424c35f8125005e2b240b3807c80df1a7435186d70db21a8436a8b43012e2c2c0e78131212604940868342806b1a74031869f0d4600d425082c90582031c03785f300f501be031802d0d3a1a841fe87d6806b1a7435183310dae1a7c36c86a10daa02341648035070e2e8c5a788ab0e2e3efc03740358d3a00b435082310d3a018c01686d70d3e1b6434086a10daa1a8c04580791f7e234c5cd8ed7026e00d40868092811700b434e86a10115023634e86a3005a1a7c350821f0462022e2ad8b6280c71a743518331005a1a7c05a80b901ce03a41638063011600f42508b2d150a02540a6864915a1022e351869f068203ac5b440558d3e1a7435189851256081c458402f8d3e1a74017400f8d3e1a0c33f869d131e) (ReplayFast.packedGroup 5 0x14bc10182f30ede1ec401788a30012006411840098eae01ac7e9800100223ccc19782bd221614bc10182f30ece00243768091005600ba004c00900ae385c017401595a6050c3a8400180d60af40008ea900d60af4000804f00d60af40008011043e02041ae80130402023c05d87790d6a00bc32882b10046005404e832b0085005670b86ed0011004e0088f3280030044799852f00d60af4000820322150006047806b16a20004009835d0ade0252009c08f00223f4c69989d88003004c047806b092e005431590731d8e00bc05e8d5509f6404c05680cf0aca17440004015892e3f4c29780110dea237c03f40138a5e023c008806b0026237c65d4013811e0af4084910b1fa6125c03f86f5002e02844ed8756802343ec0358339002208c4008800b02120af4016803101360294055801309821bd4889801509b100b680c80110016042415e86ed0132028c02d801316fe1bd488980158f5e1f4470580630179004e00380110016023c1ac862b0426036400a80f509f6156c05d85410026034a008c011011e0d6400382bd21f6002c15682d522261ae405d8e4b06521de40fa8075011241bc28b811d129d0046008800680571dcc0b38344804f12c487d40259a3e3b0c10083af0f65007619b884d1ecd006e02580c680330154464400d857a442a002c0e500bd000e71080050006131c006801d079a0f4c1e386bd004a0064756801b08be0a9a00dc0050c560f1c35c84c7007a223c5c680270266006c06e84e709f6022c196402587a60f340598797004a030c0464025816602f40388c4700d2271a00ec01d001a001401586b90006131c012802d008e1b6c36e84f5024203e403e4047898e000c35c80050056003400e80250b9500b636780ae804b243410e812100ea1b4427a401d8e4e1bec002400d800a131c1ec80970019003e00e826a801b000c00e802504d5001635c8003098e0014003800f1396047c08b90fb011e01ec6fc80470ef100167108005098e00b436886b900f10016001821f000a00b42b68003004a05fc07b800c804b2f340128266801b00b42b6800503a2000c02881c7020605ec71b800c80a31b7c8334005805a15ac001856d0dbe001477d8489013e02843ab814f0a5e3ccc08580fa80832df40208092800b00b42b68757010a1bd400282091e650016016856b000615b401786df22161bd40029021011e029c048803383c2042c0248e43012500160b38c7500a2020c0198004805b388437a8053005a000c084808f2216019439383af202639ec79940658dea023c0328f3280a7014c00186f5005a04240478f3322160196049876d0fa214bc0398e6f2025)) (q (ReplayFast.packedGroup 4 0x8437a901300aa00342978f33011e001406382d30eda1f9400d87e108d22c62005c00900020af486d80030189002644d800b00124004315816b0b56407a005d00100120004003800b07b23d22005c62b007e41c2004d00100020af48098007043e008400180bd00ce1bd4004801f00160d9473b8c1900d2028c02e86410965002e15e9013011e001c01080bd0dea168400885b90faa1dc400580130c8201b403082f300aa00da009c6f50b42001c01085b90f961f7c723802e8023004c05e4009857a001c10f8021017a1bd40048011002717e421a80b48023023c15e80bd0b42001c2dc87d50ee2002c0008045202600bc22f84511ab1002e0008045121e030402a80408013404c05e800100060d942068d5700ba02e403486411832357c7828076800f0004001800706b2011402c86f521f6002c19c80351712080444d8027133a02f42d0802901761d74017845f0162404c084808f0002011400185b90fa600ec39f8c0501a2012405f80a8800303347e98013021e0044799806b00020cbc15e852f22163f4c10182f30eda1dbc3f087b12026002424b807f0dea18ac01784c30f6e1144012840f0c5202f2004c06b057a0024008910b0a5e080c1ae862d003a15bc10f801500dd00260088f590eae01ac0088f331fa60af48858001065e) (q (ReplayFast.packedGroup 2 0x1cc79980c90009000e003800b00020af4010801100121bd40068003011e1adc00782b1009a008c7998757006600ba007c0090d6e000415e8003009a0af400880070016008410f808f0026003c01780010006033c2c28f331aba354460b825d0071003e0078dea80270af405b82688023125c15e80070016) (ReplayFast.packedGroup 0 0x3cec8008009000e0004001863d008a400c80986f50a5e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32062 : (runProg 6 (evenMask 217) (s32062,get4 s32062 0) p32062).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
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
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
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
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h64 h76 h84 h85 h91 h96 h104 h109 h112 h116 h117 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u21 := (R u85 Z1023 85)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u69 := (R u85 (R u71 (R u65 Z232 65) 71) 85)
  have good : Claims4 f s32062 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3864,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z864,(R Z5772 u112 112),Z864,Z864⟩,⟨Z1802,Z6751,Z1802,Z1802⟩,Z2674⟩,⟨⟨Z247,(R (R Z5038 u112 112) u117 117),Z247,Z247⟩,⟨(R u85 Z1108 85),Z5970,(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R Z1973 u104 104),Z6942,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u121 Z2950 121)⟩,⟨⟨(R u65 Z428 65),Z5198,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1339,Z6208,Z1339,Z1339⟩,⟨Z2207,(R Z7255 u116 116),Z2207,Z2207⟩,Z3328⟩,⟨⟨(R (R Z651 u69 69) u109 109),(R Z5570 u112 112),(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,⟨(R u96 Z1640 96),Z6440,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2426,(R Z7695 u116 116),Z2426,Z2426⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4665 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z913 u84 84),(R Z5816 u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1826,(R Z6816 u116 116),Z1826,Z1826⟩,Z2692⟩,⟨⟨(R Z298 u69 69),(R (R Z5066 u84 84) u112 112),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u71 Z1163 71),(R Z6022 u116 116),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2018 71),Z7050,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R Z487 u76 76),Z5301,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u91 Z1387 91),Z6272,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2238,(R Z7302 u104 104),Z2238,Z2238⟩,Z3386⟩,⟨⟨Z693,(R Z5665 u112 112),Z693,Z693⟩,⟨(R u65 Z1695 65),Z6560,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2509 57),(R Z7759 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4916 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z975,(R Z5838 u112 112),Z975,Z975⟩,⟨Z1859,(R Z6869 u104 104),Z1859,Z1859⟩,Z2836⟩,⟨⟨(R u71 Z330 71),(R (R Z5137 u84 84) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u96 Z1210 96),Z6092,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u57 Z2086 57),Z7133,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z3095 u58 58)⟩,⟨⟨(R u12 Z551 12),(R Z5395 u109 109),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1447,Z6340,Z1447,Z1447⟩,⟨Z2256,(R Z7479 u104 104),Z2256,Z2256⟩,Z3458⟩,⟨⟨(R u7 Z722 7),Z5696,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1741,Z6638,Z1741,Z1741⟩,⟨Z2605,(R (R Z7825 u104 104) u116 116),Z2605,Z2605⟩,Z3750⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5001 u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z996,(R Z5861 u127 127),Z996,Z996⟩,⟨(R (R (R Z1923 u69 69) u109 109) u117 117),Z6895,(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R (R Z1923 u69 69) u109 109) u117 117)⟩,Z2888⟩,⟨⟨(R u71 Z362 71),(R (R Z5176 u84 84) u112 112),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6148,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2166,Z7191,Z2166,Z2166⟩,(R (R u126 Z3210 126) u128 128)⟩,⟨⟨Z599,Z5532,Z599,Z599⟩,⟨(R u126 Z1545 126),(R Z6384 u104 104),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2294 u76 76) u112 112),Z7578,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,Z3547⟩,⟨⟨(R u12 Z771 12),(R Z5733 u112 112),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1762,(R Z6704 u116 116),Z1762,Z1762⟩,Z2657,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3881,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z882,(R Z5787 u127 127),Z882,Z882⟩,⟨Z1813,Z6764,Z1813,Z1813⟩,Z2678⟩,⟨⟨Z270,(R Z5043 u117 117),Z270,Z270⟩,⟨Z1118,Z5980,Z1118,Z1118⟩,⟨Z1977,Z6993,Z1977,Z1977⟩,(R u121 Z2955 121)⟩,⟨⟨Z440,Z5233,Z440,Z440⟩,⟨(R u91 Z1370 91),Z6224,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2220,Z7262,Z2220,Z2220⟩,Z3355⟩,⟨⟨Z657,Z5578,Z657,Z657⟩,⟨(R (R u96 Z1654 96) u128 128),Z6500,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R (R (R Z2450 u109 109) u112 112) u127 127),Z7727,(R (R (R Z2450 u109 109) u112 112) u127 127),(R (R (R Z2450 u109 109) u112 112) u127 127)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4671 u112 112) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z938 u27 27),(R (R Z5820 u109 109) u112 112),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1830,Z6841,Z1830,Z1830⟩,(R (R Z2745 u21 21) u61 61)⟩,⟨⟨(R u7 Z312 7),(R Z5082 u84 84),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u85 (R u71 Z1171 71) 85),Z6032,(R u85 (R u71 Z1171 71) 85),(R u85 (R u71 Z1171 71) 85)⟩,⟨(R u71 Z2023 71),Z7064,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z3029 57)⟩,⟨⟨(R Z492 u76 76),Z5337,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u91 Z1391 91),(R Z6288 u116 116),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2243,Z7322,Z2243,Z2243⟩,Z3424⟩,⟨⟨Z701,(R Z5673 u112 112),Z701,Z701⟩,⟨(R u65 Z1703 65),Z6572,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2541 121),(R Z7768 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4921,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z979,(R Z5844 u112 112),Z979,Z979⟩,⟨(R (R Z1869 u104 104) u116 116),Z6878,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,Z2850⟩,⟨⟨Z334,(R (R Z5147 u84 84) u127 127),Z334,Z334⟩,⟨(R u96 Z1223 96),Z6106,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u121 Z2117 121),(R Z7158 u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R Z3121 u116 116)⟩,⟨⟨(R u12 Z555 12),(R (R Z5402 u112 112) u127 127),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u85 Z1484 85),Z6350,(R u85 Z1484 85),(R u85 Z1484 85)⟩,⟨(R u12 Z2260 12),Z7490,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3491⟩,⟨⟨(R u71 Z736 71),Z5700,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1749,(R Z6656 u104 104),Z1749,Z1749⟩,⟨Z2611,(R (R Z7844 u104 104) u116 116),Z2611,Z2611⟩,Z3763⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z5017 u117 117),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R (R u85 (R Z1073 u69 69) 85) u117 117),(R Z5867 u127 127),(R (R u85 (R Z1073 u69 69) 85) u117 117),(R (R u85 (R Z1073 u69 69) 85) u117 117)⟩,⟨Z1931,(R Z6899 u116 116),Z1931,Z1931⟩,(R (R (R Z2925 u104 104) u116 116) u128 128)⟩,⟨⟨(R u71 Z368 71),(R Z5181 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1302,(R Z6164 u116 116),Z1302,Z1302⟩,⟨Z2175,Z7196,Z2175,Z2175⟩,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨Z612,Z5539,Z612,Z612⟩,⟨Z1569,(R Z6394 u116 116),Z1569,Z1569⟩,⟨(R (R Z2320 u46 46) u61 61),Z7590,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3564⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R (R Z5749 u117 117) u127 127),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1773,Z6713,Z1773,Z1773⟩,(R Z2661 u116 116),Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4177 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z897,(R (R Z5795 u109 109) u127 127),Z897,Z897⟩,⟨Z1818,Z6793,Z1818,Z1818⟩,Z2682⟩,⟨⟨Z289,Z5048,Z289,Z289⟩,⟨(R u7 Z1135 7),Z5996,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1987 7),(R (R Z7029 u104 104) u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2959 121)⟩,⟨⟨Z459,Z5266,Z459,Z459⟩,⟨(R u91 Z1376 91),Z6236,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2225,(R Z7281 u116 116),Z2225,Z2225⟩,Z3373⟩,⟨⟨Z679,(R Z5582 u117 117),Z679,Z679⟩,⟨(R (R u96 Z1658 96) u128 128),Z6520,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2459,(R Z7746 u116 116),Z2459,Z2459⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4904 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z943 u27 27),(R (R Z5827 u109 109) u127 127),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1834,(R Z6846 u116 116),Z1834,Z1834⟩,(R u126 Z2815 126)⟩,⟨⟨(R u7 Z317 7),(R Z5113 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1182,Z6048,Z1182,Z1182⟩,⟨Z2044,(R Z7077 u104 104),Z2044,Z2044⟩,(R u121 Z3047 121)⟩,⟨⟨(R u91 Z531 91),(R Z5362 u127 127),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u12 Z1408 12),Z6300,(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨Z2248,Z7447,Z2248,Z2248⟩,Z3430⟩,⟨⟨Z705,(R Z5685 u109 109),Z705,Z705⟩,⟨Z1723,Z6592,Z1723,Z1723⟩,⟨(R Z2556 u117 117),(R Z7801 u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4950,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z983,(R (R (R Z5849 u112 112) u117 117) u127 127),Z983,Z983⟩,⟨Z1879,Z6886,Z1879,Z1879⟩,(R (R Z2873 u117 117) u127 127)⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5165 u84 84) u109 109) u112 112),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1235,Z6114,Z1235,Z1235⟩,⟨(R Z2131 u109 109),(R (R Z7165 u104 104) u116 116),(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R u126 Z3198 126)⟩,⟨⟨(R u12 Z559 12),(R Z5413 u117 117),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u126 (R u96 Z1530 96) 126),Z6364,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2271,Z7519,Z2271,Z2271⟩,Z3505⟩,⟨⟨(R u71 Z745 71),Z5705,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1754,(R (R Z6682 u104 104) u116 116),Z1754,Z1754⟩,Z2620,Z3780⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z5022 u112 112),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1088,(R (R Z5871 u117 117) u127 127),Z1088,Z1088⟩,⟨(R (R Z1949 u46 46) u54 54),Z6913,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R (R (R Z2930 u104 104) u116 116) u128 128)⟩,⟨⟨(R u1 Z392 1),(R Z5185 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6176,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2185,(R Z7200 u116 116),Z2185,Z2185⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨Z621,(R Z5543 u109 109),Z621,Z621⟩,⟨(R u96 Z1581 96),Z6410,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R Z2396 u109 109) u112 112),Z7594,(R (R Z2396 u109 109) u112 112),(R (R Z2396 u109 109) u112 112)⟩,Z3570⟩,⟨⟨(R u85 (R u65 Z843 65) 85),(R Z5754 u112 112),(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨Z1789,Z6733,Z1789,Z1789⟩,Z2665,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4630 u109 109),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z909,(R (R Z5801 u112 112) u127 127),Z909,Z909⟩,⟨Z1822,(R Z6804 u116 116),Z1822,Z1822⟩,Z2686⟩,⟨⟨(R Z294 u69 69),(R (R Z5053 u117 117) u127 127),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u7 Z1148 7),(R Z6012 u104 104),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1995 7),Z7043,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z2963 121)⟩,⟨⟨Z483,(R Z5292 u112 112),Z483,Z483⟩,⟨(R u91 Z1381 91),Z6256,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2233,(R Z7288 u116 116),Z2233,Z2233⟩,Z3380⟩,⟨⟨Z687,(R Z5586 u127 127),Z687,Z687⟩,⟨(R u1 Z1672 1),Z6544,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2472,Z7753,Z2472,Z2472⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4910 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z971,(R (R Z5832 u109 109) u117 117),Z971,Z971⟩,⟨Z1838,(R Z6861 u116 116),Z1838,Z1838⟩,Z2826⟩,⟨⟨(R u71 Z322 71),(R Z5132 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1205,Z6068,Z1205,Z1205⟩,⟨Z2053,Z7084,Z2053,Z2053⟩,(R u121 (R u91 Z3060 91) 121)⟩,⟨⟨(R u12 Z547 12),Z5379,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u96 (R u91 Z1421 91) 96),Z6316,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R u12 Z2252 12),(R Z7469 u104 104),(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3449⟩,⟨⟨(R u7 Z714 7),(R Z5691 u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1734,Z6620,Z1734,Z1734⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7813 u116 116),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4978 u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z987,Z5854,Z987,Z987⟩,⟨(R (R Z1919 u69 69) u109 109),Z6891,(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,Z2878⟩,⟨⟨(R u7 Z342 7),(R (R Z5172 u84 84) u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1270 121),Z6130,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2159 u46 46) u58 58),Z7177,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u12 Z563 12),(R Z5417 u127 127),(R u12 Z563 12),(R u12 Z563 12)⟩,⟨(R u126 (R u96 Z1539 96) 126),Z6374,(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨(R (R Z2290 u76 76) u112 112),(R Z7555 u116 116),(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,Z3528⟩,⟨⟨(R u71 Z751 71),(R Z5724 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1758,(R Z6694 u116 116),Z1758,Z1758⟩,Z2651,Z3793⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z5031 u109 109),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u85 Z1103 85),Z5960,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨Z1968,(R Z6927 u104 104),Z1968,Z1968⟩,(R u57 Z2946 57)⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1328,Z6192,Z1328,Z1328⟩,⟨Z2189,Z7245,Z2189,Z2189⟩,Z3319⟩,⟨⟨(R Z646 u69 69),(R Z5551 u109 109),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u96 Z1633 96),Z6424,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2411,(R Z7621 u116 116),Z2411,Z2411⟩,Z3611⟩,⟨⟨(R u65 Z851 65),(R (R Z5761 u109 109) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1794,Z6738,Z1794,Z1794⟩,Z2670,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3866,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z875,(R (R Z5773 u112 112) u127 127),Z875,Z875⟩,⟨Z1803,Z6754,Z1803,Z1803⟩,Z2675⟩,⟨⟨Z267,(R Z5039 u112 112),Z267,Z267⟩,⟨(R u85 Z1112 85),Z5972,(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨(R Z1974 u104 104),(R Z6944 u116 116),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u65 Z430 65),(R Z5201 u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1340,Z6212,Z1340,Z1340⟩,⟨Z2210,Z7258,Z2210,Z2210⟩,Z3351⟩,⟨⟨Z652,(R (R Z5571 u112 112) u127 127),Z652,Z652⟩,⟨(R u96 Z1643 96),(R Z6444 u116 116),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2427,Z7714,Z2427,Z2427⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4666 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z914 u84 84),(R (R Z5817 u109 109) u112 112),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1827,Z6829,Z1827,Z1827⟩,(R (R Z2740 u54 54) u61 61)⟩,⟨⟨(R u7 Z304 7),(R Z5071 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1165 71),(R Z6024 u116 116),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2019 71),(R Z7051 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R Z488 u76 76),(R Z5308 u117 117),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u91 Z1388 91),(R Z6276 u104 104),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2239,Z7303,Z2239,Z2239⟩,Z3388⟩,⟨⟨Z695,Z5670,Z695,Z695⟩,⟨(R u65 Z1698 65),(R Z6562 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2512 57),(R (R Z7761 u104 104) u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4918 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z976,(R Z5841 u112 112),Z976,Z976⟩,⟨(R (R Z1865 u104 104) u116 116),Z6870,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,Z2838⟩,⟨⟨(R u71 Z331 71),(R Z5138 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1212,Z6100,Z1212,Z1212⟩,⟨(R u57 Z2089 57),Z7134,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R Z3118 u116 116) u128 128)⟩,⟨⟨(R u12 Z552 12),(R Z5397 u112 112),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨(R (R (R Z1469 u21 21) u30 30) u61 61),(R Z6342 u116 116),(R (R (R Z1469 u21 21) u30 30) u61 61),(R (R (R Z1469 u21 21) u30 30) u61 61)⟩,⟨(R u12 Z2257 12),(R (R Z7481 u104 104) u116 116),(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3472⟩,⟨⟨(R u7 Z723 7),(R Z5697 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1743,Z6644,Z1743,Z1743⟩,⟨(R Z2607 u116 116),(R Z7828 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3754⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5008 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u85 Z1054 85),(R Z5862 u127 127),(R u85 Z1054 85),(R u85 Z1054 85)⟩,⟨Z1924,(R Z6896 u104 104),Z1924,Z1924⟩,(R u64 Z2895 64)⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5177 u84 84) u112 112) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1279 121),(R Z6152 u104 104),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2167,Z7192,Z2167,Z2167⟩,(R u64 Z3219 64)⟩,⟨⟨Z603,Z5533,Z603,Z603⟩,⟨(R u126 Z1546 126),Z6386,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2310,(R Z7586 u116 116),Z2310,Z2310⟩,Z3550⟩,⟨⟨(R Z782 u32 32),(R Z5736 u112 112),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1763,Z6708,Z1763,Z1763⟩,Z2658,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4161 u84 84) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z885,(R Z5788 u127 127),Z885,Z885⟩,⟨Z1814,Z6783,Z1814,Z1814⟩,Z2679⟩,⟨⟨Z271,Z5045,Z271,Z271⟩,⟨Z1121,Z5988,Z1121,Z1121⟩,⟨(R u7 Z1981 7),Z6995,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u12 Z452 12),(R Z5234 u127 127),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u91 Z1372 91),(R Z6226 u116 116),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2222,(R Z7263 u116 116),Z2222,Z2222⟩,Z3357⟩,⟨⟨Z663,Z5579,Z663,Z663⟩,⟨(R (R u96 Z1655 96) u128 128),Z6508,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R (R (R Z2451 u109 109) u112 112) u127 127),(R Z7728 u116 116),(R (R (R Z2451 u109 109) u112 112) u127 127),(R (R (R Z2451 u109 109) u112 112) u127 127)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4707 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z940,(R (R Z5821 u109 109) u112 112),Z940,Z940⟩,⟨Z1831,Z6842,Z1831,Z1831⟩,(R u126 Z2809 126)⟩,⟨⟨(R u7 Z314 7),(R Z5085 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1172 71),Z6036,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2024 u104 104),Z7072,(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u57 Z3030 57)⟩,⟨⟨Z493,Z5338,Z493,Z493⟩,⟨(R u91 Z1392 91),Z6292,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2244,(R (R Z7390 u104 104) u116 116),Z2244,Z2244⟩,Z3425⟩,⟨⟨Z702,Z5678,Z702,Z702⟩,⟨(R u65 Z1704 65),Z6576,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2542 121),Z7784,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4927,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z980,(R Z5845 u112 112),Z980,Z980⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z6879 u116 116),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,Z2857⟩,⟨⟨(R u7 Z335 7),(R Z5151 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1224,Z6108,Z1224,Z1224⟩,⟨(R u121 Z2119 121),Z7160,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R Z3123 u116 116) u128 128)⟩,⟨⟨(R u12 Z556 12),(R Z5404 u117 117),(R u12 Z556 12),(R u12 Z556 12)⟩,⟨(R u85 Z1487 85),Z6352,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u12 Z2261 12),Z7491,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3498⟩,⟨⟨(R u71 Z739 71),(R Z5701 u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1750,Z6664,Z1750,Z1750⟩,⟨(R Z2612 u116 116),(R (R Z7848 u104 104) u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3775⟩⟩,⟨⟨⟨Z164,Z5018,Z164,Z164⟩,⟨(R (R u85 (R Z1074 u69 69) 85) u117 117),(R Z5868 u127 127),(R (R u85 (R Z1074 u69 69) 85) u117 117),(R (R u85 (R Z1074 u69 69) 85) u117 117)⟩,⟨Z1937,Z6900,Z1937,Z1937⟩,(R (R Z2926 u116 116) u128 128)⟩,⟨⟨(R Z386 u104 104),(R (R Z5182 u84 84) u127 127),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R (R Z1310 u30 30) u58 58),Z6168,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2177,(R Z7197 u104 104),Z2177,Z2177⟩,(R u64 (R u62 Z3266 62) 64)⟩,⟨⟨Z615,Z5540,Z615,Z615⟩,⟨(R (R Z1574 u27 27) u32 32),(R Z6396 u116 116),(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨(R u126 Z2391 126),Z7591,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3566⟩,⟨⟨Z811,Z5750,Z811,Z811⟩,⟨Z1779,Z6715,Z1779,Z1779⟩,(R Z2662 u116 116),Z3822⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4179 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z899,(R Z5796 u112 112),Z899,Z899⟩,⟨Z1819,Z6795,Z1819,Z1819⟩,Z2683⟩,⟨⟨Z291,(R Z5050 u127 127),Z291,Z291⟩,⟨(R u7 Z1137 7),Z6000,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1990 7),Z7037,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2960 121)⟩,⟨⟨Z472,Z5274,Z472,Z472⟩,⟨(R u91 Z1377 91),Z6240,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2226,(R Z7283 u104 104),Z2226,Z2226⟩,Z3375⟩,⟨⟨Z680,(R (R Z5583 u117 117) u127 127),Z680,Z680⟩,⟨Z1659,Z6524,Z1659,Z1659⟩,⟨Z2461,(R Z7749 u104 104),Z2461,Z2461⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4905 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u91 Z958 91),(R (R Z5828 u109 109) u117 117),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1835,Z6856,Z1835,Z1835⟩,(R u126 Z2816 126)⟩,⟨⟨(R u71 Z319 71),(R Z5127 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1183,Z6052,Z1183,Z1183⟩,⟨Z2047,Z7078,Z2047,Z2047⟩,(R u121 (R u91 Z3048 91) 121)⟩,⟨⟨(R u91 Z535 91),Z5371,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1409,Z6308,Z1409,Z1409⟩,⟨(R u12 Z2249 12),Z7449,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3443⟩,⟨⟨(R u7 Z707 7),(R (R Z5686 u109 109) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1724,(R Z6596 u116 116),Z1724,Z1724⟩,⟨Z2560,(R Z7803 u104 104),Z2560,Z2560⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4967,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z984,(R Z5850 u112 112),Z984,Z984⟩,⟨Z1893,Z6887,Z1893,Z1893⟩,(R (R Z2875 u117 117) u127 127)⟩,⟨⟨(R u7 Z339 7),(R (R Z5169 u84 84) u109 109),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1242 57),Z6116,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2136,(R Z7168 u116 116),Z2136,Z2136⟩,(R u126 Z3199 126)⟩,⟨⟨(R u12 Z560 12),(R (R Z5414 u117 117) u127 127),(R u12 Z560 12),(R u12 Z560 12)⟩,⟨(R u126 Z1533 126),Z6366,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2276,(R Z7520 u116 116),Z2276,Z2276⟩,Z3506⟩,⟨⟨(R u71 Z746 71),(R Z5706 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1755,(R (R Z6684 u104 104) u116 116),Z1755,Z1755⟩,Z2623,Z3782⟩⟩,⟨⟨⟨(R Z190 u84 84),Z5026,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R (R Z1098 u21 21) u30 30) u54 54),(R Z5872 u127 127),(R (R (R Z1098 u21 21) u30 30) u54 54),(R (R (R Z1098 u21 21) u30 30) u54 54)⟩,⟨Z1955,(R Z6915 u116 116),Z1955,Z1955⟩,(R u57 Z2940 57)⟩,⟨⟨(R u1 Z398 1),(R (R Z5186 u84 84) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1314 u30 30) u58 58),Z6178,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2186,Z7217,Z2186,Z2186⟩,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨Z625,Z5548,Z625,Z625⟩,⟨(R u96 Z1582 96),Z6412,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2402,(R Z7595 u116 116),Z2402,Z2402⟩,Z3589⟩,⟨⟨(R u65 Z845 65),Z5758,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1790,Z6734,Z1790,Z1790⟩,Z2667,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4645 u109 109) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z910,(R Z5806 u127 127),Z910,Z910⟩,⟨Z1823,Z6807,Z1823,Z1823⟩,Z2689⟩,⟨⟨(R Z295 u69 69),Z5054,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u7 Z1149 7),Z6014,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1996 7),Z7044,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2964 121)⟩,⟨⟨Z484,(R Z5293 u112 112),Z484,Z484⟩,⟨(R u91 Z1384 91),Z6260,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2234,(R Z7292 u116 116),Z2234,Z2234⟩,Z3382⟩,⟨⟨Z689,Z5657,Z689,Z689⟩,⟨(R u65 Z1689 65),Z6548,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u64 Z2474 64),(R Z7754 u104 104),(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4913 u84 84) u109 109),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z972,(R (R (R Z5834 u109 109) u117 117) u127 127),Z972,Z972⟩,⟨Z1846,(R Z6864 u104 104),Z1846,Z1846⟩,Z2827⟩,⟨⟨(R u71 Z327 71),(R Z5133 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1206 u32 32),Z6076,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2054,Z7085,Z2054,Z2054⟩,Z3071⟩,⟨⟨(R u12 Z548 12),Z5380,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u91 Z1424 91),Z6324,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2253,(R Z7472 u116 116),Z2253,Z2253⟩,Z3451⟩,⟨⟨(R u7 Z716 7),(R (R Z5692 u112 112) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1735,Z6628,Z1735,Z1735⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7821 u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3737⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4994 u109 109),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z988,Z5855,Z988,Z988⟩,⟨(R (R Z1920 u69 69) u117 117),Z6892,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,Z2884⟩,⟨⟨(R u7 Z343 7),(R (R Z5173 u84 84) u112 112),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1271 121),Z6132,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2160 u58 58),Z7179,(R Z2160 u58 58),(R Z2160 u58 58)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u12 Z564 12),Z5522,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u126 (R u96 Z1541 96) 126),Z6376,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R (R Z2291 u76 76) u112 112),(R (R Z7559 u104 104) u116 116),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,Z3531⟩,⟨⟨Z758,(R (R Z5725 u109 109) u112 112),Z758,Z758⟩,⟨Z1759,(R Z6696 u116 116),Z1759,Z1759⟩,Z2652,Z3795⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5033 u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u85 Z1105 85),Z5962,(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨Z1969,Z6928,Z1969,Z1969⟩,(R u57 Z2947 57)⟩,⟨⟨(R u65 Z422 65),(R Z5190 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1336,Z6194,Z1336,Z1336⟩,⟨Z2194,(R Z7246 u116 116),Z2194,Z2194⟩,Z3321⟩,⟨⟨(R (R Z647 u69 69) u109 109),Z5556,(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨(R u96 Z1635 96),Z6428,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2413,Z7622,Z2413,Z2413⟩,Z3613⟩,⟨⟨(R u65 Z853 65),(R Z5765 u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1796,Z6744,Z1796,Z1796⟩,Z2671,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3868,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z877,Z5777,Z877,Z877⟩,⟨Z1805,Z6760,Z1805,Z1805⟩,Z2676⟩,⟨⟨Z268,(R Z5040 u112 112),Z268,Z268⟩,⟨Z1114,Z5974,Z1114,Z1114⟩,⟨Z1975,Z6949,Z1975,Z1975⟩,(R u121 Z2953 121)⟩,⟨⟨(R u65 Z431 65),Z5206,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1368 91),(R Z6216 u104 104),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2217,Z7259,Z2217,Z2217⟩,Z3352⟩,⟨⟨Z653,Z5575,Z653,Z653⟩,⟨(R u96 Z1646 96),Z6448,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R (R Z2448 u109 109) u112 112) u127 127),Z7719,(R (R (R Z2448 u109 109) u112 112) u127 127),(R (R (R Z2448 u109 109) u112 112) u127 127)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4667 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z916 u84 84),(R (R Z5818 u109 109) u112 112),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1828,(R Z6837 u116 116),Z1828,Z1828⟩,(R (R (R Z2741 u21 21) u54 54) u61 61)⟩,⟨⟨(R u7 Z306 7),(R (R Z5072 u84 84) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u85 (R u71 Z1167 71) 85),Z6028,(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,⟨(R u71 Z2021 71),Z7061,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z3020 57)⟩,⟨⟨(R Z489 u76 76),(R (R Z5309 u117 117) u127 127),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u91 Z1389 91),Z6284,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2241,Z7304,Z2241,Z2241⟩,Z3390⟩,⟨⟨Z696,(R Z5671 u127 127),Z696,Z696⟩,⟨(R u65 Z1700 65),(R Z6564 u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2518 57),Z7763,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4919 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z977,(R (R Z5842 u112 112) u127 127),Z977,Z977⟩,⟨(R Z1866 u104 104),(R Z6874 u104 104),(R Z1866 u104 104),(R Z1866 u104 104)⟩,Z2843⟩,⟨⟨(R u71 Z332 71),(R Z5142 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u96 Z1217 96),Z6102,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u57 Z2095 57),(R Z7135 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R Z3119 u116 116) u128 128)⟩,⟨⟨(R u12 Z553 12),(R (R Z5399 u112 112) u117 117),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R (R (R Z1472 u21 21) u30 30) u61 61),(R Z6344 u116 116),(R (R (R Z1472 u21 21) u30 30) u61 61),(R (R (R Z1472 u21 21) u30 30) u61 61)⟩,⟨(R u12 Z2258 12),(R Z7484 u116 116),(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3475⟩,⟨⟨(R u7 Z725 7),(R Z5698 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1744,(R Z6646 u116 116),Z1744,Z1744⟩,⟨(R Z2608 u116 116),(R (R Z7835 u104 104) u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5010,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u85 (R Z1070 u69 69) 85),(R Z5864 u117 117),(R u85 (R Z1070 u69 69) 85),(R u85 (R Z1070 u69 69) 85)⟩,⟨Z1925,Z6897,Z1925,Z1925⟩,Z2897⟩,⟨⟨(R u71 Z365 71),(R Z5178 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1280 121),Z6154,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2171,Z7193,Z2171,Z2171⟩,(R u64 Z3220 64)⟩,⟨⟨Z606,Z5537,Z606,Z606⟩,⟨Z1553,Z6390,Z1553,Z1553⟩,⟨(R (R Z2316 u46 46) u61 61),Z7588,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3551⟩,⟨⟨(R u96 Z787 96),(R (R Z5737 u112 112) u127 127),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1764,(R Z6710 u116 116),Z1764,Z1764⟩,Z2659,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4170 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z887,(R Z5790 u109 109),Z887,Z887⟩,⟨Z1815,Z6789,Z1815,Z1815⟩,Z2680⟩,⟨⟨Z287,(R Z5046 u127 127),Z287,Z287⟩,⟨Z1128,Z5990,Z1128,Z1128⟩,⟨(R u7 Z1984 7),(R Z6996 u104 104),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u12 Z453 12),Z5248,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u91 Z1373 91),(R Z6228 u116 116),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2223,(R Z7276 u116 116),Z2223,Z2223⟩,Z3359⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5580 u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R u96 Z1656 96) u128 128),Z6512,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R (R Z2452 u112 112) u127 127),Z7742,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,Z3647⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4730 u127 127),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z941 u27 27),(R (R (R Z5822 u109 109) u112 112) u127 127),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1832,(R Z6843 u104 104),Z1832,Z1832⟩,(R u126 Z2812 126)⟩,⟨⟨(R u7 Z315 7),(R Z5086 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1174 71),Z6040,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2041,Z7075,Z2041,Z2041⟩,(R u57 Z3032 57)⟩,⟨⟨(R u12 Z500 12),(R Z5339 u127 127),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u91 Z1393 91),Z6294,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2245,Z7413,Z2245,Z2245⟩,Z3427⟩,⟨⟨Z703,(R Z5679 u127 127),Z703,Z703⟩,⟨Z1706,Z6580,Z1706,Z1706⟩,⟨(R u121 Z2547 121),(R Z7798 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4948 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z981,(R (R Z5846 u112 112) u127 127),Z981,Z981⟩,⟨Z1871,Z6884,Z1871,Z1871⟩,Z2858⟩,⟨⟨(R u7 Z336 7),(R Z5155 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u96 Z1228 96),Z6110,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u121 Z2123 121),(R Z7161 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R u12 Z557 12),Z5405,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u85 Z1490 85),Z6360,(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨(R u12 Z2262 12),(R Z7499 u116 116),(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3501⟩,⟨⟨(R u71 Z740 71),(R Z5702 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1752,Z6672,Z1752,Z1752⟩,⟨Z2613,(R Z7849 u116 116),Z2613,Z2613⟩,Z3776⟩⟩,⟨⟨⟨Z180,Z5019,Z180,Z180⟩,⟨(R (R u85 (R Z1075 u69 69) 85) u117 117),(R Z5869 u117 117),(R (R u85 (R Z1075 u69 69) 85) u117 117),(R (R u85 (R Z1075 u69 69) 85) u117 117)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6906,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R (R Z2928 u104 104) u128 128)⟩,⟨⟨Z387,(R (R Z5183 u84 84) u117 117),Z387,Z387⟩,⟨(R (R Z1311 u30 30) u58 58),Z6172,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2180,Z7198,Z2180,Z2180⟩,(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨Z618,(R Z5541 u127 127),Z618,Z618⟩,⟨(R (R Z1578 u27 27) u32 32),Z6400,(R (R Z1578 u27 27) u32 32),(R (R Z1578 u27 27) u32 32)⟩,⟨(R u126 Z2393 126),(R Z7592 u104 104),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3568⟩,⟨⟨(R u1 Z814 1),(R Z5752 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1787,Z6716,Z1787,Z1787⟩,(R Z2663 u116 116),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4485 u112 112),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z907,(R Z5799 u112 112),Z907,Z907⟩,⟨Z1820,Z6796,Z1820,Z1820⟩,Z2684⟩,⟨⟨Z292,(R Z5051 u117 117),Z292,Z292⟩,⟨(R u7 Z1139 7),Z6004,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1992 7),Z7038,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2961 121)⟩,⟨⟨Z473,Z5275,Z473,Z473⟩,⟨(R u91 Z1378 91),Z6244,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2228,(R (R Z7285 u104 104) u116 116),Z2228,Z2228⟩,Z3376⟩,⟨⟨Z682,Z5584,Z682,Z682⟩,⟨(R u1 Z1663 1),(R Z6528 u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u64 Z2462 64),Z7750,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4907 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z961 91),(R Z5829 u109 109),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1836,(R Z6858 u104 104),Z1836,Z1836⟩,(R u126 Z2818 126)⟩,⟨⟨(R u71 Z320 71),(R Z5128 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1195,Z6060,Z1195,Z1195⟩,⟨Z2051,(R Z7080 u116 116),Z2051,Z2051⟩,(R u121 Z3058 121)⟩,⟨⟨(R u91 Z538 91),(R Z5372 u127 127),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u12 Z1410 12),Z6310,(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2250,(R Z7459 u116 116),Z2250,Z2250⟩,Z3445⟩,⟨⟨(R u7 Z710 7),(R Z5687 u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1726,Z6600,Z1726,Z1726⟩,⟨Z2576,(R Z7808 u104 104),Z2576,Z2576⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4968,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z985,(R (R Z5851 u112 112) u127 127),Z985,Z985⟩,⟨Z1894,Z6888,Z1894,Z1894⟩,(R Z2876 u127 127)⟩,⟨⟨(R u7 Z340 7),(R (R Z5170 u84 84) u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z6120,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2151,(R Z7172 u116 116),Z2151,Z2151⟩,(R u126 Z3204 126)⟩,⟨⟨(R u12 Z561 12),Z5415,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u126 Z1535 126),Z6368,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2282,(R Z7529 u116 116),Z2282,Z2282⟩,Z3512⟩,⟨⟨(R u71 Z748 71),(R Z5707 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1756,(R Z6688 u104 104),Z1756,Z1756⟩,Z2632,Z3783⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z5028 u127 127),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R (R (R Z1101 u21 21) u30 30) u54 54),Z5956,(R (R (R Z1101 u21 21) u30 30) u54 54),(R (R (R Z1101 u21 21) u30 30) u54 54)⟩,⟨Z1957,Z6918,Z1957,Z1957⟩,(R u57 Z2941 57)⟩,⟨⟨(R u65 Z415 65),(R (R Z5187 u84 84) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1316,Z6180,Z1316,Z1316⟩,⟨Z2187,Z7223,Z2187,Z2187⟩,Z3317⟩,⟨⟨Z628,Z5549,Z628,Z628⟩,⟨(R u96 (R u91 Z1584 91) 96),Z6416,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨Z2404,Z7596,Z2404,Z2404⟩,Z3606⟩,⟨⟨(R u65 Z847 65),Z5759,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1791,Z6735,Z1791,Z1791⟩,Z2668,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4646 u109 109) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z911 u84 84),(R (R Z5813 u117 117) u127 127),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1824,Z6808,Z1824,Z1824⟩,Z2690⟩,⟨⟨(R Z296 u69 69),(R Z5055 u127 127),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u85 (R u71 Z1158 71) 85),Z6016,(R u85 (R u71 Z1158 71) 85),(R u85 (R u71 Z1158 71) 85)⟩,⟨(R u7 Z1997 7),(R Z7048 u104 104),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z485,(R Z5296 u112 112),Z485,Z485⟩,⟨(R u91 Z1385 91),Z6264,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2235,Z7298,Z2235,Z2235⟩,Z3384⟩,⟨⟨Z691,Z5660,Z691,Z691⟩,⟨(R u65 Z1692 65),(R Z6552 u104 104),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2476 u46 46),Z7755,(R Z2476 u46 46),(R Z2476 u46 46)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4914 u84 84) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z973,(R (R Z5836 u109 109) u127 127),Z973,Z973⟩,⟨Z1848,Z6865,Z1848,Z1848⟩,Z2830⟩,⟨⟨(R u71 Z328 71),(R Z5135 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1207 u32 32),Z6080,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2055,Z7096,Z2055,Z2055⟩,(R u64 Z3089 64)⟩,⟨⟨(R u12 Z549 12),(R Z5381 u127 127),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨(R u96 (R u91 Z1427 91) 96),Z6328,(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2254,(R Z7474 u104 104),Z2254,Z2254⟩,Z3454⟩,⟨⟨(R u7 Z719 7),Z5693,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1738,Z6632,Z1738,Z1738⟩,⟨(R (R Z2586 u54 54) u58 58),Z7822,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3738⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4995 u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z989,(R Z5858 u117 117),Z989,Z989⟩,⟨(R (R (R Z1921 u69 69) u109 109) u117 117),Z6893,(R (R (R Z1921 u69 69) u109 109) u117 117),(R (R (R Z1921 u69 69) u109 109) u117 117)⟩,Z2885⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5174 u84 84) u112 112) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6136,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7184,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u12 Z565 12),Z5523,(R u12 Z565 12),(R u12 Z565 12)⟩,⟨(R u126 (R u96 Z1542 96) 126),Z6380,(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨(R Z2292 u76 76),(R Z7564 u116 116),(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3534⟩,⟨⟨(R u12 Z759 12),(R Z5730 u109 109),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1760,Z6700,Z1760,Z1760⟩,Z2655,Z3799⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5034 u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u85 Z1106 85),Z5964,(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R Z1971 u104 104),Z6939,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u65 Z424 65),(R (R Z5191 u84 84) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1337,Z6196,Z1337,Z1337⟩,⟨Z2196,Z7251,Z2196,Z2196⟩,Z3322⟩,⟨⟨(R (R Z649 u69 69) u109 109),(R Z5563 u109 109),(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,⟨(R u96 Z1637 96),(R Z6432 u104 104),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2423,(R (R Z7625 u104 104) u116 116),Z2423,Z2423⟩,Z3620⟩,⟨⟨(R u85 (R u65 Z854 65) 85),(R Z5766 u109 109),(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,⟨Z1797,(R Z6746 u116 116),Z1797,Z1797⟩,Z2672,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3875,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z879,Z5786,Z879,Z879⟩,⟨Z1808,(R Z6762 u116 116),Z1808,Z1808⟩,Z2677⟩,⟨⟨Z269,(R (R Z5041 u112 112) u127 127),Z269,Z269⟩,⟨Z1115,Z5976,Z1115,Z1115⟩,⟨(R Z1976 u104 104),Z6961,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u121 Z2954 121)⟩,⟨⟨Z436,(R Z5207 u127 127),Z436,Z436⟩,⟨(R u91 Z1369 91),Z6220,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2219,Z7261,Z2219,Z2219⟩,Z3353⟩,⟨⟨Z654,(R Z5577 u117 117),Z654,Z654⟩,⟨(R u96 Z1649 96),Z6496,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2449 u109 109) u112 112),(R (R Z7725 u104 104) u116 116),(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4670 u112 112) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z917,(R (R (R Z5819 u109 109) u112 112) u117 117),Z917,Z917⟩,⟨Z1829,Z6840,Z1829,Z1829⟩,(R (R (R Z2744 u21 21) u54 54) u61 61)⟩,⟨⟨(R u7 Z309 7),(R (R Z5081 u84 84) u112 112),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u85 (R u71 Z1169 71) 85),Z6030,(R u85 (R u71 Z1169 71) 85),(R u85 (R u71 Z1169 71) 85)⟩,⟨(R u71 Z2022 71),(R Z7063 u104 104),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z3021 57)⟩,⟨⟨(R Z490 u76 76),(R Z5312 u127 127),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u91 Z1390 91),(R Z6286 u116 116),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2242,(R Z7305 u116 116),Z2242,Z2242⟩,Z3422⟩,⟨⟨Z699,(R Z5672 u109 109),Z699,Z699⟩,⟨(R u65 Z1701 65),Z6568,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2535 121),(R Z7764 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4920 u84 84) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z978,(R (R Z5843 u112 112) u117 117),Z978,Z978⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z6876 u104 104) u116 116),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,Z2846⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z5146 u84 84),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u96 Z1222 96),Z6104,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u121 Z2112 121),(R Z7156 u116 116),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R Z3120 u128 128)⟩,⟨⟨(R u12 Z554 12),(R Z5401 u112 112),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨(R u85 Z1475 85),Z6348,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2259,(R Z7488 u116 116),Z2259,Z2259⟩,Z3488⟩,⟨⟨(R u71 Z733 71),Z5699,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1746,Z6652,Z1746,Z1746⟩,⟨(R Z2610 u116 116),(R Z7842 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3759⟩⟩,⟨⟨⟨Z141,(R Z5011 u127 127),Z141,Z141⟩,⟨(R (R u85 (R Z1072 u69 69) 85) u117 117),Z5866,(R (R u85 (R Z1072 u69 69) 85) u117 117),(R (R u85 (R Z1072 u69 69) 85) u117 117)⟩,⟨Z1928,Z6898,Z1928,Z1928⟩,Z2908⟩,⟨⟨(R u71 Z366 71),(R Z5180 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1288,(R Z6162 u116 116),Z1288,Z1288⟩,⟨Z2173,Z7195,Z2173,Z2173⟩,Z3231⟩,⟨⟨Z609,(R Z5538 u117 117),Z609,Z609⟩,⟨Z1568,Z6392,Z1568,Z1568⟩,⟨(R (R Z2318 u46 46) u61 61),Z7589,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3563⟩,⟨⟨(R u96 Z798 96),Z5741,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1765,(R Z6712 u116 116),Z1765,Z1765⟩,(R Z2660 u116 116),Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4171 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z895,(R Z5794 u109 109),Z895,Z895⟩,⟨Z1817,(R Z6791 u116 116),Z1817,Z1817⟩,Z2681⟩,⟨⟨Z288,(R Z5047 u117 117),Z288,Z288⟩,⟨Z1129,Z5992,Z1129,Z1129⟩,⟨(R u7 Z1986 7),Z7024,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2958 121)⟩,⟨⟨(R u12 Z456 12),(R Z5261 u112 112),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u91 Z1375 91),Z6232,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2224,Z7279,Z2224,Z2224⟩,Z3372⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5581 u117 117),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z6516 u104 104),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z7743 u104 104),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3649⟩⟩,⟨⟨⟨Z35,(R Z4731 u127 127),Z35,Z35⟩,⟨(R Z942 u27 27),(R Z5826 u109 109),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1833,Z6844,Z1833,Z1833⟩,(R u126 Z2813 126)⟩,⟨⟨(R u7 Z316 7),(R (R Z5087 u84 84) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1175 71),Z6044,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2042,Z7076,Z2042,Z2042⟩,(R u121 Z3046 121)⟩,⟨⟨(R Z519 u27 27),Z5361,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1394,Z6296,Z1394,Z1394⟩,⟨(R u12 Z2246 12),(R Z7442 u116 116),(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3428⟩,⟨⟨Z704,(R (R Z5680 u109 109) u112 112),Z704,Z704⟩,⟨Z1712,(R Z6584 u104 104),Z1712,Z1712⟩,⟨(R u121 Z2548 121),Z7799,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4949,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z982,(R (R Z5848 u112 112) u117 117),Z982,Z982⟩,⟨Z1876,Z6885,Z1876,Z1876⟩,(R (R Z2872 u117 117) u127 127)⟩,⟨⟨(R u7 Z337 7),(R Z5163 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1231 u84 84),Z6112,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u121 Z2125 121),(R Z7163 u104 104),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u126 Z3197 126)⟩,⟨⟨(R u12 Z558 12),Z5406,(R u12 Z558 12),(R u12 Z558 12)⟩,⟨Z1496,Z6362,Z1496,Z1496⟩,⟨Z2270,Z7512,Z2270,Z2270⟩,Z3503⟩,⟨⟨(R u71 Z742 71),(R (R Z5704 u117 117) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1753,(R Z6680 u104 104),Z1753,Z1753⟩,⟨Z2619,(R Z7851 u116 116),Z2619,Z2619⟩,Z3778⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z5021 u109 109),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1076,(R (R Z5870 u117 117) u127 127),Z1076,Z1076⟩,⟨(R (R Z1948 u46 46) u54 54),Z6908,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,⟨⟨(R u1 Z389 1),(R Z5184 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1312 u58 58),Z6174,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2183,Z7199,Z2183,Z2183⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨Z620,Z5542,Z620,Z620⟩,⟨(R u96 (R u91 Z1580 91) 96),Z6408,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨(R u126 Z2394 126),Z7593,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3569⟩,⟨⟨(R u65 Z840 65),(R Z5753 u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1788,Z6731,Z1788,Z1788⟩,(R Z2664 u116 116),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4593 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z908,(R Z5800 u112 112),Z908,Z908⟩,⟨Z1821,Z6803,Z1821,Z1821⟩,Z2685⟩,⟨⟨Z293,(R Z5052 u117 117),Z293,Z293⟩,⟨(R u7 Z1146 7),Z6008,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1993 7),Z7042,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2962 121)⟩,⟨⟨Z476,Z5282,Z476,Z476⟩,⟨(R u91 Z1379 91),Z6252,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2230,Z7287,Z2230,Z2230⟩,Z3378⟩,⟨⟨Z683,(R Z5585 u127 127),Z683,Z683⟩,⟨(R u1 Z1666 1),Z6532,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2463,(R Z7752 u116 116),Z2463,Z2463⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4909 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z966 u84 84),(R (R Z5831 u109 109) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1837,Z6859,Z1837,Z1837⟩,Z2825⟩,⟨⟨(R u71 Z321 71),(R (R Z5131 u84 84) u112 112),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1203 u32 32),Z6064,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2052,Z7082,Z2052,Z2052⟩,(R u121 (R u91 Z3059 91) 121)⟩,⟨⟨(R Z541 u76 76),(R Z5378 u117 117),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u12 Z1414 12),Z6312,(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R u12 Z2251 12),(R Z7463 u104 104),(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3446⟩,⟨⟨(R u7 Z713 7),(R Z5690 u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1729,Z6614,Z1729,Z1729⟩,⟨(R (R Z2581 u54 54) u58 58),(R (R Z7810 u104 104) u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3733⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4976,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z986,(R (R Z5852 u112 112) u127 127),Z986,Z986⟩,⟨Z1897,Z6890,Z1897,Z1897⟩,(R (R Z2877 u117 117) u127 127)⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5171 u84 84) u109 109) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1268 121),Z6128,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2157 u46 46) u58 58),Z7173,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u12 Z562 12),(R Z5416 u127 127),(R u12 Z562 12),(R u12 Z562 12)⟩,⟨(R u126 Z1536 126),Z6370,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2289 u112 112),(R Z7550 u116 116),(R Z2289 u112 112),(R Z2289 u112 112)⟩,Z3527⟩,⟨⟨(R u71 Z749 71),Z5715,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1757,Z6692,Z1757,Z1757⟩,Z2634,Z3784⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z5029 u109 109) u112 112),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5958,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1959,Z6925,Z1959,Z1959⟩,(R u57 Z2945 57)⟩,⟨⟨(R u65 Z418 65),(R (R Z5188 u84 84) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1322,Z6184,Z1322,Z1322⟩,⟨Z2188,Z7242,Z2188,Z2188⟩,Z3318⟩,⟨⟨Z631,(R Z5550 u127 127),Z631,Z631⟩,⟨(R u96 (R u91 Z1585 91) 96),Z6420,(R u96 (R u91 Z1585 91) 96),(R u96 (R u91 Z1585 91) 96)⟩,⟨Z2407,Z7612,Z2407,Z2407⟩,Z3610⟩,⟨⟨(R u85 (R u65 Z849 65) 85),(R Z5760 u127 127),(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨Z1793,Z6737,Z1793,Z1793⟩,Z2669,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4655 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z912 u84 84),Z5814,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1825,Z6814,Z1825,Z1825⟩,Z2691⟩,⟨⟨(R Z297 u69 69),(R Z5056 u127 127),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u71 Z1161 71),Z6020,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2016 71),Z7049,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z486,(R (R Z5297 u112 112) u127 127),Z486,Z486⟩,⟨(R u91 Z1386 91),Z6268,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2236,Z7300,Z2236,Z2236⟩,Z3385⟩,⟨⟨Z692,Z5661,Z692,Z692⟩,⟨(R u65 Z1694 65),Z6554,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2507,(R Z7757 u116 116),Z2507,Z2507⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4915 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z974,(R (R Z5837 u109 109) u127 127),Z974,Z974⟩,⟨Z1853,(R Z6867 u116 116),Z1853,Z1853⟩,Z2832⟩,⟨⟨(R u71 Z329 71),(R Z5136 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1208 u32 32),(R Z6084 u104 104),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2056,Z7097,Z2056,Z2056⟩,Z3091⟩,⟨⟨(R u12 Z550 12),(R Z5394 u109 109),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u96 Z1433 96),(R Z6332 u104 104),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u12 Z2255 12),(R Z7477 u116 116),(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3456⟩,⟨⟨(R u7 Z720 7),Z5695,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1740,(R Z6636 u104 104),Z1740,Z1740⟩,⟨Z2596,(R Z7823 u104 104),Z2596,Z2596⟩,Z3741⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5000,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z990,Z5860,Z990,Z990⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),Z6894,(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,(R u64 Z2887 64)⟩,⟨⟨(R u71 Z361 71),(R (R Z5175 u84 84) u112 112),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6144,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z7186 u116 116),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u12 Z566 12),Z5530,(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R u126 Z1544 126),(R Z6382 u104 104),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z7566 u116 116),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,Z3545⟩,⟨⟨(R u12 Z769 12),(R (R Z5731 u109 109) u127 127),(R u12 Z769 12),(R u12 Z769 12)⟩,⟨Z1761,(R Z6702 u116 116),Z1761,Z1761⟩,Z2656,Z3800⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5035 u109 109) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u85 Z1107 85),Z5968,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R Z1972 u104 104),(R Z6941 u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u65 Z427 65),(R (R Z5192 u84 84) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1338,Z6200,Z1338,Z1338⟩,⟨Z2198,Z7253,Z2198,Z2198⟩,Z3326⟩,⟨⟨(R (R Z650 u69 69) u109 109),(R Z5564 u109 109),(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R u96 Z1638 96),Z6436,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2425,(R Z7628 u116 116),Z2425,Z2425⟩,Z3632⟩,⟨⟨(R u85 (R u65 Z856 65) 85),(R Z5771 u112 112),(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨Z1799,Z6749,Z1799,Z1799⟩,Z2673,Z3862⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32062 ok32062)
