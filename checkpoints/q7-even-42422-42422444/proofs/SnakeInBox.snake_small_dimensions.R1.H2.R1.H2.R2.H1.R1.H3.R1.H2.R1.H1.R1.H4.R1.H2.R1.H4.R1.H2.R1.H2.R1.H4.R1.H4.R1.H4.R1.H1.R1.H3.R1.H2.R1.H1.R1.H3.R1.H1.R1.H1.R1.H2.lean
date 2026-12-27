import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s17813 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 981894678385999944) (lf 57349) (lf 57349)) (lf 16040452263) (lf 123709622493385) (lf 3342663)) (node (node (lf 7526974222789667537028) (lf 1130517866014703642) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 35737953558569) (lf 61029808136231) (lf 13422362664)) (node (node (lf 18143888236565) (lf 765688905285664780) (lf 18143888236565) (lf 18143888236565)) (lf 97926681079912863791333380) (lf 2023603) (lf 15033303136)) (node (node (lf 88859811120685952352403462) (lf 7969714100451206758426) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 8707854109071898132676) (lf 3195157) (lf 954857687458938924))) (node (node (node (lf 1335435) (lf 1117012562409291866) (lf 1335435) (lf 1335435)) (lf 97318457409680) (lf 14832853197) (lf 3490139)) (node (node (lf 5436219409) (lf 1130511269615927332) (lf 5436219409) (lf 5436219409)) (lf 102816351084699) (lf 16711999717) (lf 125356405981236)) (node (node (lf 4228112411) (lf 6051252709085342334988) (lf 4228112411) (lf 4228112411)) (lf 126458200121538) (lf 7986667575) (lf 6641602571436743295004)) (node (lf 90068884478223274941366282) (lf 101553310987325458780586000) (lf 3178785) (lf 900818889976905780))) (node (node (node (lf 11074117765) (lf 1130507969470382092) (lf 11074117765) (lf 11074117765)) (lf 31339638464533) (lf 53332287299617) (lf 3391859)) (node (node (lf 12013723795) (lf 1130512369530224682) (lf 12013723795) (lf 12013723795)) (lf 105565935550638) (lf 15906726093) (lf 119859653066816)) (node (node (lf 123158188531856) (lf 738678302235164692) (lf 123158188531856) (lf 123158188531856)) (lf 14564270277) (lf 8523735103) (lf 8043645193033766928412)) (node (lf 26941055082509) (lf 14295916691) (lf 3260715) (lf 8412634131997808754742))) (node (node (node (lf 614411) (lf 1130494776001740822) (lf 614411) (lf 614411)) (lf 101717107859607) (lf 15772442787) (lf 837769595577647158)) (node (node (lf 14362787991) (lf 1130522266477199422) (lf 14362787991) (lf 14362787991)) (lf 1597507) (lf 16040935654) (lf 117661971955796)) (node (node (lf 55528894275619) (lf 828753594659684372) (lf 55528894275619) (lf 55528894275619)) (lf 1053962173196812426) (lf 3260675) (lf 125352782102568)) (node (lf 4228259887) (lf 48934106488855) (lf 3359035) (lf 7527172407557188288576)))) (node (node (node (node (lf 155659) (lf 8486484170782192386124) (lf 155659) (lf 155659)) (lf 62126769446959) (lf 1794139) (lf 3342667)) (node (node (lf 647215) (lf 1130494776672829472) (lf 647215) (lf 647215)) (lf 136902151184567) (lf 15504007367) (lf 1032232)) (node (node (lf 1279039888305635348) (lf 882782497342128140) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 8412634141899923931268) (lf 1859795) (lf 128658296356966)) (node (node (lf 126456052433063) (lf 6789167522324991524902) (lf 126456052433063) (lf 126456052433063)) (lf 8707854107422429315212) (lf 3162391) (lf 1116987273641852972))) (node (node (node (lf 1597603) (lf 1053968764158951526) (lf 1597603) (lf 1597603)) (lf 3691421747) (lf 15101304989) (lf 3391845)) (node (node (lf 14026940557) (lf 1130496976098770982) (lf 14026940557) (lf 14026940557)) (lf 1126002723126591642) (lf 16644866248) (lf 12080627764)) (node (node (lf 10625756950164884652048) (lf 7674566187574735667212) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 48933703852103) (lf 16577781975) (lf 8633850931400998748188)) (node (lf 129205167038635) (lf 123709085556881) (lf 3195173) (lf 8043744285419708792884))) (node (node (node (lf 319495) (lf 1130522263121756172) (lf 319495) (lf 319495)) (lf 1387139475112755220) (lf 15101272273) (lf 3449251)) (node (node (lf 945853788618670227) (lf 1130534359763107882) (lf 945853788618670227) (lf 945853788618670227)) (lf 35738356228129) (lf 15906480301) (lf 112163608428616)) (node (node (lf 3422855203) (lf 891800691847462932) (lf 3422855203) (lf 3422855203)) (lf 14564335817) (lf 1040449) (lf 8633995046589074866204)) (node (lf 130303739125901) (lf 14698569875) (lf 3178801) (lf 1035927978309894198))) (node (node (node (lf 1663115) (lf 1130514567211335702) (lf 1663115) (lf 1663115)) (lf 105015642742935) (lf 195719848542244) (lf 918844280247222279)) (node (node (lf 85231410240267290920763402) (lf 1130514570432561222) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 13356277955) (lf 16040902830) (lf 128657088397396)) (node (node (lf 55528894341157) (lf 972868784883023892) (lf 55528894341157) (lf 55528894341157)) (lf 42336231399437) (lf 3195149) (lf 7527091331768779194412)) (node (lf 7449468971) (lf 14564384919) (lf 3309887) (lf 954868681635692608)))) (node (node (node (node (lf 548883) (lf 1117009263874408532) (lf 548883) (lf 548883)) (lf 62125695639569) (lf 14832853195) (lf 3293521)) (node (node (lf 1433739) (lf 1130512368859136032) (lf 1433739) (lf 1433739)) (lf 136352328261814) (lf 16040911015) (lf 116559775957036)) (node (node (lf 120957017759898) (lf 972854491231715340) (lf 120957017759898) (lf 120957017759898)) (lf 98531217785703672605851654) (lf 2040053) (lf 136355146301546)) (node (node (lf 31339370061863) (lf 7305739406784581795878) (lf 31339370061863) (lf 31339370061863)) (lf 7449747535) (lf 3293463) (lf 8043600170231632674868))) (node (node (node (lf 2483134469) (lf 137998104690700) (lf 2483134469) (lf 2483134469)) (lf 12550840499) (lf 8265136760400524181660) (lf 3359079)) (node (node (lf 11879587985) (lf 1130507971215212582) (lf 11879587985) (lf 11879587985)) (lf 96111964126363120197550110) (lf 131407411962027) (lf 123157516910646)) (node (node (lf 106113677893777) (lf 738672804676943892) (lf 106113677893777) (lf 106113677893777)) (lf 13490512069) (lf 1121531563521802424) (lf 7527091322972686172188)) (node (lf 8633859947400709554314) (lf 123159329702032) (lf 3260711) (lf 98964503134260))) (node (node (node (lf 13422952580) (lf 137999715434516) (lf 13422952580) (lf 13422952580)) (lf 31339772698647) (lf 6913040483) (lf 3383707)) (node (node (lf 10256632915856606773254) (lf 1130517867491098672) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 106115691389089) (lf 69826572574827) (lf 13422690376)) (node (node (lf 12013838499) (lf 765702099425329172) (lf 12013838499) (lf 12013838499)) (lf 58829979639883) (lf 925761) (lf 1035922479140667432)) (node (lf 792728653582860428) (lf 1531272257522516036) (lf 3391797) (lf 8633941019886220738618))) (node (node (node (lf 81000833945388945089052676) (lf 1130493676758532122) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 7010591510958326464662) (lf 15906676963) (lf 109961632350236)) (node (node (lf 120407060603027) (lf 1130534361910591562) (lf 120407060603027) (lf 120407060603027)) (lf 15235342531) (lf 1666396739890462770) (lf 126458199326806)) (node (node (lf 1026915284114751620) (lf 936856480001851412) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 121509793849541) (lf 3326221) (lf 7527109346167288709164)) (node (lf 11879702699) (lf 14430036119) (lf 3227973) (lf 1035933474928508992)))) (node (node (node (node (lf 1204357) (lf 1026938371241181270) (lf 1204357) (lf 1204357)) (lf 91882494649641645491159056) (lf 120410684874907) (lf 3473749)) (node (node (lf 3288473613) (lf 1130494776941264932) (lf 3288473613) (lf 3288473613)) (lf 1414164371814629402) (lf 127008828350631) (lf 11543642156)) (node (node (lf 2214846491) (lf 7231817308207136849932) (lf 2214846491) (lf 2214846491)) (lf 127008023044291) (lf 8523800663) (lf 16644030584)) (node (node (lf 1333096279248805924) (lf 8781478932684030279718) (lf 1333096279248805924) (lf 1333096279248805924)) (lf 1712209) (lf 3277083) (lf 864790092018352180))) (node (node (node (lf 4630814725) (lf 1130493675819008012) (lf 4630814725) (lf 4630814725)) (lf 12550824099) (lf 1835226) (lf 3309935)) (node (node (lf 1543675923) (lf 1130534359494672422) (lf 1543675923) (lf 1543675923)) (lf 105015911309487) (lf 9224444023324234498218) (lf 12214845494)) (node (node (lf 105563922071696) (lf 882790193923571732) (lf 105563922071696) (lf 105563922071696)) (lf 14564270279) (lf 2056429) (lf 7527109337371195686940)) (node (lf 1417261) (lf 6107619411) (lf 3457321) (lf 837769594705231926))) (node (node (node (lf 1138699) (lf 138002265882644) (lf 1138699) (lf 1138699)) (lf 93696104703966975552176150) (lf 15772475619) (lf 864776894657298439)) (node (node (lf 84023517546408279781031942) (lf 1130511271360757822) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 106115624272032) (lf 61030076833839) (lf 125358016593996)) (node (node (lf 12013887651) (lf 936838887815544852) (lf 12013887651) (lf 12013887651)) (lf 99740291233317385788735498) (lf 3195139) (lf 98964502642728)) (node (lf 1062946280693858444) (lf 1098997070630109380) (lf 3522869) (lf 8634112156672061128762))) (node (node (node (lf 112710479126669) (lf 1130504671874973722) (lf 112710479126669) (lf 112710479126669)) (lf 9076653868811560468630) (lf 15369543845) (lf 128653330300956)) (node (node (lf 981870491076804746) (lf 693631310173995020) (lf 981870491076804746) (lf 981870491076804746)) (lf 55530505183301) (lf 2007219) (lf 14630649946)) (node (node (lf 56628540153895) (lf 6789122479731647971354) (lf 56628540153895) (lf 56628540153895)) (lf 130306155323589) (lf 3260687) (lf 7379562415175108132908)) (node (lf 11745452199) (lf 123709622509781) (lf 3211591) (lf 1116998269160849472))))) (node (node (node (node (node (lf 155653) (lf 1117002666804641864) (lf 155653) (lf 155653)) (lf 16040583343) (lf 136904298930389) (lf 3162443)) (node (node (lf 7527046280383705464964) (lf 1130522264061280282) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 66524279119913) (lf 13208400242012121219110) (lf 15301640232)) (node (node (lf 18143888236557) (lf 792710503452540940) (lf 18143888236557) (lf 18143888236557)) (lf 112713432342723) (lf 2056419) (lf 15033417824)) (node (node (lf 100067236438178) (lf 6789149501329412243482) (lf 100067236438178) (lf 100067236438178)) (lf 8117504253868195217548) (lf 3227925) (lf 9150566939844758159404))) (node (node (node (lf 1597579) (lf 119855224062042) (lf 1597579) (lf 1597579)) (lf 105564995960976) (lf 14832853149) (lf 3318163)) (node (node (lf 1187981) (lf 1130514568150859812) (lf 1187981) (lf 1187981)) (lf 1126004372998078634) (lf 16711999689) (lf 126455917625396)) (node (node (lf 4228112407) (lf 6789122472035066576908) (lf 4228112407) (lf 4228112407)) (lf 1646665) (lf 16712130791) (lf 6862963500321660567580)) (node (lf 90068884532267569981440010) (lf 101553901283135817486237712) (lf 3211553) (lf 8486421107193269551156))) (node (node (node (lf 13221601413) (lf 1130512367516958732) (lf 13221601413) (lf 13221601413)) (lf 1387139475112869924) (lf 15101305049) (lf 3424627)) (node (node (lf 14161207443) (lf 1130514568553513002) (lf 14161207443) (lf 14161207443)) (lf 105015844192430) (lf 15906726061) (lf 128655746220096)) (node (node (lf 1335331) (lf 747685501624123412) (lf 1335331) (lf 1335331)) (lf 14564270277) (lf 1040505) (lf 8633941003393546321948)) (node (lf 1351106279510458404) (lf 14698602707) (lf 3309867) (lf 9150548930943806783542))) (node (node (node (lf 1155211) (lf 1130496975025029142) (lf 1155211) (lf 1155211)) (lf 105015642841255) (lf 8634112179769926238370) (lf 864793387331960839)) (node (node (lf 1269787) (lf 1130534361105285182) (lf 1269787) (lf 1269787)) (lf 4765294659) (lf 131407344877742) (lf 123159530176596)) (node (node (lf 29140078370853) (lf 882796790993436692) (lf 29140078370853) (lf 29140078370853)) (lf 1679437) (lf 3318163) (lf 6715425585324827770924)) (node (lf 7449485359) (lf 14564384979) (lf 3440955) (lf 8043681241621995257920)))) (node (node (node (node (lf 286731) (lf 1117004865827897420) (lf 286731) (lf 286731)) (lf 35737416605737) (lf 50033349713947) (lf 3178833)) (node (node (lf 81605370723245044590002182) (lf 1130496975696117792) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 136902151184565) (lf 15504007335) (lf 98967589650476)) (node (node (lf 88521223397517) (lf 891789696731086860) (lf 88521223397517) (lf 88521223397517)) (lf 8412670172895966150788) (lf 1859763) (lf 15435956326)) (node (node (lf 1035927981531652258) (lf 6789194543922755797030) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 8707854109071898083468) (lf 3211543) (lf 94566456623148))) (node (node (node (lf 873787397950750852) (lf 1117021358502314090) (lf 873787397950750852) (lf 873787397950750852)) (lf 3959857203) (lf 14832804045) (lf 3457381)) (node (node (lf 1319057) (lf 1130500274633703462) (lf 1319057) (lf 1319057)) (lf 1564735) (lf 1925227) (lf 116560447045686)) (node (node (lf 87046201075363972919820304) (lf 7969714092754625363980) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 48933703852101) (lf 16577781943) (lf 6715425576528734748700)) (node (lf 102816082649251) (lf 1008921229187940496) (lf 3162407) (lf 1026919678603984948))) (node (node (node (lf 581639) (lf 1130534357749841932) (lf 581639) (lf 581639)) (lf 134152768102578) (lf 15101272225) (lf 3187075)) (node (node (lf 46732801187861) (lf 1130507971886301232) (lf 46732801187861) (lf 46732801187861)) (lf 35738356162593) (lf 1067481769849749676) (lf 116561655005256)) (node (node (lf 2886000675) (lf 936836688792256532) (lf 2886000675) (lf 2886000675)) (lf 1712329) (lf 991345) (lf 8486457122796149047324)) (node (lf 97318390243469) (lf 1744981) (lf 3244337) (lf 100064014762038))) (node (node (node (lf 1155085) (lf 1130517865746268182) (lf 1155085) (lf 1155085)) (lf 135802505322663) (lf 1603336999258325028) (lf 954873077803057159)) (node (node (lf 85232590831888008332066826) (lf 1130517868967493702) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 13624713411) (lf 131407344877742) (lf 14227996756)) (node (node (lf 88253503491431971867082756) (lf 1071947978161569812) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 44535388872717) (lf 3244301) (lf 8412535047308448284716)) (node (lf 4228243495) (lf 119311441649815) (lf 3350935) (lf 954868682575216704)))) (node (node (node (node (lf 548899) (lf 116556689178708) (lf 548899) (lf 548899)) (lf 91880723694654925561987088) (lf 14698569931) (lf 3342673)) (node (node (lf 11678122122) (lf 1130514567882424352) (lf 11678122122) (lf 11678122122)) (lf 136352328261812) (lf 16577781959) (lf 117659287601196)) (node (node (lf 990879889489084556) (lf 1071933684510261260) (lf 990879889489084556) (lf 990879889489084556)) (lf 98531217821735768226848774) (lf 2007269) (lf 15704506474)) (node (node (lf 31339370061861) (lf 7453313359374526644262) (lf 31339370061861) (lf 31339370061861)) (lf 5302214727) (lf 3162395) (lf 8412535051706494795828))) (node (node (node (lf 4630618117) (lf 1130485979237498892) (lf 4630618117) (lf 4630618117)) (lf 12550856883) (lf 15101288663) (lf 3408231)) (node (node (lf 14027071633) (lf 1130512369261789222) (lf 14027071633) (lf 14027071633)) (lf 96114251527134608856825886) (lf 131407411765419) (lf 125356540198966)) (node (node (lf 123705863938193) (lf 738675003700232212) (lf 123705863938193) (lf 123705863938193)) (lf 13490512069) (lf 2056427) (lf 8412535038512355262492)) (node (lf 8633913991695816810634) (lf 1728595) (lf 3309863) (lf 7527109351664846848054))) (node (node (node (lf 1638532) (lf 137999849668628) (lf 1638532) (lf 1638532)) (lf 34638307680279) (lf 7181475939) (lf 85771235328007)) (node (node (lf 10256777031044682629126) (lf 1130534360165761072) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 106115691323553) (lf 69826572574823) (lf 13422805064)) (node (node (lf 11476983971) (lf 792723697592205332) (lf 11476983971) (lf 11476983971)) (lf 58829979607107) (lf 794689) (lf 1053936877918584872)) (node (lf 1062946280693907620) (lf 1531270608053633044) (lf 3424565) (lf 864793390553235514))) (node (node (node (lf 81000834017446539126980612) (lf 1130494776270176282) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 9076653869361651925158) (lf 15369789637) (lf 117658213859356)) (node (node (lf 120409073885339) (lf 1130534362313244752) (lf 120409073885339) (lf 120409073885339)) (lf 14161633475) (lf 2056437) (lf 14362214486)) (node (node (lf 1026919682161262724) (lf 936859778536783892) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 112713566560397) (lf 3162383) (lf 8043618180232095678508)) (node (lf 11879702695) (lf 16577650839) (lf 3260741) (lf 1053947873438023744)))) (node (node (node (node (lf 1335429) (lf 8634112174264247173210) (lf 1335429) (lf 1335429)) (lf 106114751766673) (lf 9224362949183415074970) (lf 3490133)) (node (node (lf 5435957261) (lf 1130496975964553252) (lf 5435957261) (lf 5435957261)) (lf 105015911276715) (lf 135805726941351) (lf 11543756844)) (node (node (lf 2214846487) (lf 7305604284502109274124) (lf 2214846487) (lf 2214846487)) (lf 117661167575234) (lf 8523800631) (lf 774704900767809564)) (node (node (lf 1400875) (lf 7674728331454972461094) (lf 1400875) (lf 1400875)) (lf 44535523156041) (lf 3293467) (lf 864790092957876276))) (node (node (node (lf 1155205) (lf 1130494775330652172) (lf 1155205) (lf 1155205)) (lf 12550824083) (lf 1835222) (lf 3342703)) (node (node (lf 1812111379) (lf 1130500274902138922) (lf 1812111379) (lf 1812111379)) (lf 864796144299327662) (lf 9224435015574619766954) (lf 128655343566906)) (node (node (lf 123156108116112) (lf 891797393312530452) (lf 123156108116112) (lf 123156108116112)) (lf 14564270279) (lf 2056413) (lf 8043618171436002656284)) (node (lf 26941055131685) (lf 14430150867) (lf 3522857) (lf 8043645207327418089526))) (node (node (node (lf 106507) (lf 138004682096660) (lf 106507) (lf 106507)) (lf 101717107957927) (lf 15504007363) (lf 1053928081825431559)) (node (node (lf 12215050386) (lf 1130512370872401982) (lf 12215050386) (lf 12215050386)) (lf 106115624206496) (lf 69826438324303) (lf 126457528238156)) (node (node (lf 15235113123) (lf 972867685371379732) (lf 15235113123) (lf 15235113123)) (lf 981896882577490058) (lf 3219847) (lf 900825483422728232)) (node (lf 1433647) (lf 1098999269653364932) (lf 3359031) (lf 1035930176393625658))) (node (node (node (lf 112710479093893) (lf 1130507970409906202) (lf 112710479093893) (lf 112710479093893)) (lf 1515577) (lf 9003074083391570215076) (lf 10469900316)) (node (node (lf 981886983818403978) (lf 720652908340871180) (lf 981886983818403978) (lf 981886983818403978)) (lf 55531042054213) (lf 2056439) (lf 136354072559706)) (node (node (lf 88858040197222780681601030) (lf 7231844337501482516506) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 114912724033677) (lf 3293455) (lf 8043645201829859950636)) (node (lf 12819226795) (lf 136903762043093) (lf 3227975) (lf 7822338331533634011208))))) (node (node (node (node (node (lf 548869) (lf 109959619412040) (lf 548869) (lf 548869)) (lf 8781505959783715651750) (lf 136904298930377) (lf 3195211)) (node (node (lf 253969) (lf 1130534358689366042) (lf 253969) (lf 253969)) (lf 106115288719541) (lf 13208400238163494748198) (lf 15704342568)) (node (node (lf 15944730714125) (lf 828739301008375820) (lf 15944730714125) (lf 15944730714125)) (lf 117111747322053) (lf 2056403) (lf 15301738596)) (node (node (lf 126455515504802) (lf 6789149504627947126816) (lf 126455515504802) (lf 126455515504802)) (lf 8707800064226900869260) (lf 3277077) (lf 1026915281496997932))) (node (node (node (lf 1335443) (lf 1117012562812010586) (lf 1335443) (lf 1335443)) (lf 105564995944592) (lf 15101305045) (lf 3514795)) (node (node (lf 10805715085) (lf 1130517866685792292) (lf 10805715085) (lf 10805715085)) (lf 1126004372998078618) (lf 16711983305) (lf 128654940913716)) (node (node (lf 1318945) (lf 7231844329804901122060) (lf 1318945) (lf 1318945)) (lf 44535120453701) (lf 16712130775) (lf 7527046286976412385308)) (node (lf 102816082665643) (lf 101553901350691461298454544) (lf 3244321) (lf 954862084565925940))) (node (node (node (lf 13221798021) (lf 1130514566540247052) (lf 13221798021) (lf 13221798021)) (lf 1387139475112869908) (lf 15101305041) (lf 3506547)) (node (node (lf 12013756563) (lf 1130517867088445482) (lf 12013756563) (lf 12013756563)) (lf 1581121) (lf 15906676941) (lf 12885819456)) (node (node (lf 2617548835) (lf 828750296124751892) (lf 2617548835) (lf 2617548835)) (lf 1646789) (lf 1040497) (lf 864776898818342940)) (node (lf 97318390292645) (lf 14430134467) (lf 3326251) (lf 963870384271835190))) (node (node (node (lf 1269899) (lf 1130500273559961622) (lf 1269899) (lf 1269899)) (lf 105015642841239) (lf 1876069) (lf 1053944576715079738)) (node (node (lf 50031738724379) (lf 1130514570298343492) (lf 50031738724379) (lf 50031738724379)) (lf 5033730115) (lf 131407344877742) (lf 125358553464916)) (node (node (lf 55528357437477) (lf 891803990382395412) (lf 55528357437477) (lf 55528357437477)) (lf 44535388921925) (lf 3350935) (lf 810742498443296812)) (node (lf 3154468903) (lf 14564384967) (lf 3211583) (lf 900825486107148352)))) (node (node (node (node (lf 548875) (lf 1117004866230616140) (lf 548875) (lf 548875)) (lf 62125695672361) (lf 190221619183642) (lf 3211601)) (node (node (lf 1187979) (lf 1130500274231050272) (lf 1187979) (lf 1187979)) (lf 105565532897460) (lf 16577847527) (lf 100067101294636)) (node (node (lf 121506840682637) (lf 909804095509004300) (lf 121506840682637) (lf 121506840682637)) (lf 1630279) (lf 1728691) (lf 15436071014)) (node (node (lf 26940786663461) (lf 7010591501604692099110) (lf 26940786663461) (lf 26940786663461)) (lf 5436465227) (lf 3227927) (lf 1116987274044571692))) (node (node (node (lf 1089541) (lf 136347898544240) (lf 1089541) (lf 1089541)) (lf 3557187619) (lf 14832803997) (lf 3506533)) (node (node (lf 1450129) (lf 1103483074916057126) (lf 1450129) (lf 1450129)) (lf 69823350956091) (lf 61030076604459) (lf 117659958689846)) (node (node (lf 10625756967207516225552) (lf 6789149493632830849036) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 114912455614661) (lf 16577650871) (lf 8412526031313100505116)) (node (lf 129205167055019) (lf 114912656949392) (lf 3211559) (lf 1026919679543509044))) (node (node (node (lf 1179780) (lf 137999044263956) (lf 1179780) (lf 1179780)) (lf 134152566751396) (lf 15101206689) (lf 3219847)) (node (node (lf 10182836931262867980292) (lf 1130512369932877872) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 35737953509409) (lf 1957999) (lf 125357748158536)) (node (node (lf 11208532131) (lf 972865486348091412) (lf 11208532131) (lf 11208532131)) (lf 1777865) (lf 991297) (lf 8486529180390187106332)) (node (lf 130304007577741) (lf 46734814781461) (lf 3309873) (lf 7527136375461634375738))) (node (node (node (lf 24740152582149) (lf 1130534358420930582) (lf 24740152582149) (lf 24740152582149)) (lf 135802505322647) (lf 1603336999258325028) (lf 94568469331996)) (node (node (lf 85232590957989897410068490) (lf 1130534361642156102) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 13624729795) (lf 62129856716849) (lf 136353669906516)) (node (node (lf 810742502000967812) (lf 792726996127137812) (lf 810742502000967812) (lf 810742502000967812)) (lf 114912724082885) (lf 3260685) (lf 7084387488397454164012)) (node (lf 7449468967) (lf 14430134471) (lf 3547567) (lf 981890279399964736)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117009264277127252) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 91882494582086001678942224) (lf 14698569883) (lf 3375445)) (node (node (lf 1187857) (lf 1130517866417356832) (lf 1187857) (lf 1187857)) (lf 1531963) (lf 15503777959) (lf 119858310889516)) (node (node (lf 120956816408716) (lf 6051225687487578062860) (lf 120956816408716) (lf 120956816408716)) (lf 98531217821735768159698950) (lf 2007253) (lf 16643981424)) (node (node (lf 10920724719606218145828) (lf 7674674288259443916838) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 7449731147) (lf 3195163) (lf 819754095744565300))) (node (node (node (lf 2483200005) (lf 1130488178260787212) (lf 2483200005) (lf 2483200005)) (lf 12282388643) (lf 15034171606) (lf 3457387)) (node (node (lf 14027202705) (lf 1130514568285077542) (lf 14027202705) (lf 14027202705)) (lf 106115691405495) (lf 129207851638955) (lf 128655075131446)) (node (node (lf 123708011454621) (lf 747682203089190932) (lf 123708011454621) (lf 123708011454621)) (lf 119311039013063) (lf 2056411) (lf 8486322014807327686684)) (node (lf 8633913990596238000266) (lf 5839167571) (lf 3326247) (lf 8043618185729653817398))) (node (node (node (lf 1638544) (lf 138000118136852) (lf 1638544) (lf 1638544)) (lf 34638307581975) (lf 7181492323) (lf 12885426183)) (node (node (lf 10256777044238822162438) (lf 1130507972423172152) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 106115288670369) (lf 62129856897103) (lf 116561923440716)) (node (node (lf 12013854883) (lf 882795691481792532) (lf 12013854883) (lf 12013854883)) (lf 99739700883462732043010058) (lf 3162371) (lf 94566456066088)) (node (lf 1062946280693907596) (lf 9003002018649834406084) (lf 3473717) (lf 864793391492759610))) (node (node (node (lf 81000834017453136196747268) (lf 1130496975293464602) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (lf 9076626847213796245654) (lf 15906676933) (lf 125354795368476)) (node (node (lf 120409073868947) (lf 1130534362850115672) (lf 120409073868947) (lf 120409073868947)) (lf 15235375299) (lf 2007267) (lf 14362329174)) (node (node (lf 1026919682631049348) (lf 6789149499130388987926) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 121509793849485) (lf 3211535) (lf 8633913990591875072044)) (node (lf 12819243183) (lf 9076770979996205891734) (lf 3342661) (lf 1116998268758130752)))) (node (node (node (node (lf 1597573) (lf 1035947768579670106) (lf 1597573) (lf 1597573)) (lf 864788446912544912) (lf 15101305051) (lf 3359067)) (node (node (lf 3288604689) (lf 1130500274499485732) (lf 3288604689) (lf 3288604689)) (lf 105015911276699) (lf 131407143297191) (lf 100067638165556)) (node (node (lf 4228128799) (lf 7674539165976971395084) (lf 4228128799) (lf 4228128799)) (lf 126457260597442) (lf 7986798679) (lf 810733698323644444)) (node (node (lf 58827831877675) (lf 7969930279830390702118) (lf 58827831877675) (lf 58827831877675)) (lf 62128917192783) (lf 3326235) (lf 8043681235024925491252))) (node (node (node (lf 1351813) (lf 1130496974353940492) (lf 1351813) (lf 1351813)) (lf 6863008549520194945170) (lf 1786070) (lf 3482023)) (node (node (lf 1812127763) (lf 1130507971483648042) (lf 1812127763) (lf 1812127763)) (lf 105565935583414) (lf 9224444022773874507946) (lf 12483166266)) (node (node (lf 123158188531868) (lf 936833390257324052) (lf 123158188531868) (lf 123158188531868)) (lf 1646791) (lf 1941725) (lf 8633913981795782049820)) (node (lf 26941055131661) (lf 14698586323) (lf 3162411) (lf 864791191529979958))) (node (node (node (lf 221195) (lf 1130488178931875862) (lf 221195) (lf 221195)) (lf 105015777091751) (lf 15504007331) (lf 1053928084040663068)) (node (node (lf 14362534034) (lf 1130514569895690302) (lf 14362534034) (lf 14362534034)) (lf 869299194036617376) (lf 110620845065368920025317422) (lf 13691125836)) (node (node (lf 8338730055520019054755) (lf 1071946878649925652) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1053954476615417994) (lf 3227907) (lf 981894675969933352)) (node (lf 3288719403) (lf 1098999269854716100) (lf 3408183) (lf 1035930177333149754))) (node (node (node (lf 112711552966797) (lf 1130512368456482842) (lf 112711552966797) (lf 112711552966797)) (lf 35737953558581) (lf 1892455) (lf 11543085096)) (node (node (lf 981886983751221386) (lf 738667307118788620) (lf 981886983751221386) (lf 981886983751221386)) (lf 55531042086981) (lf 2023651) (lf 14630764634)) (node (node (lf 88859811084653856798556166) (lf 7305631313796454940698) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 130306155323533) (lf 3326223) (lf 900814491930394668)) (node (lf 16040452267) (lf 123709622509769) (lf 3260743) (lf 963880278936961096))))) (node (node (node (node (node (lf 155655) (lf 1117002667207360584) (lf 155655) (lf 155655)) (lf 1450033) (lf 1008925627905638600) (lf 3244363)) (node (node (lf 647199) (lf 1130493677161185312) (lf 647199) (lf 647199)) (lf 136901614297269) (lf 16040911075) (lf 917544)) (node (node (lf 18143888187405) (lf 855760899175251980) (lf 18143888187405) (lf 18143888187405)) (lf 7822338331541218279556) (lf 2056371) (lf 15301853284)) (node (node (lf 126456052375714) (lf 6789149506826970382372) (lf 126456052375714) (lf 126456052375714)) (lf 8707854109071898132620) (lf 3326229) (lf 1053936878321745964))) (node (node (node (lf 1597587) (lf 1053967664647323748) (lf 1597587) (lf 1597587)) (lf 1466419) (lf 15101305037) (lf 3375461)) (node (node (lf 11879456909) (lf 1130534359360454692) (lf 11879456909) (lf 11879456909)) (lf 1126004372998013082) (lf 15436906696) (lf 12080513076)) (node (node (lf 10625612834976808796176) (lf 7305631306099873546252) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 48933166964805) (lf 16712130743) (lf 8412490002516081475612)) (node (lf 129204361732267) (lf 123709085556937) (lf 3277089) (lf 954862085505450036))) (node (node (node (lf 188423) (lf 1130517865075179532) (lf 188423) (lf 188423)) (lf 11363446580124630417428) (lf 15101304993) (lf 3252619)) (node (node (lf 14161240211) (lf 1130522265135022122) (lf 14161240211) (lf 14161240211)) (lf 35738356228145) (lf 15906676909) (lf 12885934144)) (node (node (lf 2885984291) (lf 882793492458504212) (lf 2885984291) (lf 2885984291)) (lf 14564335817) (lf 1040481) (lf 8486421093999130017820)) (node (lf 97318390292621) (lf 14430134419) (lf 3457325) (lf 8634058111277509328950))) (node (node (node (lf 1400971) (lf 1130507970141470742) (lf 1400971) (lf 1400971)) (lf 100617327796375) (lf 195719848542276) (lf 918839882200645639)) (node (node (lf 50031738740763) (lf 1130534361507938372) (lf 50031738740763) (lf 50031738740763)) (lf 5033746499) (lf 16040935598) (lf 126458065109076)) (node (node (lf 55528894308389) (lf 936839987327189012) (lf 55528894308389) (lf 55528894308389)) (lf 44535388921869) (lf 3178765) (lf 810742499382820908)) (node (lf 4228243499) (lf 16577667287) (lf 3277119) (lf 900825487046672448)))) (node (node (node (node (lf 286739) (lf 9150548947436481200212) (lf 286739) (lf 286739)) (lf 62126769446953) (lf 1558295504352788506) (lf 3244369)) (node (node (lf 1433745) (lf 1130507970812559392) (lf 1433745) (lf 1433745)) (lf 136351858475188) (lf 16040911047) (lf 109962706092076)) (node (node (lf 87971467575436) (lf 936825693675880460) (lf 87971467575436) (lf 87971467575436)) (lf 98530627489893313900199942) (lf 9224480056518695862450) (lf 15704391786)) (node (node (lf 31338833174565) (lf 7231952430489609371686) (lf 31338833174565) (lf 31338833174565)) (lf 5436465223) (lf 3277079) (lf 7527091336166825705524))) (node (node (node (lf 1409392645) (lf 134699569807372) (lf 1409392645) (lf 1409392645)) (lf 3959873587) (lf 14832738461) (lf 3539301)) (node (node (lf 1712273) (lf 1130504672680280102) (lf 1712273) (lf 1712273)) (lf 69823216705591) (lf 1630361895557480490) (lf 119858981978166)) (node (node (lf 10625756967207516209168) (lf 7674737324360576057356) (lf 10625756967207516209168) (lf 10625756967207516209168)) (lf 119310502125765) (lf 16711884985) (lf 8486313007608072929308)) (node (lf 6862972516324592599178) (lf 123159329734800) (lf 3227943) (lf 1053941276368257076))) (node (node (node (lf 13422952580) (lf 137999446966292) (lf 13422952580) (lf 13422952580)) (lf 1499191) (lf 1013430876934635680) (lf 3416479)) (node (node (lf 10182981046450943836164) (lf 1130514568956166192) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 106115691389105) (lf 62129856929895) (lf 128656283091016)) (node (node (lf 11476967587) (lf 747687700647411732) (lf 11476967587) (lf 11476967587)) (lf 58829979623499) (lf 925793) (lf 981879282806915112)) (node (lf 130303739076749) (lf 48933972254741) (lf 3375413) (lf 8043645209526441345082))) (node (node (node (lf 80999653353768227677749252) (lf 1130491477735243802) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 135801968320663) (lf 195719848296484) (lf 100066027552796)) (node (node (lf 102814874558611) (lf 1130517869235929162) (lf 102814874558611) (lf 102814874558611)) (lf 14161600707) (lf 811091) (lf 125358687682646)) (node (node (lf 1026919682631049378) (lf 909834881834975252) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 114912724082829) (lf 3293453) (lf 7379535393577343860780)) (node (lf 7449600047) (lf 16577650887) (lf 3178821) (lf 981890280339488832)))) (node (node (node (node (lf 1138821) (lf 9150566962934502342742) (lf 1138821) (lf 1138821)) (lf 91882494649641645491191824) (lf 14698504347) (lf 3424597)) (node (node (lf 2214731789) (lf 1130534359092019232) (lf 2214731789) (lf 2214731789)) (lf 34638576050203) (lf 131407143526567) (lf 125355869110316)) (node (node (lf 120957017759884) (lf 6789095450437302304780) (lf 120957017759884) (lf 120957017759884)) (lf 127008023060679) (lf 2007221) (lf 1032304)) (node (node (lf 1333096278779019300) (lf 7969822193439333613606) (lf 1333096278779019300) (lf 1333096278779019300)) (lf 7449731143) (lf 3244315) (lf 819754096684089396))) (node (node (node (lf 4630683653) (lf 1130491476795719692) (lf 4630683653) (lf 4630683653)) (lf 12282388627) (lf 15034171606) (lf 3285391)) (node (node (lf 1204243) (lf 1130517866820010022) (lf 1204243) (lf 1204243)) (lf 106115691405487) (lf 9224444023324234498250) (lf 12214730806)) (node (node (lf 123708011454609) (lf 828746997589819412) (lf 123708011454609) (lf 123708011454609)) (lf 14027399367) (lf 2056379) (lf 8633895967397272535068)) (node (lf 8633913991695749628042) (lf 6107603027) (lf 3408169) (lf 8633913996089433210934))) (node (node (node (lf 13422952580) (lf 138001460477972) (lf 13422952580) (lf 13422952580)) (lf 93696104730989123407855654) (lf 15772459235) (lf 837755301926486044)) (node (node (lf 10256777044239291965446) (lf 1130534360702631992) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 106115624272048) (lf 69826438324327) (lf 117661435084876)) (node (node (lf 15235080355) (lf 891802890870751252) (lf 15235080355) (lf 15235080355)) (lf 99740291179273090748661770) (lf 3187075) (lf 98963563118632)) (node (lf 1062944631225090188) (lf 1098999269854716114) (lf 3506485) (lf 8486421110491804434490))) (node (node (node (lf 86321394720901) (lf 1130500273828397082) (lf 86321394720901) (lf 86321394720901)) (lf 9076653869361651826838) (lf 15906676901) (lf 126454307012636)) (node (node (lf 837755303000948874) (lf 675616911396077580) (lf 837755303000948874) (lf 837755303000948874)) (lf 1613893) (lf 2007251) (lf 128657491050586)) (node (node (lf 30239321546787) (lf 6051252716781923729434) (lf 30239321546787) (lf 30239321546787)) (lf 130305886871693) (lf 3244303) (lf 837764096207568940)) (node (lf 16040468655) (lf 1777753) (lf 3162439) (lf 105561572900928)))) (node (node (node (node (lf 1204363) (lf 1053962167089184858) (lf 1204363) (lf 1204363)) (lf 105564995961004) (lf 14832853205) (lf 3440987)) (node (node (lf 5436088337) (lf 1130507971080994852) (lf 5436088337) (lf 5436088337)) (lf 105015911211163) (lf 9076870067985174806694) (lf 109963242962996)) (node (node (lf 2080595991) (lf 7969687071156861091852) (lf 2080595991) (lf 2080595991)) (lf 126458200129735) (lf 7986798647) (lf 1026906483658653724)) (node (lf 90067113590792198824411146) (lf 62128917192781) (lf 3440925) (lf 9150485879449511854132))) (node (node (node (lf 1613957) (lf 1130500272888872972) (lf 1613957) (lf 1613957)) (lf 1482805) (lf 1843297) (lf 3359091)) (node (node (lf 10403111059) (lf 1130511270018580522) (lf 10403111059) (lf 10403111059)) (lf 105565935583406) (lf 15906726117) (lf 12483280954)) (node (node (lf 1008911880453062800) (lf 972862187813158932) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 14027399365) (lf 137455329968348) (lf 7379562406379015110684)) (node (lf 24741897609229) (lf 14295916739) (lf 3195179) (lf 9150485880549023481910))) (node (node (node (lf 352267) (lf 1130491477466808342) (lf 352267) (lf 352267)) (lf 105015777091735) (lf 15772442819) (lf 837769590141796359)) (node (node (lf 117659959222418) (lf 1130517868430622782) (lf 117659959222418) (lf 117659959222418)) (lf 106115221553312) (lf 110621361574202983892762670) (lf 136353133035596)) (node (node (lf 29140078338083) (lf 792724797103849492) (lf 29140078338083) (lf 29140078338083)) (lf 1053962173263995018) (lf 3252619) (lf 1117012562409111592)) (node (lf 3288719399) (lf 1761367) (lf 3424567) (lf 1053944575842664506))) (node (node (node (lf 6346382602072256233604) (lf 1130514567479771162) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 31339772813353) (lf 65428391780423) (lf 12080021544)) (node (node (lf 1286173) (lf 747674506507747340) (lf 1286173) (lf 1286173)) (lf 97926090784102505085681668) (lf 2023635) (lf 125359358771296)) (node (node (lf 88859811120685952419553286) (lf 7674566195271317061658) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 121509793800333) (lf 3178773) (lf 954857686519414828)) (node (lf 12819226791) (lf 136904298930391) (lf 3293511) (lf 963880279876485192))))))
set_option maxRecDepth 524288 in
private def p17813 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe5c45a89e1116529ce023808b140e0362535c0b7017a29aa538c0a1011529be12189f7053129b60dc81bb1446230a535ca0110e5210e29a853300d227841af884306de23aa534c3df0879299e08d811f10dd29960dd883894c722d424088e88ad319342b44a0d941a0852530c535013a028444489ad116d297e51e884294bb11a431fc4f10c7e189a52dc64d0b7d26e64dc85ae94b301245234a578232040c045807114ab15cc325856694a7018c01d807e8fbb14dc29987dd09a21f62528c53b00760452527c395072e23a22b2c601011615942be4a4d8aee022a525c6470bf529262d986230bfd291e0a5817c919b2334522c48114870b9c18a4a3d8a6a28f2520ca0103f600940db4a3d87e210f2509c5350a660e541cb88cf13c22332507c065141d1c3e385871709ae1c3a473c04711cd1e3650981ff0a6e1e340ff8a3c947f00f44e2475381420e443a945cd8b9a022a51ec0ab0126005c0264a3b809a00f44284a258156289251bc01902620132515c04701a1289e0348092942707fc29b8a2a91cf239c04547f38c8e16323f8c5330fee1fcc26b87f0940f16344dcc6470aed239e2bc89d901a11d4e04584ed0b9b15ec10b85638ac617323a8c05d00be21d22c4c64b0b11166631b85988d1f14cc3a9875509ae1d4232bc03b00a1156e2fb85a0833b156c031868f0cae239c0ce8539040e074c0fd855b00c61a3c04948ed821628da473c55b00821a3c026455b833a197442d889703ea212c0dc8537057e0b142ad80ff020628dc442455b812e284c02d81270b46156c2b4806f005a279a2cac64d0b29197629c85370a6607540ec806703f61972347c19d0a7214dc299808d011e0afc10d80a303aa076432ec14f036d067651188c90d1e067442d88d3037a212c052865d0d1e288c464819d10b6234c0de884b00c606ec4538041010614ec29c853511ce26b44de838091cf0d8c29a853313c20dcc1b788ed11ce23cc025838f05c60c9421c843d087e0f7c4dc45f78c9617da46bc64d0ae919760ce885b0d1e288c32e88c890b714dc0fa82d3057d197646981bb037a0284453884b11e601044e245ab8aae09d62d08128833b225c42d8a270a6e067404782bf015a0b7a0ceca2311921a3c0ce8a27146209d413488b903ca052c12788971426235c50385ab0caf024c0fa88d2833b14ec29b853300c60194089865d033a195a2d5c04903220b340bd81270b56192c2d04a398116282e50585a0940f225c04b809d1096234c03181f5012509d65138a31049e225c50985370a0e13ec436804704ea07fc15f82c505be281c06885890aae168442d8127012a088242dc0ff146e216c4424a378a6e14d451ac06501f528c629b82bd058607d416f4a278a6e289c51888d3059e0afa519c53705a20afa518ca2311921a3c0dd88a7037a212c517c041145b028c0264a298b1e18dc2d84a278d1e288c464808f03ea234c0dd81bd114e212c020804c9407168c2c0c64d0b011a3e29b8a2914061a3c1428a2705851a3e5148a03059e234c33e868f0a6e05bc453818d1172289c515c25d0585280e33e868f11ae28ac0b788a70326234c5138a029457141c279824a945314dc15f8a278cfa023c0ff81f51172234c0c688a7144b00f4026463f8ca218fa511c5370a6605d60338174940f02dc05e8a06944301a41b04a1f8ac616ca50ec03b0099286e12f80da943316cc04585630af5283e29b8535141d05d60fd81b282df05bc00d8174942f14dc12f82d1057928561a18052942714dc29a8119023622144368a1180ca283e05f80fc8427084c506c08b0b92282e325857290b7040442d468f8d1e27f43c4804c93fb14dc4d8c08f058523d60a681828d1f1a3c3c489e48f1b0b7c15f47898a72140c279803d007e11ea347c78913fa1e3427d84f30a620a1c250868f11ea26c44798329065623b44d788e6936323d429c850309e6282c47689b1063a11ec00e802902d9282e1938a0a8f1327f43c44a0b91ce282601f89a8940f28044424a05814601423c6c4a50f131e342a28788940702b41104a018a6e14d44ffc06501f927f62a1854b0f1527de4fb85e082af05540ab850e93e310bc4f849fb80f20e2a084c0e50211174632785d093f3149c28882890a61176e32885da93ef19442e746438c8613c230bc6490c2d27d6062850e8c2b185430ec6510c39174e09a844e8b3f167c32485d288c70094013846293e710bc03c8133022527c60988079022527be0fd81ae93db07e40d849eb82a2053c15449e9854a0aa4033814f03f606c24f3c0ad009927961a6805293c70bb41ad49e180d20bb41b049df8b56192c2e442a98a6e0aa24eec3f108690016055804e800300140018001071e0ca41f0830f01a6276e2fe89d98c6e163a4ebc31d13ab1224249850e93a701a4299836093a302cc1a4804e939f02ac09c49cd815604ea4e5c0ab009927260558343009d271e213838a938b0d2c02849c3899214fa4e0c44d076126fe0568050937b0d1402849bb81620b5411149b9861e26de1d089b58bee192c305435b80d20d6a4d9c53b089d1116222853e934f01a417589a693630cb44d7c2e9063926b6226843893570cdc18e49a9815e0cfc02749a786da0d6a4d2c3370635268e19b83b0934310bc29f46298c9e18a21e0c0c701f10efe1df83c10055267e0a981f90315) (ReplayFast.packedGroup 6 0x28b252aca5503ce07944584a5594aa22f22c2c6370b0929b627683a294d70b2c0934a6394c621b2533c8cf117612b446948b391660c3a43ac491030920a641488751175299602f8a7294c712b44314a61919212044544a5583d622a240dc8b1033a14d428184fb0a66127c46d848110351eee16587ba9427284c4694a0b941622f240fc363075918ce3208632903b13b429a85331046207c26b881c8fbf0b9c3ef4a4f816a024a3d7c7af0115291e2fc86058c9a181251cc06703e2024a1afc06906bd281e0458a0701a528de29a88df135a223a459c5330bfe188c2d988b302f9274e29a89d28fb714dc3ed4a0183e6024a3eec12100ba28023edc7dd0fb51cfe165873e946307840f588aa905707f44154a198a6a10f41ef812100ba28f450588a91402218a505c53303fa123c27546a58a661a92500c0bd11c70954539419d833a238a476c53311d926e630583a291db22cc3c648d7908a07540de876c8afb15f40454565852e14cc29b8564907320e444247df895a0d622b2c4ad0a821f7a189c565062521e62b9808a8edb0b2c14b876c90eb20a40f088bc90b7022c50685730c96172441388bd0376227a3c6ca1902f9193e29a8533072a0e5c3c646418c9e190427847bb8a6a14dc3dd87ef055e1f3a426c297056120ae23e84ea9053079c0ee88ca904f0b2c10c47af937205fa3c6c89313c222422f3c6370bcd1c4e0458a0b02591c263f985968d87005404588d70ab1170e31185c28d7717ec18746b587d203722f8c6470be118062f586008d4b07dc273468594aa022a33cc5750115197645d82971195090603382408bc70a5c0cf45e180be067a07dc0fb0115177e29c85330a6e07640eb81f1036d090629985370481138e248820109c5016602c884c8b730f7c21b43618162088a14cc1f30445016602c853305131c4c2a486c2850b14ec08a8a51145909060a981f9036d016602c82410512177a141c8750e25097e35286e9019619e2120c05904be1a1429988790f5e0a0c120871110e227944fc425f89e6141c142824a845f175431e85b882db28e409540fb8c6e15e202cc0fb00b214cc35a82af0e2503ee29b85330d75016629985370d7614cc35a8a4700b214cc3614059845e1a14279850700b203ec46a824b053103ee29b8a3110b60b0c0ff80fb0f1a21da07dc85b09e6141c50088ed0496009400c865d02d9016611786850a6614dc2f080fb059e0b0c0ff820300b205e412f8a01004a00640b9828f09421c2212fc87704be0d8207dc5e1045e21ec41388cb05aa019429a853701fa03ec29d80250032178c0b6482780ca14d429b820705b603f451b80fa8bc7072c08b45e18516177e527853310e9016602c88aa845f13cc283824d045e0a66342853304fe1a92117ca4f0a3608bc34285330a861ebc14c85e10bc6194432485cf0bbe090c12b816702f2209c2a2882a904f14cc2a288290942209a3d7ca4f0a6615143d74a4f8a661c4a523c5330a921c4a2bdc57b011529061158244944708ac14c46858a661a124fec13505b523ae52388b388fa1382450c8dd072a238a430c0650a6614dc43048758a861c42430c1b5109f0094500483990ea12b443f478d90e6064443c468f8146294a2dec5bd0d1e20c408088348d1f041c081884c8b7b213c4378105106d138e29984e28abf280400c80650a6a14dc07d853b0b79097e12f801914a21a3c50d855e8d1f0b444e7425f9396157c12f89fd0099196e1158a6e8b7b28b408b455f94ce217408c885e8aaf022c46b85be8953192c2de4361833a01642af804903c61e3428184fb0cb60274475836100c2022c2b985570ace12a424f8861005a00ec01e803f0cba288c3c3868f031a20e4450836900e51e1e3c38a651079218627d855f095214d42828053069a0fd421e44a989520cf402944a9867a1e2429b8055011e27f415f828909510d860ce80590092078c29b85350a660d844f088b3067a0154029808f014600f415f884510c20b1402d875286c31e340ce853b0a7214d4299850309f6127c5198a4100d20d841af801d05d628b41c54a4191de298c276870a93cb00f44f24a33815e285e1a5805491d714d428284fb07220e541cb88b311d610f421c8a0f88920fd2459c5350a66278447780af066e0152421c397072a0e444218a4f108a23bc19b889b8076281232dc0590cb6067244ac14b09020602443c6470b5d218653688a28f0f07040de889a8cb7196c16880ab0272013452880191401196e02481e30a6e196c026808f014602bc15f865d106e22541628a2300b61d4c0de888a8cb714ec00c803b007a280432e88370226221c427886f020a07040c6871a8abf097c4fe80db01a300640264059833a078c3c6853714c20164068825f142e0af416182c5012207ec45480db141e21cc4448119116614ec29a8533004e0d844298111116a0404256865b011615cc2ab84390b4210fc09540d18f1a0164530819d0a6a14cc43080d10236047c44488731466019450088ed135a07ec013865d107622dc4548361037a13b445a84ad0f0d016629b853300b2017402f8873148222a2068c78d10c229ac023819d1166078c29b8535011615cc2bb85570abe16842c680d111120b4415e824f14d229ca068ca6b008e14dc29a80d101a6093c1ef82bd058a29d6096843f086d22ce29a8533072a)) (q (ReplayFast.packedGroup 6 0x83c475404f80ba01b429a8121146206cc07d89ad02da22d446788f111de01241c880a109da022c2b9864b0b92182c26d80ab02720504528843f009d136e46782c5043228940c688a2840b14dc3e987f7055e1ef20b6c06d036603ec0b689ce809f013c19183a482db134402e8121146205b429c8535135a14dc1028a2503a6136c4548899116e0a5c0dd84ed0eed136e29a89ad144a0e54162812100ba28b402487870ea6211c452818d0af1081610285330a6e299c32e80ab0cca024a0b6c2c50a6a26b446988f3015628941c680a109b605b442581b914a6177e09a84388af3070404c821289b7229c04c81c102d9134603385330a6e02ac512804d003600ec2ef81b482db22e44538049031a084a07dc06d05b606cc518812100ba14ec29a80fb116a233c478889300920b2c04e84d100ce05b4035803b014610e421e86a5089e16342d386370af2210c045416d919e224c04e805d0a7614d429988450226040c3a287430872136c21f816c89a3233c44982cb11e20b6c299853711860a5c3e887d5073713443e940fb80da0b6c0d9839b145a03ea2c6c43f014600ec09580ff0d76020207dca310242017429d8535022610e421e843f07be03ec44488970c9e20dc024809901161f742bb885f0c8e28f42fd8a45112103ee090805d059602742c6883b0206196407d458d8242017402480fb0206212c1ca87dd011620cc2bb8a5f0c8e0b9c24085fb062903ee29a853301f5155e08185410e890e6e51888ab111a284c4698a2d0092048402e8535107e025c04585770c8e17ec21e83df0fba219451e88cc833f0a5c02e85bf0aca067c0de884a870f029404941b380da0e1c29c853300ce07f429b81b3036e053c0ec80a301250e1e0368a31024201742ab88b5118601240a582970b1a1cc446188cf0a7614d429c853703aa21140de8099033e16fc3268575011626b44778387071e1dc4474839b06d61dbc19988e48b1b14ec29a82db11261634051803b087210f435289c5089d163646188cf0a7214dc46b45578a6a16344d6806d1462048402e85350a6614dc16d8557115222ac44482970596027433187d10f9e0d4404585730872192c21f85a10256040442946bb874e01422abc06d0b1a28c416d8535087210fc51680490242017429d85390a6614dc0ea81130e820a5c0a587730d761db441b81bd01321dd40cf83510aad1db614b86bb0a7614e4299853705961db43e88787069e00f43e689a907111dce14b804900ba14d42998537111a20fc057809702061c8c39e873b037e0d3c1a88a57005e28ea3a0c12100ba14d429988bb107a222c0818099059603ee09587430e82169c1a880fa8e9315e404546bb8a6a14dc3e78773059606f441b458d80da1aec45482970b1a1cc445588a9116e14ec29c853703aa0e1c41d8367037a1dc235dc06d0b1a1cc435d4737871a29c235dc535087a0f7c21c844b087e0124518853b0a7214cc29b81d5070e1cdc14b86bb11a2211c0de87750ee60d3c3b846bb8092048402e838d0e9220fc42480a101161f742bb88330c8e1aec52f4749871a0a5c05580490242017429b809b06ce022c3b88573037a06fc325889d0c1600f41d08323009d1cde29a843d07be28c4090805d117620f446288c701320e340458a190aee230432386bb85ce0ca435d47318076272a2c6c53b0a6a1634051803b087210f422786a587fa013a330c38d0116028404f888c8b1b14ec29a850709f610e421e844f07d209e42c6465f91be237429d85390a6621041c3811306ce040c3a445c1807a279a2c6c53b0a7214dc1c381130cbe0a5c2c6866104aa22dc44485c11075198629b885f10d61704419465f918a222c454883d10c60d9c08182550e61170608183670e71163629a85330a6e1edc3da834f0f6501b603680670a6e14cc0f881b7015a006c02642858d0a01ca036c50309f614cc29b806d0d4a20e4090811f11ba22c445e819d10ce28f4256849f11b6206c24080e70fb101b63a8853b0a6a141c27d85390a661e2413c86a510720a14530806d11ba22c40ce8867015a12b42c6825111aa170421c843d07ca113c19b8051007a00ec52885bd03ae227c42081bf0e51170605682d50b1f29fc09c458d8a6a14cc29b87b70f8e039439b8a5106a70cf4028406d8a0e13ec13c8a550a6a14cc29b829700da22d443488f10092052c05e82550f721edc26b8181087a16cc1ef86230b220362036c50709f609e452a80ad00da1f2412a856510d901b614b85350a6614dc32f86610f6a1edc1a88a63095a0d4c05e88b9029610f41ef87dd01b2163c2c686370c8e15842e08597002a067c074802d00da06e407f807f109529863c480ad0a6a13ec2828439087a0fd41fe80548f93159445c42858d4a20e428384fb0f1209e452a8535117a230c4548863119202b412a83950f9210f41ef87dd050a26b419b888b012e195c41e4285815a14ec29c88c5013620f401d828507020ccc02842858076018c056828501011f26464850309f6230424f8a610a821f223c4c6a5147a1e2253cc10310811e263c48a7d139f29e44e74a7d8a0e13ec53e4a7f94a201323c4c4fb0a06127c056853b0a6a10e421e83e90f12113a41cc83900b11e261a584a70f12014253ec2d504e629ee53780da94f329444e54a7781ba29be00c89ca80af00fc02b4a2d8076) (ReplayFast.packedGroup 6 0x1240be417f809205fa06cc04701b1034e02380d281ab011c06a40d7808e035a1aac06106a901c602d80708347017c0d1435980c20d622c7c6490c8513ce32384f28b07191c2c1458d8c9621e226dc64b09b515e632586028aef17b42ec45758bda16ea2b9c6250c411596312861a8ac318f431a455f8c7a18aa2aec6510c6115662f5863a8aaf17ac30945558bd617d22a0c6230c7114c631b85a689c7193427145078c9a16a2278c64509e100562b0801489e7157400a44e38ab2005226dc5550029134614b812103ce0ac20ebc11903ad12f603389ec8977019c4f744b9815e268a25bc0b31381020e0318082849b145c126435d80d20d7224fc533097106de03381b6835f019c0d741b180ce06c20dac06703690a9629b82a487af14541eb447b8a6612ea20dc53508350206031808080ff018c03f445f8a2611ea1eec51507b90f6628a83d887ab14541ea43db8a2a0f6a1e0c53309790e6e29984b68497145c12543898a2214c2153c537054d0a8e29b82a2870301941e040f980ca03e207bc06501ed0d46176831a851f00f44df4241815e28fa102c03f1391075e02e80bb020203a20d9c45f0055067e260853e833b18f42e3416d8992074a09ec4c9070103f6225813a81f7112c09e40918c4617a2045c5eb0c1101b63258592809f013c03285350a6e01b453780fc80db157c0274059813a018439b84410b5615ca027c04f04820164271883880b301b4027808b00b2232c0558241117a237429d8539144a013444f81d30076294401f81bb10ae210404888d880b302ac120853900b101b604589cf011602ac07d8297009e09040368829024213cc28385390a6e0b1416b8a2500aa01340e9801b00762944126816d033a093c42685e50c9a067c4678859108a1e1c0828722833f159446988a7028e067a0cec28f0946061a0b6c04f011604e6055804d0036080443a40fb80da013c120808b0156230c45d853b0a72289402681d30076294401f8855107a1e1c45f8091871204141b4872480b3289402c80b103e60882045c04f048214e4299806d0116237446588bd09c606742568091015e0d2c028803d007629440e987870b7a1ca2048c08b11ba013c12088bd09c60674256888f145a197a045c06d05b6013c12085330a6e022c467889311860b2c14b87d50fa2138c1cd88f08117013c03680910272022c14b80fb01cd022e05782db048220a445d88c911160b2c04583370cae222c29d81130aae20f2045c2411176222c165809d072a04843a885351182012c04585730c9616840b680630b1a10e20b6c3950ea2048445d888b013a012c04585770c8e17ec17382cb0a7614d42998113107a1d04081843f0e861d1421b84d707be0c5209cc04f00da0b6c120809102720a5c07d853b0a6a10f421c844f07fa014a09cc8bb1192222c46282cb09da15043fb40fb8a7614d429c85330a6e00ec528803f0b7a0e2439d873d069e1ce2073c0af00990246271804e80db013c2e080ad03e6090429c822100b328740eb404f80da013c43f80590122134441c4091815621cc43d8a310b1e14d421c844b110610f41ef8877135a2204050838d01560124030887b058a04d45128871028a0634048812310ba28f40b6887c8123084c2bc81b914a620d202cc04f10e6012443f806100da21ec518887700b214cc29b82db10de0474165809d01ce20e44428067072a022c2b9864b0b9203ec0488213104e06e426781b502861e3207dc88510ee21ec283850309f6220427687f1040a03ec24f40e790f621cc02c850709f6039c1c9835110fa1eec07dca3d04f1039e04e811d0092018404585770c8e17ec29a853309c211f4247843d027221f2048c0af031a28fc438404f80da017402788dd1162232c048812501f606744508a37014213b40d9819d1162140c27d811f10ce28f424f88db103a120407387da8367289444f818d03be012450681bb09a222f207dc1251162232c29a8a370872112c47080fb144a227a07dc535087a0f7c1c681df009201740a2818d01f6047c4338a3d11b605b61738329116503ee0c6814501420e340ef804911d9024602788b100da232c0ef804911ba017429a888f0232027404888a1011615cc32585a101f623541668439087e04b207dc8cb111e0274458804903be022c2ba864d0b7e06740d980af069605b402888bd002e03ea0b6c1df029612b40d081bb037a227c517884081f702bc29c85330a6e0d2c51f8051003600ec0ec81b48123232c447809d023222c40ef804900ba03ec46a82cd032205b446f809101160e4c46d84db0296282a26dc1df0b5d024604e81df0a6615cc32585c90432024427381fd117905b633085770c8e17ec0b640fb9196223c45881df036602bc1a580fb041e227c0a284db072616bc46d44db815e083c44f814501f6027408c81df00920174299878d1056136a2d9c1fd09d516be08c80490a6a14cc270847d087a28f40be83df10ce16cc05e86230b22034a26dc8bd015e027408c81df009201740458091013a077c02480fb10b6083e01e805081f70634028803d113d02462bb86470b5e15cc32585a1013a046429a853301f6139c0488439087e163453c812a83670b6c29d85350a0e13ec21c843d089e0ffc1f48279052105b61c685350a66138423e848f087a236c09cc3df148503ee0ef80490a66))) (q (q (ReplayFast.packedGroup 6 0x169a0aac15504b51c9e1c68726910b00bc442486d885e21b2455c1f71375069e26181a6915302fc1f548a7817e036a0e6c0a90399193e056864e86a702b41a944f5891613d2452c8a5010600741ae48a5811e06c4014835c914707f4049432f87ca0cba234c16708d122860f98188832f065c3bb86290b6d227e012801902e5096e12d8186893f05340c343c18782127a0a0c2d1028113960fe84b309c922760a2818f02f5211e0a5884691130bf43e447f591121fd44c046dd8e0a1b7417e86ea882b031c20a489981461792044c089010e05ec433ca2901ad1cb601d834b14091986051866088bb1174015472785ca0d941aa472185520b0a38fc48f063912f60a984bc8833031c20c89fe8e3b02ac433471b882e10e2281c0bf14350bd617a85030e42059c393450382c6059439642f58e361c7c0b4871c84cf01a4137826702ae143c17a802a89fb06a40e944f589fa13d4281850902ae225e0f981848d87017405e811f0d852256056886690af120442b4893885e045a037c10700dd22460858080911f0edc1e8487d828a21f2446c449081210d2445c41701f122260838101123d107e1b689a7083e0c1a037c1c100dd2216083809700e11d1621687448c6f00bc04b863680e7070403948838296171a440c82d08dd21fe0f28a5890fb0634431487b823604b243cc513098a268243bc5fd14962764526800901a521ce28484fd07e916f602e85bc90e318142d645d18ba2092231bc1070c6d21be437897d020a249a437c1070202246a436c4c900fa0e2a435c2e706a91f4e08f87d28c6f01c431b80ce88cf11442334869884614fa433c34d00a92196026801b03051a9608e86a490c7077c2e3485f818a04421f5c3eb01b92176211811690b70b8c193830e90b3051442bc1ed02f90efe01f8a14804700740118029077e0f6242ac38d06ca0d5417f85f10c0d13ae04784ea90a70dcc426c2eb06b5105620a89fe9097047c05e80d890930f1417a850e908f07940c0484585ea0d72421c0dd04f119d6350867501961b92420c95712b60f84498483f8a6e14fa41ec2fb08af114c23341a788ae069c24f483b899201f40ea48399312264c25689988ea7114c23487530c5d1fe61ff87f8906f0e9c22748358aca0f42419c945126e040c482482d8abe1752122c229048920a6031806510511f3621287cc9057250408188fc905310a409a8112904f005c046804c903b018c032810e890f121c287481b82ca1dda3fcc52507111fde083810112391fd6082892a8fe307e40a981848fbf010c041415982b2056c28747dd8a1e056c15447db87260b9c18a8a4706b11f66225843a8fab0e54173848106291f4e05e87b4814f029c0e380828fa30a7c07b40b18162024a0e2c1f1038a053c0d7454d8a9a1f442a285490fe91f4641685510ff115362a585430a9a1fda3e7c4290f9b0fe43a247c988a611b215ec7bb01260194154429186ce0d9448441418522050429283ff057a0e243e4852502820ffc1c48a25049a0a321e0c3c109820d6a3e4c23105191f1e25683568f7b16642b680708beb00dc2fa47bb80ce07ec04947b993c2278c260849e8f6f02e405e88f88f6b011c5034709823e03a438480d28f67116c295850e89cf023c27347af83ba051c0dd81a0843313b410c478d87ca0c7a3c4c29f03f60aea112c29f0975087e112808f043d1e1e15a823305451dde22884688eeb1574313477388a229723b8c1fb05811dbe176831c8edb02a404147538aee090a20fc41f077a0f5a1edc3bd07b51d461dd83d88e8b0eec1eb474393ee29023a0c1fb057d1cf610184e48e7706a424f473983520a8a257c453095d103e1db840e8e6f07ec14f82c28e5301242ff8a4b143e2934005817c8e4b01841ca858c870f018c1c3432f85d20cbc18d46338c66120a326c043010102ce059864c8e4715a42fc46bb820e01ba352c1e105960ac2332c1e1059615ec04882b08cc710a408b46618076020232fc415070118ee037863b025119760568659807e26f2185c47906120c2c1a0841f07ad195e17486248ca3026c019836b00e517ae01e834d00a111860568a1686930d2402a41b388c206ca178c2f105de143a0e6c1cd0bd5193e0688a1a84eb162413a421d83ee0872110c1f70441192605886488c9b113409f464b852e0484074464983ea088a323c1f5149d191622083a08c870b8c187463d88fa0c7231dc5690b4509b613682650a1d18e61f8831e8c6f160c2b5463586d601c22a9c553024d18c621583d68c5714bc148462587e20c6a311c44102511886198831a8c37034c5148180802b034c4ec80148c27144429f46098b1a09d2301c58d137117ee10184e88beb0f3c06745ed85c60c422f5c37d010517a621781108bcb080c04945e3817a04642b585670ada1fcc0368531145603a4093824f052a0b1415d45d981520dec041452d821a14fa13bc5db0b9d073e0e7853e84e70374296827284e309c428082768b932924188428580b60a122e3c0490f1916fe02487ae8b7b025c52b45bb80be178a2d7c1e1104d16ae03087de8b5307ac3ee45a7809622522c9c53713d103a602e80e882f701240bd407380b601ca03ac05b00e9068602f81a081d7017407540ed80ba03b2188c04b062101be02d806e86af01841ab430f80960c3a18ac04b06290606024818082fb) (ReplayFast.packedGroup 6 0x14dc03c85150a7e050426541719102090a0a0c5370a8e10a403c851502e214fc09a822707f210f41de8140844f14dc2a384290a2a14fc09a844f06f20f720d8c0db07e903ce079841a82e315340d88171044e140411988ca844f01e41138547085214dc30984cb04ee149c15c880f087909de3e68546844f151c03c87cd0ee203cc21e41b180f2151c201854c82e301e4118824d0b2603cc2a387cf087901e603c80ef8a96150c38b407980f203bc27c8547085214dc20781710a9a20441418547086610a409a827907fa20da0b8c23309f2089c2868547085214dc2a681350a7e05041418547026a10a422987190a32146c1dc84f10ae60444071840c828303cc469841a81df151c21485370c26132c2a384290a6e184c07783ff028205c414441418a8e08cc1ff8433085214dc309823102e205020aec37d0cc5050628082870f4a1e6413b83b702b903be2a3842901de050409a88230dfa038c07986e90c2a1bda0a0c28901df151c21482330462089c0a0813510461bf414e80f305b209ec0d880ef051a0d3c34c83b7106a15143be434f844e2342146c74f08a6090c22d85d505f6157c234875c81df03bc1db86a7106a15143d041b18f36234427b41418a8e050421e415d836205743f385490f1506c61db816903620bec3f388050a921f92143c405119509de13b87ef02b909de0b4828705f61f2431785770d5e09dc3604287900215243f14141885214dc30982330462140428680f308360ddc089844b119503be22987a90f221e741da85210c7e20f203cc0790e020a0c2a383d100f21c0421980ef0f86146c1a78545101503be376807987a201e414181410a9a12f42a38453102203bc1d38279850e0edc41a828c81df151c25e813501de10a422783e707fa1ad4088827901c61bec1db840d0c3e185c44782fb100e1efc2c7879e84f31e1c15a82788283153425e8811050e145c2a38135119e0f8c1d4814108b90f8e1db8547026a10a422783e307ce0ff43ee80e3081a187c30b888f05f60a36403854510050a1e28d8824836322e444740798a8e10a429b861307fe01e40b8c13502e1050615b81338f4e0a8a03cc0790f4a050414485470ff20a1c0b78537085214941ff86130a2204cc1be815b112505763bd88c50ef1056e22685468267151c2148537089e04cc459815b02160e0c17b84570c5a159444787ec82b7233c15281b1055209740ad815c828301e42a38141051a1fe20a0c54708521fe40a0854707fe10a429b861302e3113c1be8892828304cc0a087710546042c126814f02e200740228a21089a0e0a27bc7810efd0f4630e87010e2a13dc38886df069e0bf43c18817076a0f4430c855f0ebe22223e1c825069e203227bc5470c3a1c042a68135085214dc07982a90226229420d84f7081d1c5630e86ed8e021bb230ec61d0d9f1c642a287148a37151441045198a32146c3e14615876e185436748238a8e04d421481108c3b1be430e461585f6185420647e78aa2151441a87e68df3102421e461d8c3a208c37c46fd880a20da37cc6f90a8a1bf2411c0f3054a0adc407461d8c3a149c15c880f0fd9187630e87ed8fda1fbe2a4855110451fb63f785450fd9203e467854701e627cc049475f82ca1d7a380c547085214dc265861287730edc1dc880e88bb0ea4049445b91aa090a15ec5290a1e116c22e40798c3a03cc1e18423054a06c420d82b900520d7403c82bc8c3b03cc3b844bd919e03cc2c981b1055212f430e4279897a09e22c7c2290a36163a30ec0f30552056c01484230786106c0ae89f106b9173e30e85ce8a8f151c380475582d21d522a3c54f0a8e1c5a46ac82d0f9122e645c87c881df0094077407b80f6224a3a7c1670e9d1d563aa876687ab10b41ea47dd8a6e1f740d848d386ee044a33fc1650cfd23460b487528ac302ac08b44af82f2120a207c4cb0a7d0d3e1a782fd111e103c30c80e30ac212bc15447018e021514381461d8c3a1032460c22911811e062a287809183058c460477185521dc415241c3841a070a0d5c239054505760ae81ab0125233e0328021036123360328067054d03be07781b0847308e411d802a91970a341c448c9819e280c094484385d60d72098c13105b50fee0b1824287ab0eec1fd83d48a4f149c11982a3054a12f4077884283630aa415281fb03611d3e0b4874e918f142c15148c5876e20d617d883d106a18b2461c42f13f5230613f8242917f14dc4d048bd929e257424089568e1302b438444af833612ba45bc87d11fd1d560b387548eef17542af8776902b08a4121407980f2045213ec511107d09de114827d02d2090a122c25704ee09123d9c53704661eca409c08f116d204640985450a862042409c8130a96205245dc027144122e62b2862c916f06dc0148a20916b02fc07c48b3909228823f5c02b04761fa61e3850e881f0edc20786158c2a0f423d8c0a10c051e9e51c82da8f4b1e943f585450fd11e962a4855110251e6e3d385450f491e663cc85450aa21e6a3ccc7b10a921e62458c15303f206da44cc08f036e009407b430b808a0c2a31dc0970c7501be04e806e90cb02ac02a485585ca215210cc0a1043113f6031889880e7130c27e4031806201ca384c1f310c918d604d86348d7702f438445bb805e1aea2d7c1e70b7516ae04e85ae8b4f0e4c2d5425b83d2)) (q (ReplayFast.packedGroup 6 0x2261928909007e193a016c13911fe077c055804b0e3a1964488890905c602244828a251396015447e802d069605140c6890f071e028429386c30bf217fc47c8a5b0a0e287c0bd824f04aa241c0b582d10f122402044c1df0322094404488fd0482243c29385fd0bfe276450f80d5001e05ea044c251028a227404485b50c02216a09cc1150272244a08ac4cd022a23dc0c783991205063e32e8909072e0f6c38e891110b617fc50f85fd13b202ac2e088fd031e07cc384824f04460b4c483812301ad063e18688ff0c5a07b42408145031e0604482825505aa1924483439981560134055865912120f6c1cb801d007a23f41cc88ff0e3a015448883230696216c48785f9149613b40508a5b0c1e0e8c1b1877d06ba146c25587af12010e660c6848d090217fc50f8858822b02ac08a8a17121d045648980ab0cb20c3408a8903112a17044e5891111fa005c024ca01147223fc316804912010456489839707b602ac32c890905c61e2c1878a4b0c1e0e6427680a10a560e943be843f027610e438d841102290f6e1ef83db14ee23da1edc3df01560f844888205069a112c07e8435080e10b41ed478b86520c944888205121106ee0dd818d0429106612782d3056a23ec20c811b0f6e28aa3c3c33300ad1e0e02f88828f03063439dc8fd06160904487430b83da12041cb80a109da2794512891111f61dec194860f0c22292c2a0831109ba0b84173830b09562434301835c8e4312041cb8a4b110e0c4400988568c9f0c8c029452187260e3c486890f00d2148230cc41713c1172626e83630b91180e092811b023223dc47c88930a2d0c2e173890d05c6242400682e103c613b4050838f009615f42bd86030ab2170c1b1861909ba11f424088ff109a104c18588fd0f5e1fc4480461986c617ae173890d05c21726255835c8503038406d83e90032244419480e7121d04be10187210e7901263b183230cba242419e834b1216186424082e30b92197448480ad00be07b4024848104b60e5c171824f14f623ec09789050c9e241c02a832306960c4439d890e825f093c53d88fb0cba242417180ad0092063c14088fd051e09042f58323121e24441888441013e17f452585310c1e2934097854d023203fc3be851711f11d0e00e80e6891b12041718397062905ae0a381bb02d617843a18a22890f1234243433186621c7a314c6291065121622884848d231a4433680cb0d151dfe14889708efb1df44b98369121d1df61b5836512191dee1c7844106520e923bcc01d063915261b28549095a183430283568a930d942a447718f6a0e14008830e8e43142c25887208ed7031407b4765879e0c9c3654763815a01521b8c37108222132218c447086119963fa8664837f06fc0de89528043018c033802103a91d7e41589328ebb24844bb810512810086031801700ce0084263817303a118fe437863e883710ec20e841a8ea7040c094474f94960c4239dc6010d8108f6014802704791a7634e86ab8d56032c3374719882e10d238bc0b901a91aa635385450d511c562b488848e230e3c4db85188e03048c1e844ff806e13fa257c51f095d0a36117828c8dfb059c13f82290ea51bee1f283508def0bcc2098a208ddb0f0c13946e98a7a044a36fc0b902362322369c53d03a9103601d840c88f70ed4175804e8353130c0d482a70546142c062888b08f518a63698629020a25e2369c1070c5105fe0f5817e8d8f053413481ff03051b161f0845a8d83047404f857c885710ac1ee46af8d5e041408089248d5f2464083897a8c7f18fc4854665922224fc081894c8c8b24e408189468c7f2524081893a8c6b24d408189428c5b242447f890b072e0514171832708b918a64918101122d188e311879302c61daa311c16702ca1d8a30fc0bd01a505660ac81ae82a7054c43a461d8916143a30cc391072e24ba30bc05f03ba06ec10946159412113a2ecc5550ae10d2605783488b77027c311459f82a607e40c1415782ae030c06d4299815a0a622c9c0bf01b9163e00c80508aef0bb419045738e520c442a8c00d0026171a2a6c3290c89152e10081888a930e341d145098a12211420d45438a661304309452b814229b20abc157030d149e1c783e110b5148605780928a37019c0fc80928a330e4c173830e865b0cb432b4517817e222a27fc2e3064e0f3c17f44f993b2034a27bc4f70352231a27bc4c30e7501be017806e8433078c10c44f1884e1bf2079c42301e500c604c8030897b025c2dd449b823a19921c2c04710ed0e0e1c2853d0705117624085c910ad116e08d83d088af01743e944538c5211ba084c1090b3e2902058c1f70161103e27f85010191103605180828807126c28743ff826a198a1fec5290fd10fe601f805287cf00cc31a42318462092a1f1c0d3001216321e8c0b901a50ee60fd81b6834312b40d043b7863a0fd21dac9d3009d09ce179835a84e309cc13840f188460f24078835d08350d3e29582350a1d0ade08d87b4851b058c0ca42878186143a11ac235050d0a2602185d8850f08dc0154283898614cc29f415d856e024a099c4290a7d01e603c82790a8e10a41fb8135089e0ea4414828302ba04ca141c2b708b9057627c815d117d09e613c85510a921c5a13cc6c50a8a1b1a13bc7650a8a1d9a113c6d10a8a1b4a0a0c7fd0a8a1ffa03cc5470852) (ReplayFast.packedGroup 6 0x15cc127828082ff030c0608027106220bc0bf890b067a275a0bfc01f03ca23fc0f689130f0205fa0f6c0c1018620c4417848709d1079605f88f900ba030c060802d106220bc1a8824f04de09a4130850f120e241409081ed1216012c02c81e508b2244c10d88b1072e24041a9857b0122134416282c70592240c1b088fa86a7007c04a809283db0d4406080c3106220bc137850f004a12640c241df8a521872016c02d03da244a02cc025030900b60ef81db004a060c0f1890303de241c02c890b03be076c012826911ee061423e8461005a243a02cc1df004e007c02c833d1226127418e4351804a060a10dc237017e09a415241ed83be076c012887483cb125c20141df83b6007c47f81ed1226024c27388ff03ca24040f5890703be0a7c013801f003208e40f68913004a20c441784b101ae0f1c3f583f30191035e06b83c90879077e47f81df1206007c0ed81eb120e024c0f28901004a12ec10d8740861b139448042ef9212242c171838f009601a4191826b0446244c00b88fb015a0e8c5008a3903ea23fc4808907090204743a78398844707dc1d141a183d206820c7c385061d039e05780548007000c00e80e7003a0d4c48180d5002e23ec04e82ed121a0184174890905de009c417890f07061df41c6818f1222110419583a10cd2183430586050b1a1c9c08d8119081223dc47c863907e2037c3d989fe831f005c47d809d0446063c16cc9e511f9000e18e8003092a23fa02cc1db03c605fa001c31b07e223dc1f683df063a11f400b88fb106220bc001890f05b209ac244848f13ae244c0f684570012016447c89070a36019414e8051069e26c20bfc3a31205016618e847d06360f7c1f888f7023605fc483826b0f06115c480805911f10b66001890f07220b620bfc25510ce05fa001c31b07e2000c16cc71f12250a6650f88468007005c47d88f7023616e4001426b813e04e2131c3250c85056e04e8139802e23ea08ac24f030500e600b88fb013e0c34191834d068a2444484862d08820b8c01c877b09da240c14c82c5022a23dc293855b10f50456162801711f6110404f838f022a11f418885fd0a621c24143812c822b2284130826905b100e601c82e3013e0e3c025860f0aae292c293885b062223dc1ef847d0fe2240402f814703d213cc2be80b7050e037a016c4f504d620c441782630a1e197448482e303fe148400b88fb02a60c9448683110bfa276420c8298802f0db44858115122600b448189cb002e02c2016c71d122200b41c7815b121d00b60558659121204e447f8115122603541ed885b005a17fc47b8a1f14f6093c1a8436d867a21921a8c351028a05ec44e818d120a22ac4814351944a23f218bc47d0016243c0fc890100be07cc481804703b616342d08313887610fc22688fb059604b2005c1f91202017c0f989030402244c02381db01420e44276857d0cf215642ca84dd095a243421e8409082e23e43db829701d90026091804704aa00245268a73110e003c0c040098012002c30d42e189da02840ed81ff03f623fc480830b0f0223f443f89df03750a4648984ed03360a4405083df08fa017c0ed8313062e242c02582e10afa0d8c3008559062a17ac26e431786321892170c1db011e012c17083250cb22422189c3df08fa0c8c18b890b00960c4a183c1db03e607d447f8907029609540c08a2910950b8627687b08523244c0478391072e0e54487890b121a0c6418b82e108b20a441e042e1862e2784148c43307610a1e08d811d11ee09a4483417d81820a1a0b5c5fb1225035e259841b087901663dd8059015a240a02cc29f082a1eec418882f00b224341a8841710260fbc4ff84b513e9016606b829f082a1eec04a81fb008e20c44178061071a15f4045805912220cbc1f2890905220c6c1728357005212ac0db4059812a011c1c680610e9214c414f80670882016409680ff058a1f4444c87890032009c22c834e81af011c3b7831d0f1a243401389110fa203fc02c400387be07b4057845d02fa242c00182e108fa1d0c4d540038b5a16c452d850713b2035c069825104aa000c05e87b7120e019410787bb11fa024c48081f502d6240a170c859041e23f20bec3df08ba02bc0f68481072e05f43ea848d062a243448482e106da00fc18387cd075505f62fe85ff13b2287c069800f02f911761918337067e242c48482e3072e123422e85fd001e13e22dcc34b015e014428dc03d11fa06343b1890287c7183c30587f307c5104619e8054880f005c034808d121a01441a5890f067a054c48543a3815a024a07bc8f9052a03da1ccc05f03ce2932169c2ed1349054e04481528447046c08c88f711f20fa42c94153813e0494173804b071a0184111890301aa054c303860f149a047408d8119120e23dc47c80bf05a61dec35a891085a701941c684ed1226179427384ab06b2102445a86630871088e32e8291121202b404f838d112a013448880190a9a183c52585190a4e0f7c06e88f682a7292c28c83df02a6046c08c88f70b2623e20a9c0d5009601841c6809f0cf218142c6860b1496054c04f838d1222153414881dd868a0fe20a9c38d00c20d344f288fd031e242c0a9843f077e242419287270a3210242dc418f8f1a11f424a88b682a70e3430583bf12120a4419283a081ab076c0ee81df03c6240447f81531225)))) (q (q (q (ReplayFast.packedGroup 6 0x30c47b802d0f02016408d81388013031c00f88ff04c2242c06188f7005a034404280d712261204004890703ea07ec48189010f020b8443f890f0b6a18043ea848d121a269c4844085818e007c47f82611216030c47b80b7010a09ac0ad890f1206082c0fb81f101b2244c480859109020a6206bc0c7003e23fc06188f7005a02dc10181fd120e2404091825514c90346063801f11fe002c47c80c311ee00b405b8417121a018406880d71226080c483812311c5035e068800b11f2105c4868409018e007c47f82611216030c47b802d090200243ed8907095a07ec48040d1818e030c47b80b7010a09ac0ad890f1206082c0fb81f101b2244c480858b0c0a03a2063c01f11fe098448580c311ee0f7c1f08911018e09ac0ad8353121e240c224820b03ee07c421a891312021204423887101d1031e130890b018623dc1f0891107be031c08d87d911f5031e00f88ff04c2242c07a8907018e07d40fd820312062404489805f029612043c08862818f0f7c06380c311ee007c47f80d104a2241412780f5120e098448583e11222002c47c8047005a19e452d80d701da05dc07d8903059e1e2415d8901052a17840dc821e81f721f416c40ed803e23fc00588f9018623dc023802d004a1e0c2e38901028a0a7c112878911fa07140dc82c50426240a06bc47d090205aa068c3df01a2035c48980c901d903d606188f707be007c47f802d016e095406880d71226032447340ed818603ec47b40d7803e23fc130890b018623dc023802d0902031c52685bf110e1e040c08903028a170447e40c7801623e4030890d082e10f200fc0d7018623dc00f81f31206056c0ff89070246002c47c80c7018a20c441781df062d035e00f81f912020804489805f005a07cc481815b018623dc02381ff120e048c2be808b01d216342d080b7004a035c47d82cb03da048c1ef8a7481d3002c47c82611216102420b85a71219035e00f81f91202017c01681f31206056c06188f7008e07fc48381230afa022c1008913001623e4130890b01ae0f7c1f0891108961c6421a890d0812169a06bc01f03e6240c0ad80c311ee07fc483812303f2240402f802d016e00940f6401f801623e406380270032007c0128831105e060c0c2848b069d032600588f9004e009402f80611202243425981b701ea288202cc7290aa20c52005c05912060454130890b0a4203a4483801f00b2240c08a815b018623dc08f805d01c6011c01680b7004e006433c85950016093c1618295047203b406484090501002e02e800b11fe030c47b811f00b2240c0ad80d708fa21f447e8261121600b405b8a7307c2279448840e980b2240c00588ff018623dc12a80e880b30164489801f0445035e48180c311ee002c47f817b04aa241c127811500b2244c071840f106220bc00f8093004e006401284eb025e0b0c11c87eb01ae0aa20bdc90301d2241c02c816a81d304540ad80591226002c47f80c311ee047c02e82611216011c016802502f619e42d4826f01d218141ef8901052a06dc25584b3121a0b9c37c835882f70984485801f071e024c057890e822b056c02c8913001623fc06180e3081e23dc08f8261121600b405b820303fa241c4808255052e05ec13780ed071e1024487843d08720f1c5074059801623fc06188f7023e0174130890b072e05fc02c82611216002c47f8481018623dc08f80b703e207d44808907060e0a5c12a83df07c2096c08a89110b5a09ac2ca890f111a03b202cc35304c2242c1cb800b11fe030c47b811f00ba01640bfc17f1205016606188f7001623fc08a8251120a0954483805904d10456130890b072e045202cc26112160e5c06188f7023e017401680b7049e0d4c473400b804a002c02c815b112e240a02cc0e30016062c012805903f207fc0f98901120e240c0f2826e80b3002c02c4237889210d20c5c2611216030c01283971226080411b818a8017038c0618025001607fc0c18237846e03241e48281878e10f208ac0c311ee047c02e80fb805a02dc473400b801609ac0ad890f08c2240a005c47d120e122c248811504c2242c4898397018623dc08f805d005a02dc53983e11222002c44a89028017030c47b847d120e1244489848b022a011c130890b072e047c016805d0af616342d080b714e60f7c00583e112221504012826f120203a414a81af116206e425584df04c2242c1cb80c311ee047c02e8047005a0ab42e684ed0876112448740e984c2242c06188f700ba047c05b802d14e60f8448880470af6024433c859509360ac407488fb058a03fc07d426f84c2242c06188f700ba047c05b802d14e60f8448880470af6024433c85950c960a5c26880ff09360b1407d88fa8017047c0f9800b12060c4c487411584c2242c4898397018623dc08f805d008e00b405b8027049e0454481815b0b3e19e42be89010b2a180414b80ed08120f04510890d05ce29a418a4269859e0b02130c33d043700640294003867a000a105c0c311ee007c32380b5120e280412a88fe822b07cc012811483db29cc0f2c24f030d05ee2cd80910b86165c443814b04aa16bc0bd820b09a1030e06180d1811e03420bfc15b090221f439d40c3818603040138831105e05fc48583f113aa0c820bfc1ed122605fc00f8093012a079447f80bf11f200b42408397002e23ec08c805d0b7e) (ReplayFast.packedGroup 6 0x1a2a177c63106120f620b4c1690cfd0b86057838a84a30de41bd82510265073e39b883a822f073c08b429b8a060442112c2250535097613f825c82b321840ac424d85ca0932044c11901110b664278110856b0ad41dc42cd815a0762164c4c703b103be07786ce836714cc0d942c7945a28cc1c142c390ca0b06519844e857b00fc4e58614857706b404940498802012215cc6af0c8a000a15bc1bb12a10ac604784e8855b151434d42a1874e13044e3419f8a66067a14ec2f107e90a6e36586c905fa1b32140c53b0a6a14e4299804f08f60a0214cc9e1117606c214bc70505f61baa149c1790ced044e1fe811300550a463be877f12dd09ae1358704851f0eb405483fe850f025c389428187160d7a139c41d087909be24980d484d7151438342698a8a1ae2125c3890a02092a133c4ef07a5098e00e8a2084c314d4434425d82ce205212dc055113615820dfc1bf0dd5095604f86de80f310bc03c41df8142077a117c09f045d03c601380f084a314ec08b40df84ca037a126c38d0a9108fe29b87ea845f0e3c2a641ab919a06aa112c2fb05f21b5210fc0270632087a111c027043f0f140d8421d826a151a020c041022d086634485450d0d085604783ae84271454287853b07ad075615c809283a7074c10981d481cb03945204113878a0af203ec07d085e044a109c04102e5039607285ce81db03b4338412f80fe0e0a076c0cb0d3d01e609780ed00f1082e2648612840310bc2a141ff8182286a0d9c1b30a1d05f60be80dc83fb02f420480ea83f3148c1c441f3877a0e020acc50f054205620f6c42d07b9063e0c7875e83d707ac0828103129507ae0018101125104f6330868f084e04f20c7c75d020e040448a400d8ee200340c741e7882609ca0f2c42507b9077e1c884ed074907160bb87230ca1019e03388a282eb0a743b5416582ea1d640b281670ecd06fe33d80cb0d4d06ee0df80028327276c0ad419182f6291c28c418d845e06620c5c31d10e506160b380d6830707ac0f3898881bf030406f416b823205aa0c0c09f0ef505fe1c8852a80f3119403c417b872621aa0bbc38f04c502d605a821c82eb08fc3aa414f82de05cc0a786d2814b0294448416b812e1d4a0adc11f0c3d054e20b8a20829b0d2c1a2886c829707fc0c441458cbe0fd209cc4290ba504be264883e822b114425740fb82c605943d540f782ce1ddc12440f593120a5c4c640ed898222fa074c03305fe176403840d9822e108c214843881af08ac0b84039872a00e206ac2f10635034633b86e701961a8a063c5bb140617d2042c167010a0922044c033012e040c3de80ea810b20b4235405f86de0d7a02cc4c907590126182842a80130274004403985ca1f1a016c2e90c41005e247831e8013078c52640038006244c004890b067a1c7c00e8052801328cc487801711f6054c486800900be0f7c016805d11f2222c20b8663086900b600b88fb007223dc519890f04d6012448180d5005a24441a6838f0236011c5268a4b010a1a0402c89e511fe063447e408594660224487405f802e23ec01c88f71466243c1358049120603540168911069a0e3c08d808500be1dc2042c0491206035401c88f71466243c1c7801711f6046c135802d12220d34006818f00bf0c941fc8908805b0e3c08d832907c2017c00687708007012448180d51466243c135801711f600e447b811b008e0e442768003121600b4488877b07c20f8a016c90b1466243c04288ff0f0200b202fc32901ad012605680550cba28cc487801711f60cf4485815305de243201cc0391466243a01cc0c7002e23ec0048831105e00e408e8119120e23e41f883f31216054c4868603082e0d6c4ff829d109100e6063801711f600e4481865d015a101c02f822312260fa41f8891105de012414788fc80bf005c47d890d02a6017c48540c78012037202fc039120602b420840398072242c00483f101b900e601c81dd121100e600486b505c60c9400b88fb02a624341c7804b01aa09ac4888441018e24141668039025a23fc2d285a103221c842c685731226017c23e830c818f012c00b88fb0012037406d8a1b07be093c483830f059617f452585310bce293409586a500ba03fc07b403981aa005c47d891102a624341718325071e012c13582cd018e035c47b80d111fa064c01c89130922152c3f882870c2e240206bc11b07c2063a068c00900d200f40a6802b05e6005c47d8831105e1b1c1338907093e23d42cf80df023a12441488900818f005c47d82cd04f6081c063819311fa032601e8052818f0b7c3ad40c3871e0c942f64085869a005c47d8153121a0e3c44a8055077e014c02c8903011e242400d801d0bfe292c0f184ed064a06142a0860f0a5611f42e4402d921613b40f1801711f60e3c135802d11fe0c2c24088fd10b216d444385590b96137410c82150b5606ec25582c5059a06e4483890102ea241414d852f049a0a4a016c34d005a172c5258059871e01541df8053011e242400d832505c6061423e8310805b13b400b88fb043216ac16282cd120e241412e862a803f0ba4198400b88920ec2004c02704c2242c00588f900120e4c1c7890d121e105c1ad871b074e039a004c1390012007c48980c906a6031c06188f7005a02dc15b401f8032007c4f38902803f0984485801f11fe12040048353018e)) (q (ReplayFast.packedGroup 6 0xbc074899700220f2c1e6806f019a016c4c883e50059016e1f3856b0be2292c2b3836b00b6012c171817701860c0426d851d02c208b43b9406f92c202e405d8975130622a42c98309132100461f3856b0b06026c017806f0022033a074c3e70ad6160c04d83cf0bea004403740578682001402b40df912622d2018c11b12c2025c002845b0062162c21f8569110a0d8c1b4898f067e0eaa02ec36f00ba24b42b5856d0fe614c407480df130503a604b8961020e04642a9816a81bf258420b823707be0fa422d897481b300142248347075502764b081010176265c2fa80df131d01764b0836306de22144964009800a289c4b0859703ae00244c58a3903ea03d2004c961017604642cb80eb0812001451380e91332027406a8129131a07ec06c899700122644176833513c21ee422c831c8013046402e804b072e002206cc43f134e263c4b080bb01b217d42bf85f7086a27741ef8991072e216a074c1f70406262c06a898c81bf0bac01f833f083d03664ba8961017628244c785f50afe1624362815b13220f7c16940d5813a29aa016c02d0066263c4ca8997065625841e7833d0d9502f61b18373017a0e82069ca09131d02be2fb8589061e004406940ad832605da051c4a3064102563968994811b19844e1868e810f00ec0434089800a1962043c005009901be1b580e8808b001432c898f0b260f7c454834d13ca22544c8889b130e262c49681c1038900ce1a6801f80aa00160558985014624b40448045131e02bc4ca80a3125a0014043801f0156261408183e70ace01b401980df02ea10f44ba81fd130500ce0578995014624b4022898f07ce15b429880ad1316021c00f80ab130a040c04a834e800b01144c78087003e02ac4c28103000a02bc4ca809501fe01bc4c180ad0146262c49686e900660dac1f388c30ada15c4298855702fe266418c898d05ba0b2c0f0866702561f842de8441071e265c19d899080df03fc022898f010e007c05589850206142c2808005015e265404a88ad115e02b4051898b125a00cc1b583e701aa15b42b785710a62158c2ab817f13320c644c682cb03c204ac10b839d02fa09d414240458156028c06c80ab130a028c4968045132e02241a180ad1316007c0438005015e265404a808f011a037c0ba89751306178c037408d931626144c682dd0e7d0116051892d01562614044808d015e26540558985010e007c08185bb0b4615a422080a3125a02b44c580950c7601c4022836705d6264a081c11d0236263406f8974811b028c496802f12c10116043808f011a06e40e081bd130e26240a88045047206ba06ac0870a161404286808f115a06e40de8102803f0f7c0578995012a028c055801f125a26144c883e507e2265c4ba844103c5007e00f898f014624b4057899506d60f7c0bb85f90ad209ba00fc0af132a03541c8838f003e2662081c1591311035608180d507ee021c280850d011a00fc0c883f505d208e411a89b08323021c280850d04ca03041f881b08303030406d40d581aa02ac4c240d5931a049405682dd01aa040e1df899681ab02b44c582cb03c20474051892d015e2654220805b0caa0a1a05ec38d132502de45688af0a7d021e05180ab125a26140438089820e2582043c0a3125a02bc4ca80b7131e0dac0448997015626142208005012a0f9c2b685710a62155c1d080870b7502de05b8991115a22bc174833301a902de051892d00b602ac4c280ad131602244cb80af132a025404688ad0322263c01f832f06c60d9c4c982eb03ce210c42682b70812260c0818119030203ac05b80bd036625d41f980dc83030e3c02584410b3a166403685570e9216840c0820902550cbe057899501562614051892d0112265c197822e84df028c49680ab066226120c8c0ab130a028c49680af132a0dac117860f0be213fc4b0408984de2644051892d077e263c0578995071e0dac0028095011210e421e843f07be0e844da8176811302bc4ca836b000a10240448983082e264c0c883df06710226057899506d602ac4c280890176258219cc0ab130a02bc4ca838f000a025421d843f07420cbe306856906610c261ef817684df22b445783e5067209bc18f4275808e25d2002c0af132a00144cb832913220cac4c7832305d20c6c1ef80ab130a1104051892d012a195c4ba81e3823600c44b0400586120c8c1a88005133100c6083827508b50016057899507220c241918095065e1bec1f2898f13260c6c0308365004e007400280ad01460fac4c2898b125a25d401881e3008e046c3424309864602bc4ca8991064a0fe44c7406f807e00c41b3899305d601bc4b04031806227944c3406f861201bc23c8986803f007c4c8435187ca005a1a7ca6b13190c261848363066322144b042d988da099e2b28266822f144c22f85390a1d0106020811705b205ca08bc11702dd03b607686ca856f105c1ad41bb83760ada18cc4fd01b10a0600e85371136014405789b105010a361068179051a230218bc04b00c20e4c526431387ea0f0c21c40d5863a124c4eb83ed01a90c462a286f285270a4c337430d8b3e22840e842cd945a0b3402a426b894209aa185c2b90c7e0c940f5c1eb12fe07ac3fb893c860f0ae433283270c7d0c1629a842104150bce2a2854f0e0506ee00181bb038225b2178c423086d05a60b4867d02ce) (ReplayFast.packedGroup 6 0x6dc0f882d68047001c4c280050061005e0258009132601844b080b905ce00d42718143000e26141c9860506ae12ac0bd84090646001400b898d0246008c0168031827e02cc22589950652265a016c961006a16042b48007130a03fc08580cd125a057c03a4023858a0acc14a858f13fd005e14f83b8801f00244c9899112ea0004009851906460b9c1c989610172012c03080050e2e056c380824f130626341078987006a003c1ab860709e6051c39b8988802b0724296400f800a01942f28009001d004e4b0800913260b9c1c980050bf217f430289d906ae1c5c0ad8701049e260c4c680650bca003e39b8838800325d4004899313220d8c0008995001e263c1b4892d12c202e400489930726001c4c2803b0cc202944e880ff1306265c08f832707c217d4057857e801f25d40008a09132900061b18961017200244c9899105ce012c003898500c200141b38365125a263c02187df014a260c08f800f0142262c10281c70396265c4c4898707c200040a38014801f047c4c88007130a00244c9800f0fe60c5c0ed8386801f047c4b08991000e26141e883e1040a265a005c37d00b21db2003c00b0012264c003839313220e344ca839513320cdc504898f001e0fc400b400f92c2265c1e78009132625d405c889b007224b2003c007001e015c02e892c801f034c00789990016265c00383230012264c193899100ba005c49683df07e200c44ba4007801e2664009898d000a00b4003805100ce060a003c00b132e00244c98961008e001c02589751322008c4ca8057125a01a44c783cf06ca016a011c04b1322011c4ba83f1132e258419683370636263c01183cf0cd5014600789990026263408e800b132e00244c9806112c2001452686790b1a17c42b485a100d624b4031803b00da03fc0408363012607dc4c582cb025a10fc2208051132a12e419f899109fe263a036c11d0012264c03086790ad216342d0806b125a16ec04a406b823a25840838057097a035409381b913160b1405a400f801e263c035892d1412015a035c05d001e263c009898d03de002c4cb8005115a22bc0348991009601ac4ca828906f60cfc02c8445075501ae08e800913260184002809f08821b04304855701fe02f432640698666226a007c00b132e00244c9896105ee0f3c0078047000e012c4ba8991007224b402e805b06c60d94330899503da0cdc335405b8012264c1728961006e0bfc2f785f30af216141aa80cf081203fc08088b5130500e61b48636801f00244c980610026263408e81ef12c2003c02e892d012e0da438a8678801f002c4cb8013131a003c016c09f012e00b44ca400f8012264c030811d03de0b944b083cf006e293433c87250b0617c452d85a105fe0d8c1b4892d0076198420680ff037203542fa898b001e029c0d0898880272584005899700b6263c1e7800913260014009899909fa1794496806506d218dc05d89828027258402d898f006e001400987bb13120494004899303d200e4323806500c6260c0878629125a194c1b485bc807300244c98989095a263c002898b069609044c387af0b8a022c40f803880b72824009c057125a002c4cb89950882027c004899312c2017402d89910026263c1b2808300d1004e1a2801280d30d9427f405b800a018c2f289990012264c02d80930f76076c0fa89891316077c2768611049a15044c784dd05d20ccc31e405d8646226a005c34d0016004e02b801280b7002400284fd0f7620e2005c34d000a002a02bc961020e0042009c89b12590026009892d00b626144b081070022002402e80d88027004c034899500b6261402b898f0012258403583df07ca0fa44c88975071e0c9432189db08b501ae02d8009115a1984206806b08860444141841706bd01ae330805b0e320bc4088406981b2002202dc05b010e24b202fc3490021015e02b8009801201ac496801386ee0dd405b400980d624b4206806b125a00ec02f898f03ce25840098983017601ac4968997000a22b4457808101fe17d42bf806d00122614086806906be03c4284840901d6047c0908975131a09b406d400992c2265c0098983017617d42c18119018e00244ca4069915a0a0a02fc06b125a001445687df06e20a0c421401380d624b40348005082e024c00980ff111628d40128019004e0314118808100fe054c39c8377034a17940fa81a703a5004e02f8995132e01ac496841710a6263c1958961079e00dc0028069012602244ba80b90bea15fc2c384a90bee1554293899113c618641b182ff0026027451a810b130a110412a409d8956076c14a81ad03462622044c41700d2001405f8a1101b608cc0ea8270810717c4307822e80bf01ac4968005115a22bc1b78417056e017c00e80830986111421c406b932e2584002806b005e016c4c28097020e00440448983082e269c513898f079e02744ba86df087e1c6a04ec4170a2e037c33182148113016c4c28961020e00440048583013900262d28008803f0cdc00f406f800a1e1a02dc06f096e016a01fc99712c200140288019007e03744c787510ec901be1a5805b92c2004407f810513061c6c45684171116111c013835b033e2882016c72d12590046044899512c200bc4c783e70ad6292c2c18011064a0cac4c8899707ca01bc06783cb005900464ca898f07ce15ac2c18a4b12c2))) (q (q (ReplayFast.packedGroup 6 0x27e410d80da80270004145827b13f2004c453802d0302010c06d8525002a1a4401586a8802b0f1c0138019002a1d42016c2a903fe0a9a009c52500020a2c13d80290d221aa40158043005a143400983f4805b14942888537055200bc0c5850f07860e02015c22b003e06fa014c3bb0ea226bc1fa4025801e14940038001051609ec4fc802b133e05540c3814b093e0624450801b004a00a4151808f01b60c741fa83b3078600b401981bb0d52010c33680e50d2900b603f816d010100ae0078525000e27e4015801307f2226c02a8053015600640d883c30702089c183829280570fe4009876311360324073895f0006017c0e0894e80271de4029400f93f2000413d86ad0de2147c14586a902f2004c022802b02820fe4073800e80570aac356899f02aa1bd4151802a80270004003867305161aa40a080cb00261b82015c2af00850056109847305dd004e1fc889b00aa0c7c07383d9015607cc185400f92ce25a419589628017059c17e82470baa175c2af82d8800f00044fc801300ae001c005800f05a20b3c00a81cf00f90056000828b05a212842f480e3103a0aac13d80050cb6010c2a3815d075204e2007c21d0a4a002c4fc8827043e003c28883b50056006c449801505e500ae292821f0a2210bc016807b005500b60128019004e0f1c42f83b50226275408888a710e5002e251821b043a002c25084a3005a151c00082cf051627e42888429027210cc020811113fe0eb439b827d01520744265400b80160004168802d894600b2005c4a30a4a002c02d889b04b6217429e804f0625016e29284590a6627e428888a700c20444287853d084603040d8804f88b2123c4f1839a801714cc005400f8942128c2a38139051e000409c81350da209ec288825107aa1c1403c8705052e06140214007800e003c3854035826a13c2009c013000e128c3784013802610bc12d40138282001c000828b13f21bc425086a90d5a1b5c00b86ee800f11f40098035094e131c0034035806a015c4fc805a806b004c23e84a700ca00d443c8201085e14d40274035800211f429284a7051627e4288803504c211dc23a8471097e045c07881b10ede0c74079823c806b11f401a806280cb004c23e84a70a0a21e4031c547001710a409c861307fe0eb403b800a80c30f1c4fc80da806b1414299853b009d004e02b8013094a00d434c8057094a000400989f904f60c8c01a868d001a1a5a01ac9f900ba00d4134405d8d6e23042ea855f10361c1202dc6f30d5a00d4349401380ba11f400089f9145a00cc0dc832300ae09ec252874506960cf40a6813900260184006805a80c3077451686e500c205e4359406180be1b6437f839f13360f3c4ce405f92ce000c4b281c512c5004e382801305561adc0b3851f045205e412b86dd08a61772009c6b702ce11f436e80d700261af426684f70e1d0176252832306221bcc02b800104f627e43e28819001b05e4114851f08a2059c23486270c5e176c2ae857504ae09642418485032a048c0f784d50422003202dc54f0d610166012801908c608fa027c00113f20a0427d8299009e0b4414d83b680a3076401e814e801300240bc805080af000414586a880a315143cb400184960004354404d92aa256c19589588003000402689f90d6d013600089f904d100064fc81f9000207e438681f90a8a1c2a000c21902f209fc000814b11420b5a025ca2d03ba00c402682a104c5011e0ee8750808b08a412240438d7e151435e403f807e109c2648022807f0ab434c403b82ce092404282670bad00e62a786e2806f19d41918224806b09fc1464033893e0c32018c1dd058d00be1e2829c805b1d8c09880548047226c02a83f905c1007e1068163031a0fea00bc2f902ce220412e4015827204cc0e689fc802704543ba8466802305943b0878502c61eb2002c1690009003e2a2870c801702a400540098f2a05e43ab400781920b32002c6970d42058c3414001800201bc000833d12c2263c0048993000a26541b28033132e0f3c19580070ff6226c1c14007931e00244c98005132a00cc4cb832b12c200dc1e7885508121d440f28434800b007c000c991000200141a4834b007d00160028007130a03fc0088731125900160038985139a00144ca800f00022644004899312c222b4457843f002624b4008809b06ce1c4408283231306011401f40138cc202341bf813c800b001c4c2844d000e2614002813a801f0f7c003898514ee00064c88007130a00144ba800107c2265c07e80ff145a017c4964001932200244c982e7072625d40008013062a003c2c5860506ae1154255817b0812164404885690b2a11f428c8005002a019c4c4801700461cf44c6802d130603e451a8019004e06aa016c2c5099a00244c9840b09a2147c1298632802f001c4c280ff005a260c2ef8016805b03fc003898512c2019408580b1125a262c017809900e1005e00280671312258405c86bb0c960a544c68203057d00564c8800913260b9c1c989750002004c18a800f0b1618141ab8455095605ec2c880910b0215a428c832312c202e40258007130a018400288ad115e266441c84d908fe133c26b820f130e00d427181430292005c4c1811f081600b401180ff019a1aec0af829500ea06d400a892c805b19042ee802d05560ad412b87ca805b0b144c682b3052a) (ReplayFast.packedGroup 5 0xa2c0df86eb052e00ea004c0030946000413d89f90282015c00481670d5a08a412180170baa1b5c2af846f05ee0bec21586e08013000c25086ee8007003c25280010006003c145827b13f20c8c35486ad0de21bbc00686f28007003c004800280171aa40b386d880130d143a840038026003c2528525000e000414589f90a22002400588a7145a000c0b78011002a21440ab4003801e0cf41a5800103ba28b44fc800b114e002414580070026129413d80030a6a26cc21c4015804e00bc33b4011805e0bd2005c00900020a2c0038013001e1294292827b13f228b40ee834b067a00a41fa8505000605bc01782f512aa255c4ac8933015a24c2001c003037200cc02f803d001605e439580f70e65002600880010516001c009800f094a149413d89f905aa29ec00c8a2d03ba0d2c19e8a25139602ac1fa801b0786061c4e6804b0dda0a4400481b903a2005402f85b302f222f43c781670f81002600480430456008402f81790ed1008600f805c803312942928511067a0fd41e18021004a2734223844d033e198437681dd0031009628286f70062132c21886128043149419e83f5078614144fc8001024a0a2c252827b002a1bdc51681dd069600c400582910fae1e8c0848808802b14441418447139900460038013001e004400a833d13f20004252852505161444111802b059e0084016807300b228b40ee834b03621bdc012402b8a4a27e428888cd035200aa005c74b0e9a1cd439781670ba208a42db800b03321d1c10384c900a2082a01ec63f057207140f5401593f2000414584a50a4a00541688a2d067a19dc014802f82de00140c740258706006614886da802b12944fc85250a22233400a82a300320b6c19e80ab057600aa00ac9f90a4a0052008c9f9000e004c00784a50a4a14440128011119a06a419e802b844601640d8850d0cbe0a92008c007001e129400980010516009402b89f900221494167802b067a00b644f81b10cbe27ac01e8172805706e40398a2d03ba0d2c19e84e100be22f40bc81670d6500964fc800100221294292828b004a0b44516833d004e00a64538144804f000c0b78027129e063c149402785ea188c0bc8634804b27e42928015054a229c19e8144803307c41d140158a1a08ec19e81b08023267c0aa814b054500260b782770012253c00a801109a603ea00ac16f12d6253c15880fb044208344af4013801e1294191800700020a2c13d89f900261d44068869d037e19d4006805680270d14007c007001e00940648a2d0ec6004c16484a680271494000828b13f2004c0cd801500521a4435481630032175446086aa803306740e181be802b)) (q (ReplayFast.packedGroup 3 0x36420869d01a219d40bc8196800f000414586a9000e0c14004ca690005001e4fc800100060f7c2a3842701c208641458511000e0024006800f094613c41d38137033e012400280110aee0c8400e8303025d0046420869d0cea1bf412f400f81ce151c2138865089d00362a38427006a096a004c547098a109c2528022800f0004145816f094a0322001c21900ae000c13589f90002000c00484a10946001c145827b001a011c00780ed0d3a08a400f8011006e0bec01f80388023001c004800f13f20004145804704f61a74114816702e1003e00184a302ce0fe406480e7009a089a006c4a10946011c000827b0da2) (ReplayFast.packedGroup 2 0x9e407780010a5e000c0778001080a151a001c8650ec60b7a000c5470002000c1ef827305850006000841d0011000616084a5001e004409a8a2500020af40f28a2d05161aa44fc800307be03842518007043209ec2888a33001a059c00580050cea0a0c1ae8290801f003c008c01d1395003e00183df0145)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17813 : (runProg 6 (evenMask 217) (s17813,get4 s17813 0) p17813).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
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
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  intro h12 h64 h68 h74 h76 h79 h84 h94 h103 h111 h116 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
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
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have good : Claims4 f s17813 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5686 u127 127),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u71 Z1174 71),Z2279,Z3651⟩,⟨⟨Z295,Z6276,Z295,Z295⟩,Z1399,Z2632,(R (R (R Z4756 u12 12) u76 76) u84 84)⟩,⟨⟨Z653,(R Z6889 u74 74),Z653,Z653⟩,Z1735,(R u121 Z2957 121),(R (R (R Z4886 u12 12) u76 76) u120 120)⟩,⟨⟨Z943,Z7303,Z943,Z943⟩,Z1971,Z3413,(R Z5276 u127 127)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5835 u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z1231 u84 84) u120 120),(R u126 Z2382 126),Z3739⟩,⟨⟨(R u7 Z344 7),Z6372,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1490,(R u116 Z2694 116),(R (R Z4793 u12 12) u76 76)⟩,⟨⟨(R u7 Z719 7),Z6932,(R u7 Z719 7),(R u7 Z719 7)⟩,(R (R Z1817 u67 67) u103 103),(R u57 Z3034 57),Z4921⟩,⟨Z1046,Z2052,Z3469,(R Z5362 u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6068,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1302,Z2472,Z3835⟩,⟨⟨(R u65 Z427 65),Z6468,(R u65 Z427 65),(R u65 Z427 65)⟩,(R (R Z1604 u79 79) u127 127),(R u126 Z2806 126),(R (R Z4830 u12 12) u76 76)⟩,⟨⟨(R (R Z809 u76 76) u79 79),(R Z7068 u74 74),(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,(R u116 Z1858 116),(R u64 Z3220 64),Z4983⟩,⟨Z1088,(R u121 Z2119 121),Z3522,Z5458⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z6184,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1375,(R u121 Z2551 121),Z4316⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),Z6588,(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z544 u67 67) u76 76) u79 79)⟩,Z1659,(R (R (R Z2872 u103 103) u120 120) u127 127),(R (R Z4859 u12 12) u76 76)⟩,⟨⟨Z873,(R Z7097 u74 74),Z873,Z873⟩,(R Z1923 u103 103),Z3323,(R (R Z5182 u84 84) u127 127)⟩,⟨(R u7 Z1137 7),Z2198,Z3589,Z5587⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5727,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1191,Z2295,Z3670⟩,⟨⟨(R u7 Z316 7),Z6300,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1427,(R u116 Z2642 116),(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z6893 u74 74),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,Z1761,(R u121 Z2961 121),(R (R Z4894 u12 12) u76 76)⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z7568,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,Z1975,Z3422,(R Z5310 u120 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5863 u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u57 Z1239 57),(R u126 Z2390 126),Z3776⟩,⟨⟨(R u71 Z364 71),Z6404,(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1498 u94 94),(R (R u116 (R Z2718 u84 84) 116) u120 120),(R (R (R Z4798 u12 12) u76 76) u127 127)⟩,⟨⟨(R Z780 u12 12),Z6941,(R Z780 u12 12),(R Z780 u12 12)⟩,Z1823,(R u121 Z3058 121),Z4933⟩,⟨Z1058,Z2071,Z3489,Z5382⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z6088,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1314 u30 30) u58 58),(R u111 Z2485 111),Z3861⟩,⟨⟨(R Z436 u74 74),Z6492,(R Z436 u74 74),(R Z436 u74 74)⟩,Z1612,(R u126 Z2818 126),(R (R Z4838 u12 12) u76 76)⟩,⟨⟨(R u1 Z819 1),(R Z7075 u74 74),(R u1 Z819 1),(R u1 Z819 1)⟩,(R u68 Z1862 68),(R u64 (R u62 Z3268 62) 64),Z5008⟩,⟨Z1112,(R u121 Z2128 121),Z3545,(R Z5502 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z6212,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1384,(R (R (R Z2582 u52 52) u54 54) u58 58),Z4469⟩,⟨⟨Z620,Z6632,Z620,Z620⟩,(R u65 Z1689 65),(R (R (R Z2876 u103 103) u120 120) u127 127),(R (R Z4864 u12 12) u76 76)⟩,⟨⟨Z882,(R Z7103 u74 74),Z882,Z882⟩,Z1931,Z3373,Z5211⟩,⟨(R u7 Z1145 7),(R u111 Z2222 111),Z3611,(R Z5614 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5786 u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1201,(R u111 Z2323 111),Z3694⟩,⟨⟨(R u71 Z325 71),Z6324,(R u71 Z325 71),(R u71 Z325 71)⟩,(R (R Z1445 u76 76) u84 84),(R u116 Z2646 116),(R (R Z4774 u12 12) u76 76)⟩,⟨⟨(R (R Z701 u74 74) u94 94),(R Z6897 u74 74),(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,Z1788,(R u126 (R u121 Z2992 121) 126),(R (R Z4899 u12 12) u76 76)⟩,⟨⟨Z975,Z7590,Z975,Z975⟩,(R u7 Z1987 7),Z3428,Z5319⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6032 u74 74),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u121 Z1268 121),Z2396,Z3784⟩,⟨⟨(R u71 Z368 71),Z6416,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1574,Z2758,(R (R Z4806 u12 12) u76 76)⟩,⟨⟨Z798,(R Z7039 u74 74),Z798,Z798⟩,(R u116 Z1847 116),(R Z3120 u128 128),Z4955⟩,⟨Z1072,(R (R Z2081 u103 103) u120 120),Z3503,(R (R Z5416 u120 120) u127 127)⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),(R Z6116 u74 74),(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,Z1349,(R u57 Z2509 57),Z3881⟩,⟨⟨(R Z514 u12 12),Z6516,(R Z514 u12 12),(R Z514 u12 12)⟩,Z1638,Z2827,(R (R (R Z4846 u12 12) u76 76) u120 120)⟩,⟨⟨(R u65 Z845 65),(R Z7083 u74 74),(R u65 Z845 65),(R u65 Z845 65)⟩,Z1885,(R u64 (R u62 Z3279 62) 64),(R Z5068 u84 84)⟩,⟨(R Z1123 u94 94),(R (R Z2157 u46 46) u58 58),Z3564,Z5517⟩⟩,⟨⟨⟨Z269,Z6240,Z269,Z269⟩,Z1388,(R u116 Z2587 116),(R (R Z4739 u12 12) u76 76)⟩,⟨⟨Z632,Z6672,Z632,Z632⟩,(R u65 Z1701 65),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4871 u12 12) u76 76)⟩,⟨⟨(R Z913 u84 84),(R Z7147 u74 74),(R Z913 u84 84),(R Z913 u84 84)⟩,Z1955,Z3380,Z5224⟩,⟨(R u71 Z1158 71),(R u111 Z2233 111),Z3635,(R Z5644 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5806 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1207,Z2339,Z3712⟩,⟨⟨(R u7 Z337 7),Z6352,(R u7 Z337 7),(R u7 Z337 7)⟩,(R (R Z1470 u30 30) u61 61),Z2655,(R (R (R Z4781 u12 12) u76 76) u120 120)⟩,⟨⟨(R u7 Z707 7),Z6924,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1805,(R u57 Z3030 57),(R (R (R Z4903 u12 12) u76 76) u127 127)⟩,⟨⟨(R (R Z996 u4 4) u52 52),Z7596,(R (R Z996 u4 4) u52 52),(R (R Z996 u4 4) u52 52)⟩,Z2030,Z3446,(R Z5349 u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6048,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u121 Z1279 121),(R (R u111 (R (R Z2451 u79 79) u103 103) 111) u127 127),Z3824⟩,⟨⟨(R u1 Z389 1),Z6448,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1590,Z2767,(R (R (R Z4812 u12 12) u76 76) u127 127)⟩,⟨⟨(R (R Z805 u76 76) u79 79),(R Z7060 u74 74),(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,(R u116 Z1852 116),(R u126 Z3197 126),Z4968⟩,⟨Z1076,(R u57 Z2095 57),Z3512,(R Z5430 u127 127)⟩⟩,⟨⟨⟨Z194,(R Z6148 u74 74),Z194,Z194⟩,Z1365,(R u121 Z2544 121),Z4069⟩,⟨⟨Z519,Z6572,Z519,Z519⟩,(R (R Z1655 u94 94) u128 128),Z2838,(R (R Z4853 u12 12) u76 76)⟩,⟨⟨(R u65 Z854 65),(R Z7090 u74 74),(R u65 Z854 65),(R u65 Z854 65)⟩,Z1897,Z3319,(R (R Z5087 u84 84) u127 127)⟩,⟨(R Z1128 u94 94),(R Z2186 u74 74),Z3570,Z5577⟩⟩,⟨⟨⟨Z288,Z6256,Z288,Z288⟩,Z1393,(R u116 Z2602 116),(R (R Z4747 u12 12) u76 76)⟩,⟨⟨(R Z647 u79 79),(R Z6885 u74 74),(R Z647 u79 79),(R Z647 u79 79)⟩,Z1724,(R u121 Z2953 121),(R (R (R Z4880 u12 12) u76 76) u120 120)⟩,⟨⟨Z926,Z7297,Z926,Z926⟩,Z1962,Z3386,Z5235⟩,⟨(R u71 Z1167 71),Z2269,Z3644,(R Z5652 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5705 u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u71 Z1175 71),Z2280,Z3661⟩,⟨⟨Z296,Z6280,Z296,Z296⟩,Z1409,(R Z2635 u52 52),(R (R (R Z4762 u12 12) u76 76) u84 84)⟩,⟨⟨Z654,(R Z6890 u74 74),Z654,Z654⟩,Z1739,(R u121 Z2958 121),(R (R (R Z4888 u12 12) u76 76) u127 127)⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z7322,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,Z1972,Z3415,Z5290⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5836 u120 120) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R Z1233 u84 84) u120 120),(R u126 Z2384 126),Z3756⟩,⟨⟨(R u71 (R u68 Z361 68) 71),Z6380,(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,(R Z1495 u94 94),(R u116 Z2700 116),(R (R Z4794 u12 12) u76 76)⟩,⟨⟨(R u7 Z722 7),Z6936,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1818,(R u121 Z3046 121),Z4923⟩,⟨Z1049,Z2053,Z3470,Z5368⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6076,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1310 u30 30) u58 58),(R u111 Z2481 111),Z3837⟩,⟨⟨(R u65 Z428 65),Z6472,(R u65 Z428 65),(R u65 Z428 65)⟩,(R (R Z1605 u79 79) u127 127),(R u126 Z2807 126),(R (R Z4834 u12 12) u76 76)⟩,⟨⟨Z811,(R Z7069 u74 74),Z811,Z811⟩,(R u68 Z1859 68),(R u64 (R u62 Z3265 62) 64),Z4987⟩,⟨(R (R Z1098 u30 30) u54 54),(R u121 Z2121 121),Z3524,Z5479⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z6188,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1378,Z2556,Z4369⟩,⟨⟨Z599,Z6600,Z599,Z599⟩,(R u1 Z1663 1),(R (R Z2873 u120 120) u127 127),(R (R Z4861 u12 12) u76 76)⟩,⟨⟨Z875,(R Z7099 u74 74),Z875,Z875⟩,Z1924,Z3326,Z5193⟩,⟨(R u7 Z1139 7),(R u111 Z2216 111),Z3593,Z5590⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5750 u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,Z1193,Z2313,Z3689⟩,⟨⟨(R u7 Z317 7),Z6304,(R u7 Z317 7),(R u7 Z317 7)⟩,Z1433,(R u116 Z2643 116),(R (R Z4768 u12 12) u76 76)⟩,⟨⟨Z680,(R Z6894 u74 74),Z680,Z680⟩,Z1763,(R u121 Z2962 121),(R (R (R Z4895 u12 12) u76 76) u120 120)⟩,⟨⟨(R Z969 u67 67),Z7578,(R Z969 u67 67),(R Z969 u67 67)⟩,Z1976,Z3424,(R (R Z5311 u120 120) u127 127)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z5869 u120 120),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,(R u57 Z1242 57),(R u126 Z2391 126),Z3780⟩,⟨⟨(R u71 (R u68 Z365 68) 71),Z6408,(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,Z1553,Z2719,(R (R Z4803 u12 12) u76 76)⟩,⟨⟨Z782,Z6942,Z782,Z782⟩,Z1829,(R u121 Z3059 121),Z4937⟩,⟨Z1060,(R Z2078 u103 103),Z3498,(R Z5405 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z6100,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1337 u74 74) u94 94),(R u111 Z2487 111),Z3866⟩,⟨⟨Z459,Z6500,Z459,Z459⟩,Z1614,(R Z2821 u120 120),(R (R Z4839 u12 12) u76 76)⟩,⟨⟨(R u1 Z823 1),(R Z7077 u74 74),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u116 (R u68 Z1863 68) 116),(R u64 (R u62 Z3275 62) 64),Z5016⟩,⟨Z1114,Z2136,Z3547,(R (R Z5507 u120 120) u127 127)⟩⟩,⟨⟨⟨Z247,Z6216,Z247,Z247⟩,Z1385,(R (R Z2584 u52 52) u58 58),Z4473⟩,⟨⟨Z621,Z6636,Z621,Z621⟩,(R u65 Z1692 65),(R (R Z2877 u103 103) u127 127),(R (R (R Z4865 u12 12) u76 76) u120 120)⟩,⟨⟨Z885,(R Z7106 u74 74),Z885,Z885⟩,Z1937,Z3375,Z5216⟩,⟨(R u7 Z1146 7),Z2224,Z3613,(R Z5616 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5787 u120 120) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,Z1203,(R u111 Z2332 111),Z3696⟩,⟨⟨(R (R (R u71 (R Z333 u67 67) 71) u79 79) u103 103),Z6328,(R (R (R u71 (R Z333 u67 67) 71) u79 79) u103 103),(R (R (R u71 (R Z333 u67 67) 71) u79 79) u103 103)⟩,(R (R Z1446 u76 76) u84 84),(R u116 Z2647 116),(R (R Z4775 u12 12) u76 76)⟩,⟨⟨(R Z702 u94 94),(R Z6900 u74 74),(R Z702 u94 94),(R Z702 u94 94)⟩,Z1790,(R u126 (R u121 Z2996 121) 126),(R (R (R Z4900 u12 12) u76 76) u127 127)⟩,⟨⟨Z981,Z7591,Z981,Z981⟩,(R u7 Z1990 7),Z3441,Z5321⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6036,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u121 Z1274 121),(R u111 Z2428 111),Z3786⟩,⟨⟨(R u71 Z369 71),Z6424,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1577,Z2761,(R (R Z4807 u12 12) u76 76)⟩,⟨⟨Z799,(R Z7054 u74 74),Z799,Z799⟩,(R u68 Z1848 68),(R u126 (R u121 Z3155 121) 126),Z4960⟩,⟨Z1073,Z2083,Z3505,Z5420⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),(R Z6120 u74 74),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84)⟩,Z1353,(R u57 Z2512 57),Z3898⟩,⟨⟨(R Z515 u12 12),Z6532,(R Z515 u12 12),(R Z515 u12 12)⟩,Z1640,Z2830,(R (R (R Z4848 u12 12) u76 76) u127 127)⟩,⟨⟨(R u65 Z849 65),(R Z7084 u74 74),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1888,(R u64 (R u62 Z3280 62) 64),(R Z5069 u84 84)⟩,⟨(R Z1124 u94 94),(R (R Z2161 u46 46) u58 58),Z3566,(R Z5518 u120 120)⟩⟩,⟨⟨⟨Z270,Z6244,Z270,Z270⟩,Z1389,(R u116 Z2589 116),(R (R Z4742 u12 12) u76 76)⟩,⟨⟨Z635,Z6688,Z635,Z635⟩,(R u65 Z1703 65),(R u121 Z2950 121),(R (R (R Z4873 u12 12) u76 76) u120 120)⟩,⟨⟨(R Z914 u84 84),(R Z7158 u74 74),(R Z914 u84 84),(R Z914 u84 84)⟩,Z1957,Z3382,Z5227⟩,⟨(R u71 Z1161 71),(R u111 Z2234 111),Z3637,(R Z5647 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5828,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1222,Z2346,Z3713⟩,⟨⟨(R u7 Z338 7),Z6356,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1484,Z2657,(R (R (R Z4783 u12 12) u76 76) u127 127)⟩,⟨⟨(R u7 Z710 7),Z6925,(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R Z1813 u67 67) u103 103),(R u57 Z3031 57),(R Z4904 u84 84)⟩,⟨⟨Z1023,Z7607,Z1023,Z1023⟩,Z2031,Z3447,(R Z5351 u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z6052,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,(R u121 Z1280 121),(R (R u111 (R (R Z2452 u79 79) u103 103) 111) u127 127),Z3825⟩,⟨⟨(R u1 Z392 1),Z6452,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1600 u79 79),Z2770,(R (R Z4822 u12 12) u76 76)⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R Z7061 u74 74),(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,(R u68 Z1853 68),(R u126 Z3198 126),Z4971⟩,⟨Z1077,(R u121 Z2112 121),Z3515,Z5435⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z6168 u74 74),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1369,(R u121 Z2547 121),Z4105⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),Z6576,(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,(R (R Z1656 u94 94) u128 128),Z2839,(R (R Z4854 u12 12) u76 76)⟩,⟨⟨(R u65 Z856 65),(R Z7091 u74 74),(R u65 Z856 65),(R u65 Z856 65)⟩,(R Z1919 u103 103),Z3320,(R Z5115 u84 84)⟩,⟨Z1129,(R Z2187 u74 74),Z3572,(R Z5578 u120 120)⟩⟩,⟨⟨⟨Z291,Z6260,Z291,Z291⟩,Z1394,Z2611,(R (R (R Z4748 u12 12) u76 76) u120 120)⟩,⟨⟨(R Z649 u79 79),(R Z6886 u74 74),(R Z649 u79 79),(R Z649 u79 79)⟩,Z1726,(R u121 Z2954 121),(R (R Z4881 u12 12) u76 76)⟩,⟨⟨Z938,Z7299,Z938,Z938⟩,Z1963,Z3388,Z5239⟩,⟨(R u71 Z1169 71),Z2271,Z3645,Z5653⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5706 u120 120) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1177,Z2285,Z3663⟩,⟨⟨(R u7 Z304 7),Z6292,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1421,(R Z2637 u52 52),(R (R (R Z4764 u12 12) u76 76) u84 84)⟩,⟨⟨Z657,(R Z6891 u74 74),Z657,Z657⟩,Z1749,(R u121 Z2959 121),(R (R (R Z4891 u12 12) u76 76) u120 120)⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z7413,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,Z1973,Z3417,(R Z5302 u127 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5837 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1234 u84 84) u120 120),(R u126 Z2386 126),Z3763⟩,⟨⟨(R u71 Z362 71),Z6384,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1496 u94 94),(R u116 Z2706 116),(R (R Z4795 u12 12) u76 76)⟩,⟨⟨Z758,Z6938,Z758,Z758⟩,Z1819,(R u121 Z3047 121),Z4926⟩,⟨Z1051,Z2055,Z3471,(R Z5379 u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6080,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1311 u30 30) u58 58),(R u111 Z2482 111),Z3840⟩,⟨⟨(R u65 Z430 65),Z6476,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1606,(R u126 Z2815 126),(R (R (R Z4835 u12 12) u76 76) u120 120)⟩,⟨⟨(R u1 Z814 1),(R Z7072 u74 74),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u116 (R u68 Z1860 68) 116),(R u64 (R u62 Z3266 62) 64),(R Z4990 u127 127)⟩,⟨Z1103,(R u121 Z2123 121),Z3525,(R Z5480 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z6192,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1379,Z2560,Z4408⟩,⟨⟨Z609,Z6608,Z609,Z609⟩,(R u1 Z1666 1),(R (R Z2874 u103 103) u120 120),(R (R Z4862 u12 12) u76 76)⟩,⟨⟨Z877,(R Z7100 u74 74),Z877,Z877⟩,Z1925,Z3328,(R Z5205 u120 120)⟩,⟨(R u7 Z1141 7),(R u111 Z2220 111),Z3608,(R Z5595 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5752 u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,Z1195,(R (R (R Z2318 u46 46) u47 47) u61 61),Z3690⟩,⟨⟨(R u71 Z318 71),Z6308,(R u71 Z318 71),(R u71 Z318 71)⟩,(R (R Z1441 u76 76) u84 84),(R u116 Z2644 116),(R (R Z4769 u12 12) u76 76)⟩,⟨⟨Z693,(R Z6895 u74 74),Z693,Z693⟩,Z1765,(R u121 Z2963 121),(R (R (R Z4897 u12 12) u76 76) u127 127)⟩,⟨⟨Z971,Z7588,Z971,Z971⟩,(R u7 Z1981 7),Z3425,(R Z5312 u127 127)⟩⟩,⟨⟨⟨Z35,(R (R Z5872 u120 120) u127 127),Z35,Z35⟩,(R u57 Z1244 57),(R u126 Z2393 126),Z3782⟩,⟨⟨(R u71 (R u68 Z366 68) 71),Z6410,(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,Z1557,Z2735,(R (R Z4804 u12 12) u76 76)⟩,⟨⟨(R Z783 u12 12),Z6961,(R Z783 u12 12),(R Z783 u12 12)⟩,Z1845,(R u121 Z3060 121),Z4946⟩,⟨Z1064,(R (R Z2079 u103 103) u120 120),Z3500,(R Z5407 u127 127)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),(R Z6108 u74 74),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84)⟩,(R (R Z1339 u74 74) u94 94),(R u111 Z2489 111),Z3868⟩,⟨⟨(R Z461 u12 12),Z6508,(R Z461 u12 12),(R Z461 u12 12)⟩,Z1623,Z2825,(R (R Z4843 u12 12) u76 76)⟩,⟨⟨(R u65 Z840 65),(R Z7078 u74 74),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u116 (R u68 Z1864 68) 116),(R u64 (R u62 Z3277 62) 64),Z5042⟩,⟨Z1118,Z2145,Z3550,Z5510⟩⟩,⟨⟨⟨Z259,Z6232,Z259,Z259⟩,Z1386,(R (R Z2585 u54 54) u58 58),(R (R Z4734 u12 12) u76 76)⟩,⟨⟨Z625,Z6652,Z625,Z625⟩,(R u65 Z1698 65),Z2888,(R (R Z4866 u12 12) u76 76)⟩,⟨⟨(R Z911 u84 84),(R Z7107 u74 74),(R Z911 u84 84),(R Z911 u84 84)⟩,Z1951,Z3376,Z5222⟩,⟨(R u7 Z1148 7),(R u111 Z2226 111),Z3620,(R Z5629 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5788 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1205,(R u111 Z2334 111),Z3707⟩,⟨⟨Z334,Z6332,Z334,Z334⟩,Z1447,(R u116 Z2649 116),(R (R Z4776 u12 12) u76 76)⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z6918,(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,Z1791,(R u126 (R u121 Z2997 121) 126),(R (R (R Z4901 u12 12) u76 76) u120 120)⟩,⟨⟨(R Z992 u52 52),Z7592,(R Z992 u52 52),(R Z992 u52 52)⟩,(R u7 Z1993 7),Z3443,(R Z5324 u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6040,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u121 Z1276 121),(R u111 (R (R Z2449 u79 79) u103 103) 111),Z3806⟩,⟨⟨(R u71 Z370 71),Z6428,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1580,Z2764,(R (R Z4809 u12 12) u76 76)⟩,⟨⟨Z800,(R Z7055 u74 74),Z800,Z800⟩,Z1849,(R u126 (R u121 Z3156 121) 126),Z4961⟩,⟨Z1074,(R u57 Z2086 57),Z3506,Z5423⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),(R Z6124 u74 74),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84)⟩,Z1358,(R u57 Z2518 57),(R (R Z3997 u12 12) u76 76)⟩,⟨⟨(R Z517 u12 12),Z6536,(R Z517 u12 12),(R Z517 u12 12)⟩,Z1649,Z2831,(R (R Z4849 u12 12) u76 76)⟩,⟨⟨(R u65 Z851 65),(R Z7087 u74 74),(R u65 Z851 65),(R u65 Z851 65)⟩,Z1893,Z3317,(R (R Z5072 u84 84) u127 127)⟩,⟨(R Z1126 u94 94),Z2183,Z3568,(R Z5520 u127 127)⟩⟩,⟨⟨⟨Z272,Z6248,Z272,Z272⟩,Z1391,(R u116 Z2598 116),(R (R Z4745 u12 12) u76 76)⟩,⟨⟨Z644,Z6700,Z644,Z644⟩,(R u65 Z1704 65),(R u121 Z2951 121),(R (R (R Z4875 u12 12) u76 76) u127 127)⟩,⟨⟨(R Z916 u84 84),Z7217,(R Z916 u84 84),(R Z916 u84 84)⟩,Z1959,Z3384,Z5231⟩,⟨(R u71 Z1163 71),Z2239,Z3641,(R Z5650 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5829 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1229 u84 84),(R u126 Z2377 126),Z3733⟩,⟨⟨(R u7 Z342 7),Z6360,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1485,Z2658,(R (R Z4784 u12 12) u76 76)⟩,⟨⟨(R u7 Z713 7),Z6927,(R u7 Z713 7),(R u7 Z713 7)⟩,(R (R Z1814 u67 67) u103 103),(R u57 Z3032 57),(R Z4905 u84 84)⟩,⟨⟨Z1032,Z7623,Z1032,Z1032⟩,Z2038,Z3449,Z5355⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z6056,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,Z1282,(R (R u111 (R (R Z2453 u79 79) u103 103) 111) u127 127),Z3830⟩,⟨⟨(R u1 Z398 1),Z6460,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z1602 u79 79) u127 127),Z2771,(R (R (R Z4823 u12 12) u76 76) u120 120)⟩,⟨⟨(R (R Z807 u76 76) u79 79),(R Z7063 u74 74),(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,(R u116 (R u68 Z1854 68) 116),(R u126 Z3207 126),Z4975⟩,⟨Z1079,(R u121 Z2115 121),Z3517,(R Z5440 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z6172,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1372,(R u121 Z2548 121),Z4108⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u79 79),Z6580,(R (R (R Z541 u67 67) u76 76) u79 79),(R (R (R Z541 u67 67) u76 76) u79 79)⟩,(R Z1657 u128 128),Z2848,(R (R (R Z4856 u12 12) u76 76) u120 120)⟩,⟨⟨Z859,(R Z7094 u74 74),Z859,Z859⟩,(R Z1920 u103 103),Z3321,(R Z5130 u84 84)⟩,⟨(R u7 Z1132 7),(R Z2188 u74 74),Z3574,(R Z5580 u127 127)⟩⟩,⟨⟨⟨Z293,Z6268,Z293,Z293⟩,Z1395,Z2613,(R (R (R Z4751 u12 12) u76 76) u84 84)⟩,⟨⟨(R Z651 u79 79),(R Z6887 u74 74),(R Z651 u79 79),(R Z651 u79 79)⟩,Z1729,(R u121 Z2955 121),(R (R (R Z4882 u12 12) u76 76) u127 127)⟩,⟨⟨Z940,Z7300,Z940,Z940⟩,Z1966,Z3390,(R Z5257 u127 127)⟩,⟨(R u71 Z1171 71),Z2273,Z3647,(R Z5677 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5707 u127 127),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1182,(R Z2290 u76 76),Z3665⟩,⟨⟨(R u7 Z315 7),Z6296,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1424,(R u116 Z2640 116),(R (R (R (R Z4765 u12 12) u76 76) u84 84) u120 120)⟩,⟨⟨Z663,(R Z6892 u74 74),Z663,Z663⟩,Z1760,(R u121 Z2960 121),(R (R (R Z4893 u12 12) u76 76) u127 127)⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z7491,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,Z1974,Z3420,(R Z5307 u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5857 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1235,(R u126 Z2388 126),Z3775⟩,⟨⟨(R u71 Z363 71),Z6400,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1497 u94 94),(R (R u116 (R Z2715 u84 84) 116) u120 120),(R (R (R Z4796 u12 12) u76 76) u120 120)⟩,⟨⟨(R Z779 u12 12),Z6939,(R Z779 u12 12),(R Z779 u12 12)⟩,Z1820,(R u121 Z3048 121),Z4931⟩,⟨Z1053,Z2067,Z3472,(R Z5381 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z6084,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1312 u58 58),(R u111 Z2484 111),Z3854⟩,⟨⟨(R u65 Z431 65),Z6480,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1611,(R u126 Z2816 126),(R (R (R Z4837 u12 12) u76 76) u127 127)⟩,⟨⟨(R u1 Z817 1),(R Z7074 u74 74),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u116 Z1861 116),(R u64 (R u62 Z3267 62) 64),Z5007⟩,⟨Z1105,(R u121 Z2125 121),Z3531,Z5484⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z6200,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1381,(R (R (R Z2581 u52 52) u54 54) u58 58),Z4425⟩,⟨⟨Z615,Z6628,Z615,Z615⟩,(R u1 Z1672 1),(R (R (R Z2875 u103 103) u120 120) u127 127),(R (R Z4863 u12 12) u76 76)⟩,⟨⟨Z879,(R Z7102 u74 74),Z879,Z879⟩,Z1928,Z3372,(R Z5207 u127 127)⟩,⟨(R u7 Z1143 7),(R u111 Z2221 111),Z3610,(R Z5597 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5759,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1200,(R (R Z2320 u46 46) u61 61),Z3691⟩,⟨⟨(R u71 Z321 71),Z6316,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R Z1444 u76 76) u84 84),(R u116 Z2645 116),(R (R Z4772 u12 12) u76 76)⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R Z6896 u74 74),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,Z1787,(R u121 Z2964 121),(R (R (R Z4898 u12 12) u76 76) u120 120)⟩,⟨⟨Z972,Z7589,Z972,Z972⟩,(R u7 Z1984 7),Z3427,Z5316⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z6030 u74 74),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u57 Z1248 57),(R u126 Z2394 126),Z3783⟩,⟨⟨(R u71 (R u68 Z367 68) 71),Z6412,(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,Z1566,(R (R Z2744 u54 54) u61 61),(R (R Z4805 u12 12) u76 76)⟩,⟨⟨(R Z784 u12 12),Z7017,(R Z784 u12 12),(R Z784 u12 12)⟩,Z1846,(R u116 Z3117 116),Z4947⟩,⟨Z1070,(R (R Z2080 u103 103) u120 120),Z3501,(R Z5412 u120 120)⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u76 76),(R Z6112 u74 74),(R (R u68 (R Z189 u67 67) 68) u76 76),(R (R u68 (R Z189 u67 67) 68) u76 76)⟩,Z1341,(R Z2506 u128 128),Z3875⟩,⟨⟨(R Z462 u12 12),Z6512,(R Z462 u12 12),(R Z462 u12 12)⟩,Z1637,Z2826,(R (R Z4845 u12 12) u76 76)⟩,⟨⟨(R u65 Z843 65),(R Z7082 u74 74),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1879,(R u64 (R u62 Z3278 62) 64),(R Z5065 u84 84)⟩,⟨Z1121,Z2151,Z3563,Z5513⟩⟩,⟨⟨⟨Z268,Z6236,Z268,Z268⟩,Z1387,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z4736 u12 12) u76 76)⟩,⟨⟨Z631,Z6656,Z631,Z631⟩,(R u65 Z1700 65),(R u57 Z2945 57),(R (R Z4870 u12 12) u76 76)⟩,⟨⟨(R Z912 u84 84),(R Z7146 u74 74),(R Z912 u84 84),(R Z912 u84 84)⟩,Z1954,Z3378,Z5223⟩,⟨(R u7 Z1149 7),(R u111 Z2232 111),Z3632,(R Z5631 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5794,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1206,(R u111 Z2336 111),Z3710⟩,⟨⟨(R u7 Z336 7),Z6348,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1461,Z2652,(R (R Z4778 u12 12) u76 76)⟩,⟨⟨(R (R Z704 u74 74) u94 94),Z6922,(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,Z1799,(R u126 (R u121 Z2998 121) 126),(R (R (R (R Z4902 u12 12) u76 76) u120 120) u127 127)⟩,⟨⟨(R (R Z994 u4 4) u52 52),Z7593,(R (R Z994 u4 4) u52 52),(R (R Z994 u4 4) u52 52)⟩,(R u7 Z1996 7),Z3445,(R Z5326 u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6044,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u121 Z1277 121),(R (R u111 (R Z2450 u79 79) 111) u127 127),Z3823⟩,⟨⟨Z387,Z6432,Z387,Z387⟩,Z1581,Z2766,(R (R (R Z4810 u12 12) u76 76) u120 120)⟩,⟨⟨Z804,(R Z7058 u74 74),Z804,Z804⟩,(R u68 Z1851 68),(R u126 (R u121 Z3157 121) 126),Z4962⟩,⟨Z1075,(R u57 Z2089 57),Z3509,Z5427⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u84 84),(R Z6136 u74 74),(R (R (R u68 Z193 68) u76 76) u84 84),(R (R (R u68 Z193 68) u76 76) u84 84)⟩,Z1363,(R u121 Z2538 121),Z4068⟩,⟨⟨(R Z518 u12 12),Z6568,(R Z518 u12 12),(R Z518 u12 12)⟩,(R (R Z1654 u94 94) u128 128),Z2836,(R (R Z4850 u12 12) u76 76)⟩,⟨⟨(R u65 Z853 65),(R Z7088 u74 74),(R u65 Z853 65),(R u65 Z853 65)⟩,Z1894,Z3318,(R (R Z5085 u84 84) u120 120)⟩,⟨(R Z1127 u94 94),(R Z2185 u74 74),Z3569,Z5537⟩⟩,⟨⟨⟨Z284,Z6252,Z284,Z284⟩,Z1392,(R u116 Z2599 116),(R (R Z4746 u12 12) u76 76)⟩,⟨⟨(R Z646 u79 79),(R Z6884 u74 74),(R Z646 u79 79),(R Z646 u79 79)⟩,Z1712,(R u121 Z2952 121),(R (R Z4879 u12 12) u76 76)⟩,⟨⟨Z919,Z7293,Z919,Z919⟩,Z1960,Z3385,(R Z5232 u120 120)⟩,⟨(R u71 Z1165 71),Z2242,Z3642,(R (R Z5651 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5832 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1230 u84 84) u120 120),(R u126 Z2380 126),Z3737⟩,⟨⟨(R u7 Z343 7),Z6368,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1487,Z2665,(R (R Z4787 u12 12) u76 76)⟩,⟨⟨(R u7 Z716 7),Z6928,(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R Z1816 u67 67) u103 103),(R u57 Z3033 57),(R Z4915 u84 84)⟩,⟨Z1044,Z2044,Z3454,Z5361⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z6060,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,Z1288,Z2454,Z3833⟩,⟨⟨(R u65 Z424 65),Z6464,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z1603 u79 79) u127 127),(R u126 Z2803 126),(R (R (R Z4825 u12 12) u76 76) u127 127)⟩,⟨⟨(R Z808 u79 79),(R Z7064 u74 74),(R Z808 u79 79),(R Z808 u79 79)⟩,(R u68 Z1857 68),(R (R u126 (R Z3210 u94 94) 126) u128 128),Z4979⟩,⟨Z1082,(R u121 Z2117 121),Z3519,Z5452⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z6176,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1373,(R u121 Z2550 121),Z4313⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z6584,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,(R (R Z1658 u94 94) u128 128),Z2851,(R (R Z4857 u12 12) u76 76)⟩,⟨⟨Z869,(R Z7096 u74 74),Z869,Z869⟩,(R Z1921 u103 103),Z3322,(R Z5170 u84 84)⟩,⟨(R u7 Z1135 7),Z2189,Z3575,(R Z5583 u127 127)⟩⟩,⟨⟨⟨Z294,Z6272,Z294,Z294⟩,Z1396,Z2630,(R (R (R Z4752 u12 12) u76 76) u84 84)⟩,⟨⟨Z652,(R Z6888 u74 74),Z652,Z652⟩,Z1734,(R u121 Z2956 121),(R (R Z4883 u12 12) u76 76)⟩,⟨⟨Z942,Z7302,Z942,Z942⟩,Z1968,Z3412,(R Z5274 u120 120)⟩,⟨(R u71 Z1172 71),Z2274,Z3649,(R Z5679 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17813 ok17813)
