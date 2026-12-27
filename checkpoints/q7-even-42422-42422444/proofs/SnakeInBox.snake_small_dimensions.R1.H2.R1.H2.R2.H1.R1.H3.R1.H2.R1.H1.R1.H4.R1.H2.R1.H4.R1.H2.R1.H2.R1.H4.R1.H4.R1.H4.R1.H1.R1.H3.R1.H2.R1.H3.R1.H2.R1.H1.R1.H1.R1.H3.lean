import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s9647 : Store4 := (node (node (node (node (node (lf 1106053) (lf 53332287332425) (lf 81372987424776) (lf 1106053)) (node (lf 10470203538) (lf 3391797) (lf 122060286967896) (lf 10470203538)) (node (lf 7449468967) (lf 918820094346887196) (lf 7449468967) (lf 7449468967)) (node (lf 55531042054213) (lf 105561572507700) (lf 55531042054213) (lf 55531042054213))) (node (node (lf 11074117765) (lf 123710025162959) (lf 90169885884436) (lf 11074117765)) (node (lf 5972860937) (lf 3539285) (lf 5972860937) (lf 5972860937)) (node (lf 1387139475112869924) (lf 8053489704) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 48933166948361) (lf 8456536116) (lf 48933166948361) (lf 48933166948361))) (node (node (lf 9195012228) (lf 974947) (lf 107763145932836) (lf 9195012228)) (node (lf 14966579351) (lf 3219847) (lf 14966579351) (lf 14966579351)) (node (lf 66524279136309) (lf 112158642372648) (lf 66524279136309) (lf 66524279136309)) (node (lf 1712335) (lf 112158239719496) (lf 1712335) (lf 1712335))) (node (node (lf 3288473613) (lf 3227913) (lf 118759604551736) (lf 3288473613)) (node (lf 11544076420) (lf 8053882891) (lf 11544076420) (lf 11544076420)) (node (lf 1564735) (lf 864785693166534700) (lf 1564735) (lf 1564735)) (node (lf 1761367) (lf 1008918473428697164) (lf 1761367) (lf 1761367)))) (node (node (node (lf 1204359) (lf 5973385289) (lf 96766150443016) (lf 1204359)) (node (lf 819742003734659206) (lf 3522869) (lf 7969660047360073564168) (lf 819742003734659206)) (node (lf 1433767) (lf 1008892086491807772) (lf 1433767) (lf 1433767)) (node (lf 112163408068740) (lf 8456306740) (lf 112163408068740) (lf 112163408068740))) (node (node (lf 13221798021) (lf 123710025179345) (lf 114359142055956) (lf 13221798021)) (node (lf 1269787) (lf 3391845) (lf 1269787) (lf 1269787)) (node (lf 1387139475112755220) (lf 8053538856) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 14698537165) (lf 1008906380545622070) (lf 14698537165) (lf 14698537165))) (node (node (lf 1155085) (lf 811059) (lf 101166210285606) (lf 1155085)) (node (lf 1351843) (lf 8053391371) (lf 1351843) (lf 1351843)) (node (lf 66524816023605) (lf 117656200593448) (lf 66524816023605) (lf 66524816023605)) (node (lf 14966972615) (lf 8456405064) (lf 14966972615) (lf 14966972615))) (node (node (lf 3288604689) (lf 3244303) (lf 118760007204926) (lf 3288604689)) (node (lf 22542605918217) (lf 774704901304713244) (lf 22542605918217) (lf 22542605918217)) (node (lf 864796144030826654) (lf 94566456393772) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 122609976533143) (lf 119855223881812) (lf 122609976533143) (lf 122609976533143)))) (node (node (node (lf 873787397950718084) (lf 8120967257) (lf 114358336749576) (lf 873787397950718084)) (node (lf 1543675913) (lf 3350935) (lf 891787497707929608) (lf 1543675913)) (node (lf 11879702701) (lf 819749693805658152) (lf 11879702701) (lf 11879702701)) (node (lf 12027664488512300269574) (lf 8053751860) (lf 12027664488512300269574) (lf 12027664488512300269574))) (node (node (lf 1122439) (lf 195719848542276) (lf 114359276273686) (lf 1122439)) (node (lf 1279038238836817932) (lf 3539301) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105015642742935) (lf 105561572507688) (lf 105015642742935) (lf 105015642742935)) (node (lf 44535388872717) (lf 8456405050) (lf 44535388872717) (lf 44535388872717))) (node (node (lf 81605370723245044590002182) (lf 8121147447) (lf 101166881374256) (lf 81605370723245044590002182)) (node (lf 55528357437477) (lf 8456142859) (lf 55528357437477) (lf 55528357437477)) (node (lf 66524816023593) (lf 8456699944) (lf 66524816023593) (lf 66524816023593)) (node (lf 15101206733) (lf 123153356161096) (lf 15101206733) (lf 15101206733))) (node (node (lf 14027202705) (lf 3490077) (lf 122058944790596) (lf 14027202705)) (node (lf 1417261) (lf 85769960456220) (lf 1417261) (lf 1417261)) (node (lf 12953518256) (lf 94566053871660) (lf 12953518256) (lf 12953518256)) (node (lf 1777753) (lf 8053882964) (lf 1777753) (lf 1777753)))) (node (node (node (lf 10000343173) (lf 1835225) (lf 101164465455116) (lf 10000343173)) (node (lf 5972877321) (lf 3490121) (lf 891794094777696276) (lf 5972877321)) (node (lf 12953460881) (lf 94566456066088) (lf 12953460881) (lf 12953460881)) (node (lf 40136939708425) (lf 123152013983796) (lf 40136939708425) (lf 40136939708425))) (node (node (lf 4899282953) (lf 1622182) (lf 13959299104) (lf 4899282953)) (node (lf 6375612447) (lf 3408249) (lf 6375612447) (lf 6375612447)) (node (lf 104465886920854) (lf 8053653544) (lf 104465886920854) (lf 104465886920854)) (node (lf 114362968211596) (lf 105561170018368) (lf 114362968211596) (lf 114362968211596))) (node (node (lf 1695903) (lf 1040481) (lf 104465953177656) (lf 1695903)) (node (lf 88255274378863047984037892) (lf 9060679752) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1515702) (lf 1008900880973856812) (lf 1515702) (lf 1515702)) (node (lf 1531272257522516036) (lf 8456699976) (lf 1531272257522516036) (lf 1531272257522516036))) (node (node (lf 3557007381) (lf 3440941) (lf 122059079008326) (lf 3557007381)) (node (lf 11611185293) (lf 8043600157037493141532) (lf 11611185293) (lf 11611185293)) (node (lf 1630403) (lf 100064014286900) (lf 1630403) (lf 1630403)) (node (lf 5973401685) (lf 117656200708182) (lf 5973401685) (lf 5973401685))))) (node (node (node (node (lf 1204357) (lf 66526963769429) (lf 82472499068936) (lf 1204357)) (node (lf 10000416900) (lf 3424565) (lf 14496415832) (lf 10000416900)) (node (lf 7449600047) (lf 85768618541084) (lf 7449600047) (lf 7449600047)) (node (lf 55531042086981) (lf 5637734452) (lf 55531042086981) (lf 55531042086981))) (node (node (lf 13221601413) (lf 123710025162911) (lf 101165002326036) (lf 13221601413)) (node (lf 5973155861) (lf 3318163) (lf 5973155861) (lf 5973155861)) (node (lf 1387139475112869908) (lf 8456142888) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 48933703852041) (lf 8456699956) (lf 48933703852041) (lf 48933703852041))) (node (node (lf 9664798854) (lf 974931) (lf 108862657576996) (lf 9664798854)) (node (lf 14966841503) (lf 3416479) (lf 14966841503) (lf 14966841503)) (node (lf 8120639543) (lf 6711574568) (lf 8120639543) (lf 8120639543)) (node (lf 14027448519) (lf 112158642372680) (lf 14027448519) (lf 14027448519))) (node (node (lf 5435957261) (lf 3195149) (lf 122058139484216) (lf 5435957261)) (node (lf 88858040197222780681601030) (lf 8456536075) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 69823350956087) (lf 94563637723180) (lf 69823350956087) (lf 69823350956087)) (node (lf 122610110881991) (lf 112158239916108) (lf 122610110881991) (lf 122610110881991)))) (node (node (node (lf 1597575) (lf 8120901717) (lf 101164197019656) (lf 1597575)) (node (lf 963857191810515078) (lf 3359035) (lf 675614713043927048) (lf 963857191810515078)) (node (lf 1564847) (lf 1008892086894460956) (lf 1564847) (lf 1564847)) (node (lf 13691822212) (lf 112158642372660) (lf 13691822212) (lf 13691822212))) (node (node (lf 73735) (lf 15101313240) (lf 10066591766) (lf 73735)) (node (lf 50031738724379) (lf 3424613) (lf 50031738724379) (lf 50031738724379)) (node (lf 1499191) (lf 8456192040) (lf 1499191) (lf 1499191)) (node (lf 1794253) (lf 105561572507706) (lf 1794253) (lf 1794253))) (node (node (lf 80999653353768227677749252) (lf 679987) (lf 107763280150566) (lf 80999653353768227677749252)) (node (lf 1368227) (lf 8456044555) (lf 1368227) (lf 1368227)) (node (lf 3825639465) (lf 123152013983784) (lf 3825639465) (lf 3825639465)) (node (lf 1712209) (lf 1008923970718318664) (lf 1712209) (lf 1712209))) (node (node (lf 9731940489) (lf 3293455) (lf 108864805060676) (lf 9731940489)) (node (lf 26940786663433) (lf 6715389547731715719196) (lf 26940786663433) (lf 26940786663433)) (node (lf 105015575691422) (lf 1008900881242652716) (lf 105015575691422) (lf 105015575691422)) (node (lf 122060287959190) (lf 123152013983828) (lf 122060287959190) (lf 122060287959190)))) (node (node (node (lf 872488965) (lf 8120901705) (lf 118756383326216) (lf 872488965)) (node (lf 5972877333) (lf 3547567) (lf 972852292208558088) (lf 5972877333)) (node (lf 12953460911) (lf 864785690750451752) (lf 12953460911) (lf 12953460911)) (node (lf 14430101703) (lf 8456405044) (lf 14430101703) (lf 14430101703))) (node (node (lf 1237127) (lf 195719848542244) (lf 122055857782806) (lf 1237127)) (node (lf 10537353364) (lf 3309935) (lf 10537353364) (lf 10537353364)) (node (lf 104465954168998) (lf 112155286896680) (lf 104465954168998) (lf 104465954168998)) (node (lf 14027432133) (lf 105561572573248) (lf 14027432133) (lf 14027432133))) (node (node (lf 1302673) (lf 1693419988264353848) (lf 107763951239216) (lf 1302673)) (node (lf 55528894308389) (lf 8053538827) (lf 55528894308389) (lf 55528894308389)) (node (lf 8120705081) (lf 819749693805723692) (lf 8120705081) (lf 8120705081)) (node (lf 15101206673) (lf 123153758814280) (lf 15101206673) (lf 15101206673))) (node (node (lf 10134659219) (lf 3195173) (lf 13154238532) (lf 10134659219)) (node (lf 26941055082509) (lf 85770363109404) (lf 26941055082509) (lf 26941055082509)) (node (lf 4765294659) (lf 94566456524844) (lf 4765294659) (lf 4765294659)) (node (lf 53332287348821) (lf 8456536148) (lf 53332287348821) (lf 53332287348821)))) (node (node (node (lf 11074084997) (lf 14899962010) (lf 108861046964236) (lf 11074084997)) (node (lf 2214764553) (lf 3342673) (lf 972858889278324756) (lf 2214764553)) (node (lf 864788446912544912) (lf 100059182432296) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 44535120453641) (lf 123153356161076) (lf 44535120453641) (lf 44535120453641))) (node (node (lf 79791760605864921497911300) (lf 1648386740299874350) (lf 14898937888) (lf 79791760605864921497911300)) (node (lf 6375858207) (lf 3449251) (lf 6375858207) (lf 6375858207)) (node (lf 1515577) (lf 8456306728) (lf 1515577) (lf 1515577)) (node (lf 7449747535) (lf 105561572671552) (lf 7449747535) (lf 7449747535))) (node (node (lf 1695919) (lf 1040449) (lf 107764488110136) (lf 1695919)) (node (lf 11544076450) (lf 8053653515) (lf 11544076450) (lf 11544076450)) (node (lf 1573049) (lf 94566053478444) (lf 1573049) (lf 1573049)) (node (lf 1531272257522515988) (lf 1008918473160163404) (lf 1531272257522515988) (lf 1531272257522515988))) (node (node (lf 5704491029) (lf 3457325) (lf 13288456262) (lf 5704491029)) (node (lf 96768634421388) (lf 85770363158556) (lf 96768634421388) (lf 96768634421388)) (node (lf 1613893) (lf 8456192052) (lf 1613893) (lf 1613893)) (node (lf 6510288983) (lf 123153356193888) (lf 6510288983) (lf 6510288983))))) (node (node (node (node (lf 1335429) (lf 6510288981) (lf 9127067656) (lf 1335429)) (node (lf 10470203524) (lf 3473717) (lf 5534689829625983565832) (lf 10470203524)) (node (lf 11879702695) (lf 85769960718364) (lf 11879702695) (lf 11879702695)) (node (lf 13691822274) (lf 123151745351732) (lf 13691822274) (lf 13691822274))) (node (node (lf 11074183301) (lf 1843297) (lf 107762072190996) (lf 11074183301)) (node (lf 3825475593) (lf 3342687) (lf 3825475593) (lf 3825475593)) (node (lf 11363446580124630417428) (lf 100062269456424) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 12101460469257547055112) (lf 864791192066850870) (lf 12101460469257547055112) (lf 12101460469257547055112))) (node (node (lf 106507) (lf 974899) (lf 114360215797796) (lf 106507)) (node (lf 6510092321) (lf 3383707) (lf 6510092321) (lf 6510092321)) (node (lf 35737953542185) (lf 8053751848) (lf 35737953542185) (lf 35737953542185)) (node (lf 1695943) (lf 117653516222536) (lf 1695943) (lf 1695943))) (node (node (lf 3288473609) (lf 3244301) (lf 12348932152) (lf 3288473609)) (node (lf 10846892702916925472774) (lf 8456699915) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 106115691372719) (lf 94566053642284) (lf 106115691372719) (lf 106115691372719)) (node (lf 122610110881943) (lf 1008923970718318676) (lf 122610110881943) (lf 122610110881943)))) (node (node (node (lf 1597587) (lf 66526963769417) (lf 107761266884616) (lf 1597587)) (node (lf 7896026205551422750854) (lf 3473723) (lf 7305586267904576503816) (lf 7896026205551422750854)) (node (lf 1450033) (lf 85770363502620) (lf 1450033) (lf 1450033)) (node (lf 1630279) (lf 123151745450036) (lf 1630279) (lf 1630279))) (node (node (lf 319495) (lf 15101313232) (lf 101165136543766) (lf 319495)) (node (lf 1286173) (lf 3457381) (lf 1286173) (lf 1286173)) (node (lf 105015777091735) (lf 105559827677224) (lf 105015777091735) (lf 105015777091735)) (node (lf 119860593524930) (lf 8053653562) (lf 119860593524930) (lf 119860593524930))) (node (node (lf 81000834017446539126980612) (lf 8523817079) (lf 114360350015526) (lf 81000834017446539126980612)) (node (lf 1351717) (lf 94566053412875) (lf 1351717) (lf 1351717)) (node (lf 8120639541) (lf 8053882920) (lf 8120639541) (lf 8120639541)) (node (lf 12396644407632502292496) (lf 117655797940296) (lf 12396644407632502292496) (lf 12396644407632502292496))) (node (node (lf 11879456905) (lf 3326223) (lf 114362363281476) (lf 11879456905)) (node (lf 1433773) (lf 774704903452196892) (lf 1433773) (lf 1433773)) (node (lf 106115691389105) (lf 1008900882584829996) (lf 106115691389105) (lf 106115691389105)) (node (lf 118761685827734) (lf 123153356161108) (lf 118761685827734) (lf 118761685827734)))) (node (node (node (lf 2483101701) (lf 15034163414) (lf 122054918258696) (lf 2483101701)) (node (lf 2214780937) (lf 3227975) (lf 675621310113693716) (lf 2214780937)) (node (lf 12953460909) (lf 1008900880973791272) (lf 12953460909) (lf 12953460909)) (node (lf 963883583311200390) (lf 117656200593460) (lf 963883583311200390) (lf 963883583311200390))) (node (node (lf 1368199) (lf 195719848296484) (lf 12348489760) (lf 1368199)) (node (lf 10537353356) (lf 3482023) (lf 10537353356) (lf 10537353356)) (node (lf 104465954168982) (lf 5637734440) (lf 104465954168982) (lf 104465954168982)) (node (lf 14027432077) (lf 8265060184905422045248) (lf 14027432077) (lf 14027432077))) (node (node (lf 1695889) (lf 69826438225983) (lf 108863462883376) (lf 1695889)) (node (lf 55528894341157) (lf 8456192011) (lf 55528894341157) (lf 55528894341157)) (node (lf 8120639529) (lf 864785690750517292) (lf 8120639529) (lf 8120639529)) (node (lf 1008921229322190992) (lf 8053882952) (lf 1008921229322190992) (lf 1008921229322190992))) (node (node (lf 10403111059) (lf 3162407) (lf 114362497499206) (lf 10403111059)) (node (lf 1351106279510409228) (lf 819740897981153308) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 13356277955) (lf 864791188308672564) (lf 13356277955) (lf 13356277955)) (node (lf 48934106603593) (lf 8456699988) (lf 48934106603593) (lf 48934106603593)))) (node (node (node (lf 13221568645) (lf 105785658228184424395685918) (lf 114358605185036) (lf 13221568645)) (node (lf 5972959253) (lf 3391829) (lf 891795194289324054) (lf 5972959253)) (node (lf 3691421747) (lf 105557411659816) (lf 3691421747) (lf 3691421747)) (node (lf 48933166964745) (lf 123153758814260) (lf 48933166964745) (lf 48933166964745))) (node (node (lf 79174032212100) (lf 1712305) (lf 96768029491236) (lf 79174032212100)) (node (lf 12819095707) (lf 3506553) (lf 12819095707) (lf 12819095707)) (node (lf 31339772813353) (lf 112155823800360) (lf 31339772813353) (lf 31339772813353)) (node (lf 6375989319) (lf 105561572802624) (lf 6375989319) (lf 6375989319))) (node (node (lf 927837191354318982) (lf 991329) (lf 108863999754296) (lf 927837191354318982)) (node (lf 94569074278532) (lf 9060728904) (lf 94569074278532) (lf 94569074278532)) (node (lf 1414164371814629402) (lf 94566456131628) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1531270608053633044) (lf 112158239785036) (lf 1531270608053633044) (lf 1531270608053633044))) (node (node (lf 5704687637) (lf 3178801) (lf 118761215164496) (lf 5704687637)) (node (lf 3288719399) (lf 864776898818342940) (lf 3288719399) (lf 3288719399)) (node (lf 46734412161093) (lf 105559827677236) (lf 46734412161093) (lf 46734412161093)) (node (lf 5973401673) (lf 123153759010912) (lf 5973401673) (lf 5973401673))))) (node (node (node (node (lf 1597573) (lf 66526426865737) (lf 90169080578056) (lf 1597573)) (node (lf 118209782210711) (lf 3506485) (lf 666607513789169672) (lf 118209782210711)) (node (lf 12819243183) (lf 85770363371548) (lf 12819243183) (lf 12819243183)) (node (lf 13222035588) (lf 8053653556) (lf 13222035588) (lf 13222035588))) (node (node (lf 13221666949) (lf 53332689952801) (lf 108861583835156) (lf 13221666949)) (node (lf 5972959241) (lf 3514795) (lf 5972959241) (lf 5972959241)) (node (lf 1387137825643986964) (lf 100064014286888) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12101460473106039095304) (lf 100064014532662) (lf 12101460473106039095304) (lf 12101460473106039095304))) (node (node (lf 221195) (lf 811091) (lf 118758262374436) (lf 221195)) (node (lf 2617548835) (lf 85769960259595) (lf 2617548835) (lf 2617548835)) (node (lf 4362543157) (lf 8456405032) (lf 4362543157) (lf 4362543157)) (node (lf 1827023) (lf 8053751880) (lf 1827023) (lf 1827023))) (node (node (lf 5435957257) (lf 3326221) (lf 107764890763326) (lf 5435957257)) (node (lf 26940786663461) (lf 85770363011100) (lf 26940786663461) (lf 26940786663461)) (node (lf 106115691372703) (lf 94566053740588) (lf 106115691372703) (lf 106115691372703)) (node (lf 119311441649815) (lf 117655797940308) (lf 119311441649815) (lf 119311441649815)))) (node (node (node (lf 1597603) (lf 6510288969) (lf 108860778528776) (lf 1597603)) (node (lf 2214780949) (lf 3506491) (lf 7969669054559328321544) (lf 2214780949)) (node (lf 11215841098488869093392) (lf 85770363666460) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12027664488512367419398) (lf 6711574580) (lf 12027664488512367419398) (lf 12027664488512367419398))) (node (node (lf 581639) (lf 15101264080) (lf 107762206408726) (lf 581639)) (node (lf 18143888187405) (lf 3506533) (lf 18143888187405) (lf 18143888187405)) (node (lf 101717107859607) (lf 105561169854504) (lf 101717107859607) (lf 101717107859607)) (node (lf 1679437) (lf 112158642372666) (lf 1679437) (lf 1679437))) (node (node (lf 95118293082253) (lf 8121147479) (lf 118758396592166) (lf 95118293082253)) (node (lf 29140078370853) (lf 8053489675) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362543145) (lf 8456536104) (lf 4362543145) (lf 4362543145)) (node (lf 15101206735) (lf 119854821228616) (lf 15101206735) (lf 15101206735))) (node (node (lf 14026940553) (lf 3440925) (lf 118760409858116) (lf 14026940553)) (node (lf 11678351522) (lf 85768618278940) (lf 11678351522) (lf 11678351522)) (node (lf 12953567408) (lf 1008900882987483180) (lf 12953567408) (lf 12953567408)) (node (lf 122060220711062) (lf 123153758814292) (lf 122060220711062) (lf 122060220711062)))) (node (node (node (lf 9463472261) (lf 1777878) (lf 9127706632) (lf 9463472261)) (node (lf 5972959255) (lf 3408201) (lf 7969669061156398088212) (lf 5972959255)) (node (lf 11879686289) (lf 94566053412904) (lf 11879686289) (lf 11879686289)) (node (lf 44535120453701) (lf 119855223881780) (lf 44535120453701) (lf 44535120453701))) (node (node (lf 1630343) (lf 1630375) (lf 13153894432) (lf 1630343)) (node (lf 10537304204) (lf 3252619) (lf 10537304204) (lf 10537304204)) (node (lf 101167352037526) (lf 6711476264) (lf 101167352037526) (lf 101167352037526)) (node (lf 13758931085) (lf 918839885556187200) (lf 13758931085) (lf 13758931085))) (node (node (lf 1433759) (lf 1040505) (lf 118759067680816) (lf 1433759)) (node (lf 88253503491431971867082756) (lf 105561169854475) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12886417590) (lf 94563637559340) (lf 12886417590) (lf 12886417590)) (node (lf 6107603027) (lf 8456536136) (lf 6107603027) (lf 6107603027))) (node (node (lf 1220629) (lf 3211559) (lf 118760544075846) (lf 1220629)) (node (lf 164929965760524) (lf 819740899725983772) (lf 164929965760524) (lf 164929965760524)) (node (lf 1614019) (lf 100062269456436) (lf 1614019) (lf 1614019)) (node (lf 66526426882133) (lf 1008923972329013334) (lf 66526426882133) (lf 66526426882133)))) (node (node (node (lf 10000375941) (lf 123710025195679) (lf 118756651761676) (lf 10000375941)) (node (lf 3825377289) (lf 3490133) (lf 972859988789952534) (lf 3825377289)) (node (lf 3959857203) (lf 123151745187880) (lf 3959857203) (lf 3959857203)) (node (lf 44535120437257) (lf 8053882932) (lf 44535120437257) (lf 44535120437257))) (node (node (lf 79174032212100) (lf 1704112) (lf 101166076067876) (lf 79174032212100)) (node (lf 12819095703) (lf 3187075) (lf 12819095703) (lf 12819095703)) (node (lf 3825655861) (lf 112156897542184) (lf 3825655861) (lf 3825655861)) (node (lf 7449862223) (lf 105561572966464) (lf 7449862223) (lf 7449862223))) (node (node (lf 1140957193) (lf 991297) (lf 114361557975096) (lf 1140957193)) (node (lf 11074289796) (lf 8053751819) (lf 11074289796) (lf 11074289796)) (node (lf 172627285393434) (lf 819749696892747820) (lf 172627285393434) (lf 172627285393434)) (node (lf 1531272257522401300) (lf 112158642438220) (lf 1531272257522401300) (lf 1531272257522401300))) (node (node (lf 46732801187861) (lf 3375413) (lf 13959544912) (lf 46732801187861)) (node (lf 7449485359) (lf 8265060165114212745244) (lf 7449485359) (lf 7449485359)) (node (lf 55530505183301) (lf 105561169854516) (lf 55530505183301) (lf 55530505183301)) (node (lf 8120901719) (lf 76974940848136) (lf 8120901719) (lf 8120901719))))))
set_option maxRecDepth 524288 in
private def p9647 : Prog := (q (q (ReplayFast.packedGroup 6 0x117a0bbc15b021210fa09fc02302ee04fa052c11506a60c7c08a8365014a0bf21b2c09b010a0d7a1a9c15b021210d218fc11502b604540848353063e01cc216809508690c7e1a98115063d0d8e1ea833901a60e1a1afc15b0212108a1a9c003022e04541a9435982ae0474205435389420d460ad810908150d2e0c281d104310cbe01180e2865b020418fc15b021210d404d8422863b01f403d82f2861b0c74189832c860b045400242e7888a08f421e42a3861a034c1734249863e0e640688358836f00a41518186823304641b580cf0695062612481208147028c049809d014210d4215840502b60564096826b02dd039607e80e4827f06dc0c4413d827e04f406a83f107720fea178c30500fa0bc218cc07d070d0b7602780fa8487078c0e2406181e60184087420d869a0c8406a83168407033c068839e840308041bb80cf06bd080606980d106a5020e04b84848033006404141fd842e1182077c07f05150226077823880b3009c041405380a6016202bc0570111053612b814c802305dc008414d829a055419140338066126c2448095092d07ce08a80fa80670754019848e83ab023c0488492828f051c12b81d4827b0d941b6820106cd042609e82570211076612181d883ab07cc0ea83ec828f080c0a2c1fd028d04f6106813d028a0e8a106c3bf029305341c0413d829204f2101c3d907ea08041fe41fd840e080c1e94109841a04240a5832e82a3095c16e40b5809e02d208ec11d029a05420fcc1fd041207e41e6431583a208ba185c20b04260d8a0fec3e703fa0f1a004c00902410c0e06a80d3062d0b6600082d882d3041c0b442958572094a108c18303020f02107c181057d00860648020828b05141df411d823a0836084837e840b0a840ee41fb81aa0c2c1ae41f7852a08d20fac25f0769007e00f808283ab083c1e3405980b207520a8c143063605441ba41f3840a08241e8414784220fba09fc13f070e0e6c1008390827f04fc181820d070504fe1c28207071900de01b81f3042207ec1f34037806e051c09f4037806e0f920a3c1f7040e0f2a08ec14d028e047209fc3d103ea0fda09ec38102a20c8a08ec13d0749046606a83148163047403c813f023202c2189c0d501a60c4a0edc07d03b509661ec825907a10ab61998426823700a40c3405b83060ab202ac05500b6046a0efc1df055d0c2e06983188463060c118430986160c220a2c14506a10f0e0c083c2862b034c18a407180e2046a199c25d06650c2e12e830a84fb097c13e434381a60cc20efc29f03bd0c3e1a1825904ba0fd209ec13d065d0c2618782590611109e1d1825907350eee0e0823e871f0eec12d838e87770eec12f83f4829f109c12f814e884f0e8c12d837e85fb056c21f4295853e0aba140c2b90247037414a81230496076a13ec25705f9057e0af827d05010ee6100820307a90e3e12b83b886f3095c1de41f38402080c0f983cc86870fb412b83ee8617095c185433d87360cce12b839c849b09341288378860708041018386829f095c1c0410982a6053a06bc01501ad004e02f801281df042407742ef808e057a03ac18303020cca035c07500d507ee0fc81fb006f07fc1f640338136127a000c001006e0c0c0cc803305de10ba181c0330062100c000c00101220004018808f080900de000833d00ee0c0c01b433d8002026c01bc001006200dc019848d011e1242016c0c700590cd623a819f08d50af606a800b8252002614282348003000419a800b00621002000c0090002020a14cc2990579002e0cc800b0002061c2124335806e109a181c03700661274048849885df002c0008186858b04540b8427585420a2a080c0c70202039200ec01d04e9053e0a7814706410b0e161807900fa0c0a161c2ef00f60e3a159c243048a0aca160c18105590afe0688234852308cc142c29105090aee08e8122856b075c0ed829f057a094a159c1db02460a8614482a083170d0c19e817f0669035e07480c701ad02160128082810302140018080830b0614003818a855b0a541548231048e076211dc27d05150446088823a855701fc05842a7822a08fa0afc11f02bd02fe08580be854b05d40f481c903290a8e00780de81c705d40c34013808a004a01dc02b007500b601680e2809b0114026404b808a012a0c8c02f0321063e017818e81cb00b4072403d806600f2149c2bb05550a261498288853f0a9c14f4299854e0a62138c2a704e10a4615a82ac84f70a441524273858209ca046c0330119065601b8194838b05e40e2403f856a09ea00bc017006200fa135c06d008700c4021423b822e0172009c01300990146028826b05460acc11d426d84da014215bc11502dd022e01980c103ca022a14ec07300d50a6e12e83d284cf0a6c1488266852b0b0c14e428b823e048a0aec11f02b90a0e0e8823e8503047c09040bf817a05aa035c033017e01aa00dc01b04e909fe018806f0085098615b8260808300c400c804084c70b04131426984d20142070c2b7052900f600c803c81b7070402e408980a6046a035c12d0111001606d800501c100fe035803e84fb09f414540dd85860a02010c02101b909f6162827e84df075c0ed4119824609bc15d828282270464089805c84eb00c4020410f821e09d415f827c838b00dc0e28194894300c401f40ef819603ba154c2c30551) (ReplayFast.packedGroup 6 0x19a01dc18303ee03ba01ac209061d008601a80b500ee02a401d401d802e010c00e802080cf034c11a82850249000604f80010585018e100831b06220354192406181760d3c1b980cf0741016e0ad813280a7045c027c20d009e080c181835a809f0d341018370805b03f4073802c8093031c03080e701c900ce0ae830d06fa033c1b040278066009c0248093013a122a024c0270106121a001c003031d00e60a68039069a052c1cf4039821204ec162804f029a0e44190808900920634104818100720b0414b81a4809f042409d82c5029605341a2807d062e0354194806900ea0a1c123829f03ba060419c404982960e1a010c06f03710066052847680270a7403580b28017001403d400184ae050c000800b000203a2005c38f040e0552000c00b0042095c0008019002500860058001055a00660e882a680270514031400b8016004c12b81270032094403382b9028a094a009c3330017004c00081d104ae002c03c802103b20da41d383b107d20af4055817b016201240dc4021849a0e4c1cb820b0569004e000800b0002074412b82f300260ae401082510196094a010c2f505ee0bac17c811f01aa082c04d401381ba019c00982bb05d5002e0e8811d047e06a406b4001801600040e380010012001407682a700a605ac15b4001801601fc00480050042045415380ed011e030c0008007009e0adc10f80bf0435002e12b814304ae002c12b824d0726016c1c482070725002606d811904ae002406d814881df060c0ee40098012036c03fc25f02a1002612f80db00fe095c1c080d304ae0eac004817f01d101fe06d811280c70974184830f00c601fa06dc14d00f50146081805081b309740df40a5833211ba03dc12100f6045415b80db077603b40b380d880f704a412b813500160d0418083af07be034c07782850399002e00580a501a60a8c03d8346814b0704004400b865602941d880d30306002a09ac257026a04a615681290242045416282b702b205940b380d9039e08fa094c25705e60e2c1d0807b072504860a0825703aa07ec09083df039a0ac4144807d025107361e18234824307540fd81cd00ce0ae40eb82b105120484122815304a507361b48183039a08d20ecc20b00fd075e11a81d703060d1a0ebc1c1057d0756191839306ba0e2c0c182bf039b0abc14f820b0306076402d414184ae0e8409ac3f3026a05020e0c18302fe0f220dfc1bf0381071e12e81f482ab053c1c7807f04f9050603e814080ff01fc0a0c2b30502094a031c39d02820ea2026c0630099054e109820b079105260a9814880f701ec105824100b5050e0aa8143064d02be057817d838e0fc40be818107c5071e0bf818107b907061f5817d07c106fe0bf818107b506c6111822101ad06b6185820906cd063e006818681c7038c1ea40f981f209620c5c33b04ae0ce202cc03900b1036606c82dd00b90626105838e816f048412282528083005c02080b682bb0c4c18680d106a9054612b83b680c303f4030413584160fca028c1bf00a1049e12b825d0751047610f822c8233097c1bc411784ba0322089c2570661015e00880568223059c02e410183ae081414540f984ae0a6a074c25704be0eca071c25707ad036e0ac8170817b02f405940018002036a06cc0010221035e000811280bb000402e405b80b60a5204dc1d700fa026c0ed40cb83e208ba057c3c704220f5203dc20b00f602ba000c00102a20b62064c119049101360e682670099030e0e9823e817707ec19180d101a60d72057c18303be08c2056c0eb00b101e618e830700f20e4a052c37b05f601fc1d840298052038a050c27504dd027e178807b00f20e4204dc2a1024d008607c80208127024c0ea409180da07e2028c0bb04aa0142047c05f03e501d6119828500d10186073806080db084c0ff820b078901a608f812680cf035415480dd031208ca02fc0c901bd002608f800880b3016419f818b00b205f419b405980ea062a027c1c10359012e0ff8252807b01a407f8268806300c4036805c807708ec0ae4035809e02da013c0990142029c24a401984ba0dba009c01305da01f4174401380f201ec1ab4011822a056c008801308690046008811506a20c7c00c811502b600f4013811d085a023c2114027804e045402c815b007a00ec01a81350096030c0e38110809708b410c403d80b2004418f8117022a0d4401e804a807709fc01d4059863e045401d801900b1009e008811506a2009c18f8117022a00f4025805982b604241af80a308c1012e045815b021209fc00b801d06be0bf4231822d0832117c05b81b9015e06c411382fe8077004408a8350804f04540ad8011063e045409b811d06b210b404780190845004608a815b00220c7c08a8013086a007c04d835e8027045408440118026019c00880a5002a0454078815b02120d4c013804b04ca0384130803b01d2112411b846508ba06ec1b1818f03c207fc0fe4027815a0cb2009c11502b6042411e845e8023029418f811501e208f402c841d08fe004c2268035046e032c23a819908da0044013809f0851004e02f801501d2031c080827704c609cc009804b01ae03640d780ad00f205fc0c280810849016618f8115033e068c0cd815b02120bf4230845d00b2085c1af81e7012210b21a9c15b0212106217ec15b0212116a04fc09f02b6)) (q (ReplayFast.packedGroup 5 0x61401c840d081602bc0ac800b0532069a017c415007e007c209821703c2079c10c840f037a00bc002840903a20614202840d017205cc20b803d01c2064200fc0050812028c2008073003e02141ff80fb080e03cc0d6803a808711ac236819b081900fe002823e806f03ec02140338432085c11481ee8063079c10b4015800a10240d08452802300ec109813c800b00441358005007e00c40e28033007600c411e804708ea0cd40d1818508ee06bc10a8011044a001423d8443006e06ec00a804c808f08f401d819b002200140218444806703c40028032807f010c2034037807600c401b841d0336071420d4037806200dc0e2803b006211d40ce821708f900de01d80310336067c0d18037042e11da01bc031065e085c2374033847a00cc0788031045e00dc02984468067085c018c039007e08e40188033008e021c0c980d6808f00fc0198031026e05b409c403f846e00fc0f681ef006206c410c403f806600c4097803f060a10fa01fc033025e00c4066811500ce013c02e803f062900ce0ac8011000a011a018c0310022015c0ab8109000a10fc019806302d201840b184588063015c0188107020a016a018c039002201540388031000a056c1a88177086a012c0194051809e1082025c095014e03142168461019207941164047887e010e021804e807f00e4097813103ca10fc232845908c60954030403b807600fc071403b81f20e1c01c83ad00760f3c1e383190202028405781f1062900ee1c380e303560f041e3818b063200ea011c11b0045010e12b80608017002c0c4825f04ae002c02883bc8017012c00582a703a6073c02182b68017012c02380390016074411681b10505017601c800a8097097401c8257061e0514129804b0679011e0368039008e095c129824f072a01a40698348808f095c02383f880a3053c1a18068809701f41594047849e012a010c02100a100f6010803c808b0084136403f807e095c1c480d3031500fe01c825707120f240a9803f057201a201dc18301a600e401d403f80fa048a010c021008e00e412b82d1059600fc069815f05a900fe010825705c5008601082d704b60b92010c2df00420a3c16982ef059d008601082c7008e011413882ab059d008603782cf007e0584162811502760eec169806b004201dc08580bd00b901be16482cd05c2034403781710276011c167815f05a501be17082cd01a2011408680f504f20a4c16d820f05bd00fe16782d302de043402282ef051a00fc15b80f7059901ae11d82ee80d300e412980b704820a42033c219028e1182021c165022100b603280fd021e00b2011c187004603ea01dc03b0496) (q (ReplayFast.packedGroup 4 0x4c0e88019038a07a40da8237083e113c024844700be0094013401983c60852009c0010006090c0094003807600040018185003200440cf819902fa11d411480d8802300ec0c28010800700ec0008003003200840cf8199001611d2010c03b00230064000800b0085000e000800308ee00fc005c2290431000e001803b0002066c005801103a210e404a808b0861004601d819b0432002e0d9847c800300fc005803b0002004400c81b30309006600c81a1033a11aa008c00104560042009c18508de08dc056844e802300fc0e18011000200bc01c800b02f206540f5814700ca00ac241802108d204b40ac4011800200ec005803f0396001422b819d002a11540c2817500520b9c0e8802300210006000834b007d000601f8039005e002c00082190076074402c4001843210dc1128001006202542174001886e02e4002845300ca00ac23581bd08e603fc022827b006610dc05c821703c2087412a8467053a04b40098001084900be01d800b007e00f42198035090200c410c802f08f100d601d800b007e068401a8470807b025421d403980720014228800b007e00ec03381d1030a116c0cc845d046e02b42244035830a074401a402f833207440c28470801700bc005841303d60242005c21703e200bc01f81cb03de063401d821903a2) (ReplayFast.packedGroup 3 0x60004002801b002e010407d809f01020142001c001003600740044001800200ec00180130342002c0e48019018207a41528195046e0054007800d000e112c06f806d011a03ac2208321069a04ac06a802c8017002c001803b002606740d081a30022074423a4019800600ec00981a1001600fc0e88185013210ba009c0030026007c20140138006025c202400b828e000e00184130002004c207803b003210340cb800b08210066001813f036e001401b84068027090c000400380060004002803f0026115c0f182290429004e001803f0002))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9647 : (runProg 5 (evenMask 217) (s9647,get4 s9647 0) p9647).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  intro h12 h64 h76 h80 h84 h93 h94 h100 h110 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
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
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u122 := (R (R u126 (R (R (R (R Z3210 u94 94) u110 110) u118 118) u125 125) 126) u128 128)
  have u123 := (R u122 (R u121 Z2949 121) 122)
  have u113 := (R u122 (R u121 Z2951 121) 122)
  have u105 := (R u122 (R u121 Z2952 121) 122)
  have u89 := (R u122 (R u121 Z2953 121) 122)
  have u124 := (R u126 (R u122 (R u121 Z2992 121) 122) 126)
  have u114 := (R u126 (R u122 (R u121 Z2996 121) 122) 126)
  have u106 := (R u126 (R u122 (R u121 Z2997 121) 122) 126)
  have u90 := (R u126 (R u122 (R u121 Z2998 121) 122) 126)
  have u115 := (R (R u116 (R (R (R Z2716 u84 84) u100 100) u114 114) 116) u124 124)
  have u119 := (R u120 (R u117 (R u115 Z2852 115) 117) 120)
  have u51 := (R u115 Z2613 115)
  have u101 := (R (R (R (R u117 (R Z2766 u113 113) 117) u118 118) u119 119) u125 125)
  have u85 := (R (R (R (R u117 (R Z2767 u113 113) 117) u118 118) u119 119) u125 125)
  have u69 := (R u85 (R u71 (R u65 Z232 65) 71) 85)
  have u21 := (R u85 Z1023 85)
  have good : Claims4 f s9647 := ⟨⟨⟨⟨⟨(R u65 Z19 65),Z2253,(R u122 Z5958 122),(R u65 Z19 65)⟩,⟨(R (R (R Z489 u76 76) u90 90) u106 106),Z3564,(R u122 Z6690 122),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R u7 Z1148 7),(R Z5011 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1726,(R (R Z5351 u90 90) u127 127),Z1726,Z1726⟩⟩,⟨⟨(R u65 Z67 65),Z2432,(R u122 Z6114 122),(R u65 Z67 65)⟩,⟨(R u12 Z561 12),Z3715,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R (R Z5086 u84 84) u90 90) u124 124),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z1833,(R (R (R Z5407 u90 90) u114 114) u127 127),Z1833,Z1833⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R u57 Z2939 57),(R u122 Z6370 122),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u71 Z749 71),Z3868,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1398,(R (R Z5147 u84 84) u127 127),Z1398,Z1398⟩,⟨(R u101 (R u71 Z2007 71) 101),(R (R Z5661 u100 100) u124 124),(R u101 (R u71 Z2007 71) 101),(R u101 (R u71 Z2007 71) 101)⟩⟩,⟨⟨(R u7 Z337 7),Z3353,(R u122 Z6554 122),(R u7 Z337 7)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z4687 u114 114) u124 124),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1553,(R Z5241 u114 114),Z1553,Z1553⟩,⟨Z2189,(R Z5732 u114 114),Z2189,Z2189⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u12 Z2257 12),(R u122 Z5986 122),(R u65 Z25 65)⟩,⟨(R Z540 u76 76),Z3570,Z6744,(R Z540 u76 76)⟩,⟨(R u85 (R u71 Z1167 71) 85),(R Z5040 u124 124),(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,⟨(R (R Z1763 u106 106) u114 114),(R (R (R Z5362 u90 90) u100 100) u127 127),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩⟩,⟨⟨(R u65 Z71 65),Z2485,(R u122 Z6150 122),(R u65 Z71 65)⟩,⟨Z599,Z3776,Z599,Z599⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R (R Z5113 u84 84) u93 93) u124 124),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u101 Z1899 101),(R Z5493 u127 127),(R u101 Z1899 101),(R u101 Z1899 101)⟩⟩,⟨⟨Z247,(R u57 Z2946 57),(R u122 Z6410 122),Z247⟩,⟨(R u85 (R u65 Z843 65) 85),(R (R Z4183 u84 84) u124 124),(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨Z1407,(R (R Z5164 u84 84) u127 127),Z1407,Z1407⟩,⟨(R u71 Z2021 71),(R (R (R Z5671 u100 100) u106 106) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩⟩,⟨⟨(R u7 Z342 7),Z3385,(R u122 Z6586 122),(R u7 Z342 7)⟩,⟨Z973,(R Z4921 u90 90),Z973,Z973⟩,⟨(R Z1604 u127 127),(R (R Z5276 u106 106) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2233,(R (R Z5767 u106 106) u127 127),Z2233,Z2233⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u12 Z2261 12),(R u122 Z6010 122),(R (R u65 Z34 65) u69 69)⟩,⟨(R u12 Z548 12),Z3613,(R Z6786 u80 80),(R u12 Z548 12)⟩,⟨(R u120 Z1212 120),(R Z5058 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z1791 u51 51),(R (R (R Z5380 u90 90) u106 106) u124 124),(R Z1791 u51 51),(R Z1791 u51 51)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z2581 u52 52) u54 54) u58 58),(R u122 Z6214 122),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z677 u30 30) u46 46),Z3783,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1384,(R (R Z5126 u84 84) u127 127),Z1384,Z1384⟩,⟨Z1937,(R (R (R Z5550 u93 93) u106 106) u127 127),Z1937,Z1937⟩⟩,⟨⟨(R u7 Z317 7),(R u57 Z3022 57),(R u122 Z6494 122),(R u7 Z317 7)⟩,⟨Z877,(R (R Z4311 u90 90) u127 127),Z877,Z877⟩,⟨Z1412,(R (R (R Z5192 u84 84) u124 124) u127 127),Z1412,Z1412⟩,⟨(R u120 Z2070 120),(R (R Z5691 u100 100) u124 124),(R u120 Z2070 120),(R u120 Z2070 120)⟩⟩,⟨⟨(R u71 Z370 71),Z3456,(R u122 Z6618 122),(R u71 Z370 71)⟩,⟨Z1076,(R (R Z4950 u90 90) u124 124),Z1076,Z1076⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R Z5301 u114 114) u124 124),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨Z2242,(R (R (R Z5777 u106 106) u114 114) u124 124),Z2242,Z2242⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R (R Z2294 u76 76) u100 100) u106 106) u124 124),(R u122 Z6062 122),(R u65 Z63 65)⟩,⟨(R u12 Z555 12),Z3658,(R Z7075 u80 80),(R u12 Z555 12)⟩,⟨(R u120 Z1228 120),(R (R Z5072 u84 84) u127 127),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z1822,(R (R Z5397 u90 90) u114 114),Z1822,Z1822⟩⟩,⟨⟨(R u12 Z161 12),(R (R (R u115 (R Z2665 u113 113) 115) u119 119) u123 123),(R u122 (R Z6330 u80 80) 122),(R u12 Z161 12)⟩,⟨(R u7 Z714 7),Z3859,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1393 u89 89) u123 123),(R (R (R Z5136 u84 84) u100 100) u124 124),(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R Z5615 u106 106) u124 124),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩⟩,⟨⟨(R u71 Z331 71),(R u64 (R u62 Z3267 62) 64),(R u122 Z6534 122),(R u71 Z331 71)⟩,⟨Z887,(R (R Z4506 u100 100) u124 124),Z887,Z887⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R Z5201 u90 90),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R (R Z5707 u100 100) u124 124) u127 127),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩⟩,⟨⟨(R u12 Z452 12),Z3530,(R u122 Z6642 122),(R u12 Z452 12)⟩,⟨(R u85 Z1108 85),Z4958,(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z5326 u90 90) u127 127),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u12 Z2246 12),(R (R Z5806 u114 114) u127 127),(R u12 Z2246 12),(R u12 Z2246 12)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2254,(R u122 Z5962 122),(R u65 Z21 65)⟩,⟨(R (R (R Z490 u76 76) u90 90) u106 106),Z3566,(R u122 (R Z6698 u119 119) 122),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R u7 Z1149 7),(R (R Z5015 u106 106) u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1729,(R (R (R Z5353 u90 90) u100 100) u106 106),Z1729,Z1729⟩⟩,⟨⟨(R u65 Z68 65),Z2434,(R u122 Z6130 122),(R u65 Z68 65)⟩,⟨(R u12 Z562 12),Z3756,(R u12 Z562 12),(R u12 Z562 12)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R (R Z5087 u84 84) u90 90) u127 127),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z1836,(R (R (R Z5417 u90 90) u124 124) u127 127),Z1836,Z1836⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R u57 Z2940 57),(R u122 Z6374 122),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R u71 Z751 71),Z3875,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u12 Z1404 12),(R (R (R Z5151 u84 84) u106 106) u114 114),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u71 Z2010 71),(R (R Z5662 u100 100) u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩⟩,⟨⟨(R u7 Z338 7),Z3373,(R u122 Z6558 122),(R u7 Z338 7)⟩,⟨Z938,(R (R Z4691 u114 114) u127 127),Z938,Z938⟩,⟨Z1560,(R (R Z5248 u100 100) u106 106),Z1560,Z1560⟩,⟨Z2220,(R (R Z5741 u114 114) u124 124),Z2220,Z2220⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u12 Z2258 12),(R u122 Z5990 122),(R u65 Z27 65)⟩,⟨(R Z541 u76 76),Z3589,(R Z6749 u80 80),(R Z541 u76 76)⟩,⟨(R u85 (R u71 Z1169 71) 85),(R Z5041 u127 127),(R u85 (R u71 Z1169 71) 85),(R u85 (R u71 Z1169 71) 85)⟩,⟨(R (R (R Z1764 u100 100) u106 106) u114 114),(R (R Z5372 u90 90) u127 127),(R (R (R Z1764 u100 100) u106 106) u114 114),(R (R (R Z1764 u100 100) u106 106) u114 114)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z2503 u80 80) u110 110) u128 128),(R u122 (R Z6174 u80 80) 122),(R u7 (R u1 Z89 1) 7)⟩,⟨Z609,Z3778,Z609,Z609⟩,⟨Z1341,(R (R (R Z5114 u84 84) u93 93) u127 127),Z1341,Z1341⟩,⟨(R u117 (R u101 Z1905 101) 117),(R (R Z5520 u93 93) u127 127),(R u117 (R u101 Z1905 101) 117),(R u117 (R u101 Z1905 101) 117)⟩⟩,⟨⟨Z268,(R u57 Z2947 57),(R u122 Z6418 122),Z268⟩,⟨(R u85 (R u65 Z849 65) 85),(R (R Z4187 u84 84) u127 127),(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨(R u12 Z1408 12),(R (R Z5172 u84 84) u114 114),(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨Z2030,(R Z5673 u100 100),Z2030,Z2030⟩⟩,⟨⟨(R u71 Z361 71),Z3388,(R u122 Z6602 122),(R u71 Z361 71)⟩,⟨Z976,Z4922,Z976,Z976⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5292 u114 114),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R Z2238 u105 105) u123 123),(R (R Z5768 u106 106) u114 114),(R (R Z2238 u105 105) u123 123),(R (R Z2238 u105 105) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u12 Z2262 12),(R u122 Z6014 122),(R u1 Z36 1)⟩,⟨(R u12 Z550 12),Z3620,(R Z6789 u80 80),(R u12 Z550 12)⟩,⟨(R u120 Z1217 120),(R Z5060 u84 84),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u115 Z1808 115),(R (R (R Z5381 u90 90) u106 106) u127 127),(R u115 Z1808 115),(R u115 Z1808 115)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z2582 u52 52) u54 54) u58 58),(R u122 Z6222 122),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R Z701 u80 80) u94 94) u110 110),Z3824,(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨(R (R Z1389 u89 89) u123 123),(R (R Z5127 u84 84) u100 100),(R (R Z1389 u89 89) u123 123),(R (R Z1389 u89 89) u123 123)⟩,⟨(R u101 Z1951 101),(R (R Z5597 u100 100) u127 127),(R u101 Z1951 101),(R u101 Z1951 101)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z3095 u52 52) u58 58),(R u122 Z6502 122),(R u71 Z320 71)⟩,⟨Z879,(R (R Z4415 u93 93) u124 124),Z879,Z879⟩,⟨(R u12 Z1413 12),(R Z5193 u90 90),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R u120 Z2076 120),(R (R Z5692 u100 100) u127 127),(R u120 Z2076 120),(R u120 Z2076 120)⟩⟩,⟨⟨(R u65 Z415 65),Z3489,(R u122 (R Z6626 u119 119) 122),(R u65 Z415 65)⟩,⟨Z1088,(R (R Z4951 u90 90) u127 127),Z1088,Z1088⟩,⟨(R u1 Z1663 1),(R (R Z5302 u114 114) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2243,(R (R (R Z5778 u106 106) u114 114) u127 127),Z2243,Z2243⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z2344 u105 105) u110 110) u125 125),(R u122 Z6074 122),(R u65 Z64 65)⟩,⟨(R u12 Z557 12),Z3696,(R Z7078 u80 80),(R u12 Z557 12)⟩,⟨(R Z1229 u84 84),(R (R Z5073 u84 84) u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z1825,(R (R Z5401 u90 90) u124 124),Z1825,Z1825⟩⟩,⟨⟨Z164,(R (R Z2850 u51 51) u56 56),(R u122 (R Z6338 u80 80) 122),Z164⟩,⟨(R u7 Z725 7),Z3861,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1394,(R (R (R Z5137 u84 84) u100 100) u127 127),Z1394,Z1394⟩,⟨(R u7 Z1987 7),(R (R Z5616 u106 106) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩⟩,⟨⟨(R u71 Z332 71),(R u64 (R u62 Z3268 62) 64),(R u122 Z6538 122),(R u71 Z332 71)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z4507 u100 100) u124 124),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R Z5206 u90 90) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5710 u106 106),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩⟩,⟨⟨(R u12 Z453 12),Z3531,(R u122 (R Z6650 u119 119) 122),(R u12 Z453 12)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z4978 u93 93) u127 127),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z1712,(R (R (R Z5339 u90 90) u93 93) u127 127),Z1712,Z1712⟩,⟨(R u12 Z2249 12),(R (R Z5841 u114 114) u124 124),(R u12 Z2249 12),(R u12 Z2249 12)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u12 Z2255 12),(R u122 (R Z5970 u80 80) 122),(R u65 Z22 65)⟩,⟨(R (R (R Z492 u76 76) u90 90) u106 106),Z3568,Z6731,(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R u71 Z1161 71),(R (R Z5019 u106 106) u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z1759 u100 100) u106 106) u114 114),(R (R Z5356 u90 90) u100 100),(R (R (R Z1759 u100 100) u106 106) u114 114),(R (R (R Z1759 u100 100) u106 106) u114 114)⟩⟩,⟨⟨(R u65 Z69 65),Z2454,(R u122 Z6138 122),(R u65 Z69 65)⟩,⟨(R u12 Z563 12),Z3757,(R u12 Z563 12),(R u12 Z563 12)⟩,⟨(R Z1312 u58 58),(R (R Z5096 u84 84) u114 114),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R Z1842 u52 52),(R Z5441 u124 124),(R Z1842 u52 52),(R Z1842 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R u57 Z2941 57),(R u122 Z6382 122),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u12 Z777 12),Z3881,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1405,(R (R (R Z5155 u84 84) u106 106) u124 124),Z1405,Z1405⟩,⟨(R u101 (R u71 Z2016 71) 101),(R (R Z5663 u100 100) u106 106),(R u101 (R u71 Z2016 71) 101),(R u101 (R u71 Z2016 71) 101)⟩⟩,⟨⟨(R u7 Z340 7),Z3375,(R u122 (R Z6566 u119 119) 122),(R u7 Z340 7)⟩,⟨(R Z940 u51 51),(R (R Z4731 u124 124) u127 127),(R Z940 u51 51),(R Z940 u51 51)⟩,⟨Z1584,(R (R Z5256 u100 100) u124 124),Z1584,Z1584⟩,⟨Z2222,(R Z5754 u106 106),Z2222,Z2222⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2259,(R u122 Z5998 122),(R u65 Z32 65)⟩,⟨Z545,Z3594,Z6757,Z545⟩,⟨Z1182,(R (R Z5046 u114 114) u127 127),Z1182,Z1182⟩,⟨Z1765,(R (R Z5375 u90 90) u106 106),Z1765,Z1765⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z2504 u80 80) u110 110) u128 128),(R u122 Z6194 122),(R u7 (R u1 Z100 1) 7)⟩,⟨Z652,Z3780,Z652,Z652⟩,⟨Z1373,(R (R Z5121 u84 84) u114 114),Z1373,Z1373⟩,⟨(R u101 (R Z1919 u69 69) 101),(R (R (R Z5530 u93 93) u100 100) u124 124),(R u101 (R Z1919 u69 69) 101),(R u101 (R Z1919 u69 69) 101)⟩⟩,⟨⟨Z270,(R u57 Z3019 57),(R u122 Z6430 122),Z270⟩,⟨Z864,(R Z4247 u124 124),Z864,Z864⟩,⟨(R u12 Z1410 12),(R (R (R Z5181 u84 84) u114 114) u124 124),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R Z2054 u56 56),(R (R Z5678 u100 100) u124 124),(R Z2054 u56 56),(R Z2054 u56 56)⟩⟩,⟨⟨(R u71 Z366 71),Z3390,(R u122 Z6610 122),(R u71 Z366 71)⟩,⟨(R u117 (R u85 Z1053 85) 117),(R Z4927 u106 106),(R u117 (R u85 Z1053 85) 117),(R u117 (R u85 Z1053 85) 117)⟩,⟨Z1637,(R Z5296 u124 124),Z1637,Z1637⟩,⟨(R (R Z2239 u105 105) u123 123),(R (R Z5772 u106 106) u124 124),(R (R Z2239 u105 105) u123 123),(R (R Z2239 u105 105) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z2289 u100 100) u106 106) u124 124),(R u122 Z6018 122),(R u1 Z38 1)⟩,⟨(R u12 Z551 12),Z3645,(R Z7038 u80 80),(R u12 Z551 12)⟩,⟨(R u120 Z1223 120),(R Z5066 u84 84),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z1813 u100 100),(R (R Z5389 u90 90) u127 127),(R Z1813 u100 100),(R Z1813 u100 100)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z2586 u52 52) u54 54) u58 58),(R u122 (R Z6310 u80 80) 122),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z3830,(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R (R Z1390 u89 89) u123 123),(R (R (R Z5128 u84 84) u100 100) u106 106),(R (R Z1390 u89 89) u123 123),(R (R Z1390 u89 89) u123 123)⟩,⟨(R u101 Z1954 101),Z5601,(R u101 Z1954 101),(R u101 Z1954 101)⟩⟩,⟨⟨(R u71 Z322 71),Z3231,(R u122 Z6506 122),(R u71 Z322 71)⟩,⟨Z882,(R (R Z4419 u93 93) u127 127),Z882,Z882⟩,⟨(R u12 Z1414 12),(R Z5195 u90 90),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R Z2078 u100 100),(R (R (R Z5696 u100 100) u114 114) u124 124),(R Z2078 u100 100),(R Z2078 u100 100)⟩⟩,⟨⟨(R u65 Z424 65),Z3498,(R u122 Z6634 122),(R u65 Z424 65)⟩,⟨(R (R Z1099 u21 21) u54 54),(R Z4952 u93 93),(R (R Z1099 u21 21) u54 54),(R (R Z1099 u21 21) u54 54)⟩,⟨(R u65 Z1689 65),(R Z5314 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2244,(R (R (R Z5788 u106 106) u124 124) u127 127),Z2244,Z2244⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2426,(R u122 Z6082 122),(R u65 Z65 65)⟩,⟨(R u12 Z559 12),Z3708,(R Z7195 u80 80),(R u12 Z559 12)⟩,⟨(R u57 Z1239 57),(R (R Z5075 u84 84) u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1827,(R (R Z5402 u90 90) u127 127),Z1827,Z1827⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R u120 (R u116 Z2923 116) 120),(R u122 Z6358 122),(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z745 71),Z3863,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1396,(R (R Z5138 u84 84) u106 106),Z1396,Z1396⟩,⟨(R u7 Z1995 7),(R (R Z5642 u114 114) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u64 (R u62 Z3276 62) 64),(R u122 Z6542 122),(R u71 (R Z333 u69 69) 71)⟩,⟨(R (R Z913 u84 84) u114 114),(R (R Z4510 u100 100) u127 127),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5207 u90 90) u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5715 u106 106) u124 124),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩⟩,⟨⟨(R u12 Z456 12),Z3545,(R u122 Z6674 122),(R u12 Z456 12)⟩,⟨(R u7 Z1135 7),(R Z4990 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1723,(R (R Z5346 u90 90) u114 114),Z1723,Z1723⟩,⟨(R u12 Z2251 12),(R (R Z5852 u124 124) u127 127),(R u12 Z2251 12),(R u12 Z2251 12)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2256,(R u122 Z5974 122),(R u65 Z23 65)⟩,⟨Z538,Z3569,(R Z6733 u80 80),Z538⟩,⟨(R u71 Z1163 71),(R (R Z5020 u106 106) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R Z1762 u100 100) u106 106) u114 114),(R (R (R Z5361 u90 90) u100 100) u124 124),(R (R (R Z1762 u100 100) u106 106) u114 114),(R (R (R Z1762 u100 100) u106 106) u114 114)⟩⟩,⟨⟨(R u65 Z70 65),Z2463,(R u122 Z6142 122),(R u65 Z70 65)⟩,⟨(R u12 Z564 12),Z3763,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5101 u84 84) u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z1843 u52 52),(R (R Z5472 u106 106) u127 127),(R Z1843 u52 52),(R Z1843 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u57 Z2945 57),(R u122 Z6386 122),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u1 Z814 1),(R Z4115 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u12 Z1406 12),(R (R (R Z5156 u84 84) u106 106) u127 127),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R u101 (R u71 Z2018 71) 101),(R (R (R Z5670 u100 100) u106 106) u124 124),(R u101 (R u71 Z2018 71) 101),(R u101 (R u71 Z2018 71) 101)⟩⟩,⟨⟨(R u7 Z341 7),Z3380,(R u122 Z6570 122),(R u7 Z341 7)⟩,⟨Z971,(R (R Z4920 u84 84) u127 127),Z971,Z971⟩,⟨Z1585,(R (R Z5275 u106 106) u124 124),Z1585,Z1585⟩,⟨Z2224,(R (R Z5759 u106 106) u124 124),Z2224,Z2224⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u12 Z2260 12),(R u122 Z6002 122),(R u65 Z33 65)⟩,⟨(R u12 Z547 12),Z3595,Z6760,(R u12 Z547 12)⟩,⟨(R Z1205 u56 56),(R (R Z5056 u124 124) u127 127),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z1790 u51 51),(R (R (R Z5376 u90 90) u106 106) u114 114),(R Z1790 u51 51),(R Z1790 u51 51)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z2506 u80 80) u110 110) u128 128),(R u122 Z6202 122),(R u7 (R u1 Z101 1) 7)⟩,⟨Z663,Z3782,Z663,Z663⟩,⟨Z1375,(R (R Z5125 u84 84) u124 124),Z1375,Z1375⟩,⟨Z1924,(R (R Z5541 u93 93) u127 127),Z1924,Z1924⟩⟩,⟨⟨Z287,(R u57 Z3021 57),(R u122 Z6434 122),Z287⟩,⟨Z875,(R (R Z4307 u90 90) u124 124),Z875,Z875⟩,⟨(R u12 Z1411 12),(R (R (R Z5182 u84 84) u114 114) u127 127),(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨(R u120 Z2064 120),(R (R Z5685 u100 100) u124 124),(R u120 Z2064 120),(R u120 Z2064 120)⟩⟩,⟨⟨(R u71 Z367 71),Z3454,(R u122 Z6614 122),(R u71 Z367 71)⟩,⟨(R (R u85 (R Z1070 u69 69) 85) u93 93),(R (R Z4946 u90 90) u114 114),(R (R u85 (R Z1070 u69 69) 85) u93 93),(R (R u85 (R Z1070 u69 69) 85) u93 93)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5297 u127 127),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R (R Z2241 u105 105) u123 123),(R (R Z5773 u106 106) u127 127),(R (R Z2241 u105 105) u123 123),(R (R Z2241 u105 105) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R (R Z2292 u76 76) u100 100) u106 106) u124 124),(R u122 (R Z6026 u119 119) 122),(R u65 Z62 65)⟩,⟨(R u12 Z553 12),Z3653,Z7049,(R u12 Z553 12)⟩,⟨(R u120 Z1224 120),(R (R Z5071 u84 84) u124 124),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z1819,(R (R Z5396 u90 90) u127 127),Z1819,Z1819⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u116 (R u115 Z2649 115) 116),(R u122 (R Z6318 u80 80) 122),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R Z704 u80 80) u94 94) u110 110),Z3854,(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨(R (R Z1391 u89 89) u123 123),(R (R (R Z5132 u84 84) u100 100) u114 114),(R (R Z1391 u89 89) u123 123),(R (R Z1391 u89 89) u123 123)⟩,⟨(R u101 Z1957 101),(R Z5607 u127 127),(R u101 Z1957 101),(R u101 Z1957 101)⟩⟩,⟨⟨(R u71 Z330 71),(R u64 (R u62 Z3265 62) 64),(R u122 Z6518 122),(R u71 Z330 71)⟩,⟨Z885,(R Z4463 u124 124),Z885,Z885⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R Z5198 u90 90) u106 106),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨(R u57 Z2089 57),(R (R (R Z5697 u100 100) u114 114) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩⟩,⟨⟨Z440,Z3500,(R u122 Z6638 122),Z440⟩,⟨(R (R (R Z1100 u21 21) u30 30) u54 54),(R Z4956 u106 106),(R (R (R Z1100 u21 21) u30 30) u54 54),(R (R (R Z1100 u21 21) u30 30) u54 54)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z5321 u90 90) u114 114),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2245,(R Z5800 u124 124),Z2245,Z2245⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2431,(R u122 Z6086 122),(R u65 Z66 65)⟩,⟨(R u12 Z560 12),Z3713,(R Z7198 u80 80),(R u12 Z560 12)⟩,⟨(R u57 Z1242 57),(R (R Z5081 u84 84) u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1831,(R (R (R Z5406 u90 90) u114 114) u124 124),Z1831,Z1831⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R (R u120 (R (R Z2928 u118 118) u119 119) 120) u128 128),(R u122 Z6362 122),(R (R Z190 u84 84) u100 100)⟩,⟨(R u71 Z748 71),Z3866,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u12 Z1397 12),(R (R Z5142 u84 84) u114 114),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R u7 Z1997 7),(R (R Z5652 u124 124) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩⟩,⟨⟨(R u7 Z335 7),(R u64 (R u62 Z3277 62) 64),(R u122 Z6550 122),(R u7 Z335 7)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z4583 u106 106) u124 124),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R (R (R Z1472 u21 21) u30 30) u61 61),(R Z5216 u114 114),(R (R (R Z1472 u21 21) u30 30) u61 61),(R (R (R Z1472 u21 21) u30 30) u61 61)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z5716 u106 106) u127 127),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩⟩,⟨⟨Z459,Z3563,(R u122 (R Z6686 u119 119) 122),Z459⟩,⟨(R u7 Z1139 7),Z5005,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1724,(R (R Z5350 u90 90) u124 124),Z1724,Z1724⟩,⟨(R u12 Z2252 12),(R u122 Z5954 122),(R u12 Z2252 12),(R u12 Z2252 12)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9647 ok9647)
