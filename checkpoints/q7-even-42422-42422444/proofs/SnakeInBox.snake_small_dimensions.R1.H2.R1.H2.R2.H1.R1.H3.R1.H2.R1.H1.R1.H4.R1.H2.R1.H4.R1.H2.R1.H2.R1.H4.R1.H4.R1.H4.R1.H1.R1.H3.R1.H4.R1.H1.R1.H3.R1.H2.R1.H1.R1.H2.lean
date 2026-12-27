import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s29493 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 954863182198259723) (lf 155653) (lf 155653)) (node (lf 1297054836638056464) (lf 5460866824533992112136) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 1035945575865442438) (lf 8191120063133374562326) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1630361895557480490) (lf 7969930297422576746566) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 42334217707533) (lf 136353804247126) (lf 42334217707533) (lf 42334217707533)) (node (lf 7046897673) (lf 74770549178376) (lf 7046897673) (lf 7046897673)) (node (lf 1695823) (lf 747685502832132128) (lf 1695823) (lf 1695823)) (lf 15839494332)) (node (node (lf 1812127763) (lf 1117021361991925804) (lf 1812127763) (lf 1812127763)) (node (lf 12550840499) (lf 8191029985643268849676) (lf 12550840499) (lf 12550840499)) (node (lf 47834326425623) (lf 765703200681836582) (lf 47834326425623) (lf 47834326425623)) (lf 3457325)) (node (node (lf 85232590831888008332066826) (lf 112163071557704) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953559197) (lf 693635710233821204) (lf 12953559197) (lf 12953559197)) (node (lf 1004422578034032798) (lf 130849266139184) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3490139))) (node (node (node (lf 1204359) (lf 131953878720570) (lf 1204359) (lf 1204359)) (node (lf 15235063971) (lf 7305577260705321746440) (lf 15235063971) (lf 15235063971)) (node (lf 48933166948361) (lf 7969849206241004863510) (lf 48933166948361) (lf 48933166948361)) (lf 16175177901)) (node (node (lf 7526974222789667537028) (lf 16644964359) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8633913991695816810634) (lf 1044909887320424456) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14966972619) (lf 855771894694527008) (lf 14966972619) (lf 14966972619)) (lf 3227913)) (node (node (lf 10182981059645083369476) (lf 1080980470881746996) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 99517816152213) (lf 7969714092754625363980) (lf 99517816152213) (lf 99517816152213)) (node (lf 999917328870719638) (lf 891803990382542886) (lf 999917328870719638) (lf 999917328870719638)) (lf 3506491)) (node (node (lf 18143888236557) (lf 136354073149530) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953575599) (lf 8560036929110215540756) (lf 12953575599) (lf 12953575599)) (node (lf 1859747) (lf 1071975465952673840) (lf 1859747) (lf 1859747)) (lf 3359091))) (node (node (node (lf 4630683653) (lf 116557292929096) (lf 4630683653) (lf 4630683653)) (node (lf 11611185285) (lf 7674539163777948139528) (lf 11611185285) (lf 11611185285)) (node (lf 120410416455883) (lf 6125039693076896153626) (lf 120410416455883) (lf 120410416455883)) (lf 16040943847)) (node (node (lf 1695889) (lf 954848888547246108) (lf 1695889) (lf 1695889)) (node (lf 103915460010125) (lf 7969903241739952013320) (lf 103915460010125) (lf 103915460010125)) (node (lf 131955422757008) (lf 8781587015776552484896) (lf 131955422757008) (lf 131955422757008)) (lf 3195157)) (node (node (lf 1237015) (lf 954863182198407222) (lf 1237015) (lf 1237015)) (node (lf 105015642841255) (lf 8781415867995595816972) (lf 105015642841255) (lf 105015642841255)) (node (lf 1558297154224209946) (lf 7969885243834116915238) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3342663)) (node (node (lf 103914654638221) (lf 131957099675720) (lf 103914654638221) (lf 103914654638221)) (node (lf 1597507) (lf 891794094777991188) (lf 1597507) (lf 1597507)) (node (lf 61029808365639) (lf 936859778536783928) (lf 61029808365639) (lf 61029808365639)) (lf 837755296490422283))) (node (node (node (lf 1630343) (lf 136353133158476) (lf 1630343) (lf 1630343)) (node (lf 7046750245) (lf 8560027915313891016712) (lf 7046750245) (lf 7046750245)) (node (lf 1495239061920104516) (lf 7969759136447480545306) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 811059)) (node (node (lf 2214731785) (lf 136355549249564) (lf 2214731785) (lf 2214731785)) (node (lf 7449468967) (lf 7010429357724455305228) (lf 7449468967) (lf 7449468967)) (node (lf 48933972254741) (lf 1071946878650023972) (lf 48933972254741) (lf 48933972254741)) (lf 3375389)) (node (node (lf 10805764233) (lf 1117021362663014454) (lf 10805764233) (lf 10805764233)) (node (lf 105016045559963) (lf 972854491232108556) (lf 105016045559963) (lf 105016045559963)) (node (lf 14832853197) (lf 936842186350690346) (lf 14832853197) (lf 14832853197)) (lf 3375445)) (node (node (lf 6375596059) (lf 1080990368634028116) (lf 6375596059) (lf 6375596059)) (node (lf 11953868503918762827780) (lf 7010483406417541988374) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1071984270166999238) (lf 936857579513495620) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 131952938418187)))) (node (node (node (node (lf 155659) (lf 131953610252342) (lf 155659) (lf 155659)) (node (lf 10805813393) (lf 630578717843881992) (lf 10805813393) (lf 10805813393)) (node (lf 57729259987013) (lf 82467935879190) (lf 57729259987013) (lf 57729259987013)) (node (lf 129207851638955) (lf 8781623065464292442182) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 81000833945388945089052676) (lf 136354072682586) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 58827831877675) (lf 909801896485978120) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449747535) (lf 8781415878990712094752) (lf 7449747535) (lf 7449747535)) (lf 1818814)) (node (node (lf 14161191059) (lf 1080966177230372916) (lf 14161191059) (lf 14161191059)) (node (lf 12282388643) (lf 693631312187310092) (lf 12282388643) (lf 12282388643)) (node (lf 103367511432038939215151126) (lf 8560054953404329705510) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3391797)) (node (node (lf 102814874558611) (lf 954875284074168396) (lf 102814874558611) (lf 102814874558611)) (node (lf 7084401006900703232156) (lf 7969687075554907602964) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 6376005665) (lf 108856349327408) (lf 6376005665) (lf 6376005665)) (lf 3490145))) (node (node (node (lf 1335435) (lf 12886007880) (lf 1335435) (lf 1335435)) (node (lf 12013887651) (lf 5903633718300100444168) (lf 12013887651) (lf 12013887651)) (node (lf 57729796874249) (lf 936831191234412566) (lf 57729796874249) (lf 57729796874249)) (lf 1957999)) (node (node (lf 253969) (lf 1080958479038251036) (lf 253969) (lf 253969)) (node (lf 26941055131685) (lf 7674701293364533772296) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040845519) (lf 936836688792551456) (lf 16040845519) (lf 16040845519)) (lf 3195149)) (node (node (lf 14295408787) (lf 1080983769416679476) (lf 14295408787) (lf 14295408787)) (node (lf 99517749035156) (lf 7305649320498383061004) (lf 99517749035156) (lf 99517749035156)) (node (lf 5973401673) (lf 999890383050047526) (lf 5973401673) (lf 5973401673)) (lf 3350935)) (node (node (lf 1279039888305635340) (lf 136355146891370) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12819325111) (lf 81367618945044) (lf 12819325111) (lf 12819325111)) (node (lf 15772442819) (lf 1044939574134423608) (lf 15772442819) (lf 15772442819)) (lf 3252619))) (node (node (node (lf 10000375941) (lf 119852807815179) (lf 10000375941) (lf 10000375941)) (node (lf 3691307043) (lf 720650711733633032) (lf 3691307043) (lf 3691307043)) (node (lf 129206509461699) (lf 7305631313796454940698) (lf 129206509461699) (lf 129206509461699)) (lf 16040911023)) (node (node (lf 1302663) (lf 1080976071224557596) (lf 1302663) (lf 1302663)) (node (lf 1062944631225090188) (lf 8191327221019652587528) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6107619411) (lf 7010510435711887654948) (lf 6107619411) (lf 6107619411)) (lf 3162391)) (node (node (lf 10256777044238822162438) (lf 1117004869988352054) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 104465887019174) (lf 891789696731316236) (lf 104465887019174) (lf 104465887019174)) (node (lf 121510733439179) (lf 7969930279830390702118) (lf 121510733439179) (lf 121510733439179)) (lf 3195211)) (node (node (lf 6936696433977169445004) (lf 1117009269511323724) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 13624729795) (lf 7674737328758622568468) (lf 13624729795) (lf 13624729795)) (node (lf 108203214755541699262988326) (lf 999913472794427448) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 963856091493089308))) (node (node (node (lf 9731907717) (lf 981901273039798283) (lf 9731907717) (lf 9731907717)) (node (lf 3825524745) (lf 747672308692598792) (lf 3825524745) (lf 3825524745)) (node (lf 130306155323595) (lf 84666959200282) (lf 130306155323595) (lf 130306155323595)) (lf 1859763)) (node (node (lf 5436088337) (lf 1116994973712465964) (lf 5436088337) (lf 5436088337)) (node (lf 16040452267) (lf 7674512144379207122956) (lf 16040452267) (lf 16040452267)) (node (lf 1531272257522401300) (lf 936838887815708708) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3178785)) (node (node (lf 14563942549) (lf 136351924682810) (lf 14563942549) (lf 14563942549)) (node (lf 102816351084699) (lf 8781541968785162420236) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832738461) (lf 7674755355251759988778) (lf 14832738461) (lf 14832738461)) (lf 3490133)) (node (node (lf 10805829787) (lf 1080983771698380886) (lf 10805829787) (lf 10805829787)) (node (lf 47834058006599) (lf 7969714098252183502870) (lf 47834058006599) (lf 47834058006599)) (node (lf 1908841) (lf 1071965570347876420) (lf 1908841) (lf 1908841)) (lf 136350985707564)))) (node (node (node (node (lf 548883) (lf 136351656796214) (lf 548883) (lf 548883)) (node (lf 864779649745649808) (lf 8559919828922833928200) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 44535120453641) (lf 972859988790083606) (lf 44535120453641) (lf 44535120453641)) (node (lf 1062978719843958954) (lf 8781623067663315697738) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 95117487743109) (lf 131956831207435) (lf 95117487743109) (lf 95117487743109)) (node (lf 102816082665643) (lf 1071931485487235080) (lf 102816082665643) (lf 102816082665643)) (node (lf 6375989319) (lf 891800691847594016) (lf 6375989319) (lf 6375989319)) (lf 3195139)) (node (node (lf 12013756563) (lf 136352328220724) (lf 12013756563) (lf 12013756563)) (node (lf 6863008549520194945170) (lf 7969687071156861091852) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 119311441649815) (lf 909818389160394790) (lf 119311441649815) (lf 119311441649815)) (lf 3522869)) (node (node (lf 120409073868947) (lf 981901279884951636) (lf 120409073868947) (lf 120409073868947)) (node (lf 1432179320012783646) (lf 7305631310497920057364) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 663585) (lf 972886377069330480) (lf 663585) (lf 663585)) (lf 3457383))) (node (node (node (lf 1597603) (lf 16107700359) (lf 1597603) (lf 1597603)) (node (lf 29140078338083) (lf 675614715459846152) (lf 29140078338083) (lf 29140078338083)) (node (lf 99135754527527676485861384) (lf 7969885235038023893014) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1648378493358686254)) (node (node (lf 385055) (lf 819740898920677404) (lf 385055) (lf 385055)) (node (lf 1351106279510458404) (lf 936823494653018120) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 12396576851988690042896) (lf 1071944679626932256) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3326221)) (node (node (lf 12147990677) (lf 1080992565509832756) (lf 12147990677) (lf 12147990677)) (node (lf 34638441930791) (lf 747674508521160716) (lf 34638441930791) (lf 34638441930791)) (node (lf 14564384981) (lf 7305766428382346068006) (lf 14564384981) (lf 14564384981)) (lf 3227973)) (node (node (lf 88521223397517) (lf 136353132675144) (lf 88521223397517) (lf 88521223397517)) (node (lf 12819292319) (lf 936830091722620948) (lf 12819292319) (lf 12819292319)) (node (lf 15906709669) (lf 118753161936952) (lf 15906709669) (lf 15906709669)) (lf 3416479))) (node (node (node (lf 1105927) (lf 16107266120) (lf 1105927) (lf 1105927)) (node (lf 819750800901554310) (lf 8560009900915381501960) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8634004080183119200394) (lf 747682204297248794) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 132507057856721)) (node (node (lf 1695903) (lf 1080981568782778396) (lf 1695903) (lf 1695903)) (node (lf 1433647) (lf 5534689831825006821388) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 8560036937906308562980) (lf 14295916691) (lf 14295916691)) (lf 3293463)) (node (node (lf 14429642899) (lf 1117009268034928694) (lf 14429642899) (lf 14429642899)) (node (lf 855784546461073558) (lf 76970377805836) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 122610245001371) (lf 93463052156970) (lf 122610245001371) (lf 122610245001371)) (lf 3375437)) (node (node (lf 8117414157133615890572) (lf 1080990368097157196) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 15235375299) (lf 8781587009179482718228) (lf 15235375299) (lf 15235375299)) (node (lf 128108608643239) (lf 1044957166320730168) (lf 128108608643239) (lf 128108608643239)) (lf 136349911932956))) (node (node (node (lf 221195) (lf 131955623551060) (lf 221195) (lf 221195)) (node (lf 3288637449) (lf 7674593206973476683784) (lf 3288637449) (lf 3288637449)) (node (lf 121510062301325) (lf 999883785980280858) (lf 121510062301325) (lf 121510062301325)) (lf 7986798647)) (node (node (lf 14026940557) (lf 136350985158700) (lf 14026940557) (lf 14026940557)) (node (lf 3288702993) (lf 8781316788803793485836) (lf 3288702993) (lf 3288702993)) (node (lf 990910679573217428) (lf 936838887815807012) (lf 990910679573217428) (lf 990910679573217428)) (lf 3227943)) (node (node (lf 972865490509791368) (lf 1117009268303364154) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 846779546229620890) (lf 8781587004781436207116) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 6376054815) (lf 8781623050071129653290) (lf 6376054815) (lf 6376054815)) (lf 3424599)) (node (node (lf 10671579287) (lf 136355549724758) (lf 10671579287) (lf 10671579287)) (node (lf 98531217821735768226848774) (lf 7010501420816051503126) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 136905372803303) (lf 1044949469739221060) (lf 136905372803303) (lf 136905372803303)) (lf 954862082686615563)))) (node (node (node (node (lf 1138821) (lf 954865381221548043) (lf 1138821) (lf 1138821)) (node (lf 6644129827) (lf 6124985639985762959368) (lf 6644129827) (lf 6644129827)) (node (lf 48933703852101) (lf 972859988790149142) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906726093) (lf 8781650092559614853200) (lf 15906726093) (lf 15906726093))) (node (node (lf 95118293049477) (lf 136354878021734) (lf 95118293049477) (lf 95118293049477)) (node (lf 129205167038635) (lf 909801896486043656) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027448519) (lf 891800691847659552) (lf 14027448519) (lf 14027448519)) (lf 3318163)) (node (node (lf 29139004465171) (lf 8486421107193269551156) (lf 29139004465171) (lf 29139004465171)) (node (lf 1387139475112869908) (lf 720652909951582220) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 999917878962176198) (lf 1044926379994775590) (lf 999917878962176198) (lf 999917878962176198)) (lf 3359035)) (node (node (lf 8043618171440365453450) (lf 136353670496340) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115691405471) (lf 738671705970737172) (lf 106115691405471) (lf 106115691405471)) (node (lf 6913024035) (lf 972888576092618800) (lf 6913024035) (lf 6913024035)) (lf 3285391))) (node (node (node (lf 4630585349) (lf 16644571147) (lf 4630585349) (lf 4630585349)) (node (lf 11611185315) (lf 5903651732698609958920) (lf 11611185315) (lf 11611185315)) (node (lf 99739700883462732043010058) (lf 7969930271034297679894) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 132507192090799)) (node (node (lf 1187979) (lf 1116994972638724124) (lf 1187979) (lf 1187979)) (node (lf 95119232770189) (lf 7674737322161552801800) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912791199888) (lf 8560181050895361425440) (lf 114912791199888) (lf 114912791199888)) (lf 3260687)) (node (node (lf 14295670933) (lf 1116994974383554614) (lf 14295670933) (lf 14295670933)) (node (lf 93696104730989123407855654) (lf 765688906225369100) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1794139) (lf 936839987327434790) (lf 1794139) (lf 1794139)) (lf 3211591)) (node (node (lf 103914386186389) (lf 136353803845704) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115624304800) (lf 81368424316948) (lf 106115624304800) (lf 106115624304800)) (node (lf 15839543460) (lf 936857579513495608) (lf 15839543460) (lf 15839543460)) (lf 774704900767711243))) (node (node (node (lf 581639) (lf 963882479772155980) (lf 581639) (lf 581639)) (node (lf 8486322024707295297670) (lf 738665110243147784) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388921925) (lf 8191102050933888303130) (lf 44535388921925) (lf 44535388921925)) (lf 132506990739664)) (node (node (lf 1140957193) (lf 1080990364875931676) (lf 1140957193) (lf 1140957193)) (node (lf 7449485359) (lf 6124985642184786214924) (lf 7449485359) (lf 7449485359)) (node (lf 14698569923) (lf 90163711967268) (lf 14698569923) (lf 14698569923)) (lf 3244315)) (node (node (lf 7896026205551422750854) (lf 1117012566569861174) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1414164371814629418) (lf 972854491232010252) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 999920078253801626) (lf 909820588183715882) (lf 999920078253801626) (lf 999920078253801626)) (lf 3211601)) (node (node (lf 4228128799) (lf 1080981572540874836) (lf 4228128799) (lf 4228128799)) (node (lf 97926090784102505085681668) (lf 6272586621870053474326) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407143526599) (lf 8560181067388035842110) (lf 131407143526599) (lf 131407143526599)) (lf 954857684640038923))) (node (node (node (lf 1269899) (lf 981902372551442443) (lf 1269899) (lf 1269899)) (node (lf 7046733833) (lf 8781397851398063046664) (lf 7046733833) (lf 7046733833)) (node (lf 1062963875027697804) (lf 7969885237237047148570) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 16712007896)) (node (node (lf 936836693155217544) (lf 1117009267363840044) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 3959857203) (lf 7305586270103599759372) (lf 3959857203) (lf 3959857203)) (node (lf 1761367) (lf 8191327236412815376420) (lf 1761367) (lf 1761367)) (lf 3244331)) (node (node (lf 118757994430600) (lf 1080990366889197626) (lf 118757994430600) (lf 118757994430600)) (node (lf 12685107373) (lf 7674521155976508391444) (lf 12685107373) (lf 12685107373)) (node (lf 14967070927) (lf 114354578456624) (lf 14967070927) (lf 14967070927)) (lf 3359067)) (node (node (lf 14966579351) (lf 136355549757530) (lf 14966579351) (lf 14966579351)) (node (lf 127008023044291) (lf 7453232285785140805654) (lf 127008023044291) (lf 127008023044291)) (node (lf 61030076604459) (lf 1071975465952673860) (lf 61030076604459) (lf 61030076604459)) (lf 136351522545716))))) (node (node (node (node (node (lf 286725) (lf 954863185889493046) (lf 286725) (lf 286725)) (node (lf 10805829789) (lf 5682227753418909384712) (lf 10805829789) (lf 10805829789)) (node (lf 8486466157489704943750) (lf 8781415873493153955862) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407411962059) (lf 8191291226307494019142) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 42334217674757) (lf 136353803845643) (lf 42334217674757) (lf 42334217674757)) (node (lf 1400875) (lf 855758700152225800) (lf 1400875) (lf 1400875)) (node (lf 5436465227) (lf 7674593220167616217120) (lf 5436465227) (lf 5436465227)) (lf 16040845503)) (node (node (lf 10134659219) (lf 136355549380652) (lf 10134659219) (lf 10134659219)) (node (lf 12148170915) (lf 8781325796003048243212) (lf 12148170915) (lf 12148170915)) (node (lf 52232641372183) (lf 7674611237864660615206) (lf 52232641372183) (lf 52232641372183)) (lf 3522861)) (node (node (lf 85232590957989897410068490) (lf 116561118134344) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12685058221) (lf 693635711039127572) (lf 12685058221) (lf 12685058221)) (node (lf 6376071249) (lf 104458168549424) (lf 6376071249) (lf 6376071249)) (lf 3539291))) (node (node (node (lf 1335431) (lf 136351925198906) (lf 1335431) (lf 1335431)) (node (lf 11476983971) (lf 7674512142180183867400) (lf 11476983971) (lf 11476983971)) (node (lf 57729259970569) (lf 8781505945485701529622) (lf 57729259970569) (lf 57729259970569)) (lf 1941709)) (node (node (lf 7527046280383705464964) (lf 16644964487) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8633913990596238000266) (lf 1071931485487300616) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16040714443) (lf 7305766425083811184672) (lf 16040714443) (lf 16040714443)) (lf 3260681)) (node (node (lf 10182981059645553156100) (lf 1117009267900710964) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 103915996881045) (lf 8191075021639542636556) (lf 103915996881045) (lf 103915996881045)) (node (lf 1777753) (lf 909818389160460326) (lf 1777753) (lf 1777753)) (lf 3522875)) (node (node (lf 15944730714125) (lf 131956831944806) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953575583) (lf 765693303735009300) (lf 12953575583) (lf 12953575583)) (node (lf 15772475619) (lf 1071984262045827120) (lf 15772475619) (lf 15772475619)) (lf 3391859))) (node (node (node (lf 9463472261) (lf 116557561364552) (lf 9463472261) (lf 9463472261)) (node (lf 12148056197) (lf 6125039683181291503624) (lf 12148056197) (lf 12148056197)) (node (lf 120410282221763) (lf 720660606532976666) (lf 120410282221763) (lf 120410282221763)) (lf 16040943823)) (node (node (lf 1302667) (lf 1035913683047874588) (lf 1302667) (lf 1302667)) (node (lf 130303739076749) (lf 7969930263337716285448) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728595) (lf 8781623044573571514400) (lf 1728595) (lf 1728595)) (lf 3227925)) (node (node (lf 47832447049751) (lf 131953609736246) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015642841239) (lf 76969572433932) (lf 105015642841239) (lf 105015642841239)) (node (lf 1558295504352788506) (lf 8560181054193896308774) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3408201)) (node (node (lf 121506840682637) (lf 136355146186824) (lf 121506840682637) (lf 121506840682637)) (node (lf 4765294659) (lf 936830091722784788) (lf 4765294659) (lf 4765294659)) (node (lf 61029808136231) (lf 972888576092618808) (lf 61029808136231) (lf 61029808136231)) (lf 105563586387996))) (node (node (node (lf 1122313) (lf 136353133191244) (lf 1122313) (lf 1122313)) (node (lf 3825606695) (lf 8781388844198808289288) (lf 3825606695) (lf 3825606695)) (node (lf 1495239061920104460) (lf 84666153828378) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 679987)) (node (node (lf 3288473609) (lf 1080962878158569516) (lf 3288473609) (lf 3288473609)) (node (lf 7449600047) (lf 666609715228344332) (lf 7449600047) (lf 7449600047)) (node (lf 1531272257522516036) (lf 855774093315080228) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3440925)) (node (node (lf 14563942551) (lf 136355549462582) (lf 14563942551) (lf 14563942551)) (node (lf 105015911276715) (lf 1071933684510654476) (lf 105015911276715) (lf 105015911276715)) (node (lf 14832853149) (lf 7674737340853250474026) (lf 14832853149) (lf 14832853149)) (lf 3391829)) (node (node (lf 4228112407) (lf 1117019165652992084) (lf 4228112407) (lf 4228112407)) (node (lf 1630279) (lf 720658408315027478) (lf 1630279) (lf 1630279)) (node (lf 1071984270166999206) (lf 972886377069330500) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 131952939196460)))) (node (node (node (node (lf 286731) (lf 131953610285110) (lf 286731) (lf 286731)) (node (lf 12953329821) (lf 630578718380752904) (lf 12953329821) (lf 12953329821)) (node (lf 40136939708425) (lf 891795194289455126) (lf 40136939708425) (lf 40136939708425)) (node (lf 1071986469458690250) (lf 8560289158177139441734) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 81000834017446539126980612) (lf 136354072313867) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90067113590792198824411146) (lf 936823494652854280) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5302214727) (lf 87964688711712) (lf 5302214727) (lf 5302214727)) (lf 15973728446)) (node (node (lf 10403111059) (lf 1116994974249336884) (lf 10403111059) (lf 10403111059)) (node (lf 12282388627) (lf 693631312992616460) (lf 12282388627) (lf 12282388627)) (node (lf 119311441748167) (lf 91263223595046) (lf 119311441748167) (lf 119311441748167)) (lf 3424565)) (node (node (lf 120409073885339) (lf 131955087114316) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564735) (lf 6125039689778361270292) (lf 1564735) (lf 1564735)) (node (lf 778273) (lf 114354578554928) (lf 778273) (lf 778273)) (lf 3514795))) (node (node (node (lf 1597579) (lf 112163072073804) (lf 1597579) (lf 1597579)) (node (lf 15235113123) (lf 6124994647185017716744) (lf 15235113123) (lf 15235113123)) (node (lf 57730333745161) (lf 972859988790247446) (lf 57730333745161) (lf 57730333745161)) (lf 61030076833839)) (node (node (lf 385041) (lf 1116987276057215004) (lf 385041) (lf 385041)) (node (lf 26941055131661) (lf 7969849198544423469064) (lf 26941055131661) (lf 26941055131661)) (node (lf 1712209) (lf 972865486348386336) (lf 1712209) (lf 1712209)) (lf 3244301)) (node (node (lf 117108525670547) (lf 1117012566435643444) (lf 117108525670547) (lf 117108525670547)) (node (lf 846776247694688404) (lf 7969732107153134878732) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 5973385289) (lf 1044926379994841126) (lf 5973385289) (lf 5973385289)) (lf 3547567)) (node (node (lf 1279038238836817932) (lf 16644964544) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12819325103) (lf 855765297221992468) (lf 12819325103) (lf 12819325103)) (node (lf 15772442787) (lf 108856349327416) (lf 15772442787) (lf 15772442787)) (lf 3449251))) (node (node (node (lf 11074117765) (lf 126452897726536) (lf 11074117765) (lf 11074117765)) (node (lf 6912598055) (lf 7305631303900850290696) (lf 6912598055) (lf 6912598055)) (node (lf 129207314800843) (lf 7674566195271317061658) (lf 129207314800843) (lf 129207314800843)) (lf 8855513644349823500462)) (node (node (lf 1433735) (lf 1117004868243521564) (lf 1433735) (lf 1433735)) (node (lf 1062952877763674252) (lf 8560262102494514708488) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14430150867) (lf 7305658340891777351716) (lf 14430150867) (lf 14430150867)) (lf 3211543)) (node (node (lf 10256777044239291965446) (lf 7896161326730020814902) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 104465887019158) (lf 972854491231944716) (lf 104465887019158) (lf 104465887019158)) (node (lf 121510733373595) (lf 8191291208715307974694) (lf 121510733373595) (lf 121510733373595)) (lf 3244363)) (node (node (lf 8117288054694580748428) (lf 1080981572004003916) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 14161600707) (lf 7969885233938512265236) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118569510) (lf 1044949469739221048) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 981870486713761803))) (node (node (node (lf 79174032212100) (lf 1053958870366240852) (lf 79174032212100) (lf 79174032212100)) (node (lf 7046897703) (lf 747672309497905160) (lf 7046897703) (lf 7046897703)) (node (lf 114912724082829) (lf 891797393312776218) (lf 114912724082829) (lf 114912724082829)) (lf 1728691)) (node (node (lf 5436219409) (lf 131954281644076) (lf 5436219409) (lf 5436219409)) (node (lf 12819226791) (lf 7969660049559096819724) (lf 12819226791) (lf 12819226791)) (node (lf 119311307530389) (lf 972867685371543588) (lf 119311307530389) (lf 119311307530389)) (lf 3211553)) (node (node (lf 14563844233) (lf 1080976073237823546) (lf 14563844233) (lf 14563844233)) (node (lf 855787295844221098) (lf 7674755338759085572108) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 995415378645057692) (lf 7969903260431649685546) (lf 995415378645057692) (lf 995415378645057692)) (lf 3539285)) (node (node (lf 10805829783) (lf 1117012568717344854) (lf 10805829783) (lf 10805829783)) (node (lf 56630687899719) (lf 8781370837496880168982) (lf 56630687899719) (lf 56630687899719)) (node (lf 7047274569) (lf 972888576092618820) (lf 7047274569) (lf 7047274569)) (lf 819754097556504628)))) (node (node (node (node (lf 548899) (lf 105565599653946) (lf 548899) (lf 548899)) (node (lf 1335331) (lf 5682263782215928414216) (lf 1335331) (lf 1335331)) (node (lf 57730333745223) (lf 999881586956959766) (lf 57730333745223) (lf 57730333745223)) (node (lf 1071985919098699946) (lf 8191327260602071187536) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 95118293082253) (lf 136354877718535) (lf 95118293082253) (lf 95118293082253)) (node (lf 129204361732267) (lf 855758700152291336) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449731143) (lf 972865486348222496) (lf 7449731143) (lf 7449731143)) (lf 3227907)) (node (node (lf 14161240211) (lf 131953475518516) (lf 14161240211) (lf 14161240211)) (node (lf 1482805) (lf 6125039685380314759180) (lf 1482805) (lf 1482805)) (node (lf 122609976631495) (lf 936839987327270950) (lf 122609976631495) (lf 122609976631495)) (lf 3359031)) (node (node (lf 6862900449933387776138) (lf 1035944475413495892) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 11732412989545260630046) (lf 7674566191972782178324) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1585318751787155488) (lf 1044943972181000240) (lf 1585318751787155488) (lf 1585318751787155488)) (lf 3359083))) (node (node (node (lf 7158066364012550996100) (lf 16107700235) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3557138469) (lf 7305586267904576503816) (lf 3557138469) (lf 3557138469)) (node (lf 1663051) (lf 8781541974282720559126) (lf 1663051) (lf 1663051)) (lf 13503516619794991923246)) (node (node (lf 647199) (lf 1080963976596471836) (lf 647199) (lf 647199)) (node (lf 1351104630041640972) (lf 972852292208853000) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 132505178595533) (lf 7674737335355692335136) (lf 132505178595533) (lf 132505178595533)) (lf 3162383)) (node (node (lf 14295474325) (lf 1117021362528796724) (lf 14295474325) (lf 14295474325)) (node (lf 34638441930775) (lf 8191102043237306908684) (lf 34638441930775) (lf 34638441930775)) (node (lf 16711885015) (lf 7674701309857208188966) (lf 16711885015) (lf 16711885015)) (lf 3260741)) (node (node (lf 103914654638235) (lf 131955623100488) (lf 103914654638235) (lf 103914654638235)) (node (lf 7084410014100092207262) (lf 972858889278455828) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15839592674) (lf 122052099473464) (lf 15839592674) (lf 15839592674)) (lf 3383707))) (node (node (node (lf 73735) (lf 16644104264) (lf 73735) (lf 73735)) (node (lf 1035923583015338118) (lf 6125057697579801018376) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8634058124478226456714) (lf 747682205102555162) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 1085498367919587536)) (node (node (lf 1695919) (lf 1117010365801742364) (lf 1695919) (lf 1695919)) (node (lf 3288719403) (lf 5682263784414951669772) (lf 3288719403) (lf 3288719403)) (node (lf 14698602707) (lf 765702100364902436) (lf 14698602707) (lf 14698602707)) (lf 3326231)) (node (node (lf 12282224791) (lf 1080981570527608886) (lf 12282224791) (lf 12282224791)) (node (lf 3825655861) (lf 891789696731381772) (lf 3825655861) (lf 3825655861)) (node (lf 120410684874907) (lf 891806189405732906) (lf 120410684874907) (lf 120410684874907)) (lf 3457357)) (node (node (lf 1302559) (lf 1117019165116121164) (lf 1302559) (lf 1302559)) (node (lf 1017928978064261315) (lf 8191327227616722354196) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 131407277777095) (lf 891817184522174526) (lf 131407277777095) (lf 131407277777095)) (lf 136349911056395))) (node (node (node (lf 352267) (lf 136353670029396) (lf 352267) (lf 352267)) (node (lf 7046832165) (lf 7969741112153366380552) (lf 7046832165) (lf 7046832165)) (node (lf 130306155323533) (lf 1044919782925074458) (lf 130306155323533) (lf 130306155323533)) (lf 7986667575)) (node (node (lf 10805715081) (lf 1080976072298299436) (lf 10805715081) (lf 10805715081)) (node (lf 1369121227842879504) (lf 5903633720499123699724) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 118761551708308) (lf 7674737337554715590692) (lf 118761551708308) (lf 118761551708308)) (lf 3260711)) (node (node (lf 118757994446996) (lf 1117010367815008314) (lf 118757994446996) (lf 118757994446996)) (node (lf 855786745484361882) (lf 675621311187435540) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122610245099727) (lf 4563861552) (lf 122610245099727) (lf 122610245099727)) (lf 3473751)) (node (node (lf 12819095707) (lf 1080990369036681306) (lf 12819095707) (lf 12819095707)) (node (lf 98531217821735768159698950) (lf 747680005273993238) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16712081641) (lf 1071971067906097220) (lf 16712081641) (lf 16712081641)) (lf 963869282075574283)))) (node (node (node (node (lf 1204357) (lf 963872580610506763) (lf 1204357) (lf 1204357)) (node (lf 11208532131) (lf 666607514862911496) (lf 11208532131) (lf 11208532131)) (node (lf 57729796874309) (lf 855766397136388118) (lf 57729796874309) (lf 57729796874309)) (lf 15906726061)) (node (node (lf 112711552835717) (lf 131957099675659) (lf 112711552835717) (lf 112711552835717)) (node (lf 129205167055019) (lf 936823494652919816) (lf 129205167055019) (lf 129205167055019)) (node (lf 14966989007) (lf 936836688792453152) (lf 14966989007) (lf 14966989007)) (lf 3449251)) (node (node (lf 46732801187861) (lf 1080976072835170356) (lf 46732801187861) (lf 46732801187861)) (node (lf 1387137825643986964) (lf 720652910756888588) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 999917878962176150) (lf 1071947978161651750) (lf 999917878962176150) (lf 999917878962176150)) (lf 3391803)) (node (node (lf 8043618172539877081226) (lf 131955758202966) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953575611) (lf 738671706507608084) (lf 12953575611) (lf 12953575611)) (node (lf 1892579) (lf 972891874627551280) (lf 1892579) (lf 1892579)) (lf 3309935))) (node (node (node (lf 1409392645) (lf 16644571275) (lf 1409392645) (lf 1409392645)) (node (lf 12148056227) (lf 6125012661583527231496) (lf 12148056227) (lf 12148056227)) (node (lf 99740291179273090748661770) (lf 8191291199919214952470) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16175194343)) (node (node (lf 1187975) (lf 131954281512988) (lf 1187975) (lf 1187975)) (node (lf 130303739125925) (lf 7969885227341442498568) (lf 130303739125925) (lf 130303739125925)) (node (lf 1080978823360118928) (lf 8781541979780278698016) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3293455)) (node (node (lf 117108525670533) (lf 954868686333313078) (lf 117108525670533) (lf 117108525670533)) (node (lf 93696104730989123407855638) (lf 7453250294686092181516) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 52232909840411) (lf 972868784883269670) (lf 52232909840411) (lf 52232909840411)) (lf 3227975)) (node (node (lf 121506572230805) (lf 136354072313928) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115624304800) (lf 891794094777892884) (lf 106115624304800) (lf 106115624304800)) (node (lf 15839592612) (lf 972886377069330488) (lf 15839592612) (lf 15839592612)) (lf 774704907143184412))) (node (node (node (lf 1122439) (lf 981896874993221643) (lf 1122439) (lf 1122439)) (node (lf 3288653861) (lf 7305649318299359805448) (lf 3288653861) (lf 3288653861)) (node (lf 44535388921869) (lf 765696602269892634) (lf 44535388921869) (lf 44535388921869)) (lf 974931)) (node (node (lf 2214731789) (lf 1117019161894895644) (lf 2214731789) (lf 2214731789)) (node (lf 4228243499) (lf 6272559594774731063308) (lf 4228243499) (lf 4228243499)) (node (lf 14698569875) (lf 891802890870849572) (lf 14698569875) (lf 14698569875)) (lf 3277083)) (node (node (lf 10805764245) (lf 1080990366620762166) (lf 10805764245) (lf 10805764245)) (node (lf 1414164371814629402) (lf 999876089398886412) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 990912328639266970) (lf 972870983906426922) (lf 990912328639266970) (lf 990912328639266970)) (lf 3244369)) (node (node (lf 6375612447) (lf 1117010369559838804) (lf 6375612447) (lf 6375612447)) (node (lf 11953832472922519257092) (lf 7010456384819777716246) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 131407143526567) (lf 8781587032269226901566) (lf 131407143526567) (lf 131407143526567)) (lf 954857688331354156))) (node (node (node (lf 1400971) (lf 981902375839809622) (lf 1400971) (lf 1400971)) (node (lf 3825606665) (lf 765686706665242632) (lf 3825606665) (lf 3825606665)) (node (lf 8707854109071898132620) (lf 7969930273233320935450) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1941725)) (node (node (lf 1204243) (lf 1117010366875484204) (lf 1204243) (lf 1204243)) (node (lf 3557187603) (lf 7453160222693544607756) (lf 3557187603) (lf 3557187603)) (node (lf 52232775721031) (lf 8781695104366632828964) (lf 52232775721031) (lf 52232775721031)) (lf 3309867)) (node (node (lf 1269787) (lf 1117019163908161594) (lf 1269787) (lf 1269787)) (node (lf 12685107357) (lf 8781325800401094754324) (lf 12685107357) (lf 12685107357)) (node (lf 14967070879) (lf 118753161838640) (lf 14967070879) (lf 14967070879)) (lf 3391835)) (node (node (lf 14966841503) (lf 1117021365884239974) (lf 14966841503) (lf 14966841503)) (node (lf 963883583311200390) (lf 7674593214670058078230) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1630363545429098570) (lf 1044957166320730180) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 136351521865739))))) (node (node (node (node (node (lf 548869) (lf 963870384875814966) (lf 548869) (lf 548869)) (node (lf 106113677910173) (lf 5903588682303826657288) (lf 106113677910173) (lf 106113677910173)) (node (lf 44535120453701) (lf 82467130572822) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407411962027) (lf 8560226107782356140102) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 42334217805837) (lf 136353804279894) (lf 42334217805837) (lf 42334217805837)) (node (lf 32438747504683) (lf 74771354484744) (lf 32438747504683) (lf 32438747504683)) (node (lf 5436465223) (lf 8560036935707285307424) (lf 5436465223) (lf 5436465223)) (lf 1949918)) (node (node (lf 10403094675) (lf 1080963978207084596) (lf 10403094675) (lf 10403094675)) (node (lf 12148170899) (lf 6125012663782550487052) (lf 12148170899) (lf 12148170899)) (node (lf 65426780905495) (lf 7969759143044550311974) (lf 65426780905495) (lf 65426780905495)) (lf 3309873)) (node (node (lf 102815008792731) (lf 16107700296) (lf 102815008792731) (lf 102815008792731)) (node (lf 12685058205) (lf 7305604288900155785236) (lf 12685058205) (lf 12685058205)) (node (lf 6376071201) (lf 936853181466918960) (lf 6376071201) (lf 6376071201)) (lf 3318163))) (node (node (node (lf 1597575) (lf 136351924568075) (lf 1597575) (lf 1597575)) (node (lf 12013854883) (lf 8559955857719852957704) (lf 12013854883) (lf 12013854883)) (node (lf 57730333810761) (lf 891795194289618966) (lf 57730333810761) (lf 57730333810761)) (lf 1941677)) (node (node (lf 7527046286980976582794) (lf 16644964363) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8633913991695749628042) (lf 855758700554993672) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14966972615) (lf 7674701306558673305632) (lf 14966972615) (lf 14966972615)) (lf 3326217)) (node (node (lf 10537312403) (lf 1080981570393391156) (lf 10537312403) (lf 10537312403)) (node (lf 103366241173668) (lf 8781370831999322030092) (lf 103366241173668) (lf 103366241173668)) (node (lf 5973401685) (lf 936839987327336486) (lf 5973401685) (lf 5973401685)) (lf 3162431)) (node (node (lf 18143888187405) (lf 136354878455910) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911309487) (lf 7305676346494193844244) (lf 105015911309487) (lf 105015911309487)) (node (lf 15504007363) (lf 891817184522125368) (lf 15504007363) (lf 15504007363)) (lf 3424627))) (node (node (node (lf 10000343173) (lf 117656804573256) (lf 10000343173) (lf 10000343173)) (node (lf 810742502000967812) (lf 720650710391455752) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 129206375243971) (lf 7010483408616565243930) (lf 129206375243971) (lf 129206375243971)) (lf 16040943791)) (node (node (lf 1433739) (lf 131951864905756) (lf 1433739) (lf 1433739)) (node (lf 846771849111306380) (lf 8191291192222633558024) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5839167571) (lf 747687701318516772) (lf 5839167571) (lf 5839167571)) (lf 3277077)) (node (node (lf 10256632915856606773254) (lf 136351656247350) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 100617327796375) (lf 855760899175481356) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610379350219) (lf 7674755353052736733222) (lf 122610379350219) (lf 122610379350219)) (lf 3457353)) (node (node (lf 103914386137229) (lf 16644964424) (lf 103914386137229) (lf 103914386137229)) (node (lf 5033730115) (lf 972858889278619668) (lf 5033730115) (lf 5033730115)) (node (lf 108203214782563847118798918) (lf 1044946171204288568) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 85770967253020))) (node (node (node (lf 4899086345) (lf 963886874261880843) (lf 4899086345) (lf 4899086345)) (node (lf 3288653833) (lf 6272640657369000624136) (lf 3288653833) (lf 3288653833)) (node (lf 1495239061920055308) (lf 84666959134746) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 1666396739890462770)) (node (node (lf 5435957257) (lf 1116991675177533484) (lf 5435957257) (lf 5435957257)) (node (lf 11745452199) (lf 7305577262904345001996) (lf 11745452199) (lf 11745452199)) (node (lf 1531272257522515988) (lf 891802890870915108) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3490077)) (node (node (lf 14563860617) (lf 136352328269882) (lf 14563860617) (lf 14563860617)) (node (lf 105015911276699) (lf 7674737324360576057356) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832804045) (lf 7969885246033140170794) (lf 14832804045) (lf 14832804045)) (lf 3424597)) (node (node (lf 6375596055) (lf 1117021364676280404) (lf 6375596055) (lf 6375596055)) (node (lf 43435608825923) (lf 7305631311597431685142) (lf 43435608825923) (lf 43435608825923)) (node (lf 1044962122311188646) (lf 999907975236206660) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 136350985674796)))) (node (node (node (node (lf 548875) (lf 136351656763446) (lf 548875) (lf 548875)) (node (lf 106113677893777) (lf 630578719186059272) (lf 106113677893777) (lf 106113677893777)) (node (lf 48933703852103) (lf 909809593067372566) (lf 48933703852103) (lf 48933703852103)) (node (lf 1071986469458690218) (lf 8191291228506517274698) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 81000834017453136196747268) (lf 136354072715354) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 90068884478223274941366282) (lf 972852292208689160) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989323) (lf 855771894291759136) (lf 6375989323) (lf 6375989323)) (lf 15973728446)) (node (node (lf 12013723795) (lf 954868686199095348) (lf 12013723795) (lf 12013723795)) (node (lf 12550824099) (lf 7305604284502109274124) (lf 12550824099) (lf 12550824099)) (node (lf 122610110881991) (lf 91264028901414) (lf 122610110881991) (lf 122610110881991)) (lf 3473717)) (node (node (lf 102815008776339) (lf 136353133625420) (lf 102815008776339) (lf 102815008776339)) (node (lf 34638576148527) (lf 720657307998093332) (lf 34638576148527) (lf 34638576148527)) (node (lf 5973352481) (lf 118753161936944) (lf 5973352481) (lf 5973352481)) (lf 3408231))) (node (node (node (lf 1335443) (lf 119859653468250) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 675614714117668872) (lf 1351717) (lf 1351717)) (node (lf 99135754527527676485877828) (lf 1071939182068793366) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 13503516619794991923246)) (node (node (lf 385035) (lf 810733699665920028) (lf 385035) (lf 385035)) (node (lf 24741897609229) (lf 8560145008904202862600) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465225) (lf 999887084515262496) (lf 5436465225) (lf 5436465225)) (lf 3260685)) (node (node (lf 117110136283283) (lf 1080990366486544436) (lf 117110136283283) (lf 117110136283283)) (node (lf 103366241058964) (lf 747674507178983436) (lf 103366241058964) (lf 103366241058964)) (node (lf 1549287205854937160) (lf 1071947978161717286) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 3178821)) (node (node (lf 1279039888305586188) (lf 981896874993221704) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12819325087) (lf 81368424251412) (lf 12819325087) (lf 12819325087)) (node (lf 15638225061) (lf 111055641018424) (lf 15638225061) (lf 15638225061)) (lf 3187075))) (node (node (node (lf 11074183301) (lf 16107233352) (lf 11074183301) (lf 11074183301)) (node (lf 6912663591) (lf 7453205256490795139080) (lf 6912663591) (lf 6912663591)) (node (lf 129207314768067) (lf 7969714100451206758426) (lf 129207314768067) (lf 129207314768067)) (lf 132507192107241)) (node (node (lf 1695879) (lf 1080980469271134236) (lf 1695879) (lf 1695879)) (node (lf 8707709974640019669132) (lf 8560289124092278980616) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698586323) (lf 7674593222366639472676) (lf 14698586323) (lf 14698586323)) (lf 3227927)) (node (node (lf 84023517546408279781031942) (lf 8486457137089800208438) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 100617260679318) (lf 1044912086343614476) (lf 100617260679318) (lf 100617260679318)) (node (lf 122610245066955) (lf 93462246850602) (lf 122610245066955) (lf 122610245066955)) (lf 3293515)) (node (node (lf 8117414157133615939732) (lf 1117010369022967884) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 15235342531) (lf 8781541973183208931348) (lf 15235342531) (lf 15235342531)) (node (lf 108203214782563297027211302) (lf 999917870841004088) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 1053928084040663068))) (node (node (node (lf 1138699) (lf 131955623518292) (lf 1138699) (lf 1138699)) (node (lf 7046750217) (lf 7305658325498614562824) (lf 7046750217) (lf 7046750217)) (node (lf 121509793849485) (lf 936833390257569818) (lf 121509793849485) (lf 121509793849485)) (lf 15168323762)) (node (node (lf 9731940489) (lf 136352328155180) (lf 9731940489) (lf 9731940489)) (node (lf 16040452263) (lf 8191020978444014092300) (lf 16040452263) (lf 16040452263)) (node (lf 121510599237781) (lf 1071946878650089508) (lf 121510599237781) (lf 121510599237781)) (lf 3244321)) (node (node (lf 14563942537) (lf 1117004870256787514) (lf 14563942537) (lf 14563942537)) (node (lf 855787295844221082) (lf 7969930265536739541004) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1826911) (lf 8781587021274110623786) (lf 1826911) (lf 1826911)) (lf 3359063)) (node (node (lf 12819112095) (lf 1117019165787209814) (lf 12819112095) (lf 12819112095)) (node (lf 98530627489893313900199942) (lf 6125057705276382412822) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175145191) (lf 972891874627551300) (lf 16175145191) (lf 16175145191)) (lf 98965106786356)))) (node (node (node (node (lf 77978150488493595035746308) (lf 102263641669690) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 5903624711100845686792) (lf 2885984291) (lf 2885984291)) (node (lf 48933166964745) (lf 1071939182068629526) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175177963) (lf 8560262142076933308496) (lf 16175177963) (lf 16175177963))) (node (node (lf 112710479126669) (lf 136354877988966) (lf 112710479126669) (lf 112710479126669)) (node (lf 102815948431523) (lf 74771354550280) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449862223) (lf 1044923081459892256) (lf 7449862223) (lf 7449862223)) (lf 3260675)) (node (node (lf 7748434236364146507923) (lf 136351522029620) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638464533) (lf 6272613637970259607564) (lf 31339638464533) (lf 31339638464533)) (node (lf 122609976631447) (lf 972868784883105830) (lf 122609976631447) (lf 122609976631447)) (lf 3408183)) (node (node (lf 8043492070650799079562) (lf 1053958873923010644) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691405495) (lf 7969714097152671875092) (lf 106115691405495) (lf 106115691405495)) (node (lf 1859683) (lf 1071965570347876400) (lf 1859683) (lf 1859683)) (lf 3441003))) (node (node (node (lf 872488965) (lf 16107700363) (lf 872488965) (lf 872488965)) (node (lf 3557072901) (lf 7674521149379438624776) (lf 3557072901) (lf 3557072901)) (node (lf 58829979623499) (lf 7674755344256643710998) (lf 58829979623499) (lf 58829979623499)) (lf 16175194347)) (node (node (lf 647215) (lf 1116992773615435804) (lf 647215) (lf 647215)) (node (lf 1351106279510409228) (lf 999873890375729160) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 132505178579089) (lf 7969885240535582031904) (lf 132505178579089) (lf 132505178579089)) (lf 3211535)) (node (node (lf 12147925125) (lf 136355549446196) (lf 12147925125) (lf 12147925125)) (node (lf 31339772698647) (lf 8560036924712169029644) (lf 31339772698647) (lf 31339772698647)) (node (lf 16711885013) (lf 7969849215037097885734) (lf 16711885013) (lf 16711885013)) (lf 3342661)) (node (node (lf 121506840682651) (lf 136353669611592) (lf 121506840682651) (lf 121506840682651)) (node (lf 106115691421857) (lf 1044916484390125588) (lf 106115691421857) (lf 106115691421857)) (node (lf 129757943185572) (lf 130849266237496) (lf 129757943185572) (lf 129757943185572)) (lf 9060286475))) (node (node (node (lf 188423) (lf 16644137032) (lf 188423) (lf 188423)) (node (lf 1035927981061849222) (lf 738665108900970504) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8634058124478159274122) (lf 7453232287984164061210) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 132507124990184)) (node (node (lf 7600842271574581133446) (lf 1080983767806066716) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3288719399) (lf 5903624713299868942348) (lf 3288719399) (lf 3288719399)) (node (lf 14430134467) (lf 7305676355290286866468) (lf 14430134467) (lf 14430134467)) (lf 3162395)) (node (node (lf 14429708439) (lf 1117010367546572854) (lf 14429708439) (lf 14429708439)) (node (lf 1531963) (lf 909804095509299212) (lf 1531963) (lf 1531963)) (node (lf 999920078253867210) (lf 936842186350526506) (lf 999920078253867210) (lf 999920078253867210)) (lf 3539277)) (node (node (lf 2214846491) (lf 1117021364139409484) (lf 2214846491) (lf 2214846491)) (node (lf 46734412161093) (lf 8781623037976501747732) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407277777063) (lf 1044939574134472766) (lf 131407277777063) (lf 131407277777063)) (lf 136349911965724))) (node (node (node (lf 614411) (lf 136353669611531) (lf 614411) (lf 614411)) (node (lf 3825508361) (lf 8191102041038283653128) (lf 3825508361) (lf 3825508361)) (node (lf 1062970472298815690) (lf 936833390257668122) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 2040040)) (node (node (lf 14026940553) (lf 1117004869317263404) (lf 14026940553) (lf 14026940553)) (node (lf 1466419) (lf 675616913140924428) (lf 1466419) (lf 1466419)) (node (lf 120960574963860) (lf 7969885242734605287460) (lf 120960574963860) (lf 120960574963860)) (lf 3162411)) (node (node (lf 118757323341960) (lf 1080983769819332666) (lf 118757323341960) (lf 118757323341960)) (node (lf 12953559227) (lf 675621312529612820) (lf 12953559227) (lf 12953559227)) (node (lf 14967070935) (lf 108856349229104) (lf 14967070935) (lf 14967070935)) (lf 3490135)) (node (node (lf 14966579355) (lf 1117019166055645274) (lf 14966579355) (lf 14966579355)) (node (lf 118211393151171) (lf 747680006079299606) (lf 118211393151171) (lf 118211393151171)) (node (lf 136355549880550) (lf 999917870841004100) (lf 136355549880550) (lf 136355549880550)) (lf 981883680853491723)))) (node (node (node (node (lf 1335429) (lf 981886979388424203) (lf 1335429) (lf 1335429)) (node (lf 11476967587) (lf 666607515399782408) (lf 11476967587) (lf 11476967587)) (node (lf 44535120437257) (lf 7305766419586253045782) (lf 44535120437257) (lf 44535120437257)) (lf 1974509)) (node (node (lf 112711552966797) (lf 136355146424426) (lf 112711552966797) (lf 112711552966797)) (node (lf 6862972516324592599178) (lf 972852292208754696) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040730831) (lf 999887084515164192) (lf 16040730831) (lf 16040730831)) (lf 3178761)) (node (node (lf 10182836931262867980292) (lf 1117004869854134324) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1387139475112755220) (lf 7305631306099873546252) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 972895731106496662) (lf 855775192826708006) (lf 972895731106496662) (lf 972895731106496662)) (lf 3440955)) (node (node (lf 1286173) (lf 136353804714070) (lf 1286173) (lf 1286173)) (node (lf 106115691372703) (lf 747678905225494548) (lf 106115691372703) (lf 106115691372703)) (node (lf 1925347) (lf 1071971067906097200) (lf 1925347) (lf 1925347)) (lf 3342703))) (node (node (node (lf 4630618117) (lf 112159514787912) (lf 4630618117) (lf 4630618117)) (node (lf 99517413499013) (lf 693629112627183624) (lf 99517413499013) (lf 99517413499013)) (node (lf 99740291233317385788735498) (lf 8781587010278994346006) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16175194319)) (node (node (lf 1302673) (lf 136352328024092) (lf 1302673) (lf 1302673)) (node (lf 103915460059277) (lf 8191246156226359771144) (lf 103915460059277) (lf 103915460059277)) (node (lf 1080978823360118928) (lf 7969930276531855818784) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3326223)) (node (node (lf 117110136283269) (lf 131954281726006) (lf 117110136283269) (lf 117110136283269)) (node (lf 93696104703966975552176150) (lf 7674611223571009454092) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1558297154224275530) (lf 1044926379994939430) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3260743)) (node (node (lf 103914386186381) (lf 131956831207496) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953567392) (lf 936830091722686484) (lf 12953567392) (lf 12953567392)) (node (lf 1892455) (lf 999907975236206648) (lf 1892455) (lf 1892455)) (lf 819740897712504843))) (node (node (node (lf 1237127) (lf 131955086163979) (lf 1237127) (lf 1237127)) (node (lf 3825524773) (lf 7674584199774221926408) (lf 3825524773) (lf 3825524773)) (node (lf 42336231399437) (lf 765696602806763546) (lf 42336231399437) (lf 42336231399437)) (lf 974899)) (node (node (lf 3288473613) (lf 1080992563899219996) (lf 3288473613) (lf 3288473613)) (node (lf 7449468971) (lf 666609713886167052) (lf 7449468971) (lf 7449468971)) (node (lf 8043744303020015894674) (lf 972867685371478052) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3293467)) (node (node (lf 10134659209) (lf 1117019163639726134) (lf 10134659209) (lf 10134659209)) (node (lf 1414162721943142426) (lf 1044912086343680012) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 999919527894007962) (lf 999892582073303082) (lf 999919527894007962) (lf 999919527894007962)) (lf 3293521)) (node (node (lf 2080595991) (lf 1080983771564163156) (lf 2080595991) (lf 2080595991)) (node (lf 11953868501719538221060) (lf 8191048005539336503318) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 127008828350631) (lf 8560262132181328658494) (lf 127008828350631) (lf 127008828350631)) (lf 963864887586111532))) (node (node (node (lf 1663115) (lf 1053959969877868630) (lf 1663115) (lf 1663115)) (node (lf 7046897713) (lf 765686707202113544) (lf 7046897713) (lf 7046897713)) (node (lf 1062970472097464460) (lf 8560262112390119358490) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 1941693)) (node (node (lf 1543675923) (lf 1117012565898772524) (lf 1543675923) (lf 1543675923)) (node (lf 3959873587) (lf 7674521151578461880332) (lf 3959873587) (lf 3959873587)) (node (lf 52232775720983) (lf 765703199339659302) (lf 52232775720983) (lf 52232775720983)) (lf 3326251)) (node (node (lf 50031738724379) (lf 1117021362931449914) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953559221) (lf 5903651739295679725588) (lf 12953559221) (lf 12953559221)) (node (lf 14967038159) (lf 122052099375152) (lf 14967038159) (lf 14967038159)) (lf 3440987)) (node (node (lf 1318945) (lf 136355549855846) (lf 1318945) (lf 1318945)) (node (lf 1035941177349128326) (lf 765694403246637078) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1630363545429098538) (lf 7674755370644922777670) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 136351522578484))))) (node (node (node (node (node (lf 155655) (lf 1035927978913873974) (lf 155655) (lf 155655)) (node (lf 12953329823) (lf 6124949611188743929864) (lf 12953329823) (lf 12953329823)) (node (lf 48933166964805) (lf 855766396733620246) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407411765419) (lf 8560262136579375169606) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 80999653353768227677749252) (lf 131956026204250) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 32438613270563) (lf 891787497708060680) (lf 32438613270563) (lf 32438613270563)) (node (lf 6376005711) (lf 765699900804775968) (lf 6376005711) (lf 6376005711)) (lf 1949886)) (node (node (lf 12013707411) (lf 1116992775226048564) (lf 12013707411) (lf 12013707411)) (node (lf 12550856883) (lf 6272586616372495335436) (lf 12550856883) (lf 12550856883)) (node (lf 103367511432038939215151174) (lf 8191120071929467584550) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3375413)) (node (node (lf 120407194837147) (lf 16644571208) (lf 120407194837147) (lf 120407194837147)) (node (lf 12684992669) (lf 7674539170375017906196) (lf 12684992669) (lf 12684992669)) (node (lf 778321) (lf 972881979022753840) (lf 778321) (lf 778321)) (lf 3408225))) (node (node (node (lf 1204363) (lf 136351925231674) (lf 1204363) (lf 1204363)) (node (lf 15235080355) (lf 5682272789415183171592) (lf 15235080355) (lf 15235080355)) (node (lf 48933703852041) (lf 909809593067536406) (lf 48933703852041) (lf 48933703852041)) (lf 15906480301)) (node (node (lf 7527046286980775231620) (lf 16644964491) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1417261) (lf 7305766411889671651336) (lf 1417261) (lf 1417261)) (node (lf 16040714439) (lf 891800691847757856) (lf 16040714439) (lf 16040714439)) (lf 3178765)) (node (node (lf 12147925139) (lf 1117010367412355124) (lf 12147925139) (lf 12147925139)) (node (lf 103366241173652) (lf 738667308461096972) (lf 103366241173652) (lf 103366241173652)) (node (lf 48934106603593) (lf 972868784883171366) (lf 48934106603593) (lf 48934106603593)) (lf 3309887)) (node (node (lf 1279039888305635348) (lf 131957100380266) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 105015911309471) (lf 8781415872393642328084) (lf 105015911309471) (lf 105015911309471)) (node (lf 15504007331) (lf 972881979022753848) (lf 15504007331) (lf 15504007331)) (lf 3506547))) (node (node (node (lf 11074084997) (lf 117657073008712) (lf 11074084997) (lf 11074084997)) (node (lf 1368103) (lf 720650710928326664) (lf 1368103) (lf 1368103)) (node (lf 129207314784459) (lf 720660607338283034) (lf 129207314784459) (lf 129207314784459)) (lf 16040911055)) (node (node (lf 1695883) (lf 136349911416860) (lf 1695883) (lf 1695883)) (node (lf 1062952877763674276) (lf 8560226073697495678984) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 6107603027) (lf 747687701855387684) (lf 6107603027) (lf 6107603027)) (lf 3326229)) (node (node (lf 10256777031044682629126) (lf 1080976072969388086) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015642742935) (lf 76970377740300) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610379350171) (lf 7969903258232626429990) (lf 122610379350171) (lf 122610379350171)) (lf 3162443)) (node (node (lf 121506572181645) (lf 1080980472492359756) (lf 121506572181645) (lf 121506572181645)) (node (lf 5033746499) (lf 1071938082557165588) (lf 5033746499) (lf 5033746499)) (node (lf 108203214782563847118798886) (lf 972891874627551288) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 954848892238331932))) (node (node (node (lf 9740205138888510980100) (lf 963886877818667092) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7046832167) (lf 747672308155727880) (lf 7046832167) (lf 7046832167)) (node (lf 121510062301387) (lf 972862187813339162) (lf 121510062301387) (lf 121510062301387)) (lf 1859795)) (node (node (lf 3288604689) (lf 1116992774689177644) (lf 3288604689) (lf 3288604689)) (node (lf 12819226795) (lf 7453151215494289850380) (lf 12819226795) (lf 12819226795)) (node (lf 1531270608053633044) (lf 909817289648832548) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3522845)) (node (node (lf 10805747849) (lf 131953878171706) (lf 10805747849) (lf 10805747849)) (node (lf 105015911211163) (lf 7969885229540465754124) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832803997) (lf 8781541985277836836906) (lf 14832803997) (lf 14832803997)) (lf 3473749)) (node (node (lf 6375858207) (lf 136355549708372) (lf 6375858207) (lf 6375858207)) (node (lf 47833655337027) (lf 7674566193072293806102) (lf 47833655337027) (lf 47833655337027)) (node (lf 1071983720075411622) (lf 1044943972181000260) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 136350984929291)))) (node (node (node (node (lf 286739) (lf 136351656099851) (lf 286739) (lf 286739)) (node (lf 12953329809) (lf 7969624018563054534664) (lf 12953329809) (lf 12953329809)) (node (lf 57729796874311) (lf 936831191234248726) (lf 57729796874311) (lf 57729796874311)) (node (lf 1071986469458493610) (lf 8781587038866296668234) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 86321394720901) (lf 131956831477862) (lf 86321394720901) (lf 86321394720901)) (node (lf 90068884532267569981440010) (lf 1044909887320358920) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731147) (lf 87965494018080) (lf 7449731147) (lf 7449731147)) (lf 3162371)) (node (node (lf 14161207443) (lf 131954281709620) (lf 14161207443) (lf 14161207443)) (node (lf 12550824083) (lf 7674539165976971395084) (lf 12550824083) (lf 12550824083)) (node (lf 122610110881943) (lf 891803990382477350) (lf 122610110881943) (lf 122610110881943)) (lf 3506485)) (node (node (lf 120407194820755) (lf 963886881375436884) (lf 120407194820755) (lf 120407194820755)) (node (lf 34638576148511) (lf 720657308803399700) (lf 34638576148511) (lf 34638576148511)) (node (lf 729121) (lf 936857579513495600) (lf 729121) (lf 729121)) (lf 3424615))) (node (node (node (lf 1597587) (lf 128655746490474) (lf 1597587) (lf 1597587)) (node (lf 3557072931) (lf 675614714654539784) (lf 3557072931) (lf 3557072931)) (node (lf 99135754527527676485877768) (lf 7674737329858134196246) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1648378493627121710)) (node (node (lf 385031) (lf 1116991674103791644) (lf 385031) (lf 385031)) (node (lf 26941055082509) (lf 891787497708224520) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436448841) (lf 1044923081460056096) (lf 5436448841) (lf 5436448841)) (lf 3293453)) (node (node (lf 10537312389) (lf 1117019163505508404) (lf 10537312389) (lf 10537312389)) (node (lf 1499191) (lf 747674507715854348) (lf 1499191) (lf 1499191)) (node (lf 136903762043093) (lf 855775193229410342) (lf 136903762043093) (lf 136903762043093)) (lf 3195205)) (node (node (lf 88521223397525) (lf 131955086164040) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819292335) (lf 891794094777827348) (lf 12819292335) (lf 12819292335)) (node (lf 15906660517) (lf 114354578554936) (lf 15906660517) (lf 15906660517)) (lf 3219847))) (node (node (node (lf 738671712145571973) (lf 16106717195) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 88859811120685952352403462) (lf 7969714090555602108424) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8043708269824413548682) (lf 6272640667264605274138) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 132507192074449)) (node (node (lf 1433759) (lf 1117009266290098204) (lf 1433759) (lf 1433759)) (node (lf 1062952877763625100) (lf 8781695088973470040072) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14295916739) (lf 7969741127546529169444) (lf 14295916739) (lf 14295916739)) (lf 3277079)) (node (node (lf 12282159251) (lf 1080980471015964726) (lf 12282159251) (lf 12282159251)) (node (lf 104465886920854) (lf 1071933684510490636) (lf 104465886920854) (lf 104465886920854)) (node (lf 122610245066907) (lf 855777391849898026) (lf 122610245066907) (lf 122610245066907)) (lf 3342667)) (node (node (lf 8117414157133615939724) (lf 1117012568046256204) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14161633475) (lf 8191291198819703324692) (lf 14161633475) (lf 14161633475)) (node (lf 128108608643271) (lf 1071975465952673848) (lf 128108608643271) (lf 128108608643271)) (lf 131951864545291))) (node (node (node (lf 106507) (lf 131955623100427) (lf 106507) (lf 106507)) (node (lf 3825606693) (lf 7453232278088559411208) (lf 3825606693) (lf 3825606693)) (node (lf 130305886871693) (lf 972862187813404698) (lf 130305886871693) (lf 130305886871693)) (lf 7986798679)) (node (node (lf 10805715085) (lf 131952938647596) (lf 10805715085) (lf 10805715085)) (node (lf 16040583343) (lf 8559955859918876213260) (lf 16040583343) (lf 16040583343)) (node (lf 120960776315090) (lf 891802890871013412) (lf 120960776315090) (lf 120960776315090)) (lf 3277089)) (node (node (lf 87970997764232) (lf 1080980471284400186) (lf 87970997764232) (lf 87970997764232)) (node (lf 855787295844155546) (lf 8191291194421656813580) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 6376087639) (lf 8560262121186212380714) (lf 6376087639) (lf 6376087639)) (lf 3408215)) (node (node (lf 14966595743) (lf 1117021364810498134) (lf 14966595743) (lf 14966595743)) (node (lf 98531217785703672605851654) (lf 738672806019235862) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16712016103) (lf 999913472794427460) (lf 16712016103) (lf 16712016103)) (lf 98960878764043)))) (node (node (node (node (lf 1106053) (lf 102259413696523) (lf 1106053) (lf 1106053)) (node (lf 2886000675) (lf 6051198663690790535176) (lf 2886000675) (lf 2886000675)) (node (lf 57729259986953) (lf 936831191234314262) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941739) (lf 8781623070961850581072) (lf 1941739) (lf 1941739))) (node (node (lf 112711552868493) (lf 136354877718539) (lf 112711552868493) (lf 112711552868493)) (node (lf 129204227498147) (lf 891787497708126216) (lf 129204227498147) (lf 129204227498147)) (node (lf 14027448523) (lf 1071944679626768416) (lf 14027448523) (lf 14027448523)) (lf 3285391)) (node (node (lf 1220629) (lf 7896125296833490157620) (lf 1220629) (lf 1220629)) (node (lf 1387139475112869924) (lf 720652909414711308) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 122609976533143) (lf 999890383049981990) (lf 122609976533143) (lf 122609976533143)) (lf 3424567)) (node (node (lf 8043618172539944263818) (lf 131955623985236) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115691405487) (lf 8781370836397368541204) (lf 106115691405487) (lf 106115691405487)) (node (lf 7181492323) (lf 936859778536783920) (lf 7181492323) (lf 7181492323)) (lf 3457387))) (node (node (node (lf 1409359877) (lf 16644571271) (lf 1409359877) (lf 1409359877)) (node (lf 99517413499043) (lf 7969669054559328321544) (lf 99517413499043) (lf 99517413499043)) (node (lf 58829979639883) (lf 8781559988681230073878) (lf 58829979639883) (lf 58829979639883)) (lf 132507192090831)) (node (node (lf 81605370723245044590002182) (lf 1080966175619760156) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 103915460059301) (lf 1044909887320522760) (lf 103915460059301) (lf 103915460059301)) (node (lf 131955422773452) (lf 8191246169420499304480) (lf 131955422773452) (lf 131955422773452)) (lf 3244303)) (node (node (lf 14295408773) (lf 1080966177364590646) (lf 14295408773) (lf 14295408773)) (node (lf 34638307581975) (lf 765688905688498188) (lf 34638307581975) (lf 34638307581975)) (node (lf 136354006221012) (lf 891803990382641190) (lf 136354006221012) (lf 136354006221012)) (lf 3162439)) (node (node (lf 86322065875085) (lf 131955757334600) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953567420) (lf 1071938082557001748) (lf 12953567420) (lf 12953567420)) (node (lf 15571108004) (lf 909835981346619448) (lf 15571108004) (lf 15571108004)) (lf 16644104203))) (node (node (node (lf 319495) (lf 954875280517398604) (lf 319495) (lf 319495)) (node (lf 1035927981531652230) (lf 738665109437841416) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1679437) (lf 7969741122048971030554) (lf 1679437) (lf 1679437)) (lf 132507124990160)) (node (node (lf 1187857) (lf 1117012564825030684) (lf 1187857) (lf 1187857)) (node (lf 4228259887) (lf 6051198665889813790732) (lf 4228259887) (lf 4228259887)) (node (lf 14430134419) (lf 7969759141945038684196) (lf 14430134419) (lf 14430134419)) (lf 3195163)) (node (node (lf 14429905047) (lf 1080983769550897206) (lf 14429905047) (lf 14429905047)) (node (lf 34638576050203) (lf 936825693676175372) (lf 34638576050203) (lf 34638576050203)) (node (lf 999920078253867162) (lf 972870983906361386) (lf 999920078253867162) (lf 999920078253867162)) (lf 3178833)) (node (node (lf 2214846487) (lf 136355549642828) (lf 2214846487) (lf 2214846487)) (node (lf 46734412128261) (lf 5903651740395191353366) (lf 46734412128261) (lf 46734412128261)) (node (lf 128108608413863) (lf 7969885257028256448574) (lf 128108608413863) (lf 128108608413863)) (lf 105564660129836))) (node (node (node (lf 1155211) (lf 136353670062164) (lf 1155211) (lf 1155211)) (node (lf 7046897701) (lf 8560036922513145774088) (lf 7046897701) (lf 7046897701)) (node (lf 990906280989769868) (lf 972862187813503002) (lf 990906280989769868) (lf 990906280989769868)) (lf 2040024)) (node (node (lf 14027071633) (lf 1080980470344876076) (lf 14027071633) (lf 14027071633)) (node (lf 3691421747) (lf 675616914483101708) (lf 3691421747) (lf 3691421747)) (node (lf 120960776315028) (lf 7674755351953225105444) (lf 120960776315028) (lf 120960776315028)) (lf 3195179)) (node (node (lf 118757994446984) (lf 1117012566838296634) (lf 118757994446984) (lf 118757994446984)) (node (lf 12685107381) (lf 7305586274501646270484) (lf 12685107381) (lf 12685107381)) (node (lf 122610245099679) (lf 111055640920112) (lf 122610245099679) (lf 122610245099679)) (lf 3277145)) (node (node (lf 12819095703) (lf 1117021365078933594) (lf 12819095703) (lf 12819095703)) (node (lf 127007486173379) (lf 7305658333195195957270) (lf 127007486173379) (lf 127007486173379)) (node (lf 1925227) (lf 1044953867785797700) (lf 1925227) (lf 1925227)) (lf 131953475354635)))) (node (node (node (node (lf 1597573) (lf 1053944576715079738) (lf 1597573) (lf 1597573)) (node (lf 12013838499) (lf 666607516205088776) (lf 12013838499) (lf 12013838499)) (node (lf 57730333745221) (lf 7674701301061115166742) (lf 57730333745221) (lf 57730333745221)) (lf 16175177933)) (node (node (lf 6346382602072256233604) (lf 136355146457194) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8633859947400709554314) (lf 999873890375630856) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13893198023) (lf 1044923081459957792) (lf 13893198023) (lf 13893198023)) (lf 3211529)) (node (node (lf 10182981046450943836164) (lf 7896161325630509187124) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 103915996995749) (lf 7674566187574735667212) (lf 103915996995749) (lf 103915996995749)) (node (lf 999917878962077846) (lf 91264028966950) (lf 999917878962077846) (lf 999917878962077846)) (lf 3473723)) (node (node (lf 18143888236565) (lf 131956026638426) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953575607) (lf 747678905762365460) (lf 12953575607) (lf 12953575607)) (node (lf 1859779) (lf 999917870841004080) (lf 1859779) (lf 1859779)) (lf 3482023))) (node (node (node (lf 2483200005) (lf 116553870278663) (lf 2483200005) (lf 2483200005)) (node (lf 12148121765) (lf 693629113164054536) (lf 12148121765) (lf 12148121765)) (node (lf 113813212455107) (lf 8781623039076013375510) (lf 113813212455107) (lf 113813212455107)) (lf 16175194287)) (node (node (lf 1433745) (lf 918820090991411228) (lf 1433745) (lf 1433745)) (node (lf 130303739125901) (lf 8560181037701221892104) (lf 130303739125901) (lf 130303739125901)) (node (lf 131955422773392) (lf 8191291205416773091360) (lf 131955422773392) (lf 131955422773392)) (lf 3178773)) (node (node (lf 7822230220957683957892) (lf 136352328237110) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93696104730988573316399126) (lf 7969759128750899150860) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1558297154224275482) (lf 7674737338654227218470) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3293511)) (node (node (lf 88521223348365) (lf 136354877718600) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953551008) (lf 972858889278521364) (lf 12953551008) (lf 12953551008)) (node (lf 57731273252903) (lf 1071965570347876408) (lf 57731273252903) (lf 57731273252903)) (lf 819740903416971292))) (node (node (node (lf 1368199) (lf 131955086680140) (lf 1368199) (lf 1368199)) (node (lf 2617548809) (lf 7969732104954111623176) (lf 2617548809) (lf 2617548809)) (node (lf 44535388872717) (lf 7674611231267590848538) (lf 44535388872717) (lf 44535388872717)) (lf 811091)) (node (node (lf 5435957261) (lf 1117021360918183964) (lf 5435957261) (lf 5435957261)) (node (lf 4228243495) (lf 666609714423037964) (lf 4228243495) (lf 4228243495)) (node (lf 1744981) (lf 1044925280483147812) (lf 1744981) (lf 1744981)) (lf 3326235)) (node (node (lf 14563860629) (lf 1080992565644050486) (lf 14563860629) (lf 14563860629)) (node (lf 105016045559979) (lf 936825693676273676) (lf 105016045559979) (lf 105016045559979)) (node (lf 14832853205) (lf 1044928579018096682) (lf 14832853205) (lf 14832853205)) (lf 3342673)) (node (node (lf 4228112411) (lf 1117012568583127124) (lf 4228112411) (lf 4228112411)) (node (lf 11953868503918561476612) (lf 720658406972850198) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 131407143297191) (lf 8781623061066245931070) (lf 131407143297191) (lf 131407143297191)) (lf 981879286095626284))) (node (node (node (lf 1155085) (lf 131955757736022) (lf 1155085) (lf 1155085)) (node (lf 7046832137) (lf 7674611221371986198536) (lf 7046832137) (lf 7046832137)) (node (lf 1062970472298815628) (lf 747685502295261216) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 1810621)) (node (node (lf 1812111379) (lf 1117019162968637484) (lf 1812111379) (lf 1812111379)) (node (lf 12282405043) (lf 7969669056758351577100) (lf 12282405043) (lf 12282405043)) (node (lf 48934106488855) (lf 765703199876530214) (lf 48934106488855) (lf 48934106488855)) (lf 3391789)) (node (node (lf 85231410240267290920763402) (lf 136355549495354) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953559213) (lf 6125012668180596998164) (lf 12953559213) (lf 12953559213)) (node (lf 14967038111) (lf 127550328602672) (lf 14967038111) (lf 14967038111)) (lf 3473755)) (node (node (lf 2214830097) (lf 136355549888618) (lf 2214830097) (lf 2214830097)) (node (lf 1035945575395639430) (lf 7305676347593705472022) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1630363545428901930) (lf 8191264204709729747014) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 100064618414134))))))
set_option maxRecDepth 524288 in
private def p29493 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e7c3cb47918f3e1e423a9c79f0ea51d163cf87448d2b1ecc34a47938f661e4a394c7290f391d7e394875e8e6b1ca439a47858f0a1e6a3bbc7990eed1bbe3cc86ee8d231ebc348472f8f5e1cba332c7a70cc91a563d08664802b1a5400a46938d260052348c69100291a3e34780149ebb0b9c31a839b05493d460ea8f509d6f0ddc75b4eaf86ee3aba746c07b1d193a1e03d8e869d1301ec7444e7780f639da71dc0611c753d6e07b8e46889f01f422740a780ee029a051c0770145094602f825088a301f4228425980be096212ac05f04a9094e02f825284af017c12b42a580f60a9214ec07b05390a7e03d829e854301ec1504e2d80f638b2151c07b05450ff603083fc82b301740ac40a180ee028204fc077013d029603b80a49c4b01e4712419580f206520c9c0790325066603c819887ff01841ff440180c210021fdc06107f539661e48e589eb303d477a4e2180be38827abc2c10d013d561778f069ea7167c1e94f5180e203fc0cf817e9e9f16a40194f4d8c321a027a5c2b30e1a1c063cf87009e930dfc16341cb8c461a020e4c1cb0cfe072278cc627058d1b3637c87a90d9a3c627a3c04301da390a78cc1df00ae0cdc78c440380c2100a393c7850e4d2a261318a889e8b19fc1db4a8984d22a223a7c7290e9d1b563d686d4828b03f40a24e2f829e045235cc07b1c5d01ae021806a816f1ae405b4f43804600740354f418936035279fcefd01151b163cc86c49e7b10442584f3b8e6e1a7279cc6d70e711e363d1878c9e5f0f1c79747498f5e1d22229c07d08a5001602980048e0b02dc3828146800b019c00283ec88ab01f422a4f3783be01c408083371e013cd601a808a8eaf1d5c25846bd8d7a02da799c053028d3cc60a9834a9e5f17e421e46b38d6602da3d1c7b10f461992796c0530072108c0334f2b9db21b62772c015016e3b9434846fb8f0a1bea774c07b1dd13ca606984be8e631ea43984f27843a0b2a3a0c7290e813c9639387850db93bf677e80b69e47087412246b58d6a02da773c357016e3b9c0bf4f21806e014c070819f00ce1b0408e4f1f8436091278ec05301b2021c0338f1b8d421aaa78cc10102890a2e1ab828a9e2f13242b7853e9e2b01cc145471b8f621c6a789c6fb0f0a1aba788c52102c61462787c15b07711dee3d8877a8d771aec05b47638f621d8a786c2f906313c2e17c835a9e130be418b41bf877e03bc0df46c18d821ebc34f4f07893a035277dc0ed1df53bfe0be82f91dfd1bd63d686f48de31ea43784f058dda1a863d486a09e07067c1004f0180aa02dc382814c9dff0c5c758835a8e331ecc38c46a98f5e1aa237bc7af0ded3bf635987ad0d4d3bee03b8043013d1ade35b80b69df302dc1f786b70e771ea439d4ef7878e140c1f9469780aa1a5a77ac0471c851a6634c80b69de7040434b4ef180aa0512777c07d1ddb125c06a4eeb8e0a02da34bc697016d3b663d486cc8e0b1b343d486b68d2f1a5c35c46998d760bce17986990e0906fe03b81bf1db11b263d686c89db702dc76d869c8db71e6436d46cf84160efa34bc6970d9e051236bc7af0dad3ba610e82a48e6f1eb439b4ee78dae3b963d786b49dc701cc16980e71dc3080405b8edb0dd1065e03c81968de71b3c3cc86f29dbf1ebc3604edd80f63b7272bc07d1cad3b7617382a0833701e4085819a9db71eb43594ed98092027a76bc05f05d6086c1284ed580be0bac10d82529da7007c01882449da301e40cd4ecf8c761a1a766c15706120d2a758ceb10e313b2e29786769d930894113866c9d8f055c1a64ec5812a11fa761c17d034d1c263d887089d8303dc1084ebf8cde0fac2834ebd85fe0c9a75dc22100653ae61bd81311d6d1c4e3d987129d6f0c041934eb5899614c4759c567026613c2758c7b30e0d3abe1808ead82720c9a755c4c709c93aa62b086809d4f0bdc12683388f4b1e943324ea5896a195a751c6e30ecb1eac3b247798ef21ecc3704ea18a7e3a7e1ad8e9d8f021e2c3904e9b8f661de234dc507086a1dc429e869b0ef93a6629f8e978cca1df43d587a49d2b141c749c7610edb1ecc3b64e9186da0dbc186829e9d1f1b8c385c7ab0e153a3611582e9053d3a2e1c086809d130b9c14e4e8785ca0a7a742c5651d07188c23a44c18c3215842238474896f12dc06084c09d03149c73fc4c509c539f610f821d06e139ee1b683711cf301ec10e82e7053d39de10e82b7053939d61cd836c9c830f247204e7380fa127c1e484549ce339c4561840f157539c67348ac708262ae2737c37906e139b625281f90a2e1602392c7ad0e4939ae1bf86809cd310942068abe9ccf14747274e658e7a398e3cc86ce9cc30ff472fc5cf0cd939761bb83010649396e06380cd0065088610f82210cd93966030849f07f5395e25084549cab12a406a4e538cce146a728c49b1c9f07bc2c04e4d91f60de44b94e4b817603241084e4991da0de44b24e47893612fa722c0cf0421390e02d806a846f049c11b80329c8301f424f844e9c7f126425f4e3d80b603d40354e3b89320fea71cc4d509ae19ac1928e37848608ec0194e358c4e15a4719c3870d0138c62b486809c5f0ba41504e2d84460a72715c4350bfd38a633581f103e60d2a713c4350a85389608981949c47133c26880329c43088c17282589c3f15bc70ec4c90a79386e4ce8529130d) (ReplayFast.packedGroup 6 0x428e84387d4a143009c061909b02b1427e843888c9a130934684509d8512318284dc07d00f242127c7c07d00f63e3a84cc50f0d11425e38d8714a12b0df41df4f1b897e11ea6acc03500ce3c6c3cc479f87020ee610583b887af424c1eb83810f3d0f5e849908d07ae082c3cfc67710750f5e01380c32126056475a819d00ee01e40e481cf022e04c40ae85690ac619dc431888d102221dc3fe8353098e01f403b807b1e1a1c3c3b484e707aa0f5c7b9889f086a2d5454c8d5905121e7a849c07700f2057c0b181c8a12306940cf8b0ea11f19fc1df508d8186009c0ac9087104d422e31a8656a113068c59050878a6619da842c4d30aea1572841c0c301720842840c2e50446094a83fc4cb09dd41f6114822b0cd941ee03982d30d7541e610d8252a0ef0404382507588a21154839c561206141c603a848d0d6541be13f90631a5537d66fa85830b1a32b26facdf50b1232aa836c1f306ce064a835c1ed01a941a60f780d4a0cf129c2005065843a0a72831d063151e09a468c506384fa098c13d8a769ff3134c7fc5061a0aa035403c8370a0bf116c22c8ae29e773cec1f646138c261864227505d894e1a1282dc50d079a1a142ec83fca0b314ec21c4f1385563c4a78ac427083a30aa789c0871e263c5282bc5f908753cf60208f3ca0ab01ec17380d48d83108427086c100cd414e08883650aea3b42828c0fd02022b4a360c6c1023d11ce23980a30c4212f2382c0550e093cae0ee817f1e56051a827c5a50cd941361bf86272097025c16550498b72188c31280a6a08f0b4c10a82a90519411606980c11e873d0c129504383e2042c0ac50418a1a40fe2528400a053127c8144eeb83ae3bac0a5503d85fe0e14193503b83e60d9c17383b2a0730d9c7445037872a0c1c1b55035898a1494272503382620c9a818c4d30aad40be0828192a05b1334277502b8c2a1a02814c3c907f9409e30e8658a04b03c405150238cd216e2810c5f30b65407e2af84cd09e140761808370a037133427a5019847e0caa80bc1570a41405626584f2a0271d9427450118cce16ca807c4cb09e140361be8680a0170bfc194500986fa0c9a803ceb11e1940160ab834aa0070a6473750018b3a182a7ffc561088e15527fec5631ff13fee0ab85310a353fe60c585569fef0f6c39787589feb16842cf80329fe713342aa4ff186f21a027f7c63f01a93fb608d81aa9fd70d843404fe9853218327f3c29906d5225e17c835c9123225c4488fe58be619d27f1c21d053d3f863108e6a9fbf131c2a14fdd80ee03bc06a4fdb803609127ecc67d0cfe11d27ebc5610ab51e363c685c69eef08047bb80869fab0d5c1c94fd38d521ce25a2c2d905c62d126edcd9d05ae376a7e8c1ef01ee3d020a6c0550a061e94732814c9f9f00ec02a80db1f9605147e6c6c90d4d3f2e0d280869f93168c3054fc781ba117401e808a9f8b037422e803d0f5d3f0e01c840b07de3cee79d80669f833f046c884211b113f0620584151b193efe02180a09f7b07c408581929f77189c23e4fb98a9e38927dbc3331de13ed6088830103253ece0f183371de13ec606f803d08be022a7b9c6171ee53ebe0c98197022615527a7c0d3097537fe2d58f4e9bfb37fc24384911bf937fe70684851bfd3eb62b386809f570f341e5866c9dcf01cc16d8ee69f5312641fe4fa78f161df429e4fa58c7a1a127d1c4c70a793e8617f83249f3f01740fb80d49f3b00d420e845f00ce3e6e78d80889f3318643084f978c861a127cac0191c853e4e2ce85b29f2318547c7c6350c1d3e360228e429f170d5c1c84f8981a612e27c3c1fb07653e161ab81df02fd3e0e1c3862105990e661cc80d49f03187c7184f7f83f639527bec3c307d93dee30f86809ef3040c0ac4f5583ee01747aa4f778d521baa7bac3430cd939561778e549ee716743084f71810e04747b7c6c30d553db636a81809ed7115c25c4f698b5a19b27b3c2f906b13d9622f80888de7051c379824e802b051c73180149ec319447b04f63893212e27b0c0ef097d194632886809ebf03c40e3847101413d5e281814c9e7f1acc3ab4f3d89c2047a317c7850c5d3cde27c85809e6b15943404e6981c6109c7344f33864e0912797c3b305de1a12164c3c307dd0b16164867d05893c860e0809e8eeb1dd43324f1d83aa3bde35686ef040139c60e081c30d010b0e1618f569cd312242584e618e261c1a3d9c0f709711ec626383d509c51ebe0378f3e8f5b018473047ab81d63cf211bc135046d0a2e039828a8f5301d479747a785be3cda3d2c48d1ded1e8607f8f208f3f01bc78e479d8bd239c20a2c1d7028901ae02d806a8f37075c799479980de3cd23c7c4271cd1019e029806682ff01c40bf408b80de022a046c06f01190a36039828c830301c40c0418380e2060a1f7c05907dd021e0378086887701d421d43ed80b20fb21f9c05907e50fc602c83f0849f015c127414d80aa05320a3c055028d052602a8148829701540a5443980ea10e2044c06f01110a3e039828e887b01d421e478b8f561e923b8c7ab0f1d1d1e3d587708e2f1eac38b46ff8f621bfa349c7a90d251b0e3d486c28d671eb4359468f8f5a1a3a395c7ad0e8d1c8e39587228e231cac38847038e561c0a373c72b0dcd1e263c587888f031e2c3c047758f161dd23b4c78b0ed11b963c586e48f2f)) (q (ReplayFast.packedGroup 6 0xbfc1a648058a6619d440286850fb6372402f90991a9542b62058a76905318942dd45e580c2017c2cd85e4900b033405d880510523f9425f805b153609946bc50a380c2016c54b82651ae920a633a80cd0176017c4148d24900b19d406680bb100a20a62f984be900f09a454348058cea201c3438d33100a0e7c84c88288eeb19bc3ba8ebe905320a402f805b14e2018469fd0ad1a7d34ce69990a2a15b102c69c50a380be016c689ca7104f6344a699c05d00b60cd41348a34900f19d402f805d0d060d3c6998805900a201c84cc05b04c609a454548078ffe018402f8d3f07d617bc4034d3380be426419983351a65426602f805d17f60cc460f47db819a02ec3ed503780be01741cf834e9e67007412840058d461cf420880049e270a9414f83071dc30de41b64e9f8786101c1f64e99803e009401580311c4613ca6dfc7310e9536d672d83fc9ac3129c1fe4c958bae41e2642cc9504ca321268bc1d91dc11bee16c80dd0d6d1b762a78ed08db73b24128417f86ae0aac36d817f0002003c68b46db8dba1b6c37d86ad0516000c0434d5d86f638c268dc53b0305345e1698f129a0f0f44336462d8aa23902178c0590b8601d42fc821705e20a3437e87290c590bc61788cc9a15a18b263ac04d0b71317e3368c5d8946180c1e884508eff1e5c3bf4c598f261c1a627c375206d304e02f825300520352600c2fd02fa3a623bcc53f0ef206a25eec3750d012f6631d8684967b132c336465d82ae2cc232dc65b0cba4262599c39f0d112cc6269855520521482580c1ed20a9221e32f84e490fb19f433d81cf039a0124051487b888e11f2438c59d05261832435c305025a0caa433cdb51546102c6df4843908602023c6c5970f1921665348d1f08163482421c37f00ee01ec31282ca904333fc69185f91a59202e03b807b0c4a08fc16647dd8a6a19da3e4c08121662082040c081104e020433a85f310410a162fc8d1a81070ccc664408180fa01dc03d80810fd2020c1eb888d050a218c3e4889f051210d459d80850faa0e042b390a30d011f260408f8f114d0a162b2807d00ee229c30f847c81070204453808110ee020c42187e910160cec03e80770c3e0a1423d85610ad222343ea817d0f920bf403d80790512317c62e8bd90b0e0ccc75042858c3e21dc42187e900fa01ec42a852b0fba3dcc44f828500fa01dc00c802909ca045c23e85b30b7619fc3348f32850b0a2417e87670ec21e5c38c828506b2211e1c58686850b18a41448284908701f403c84c3098e3f5c44647dd8fd2031403e807b0052193c307889f0512094405c801900f6390c2f68899049a33fc67e827b14c9020e040880b0676020a3e4cf8f113d0a1e1be8324850b17f42cb863b1131020e4318877018e031405c802910aa12e412884af07aa34e461483351b5d02063e3884301020a1c405833b050a0f5c76580830f910a160408285210e1f22142c84301020a1c405833b050a421c041c0c7018601e443d858101050a16143833b00ee421c3ee88670cea211c1428859010a0f5443542858ac20a12435caf716a20cd459848438102031c05c807d00ee01e42b6886b07ae421c2ac88430fba1f24433856109722164423808507aa12bc5af486b8102202c19d87c710d6421c03e807b1ee621f2435c86b10e2421c3ee4871850e01ec03c8289210e1f240be8c4f18ba0cd45ec486ba10e21ea42bd05b0a4121463258684908701f403c85630ab11f8e3f18afd08b22bda3f1c45b08ba30a2040c0810f8f0e0436740818cee14d4040408382fa31c45ee833518b1020619d880b0102020c33a828709f2031c06185810f8e15bc2f988868fbf031c05c87db8c9e12fa3e3c33b00ee01ec3dd87db0f8e341c1558d168fb701ec60082ab18251f1e03d83351aba0aac6be47bb96b62c0419a8b32850f03140148250810713e406380c30b020bf403c87bb0fb61f7c0be84c70ade31c429f8bdd06663a7a040c33b07ae19d404187e30cea0a1406380b900fa01dc03d84b901021f1c42b8843010a12bc59e828910d502060408285818e02e403e80770c4617cc78d40838ac20f5c33a833b0fc602042f98870810302042f9885e810313e406380b900ee01b4015807b00f20fec25c80810be62142040c3d5095e31d46148d611bc22d7c0ee810100aa0a1414383e707d2020c0408ee48fc717cc3f1480b90223f944054f8f8c2a3e3a85dc07d00f63dca85cc6650ed2138a85bc7690cc942d630e868090d73dcc4354b8d8ad211ea5c0cb8d1702068456f50b386fe42a603b807b215142c617b8318a15f18c4856c7850d7542ae21a85fa87af01f403c855f07ad428e30e88a6a1331394846c3190e2f1c443b543d7899a156a19dc0c3211a0f5c84c802702b2426c84387d51022223417e817d06b61c843c0833b0cb619c429f88990ada1a1419fc63b114d0cee84680c3004e0564851908710220bf40a0909907ae1f5484d888d02fa0d6c38e8717067e0cec1a980c3004e056484387fd06fa01e41318269077e058451e50a3804e030c84f8158a14317cc33c5099804e030c0ac9099213f421c41d50998716009c061815921324234061802702b2428484f83d7214605f41c586770d0e229c314881105fa01dc03d8ecf0c6a226444f8597214e1fa41bf90a98c420b2a853c28906ba17f4852c7970e3d) (ReplayFast.packedGroup 6 0x28be1738a2e90170e0c4054e8d826240f2716c1f51f71226e3028e8c90bb0b9471647038c2e1c0a427c3670d111f860c585588f2701c403988968e071c0c30e889a8e071874381475589520ba406a47518b86179c448470390ba18943f0807500de01cc452884f0ea21d543c987030c020acc2ca8597045a22442f785b6909f01d40378463095e213a42ec61d0c46217288ec3070691446e44891198bde19d288bc39b0d0d44561cf8686a2270ddc1b5511186da0dcc1bc8e8c9e4303bc790510f84360952309c6130c194436335834c9e3f011c78f510b86020ddc1b651099ef205e2883c0f10149441625182e90c0e192a875c4d30aea1462844c57520613136026813e836706cc8448c4ca1cf104487f50e18b3617823ced0e10f391e3e8708ac70f1e2b2a870d0eb21c11b7608986dc9cab016c0768e549f7f03b47df50e3899a155a869c5a7006543261e28459087142662e98d609d0f088c7435077870642627d9c6190b5211143054f7785320b1a7b0c56903a1392e2028ac4962306c40504a95898e138a549c5390b0129d62a88194945f0d7c73b4a1383ae039c382488f848a16e243fc1a50383036c7bb41b3834a067c58840518cd60d4200bc05b21a6005c54d884510fd005e86980170da21e1443f805b21c6017c53480610fb6223c433849314e9005e06680bb097221fc02d806121a6438c87387db10ce124c06680bb097e2a0402f8a69111e0174517801701fa3ecc5498a950082032402884570382282c0378a1301ba119c32883b503660844359819d0d4e02220e0c471019a3d840e083b51c95284e43f805b21a62a64245807508ae005c54a80410786438c02e8a2f01fa017c53480cd0176014403f9077219211f425f867f111e284c5408a3f01ba077435a507780be016c53480cb00a2008c3a486a920ee10ec53e85f7053e0a9c04580dd1501440e0f28503028d44061328d42a1ff43fc20e84231c0943fe6f084291bcd439e00b811700ba016c0b74a13942619427afc1a51ebd41de03982170d213d7e06d808894771b0c36c47b78076036c51d42f18b660af633384f4802f033405d90e7097e12e486987b700c2017c02e805b00a2005c50e8a9714d228bc54a849121c6079428183c30fb6223c4338a810b860fcc3a090ff14163d7c2358651153241dc17882bd14f9439e869806100b6439c54b50ff80de0b5406e86bca1fb101451a486d881e21b287dc76b0e220c7287cc66b0a4143de1328d7aa1eb104c20f8aaea1e710446e350f1884e36e2877d0ef1bc610ac6f350ef8842108c70350ed8816105c20a8df6a1d7105420884171c2943a655f8407156d41de05d801720ed439e4228a9aa1cb17b425f50e39542102454a50e1a1c2109c2148e06a1c338042158e048f6f016c86987b71439433639e873b1cc61adc00481468f6f434c030805b152e050c86687b690db102455847b7828621b486990e100b62a6c8718aa11502039c02f8a690fb62a8c2e18493111e017451781d700a21edc85750e3819a02ec02d90d310da2a6c25f805f14d2050c2df85e51129438602d8a9d02d2291a547c6670a3929de5478a76a1bf17d42cd85b8a1bb099466e50cd8a46433286dc6271cd54336295852910e6433444050d9881636ba869c87f0816017c68f82651ae5428e69582651afd41de0e2809e90ff018402f887e9477069451d4b0d961a31240d18b1c961b06940cf8b0c942715845094f6f8aca13d22f2c5ed0bc93a4e223860a9a970cdc16f8eea9a6f0f1c21c4a758b8618c250ac1dd20ed284e0648021032a35747684a05827e05ba501ca03142a28040d08a129407280c50281a31471280e0d2819f140528ee0448f6f023d06ce02d805d145e07740eb8a3f148e06cc725488f85aa2a02436c06100be21b443fd0a31a4121b602d8411108b101454a48418a0a2a5a0a1c1431fca20c20a1c6770a6a050c33a48158c3a16ca0a1c5f302862132402c03900ce1e8e1ed872f0d3d050e2f985ef0286045c33b853310da19dc29187a28fdb131475f47c586fe0efa3dac6410bcd050e0a186770a461ed42f785f30a6621b43d1c88f10fe131475f8e932069050e51d814304d21e8c3dac5f310991e8e402806100be1706208841d1a6d050e51d90d902851416208841d1b55050e02d805d02de082c33b8533006e2014072806100be01445f98d211a52121420887b51082019c42287c5206e1a84262850502361ffc3f6814306fa0c9c75b86b705ea19a440a838d1a3a0ce434187150bce34b43d185c1109528ee33b80c900ba016c86d88410a6605bc10587c502361fb46a5837d064e0cb47da90d3019a032405d805f00b6005c53a8a3b0b02068c50380a1013e1584161500d8ac2403286dc05f00b6436c86c8a6aa1b72014030805f00b6101453690d9a06e434a510c411083a2f0250fca21080a287a86bc75f096143563128680a1a717bc2f98809049a223a7e1c3c31f85434612d825f1519433e5618d4904ca366a866c06100ba132c28e50cb8e5e0f62402c8050ced3aa606680bb09723aa4864c0cd017612fc30f84b8951f096c54750c786ee1a02718c3851c6129165218267148931fe136827f18fd43161cd90c386ea0eea860c5630d012ed65da8a1b04da2e7285fc7171e1942f6132825f19b14266312823f20460c926a5c05f00ba))) (q (q (ReplayFast.packedGroup 6 0x165c8e651e1a38e26a28efc4c712c225148ec84e2a3bb471c4c64e919fd60dec4f390b5133221dc1cd81b59d2206d41dd51cd886a1e2c3be91cca333131c21a85c58a5611861ea84af08c1138e1ea84af086a118627184610a2b1d4c3b3418586f6469c8cc91a5030a14542e289aaa3b7131c29f489b82ae0d4228ac3a9060e45a4343863d1136160428a866c9ff315d47fc51d98a5625128ebc6690b42465a8eac9150a56248a8e8c353127d3c6e03b807d0172031c78d511fa23e47428e9d1c306d543de69390f7153947464ed8529136946b61cd91430d0e12a42c080c3235925062508940a39b473429e4e0d886a38328e7c36d06de01ec8e151cd8ada450a8e5c07900f60dba8e4c4a91c9d471e1bd83b987360ee28e2c0c10b01470e186830f006547061b7807b1d2146f61c58688a27b44f423e519d88fa03c425f4feb8ace46742668feaa33b159c8ce8feaa35b07d48d6519da3820dec2b390b5237a0e6c8ce51c186f6159c85a9143233b46744d551bd899646f2748c39b1d220dbc8dfc2e90d0d466618383a923320d428dec66b06da07d48ddc58109521a1a8dcc0d30b0146de1b5889b0cd946d618685a10cd946762b3919c9de7015477951b38bde19e2706c4af1c1946c610683ba98bb04cc62e431784660c5a8bfc5b322fe16ea8d7c4a707f546b606781fb1d2146ae3118d5ca3530884122517b860e0dec8bd836aa33b14d48ce51a7860e0ea41b651a5860e0ea41b551a38c4616e28d0c507233f1d1c3be4def8092027a562cdef1c06102c562519d826613da8cdc6211fe1169e2d3866ca3333a1c1b5519786e20db4173829ea32b187c2b28bdca023159c7f5c13309e9260e1838b3c8a933fac80885490c3e15947f889828827109420f84131bc145ce30e91729fd715242af861d099a155c7f58688a32718742cd85ed0b6546462af84cd231f013427a488f8c3a223a8c6c3070cd9264e4c9829ea31718748c3ce3308a544de3108656909f0c1c1b945498a92213a846c4c513d5213e4c1884f2119260e30e89829d8b15a4762484f8c3e213a846c54920233e942294c5d841607424c9c5a1226d260e4478e3308a92536016829e9297128c329494189461a122a4c5490cf6187c3448fa50d0a114462e83cf0aae0d943364771a11a13a22e2c307189e0e5474383488a9315242b091430d0a18a48088681230e26548b48bd908661dc44c98983131e165c33885c48ee310cc4a6894b1282165c33785c587d617ec3ca87710b8946261f585c58bd61712808c549228640447f289a8a02315848a1843320221a048c386850c5245a45ec8fe5127e269417b85970ce217ec3ca878b098a2672808c5610d02450c48885f30d120d848088556a30f42248c2c3610d11460e12683eb1a1d460617b8316a2ff19a473d517d8a6619e28bdce87223945e60ab851aa2ef17c433a45498a9245ca8bac353062d45ce447916ca2e3012c053516f898a1392447c031003e223a825c375060e0e541b6488f87a2223a810c04b014115261bc854920961a042a583710cd24082825d16f20961a248b491430716244445e8bd9023624fc4d282f70ce209341a98e6186723984858516fa28626622a4c84f06f215228b6ce3308a145ae2cd85ed0b6938ce24b8e32a25f125c2284c5f823644ba2a4c6890d021a141b1854918bd45a61d48688910f1da44435159895e1182898c3c9093e1142825c5631fe1213e427913122b21a241bc807d07560eb47d2904b01a9459e1bf83baa2cb193c34251639d4640d28b0c565092e13bc26784cd08a9452e05f80c1229545360608454a27b115424b847e909f213c89e914ca2bf3a741ae4d07879e341a8acc02522b145760ad851ea2b713540194203840603528acc0cd08a9455e2cd85e6a2ab1dfc2a1515388aa45461e885b2a29f08ac10e85b4a29b1a2434282e70946452e152803108a945261a5914783e2042c0ca514581ee12fa8a1c39b0d1145061a9893c9afb35e464585891af944f634284a308aa0f3c1e8913ca27f00cc187879d89ae19b23c7c79d0f1d44f6336913b86c61a2289cc0eb1e7d44d60f483ba9c67128c32b484f909e15847195109a21205da758c8971d623c22427c84f226918063c587950c0144de10e85b8a26b15842ab86670d020adc2dc5133819600ca898c5611fe144be38890b0a25b09042dc512b91c2046c4f3512383d20352775c0551dd543ee29589c2a0df43ec274484f909e448c83751299c8605ba893c2e90ca9449611182e50549448e05f80bd054a00b40c9506f888241ba890c105027d447e29585251371444e0f48210a0df01f434482e720da07cc01080d482ff0b5c0bf4ee780c641ba642c1df1dcd0016072800498ff31fc64246fb80de1bea83fc53120fd44460fd9052829b07940a64fd585b63f523d5c4890f5543be3349110a1cf12ac8734e5580ee39527bbc61b1eed42f613490bc90db105c43650eda1da43ba68dc1e11a3521ee2b0887a9ecb037c7b24f2b82023caa7e5c03b1f953ede0f18fb69f3b037c7ce428b85b60a2a3d4c48b0f511e9602c87a48fc3158c3f050c98906432281ec1f514e93d7e01d8f5e90e3186c4384ead86fa3ab2819c38520653fe62b18ff89d8307bc760414580aa05123ccc0d90f3139d61ba8e74a0030c048894fb98c2e400236ec1f50db9) (ReplayFast.packedGroup 6 0x8ac30552d3821640f2360c0370d814b461da86809eaf07947ab52cf8786101c27083d8a59b3d7c7e68144a59703d491345cd81e2125c23580a1003e113a280c59d0c190cf62e6850106794b2631a8654a1c718d430647638abe438a2e5c24d0b951d0e3b187428d2b1a5478652c7a1621a5638b90348a03140434a52c582fa3c5a782c0e104023c1403352c3881637c2745c5671d154b06030805d257f134c2ba8520a57b34842818d28a57719a41a652b985f21a5295bc6351f714ad631086549fcf0de47f352b3857a16e27f4c61b1fd14ac6174907d1e254abe2ef8ddc9fab077c7ea4dfd8ada37f2907c09d241d49d6313912c9cab07ec72a4f7786f23dda43dc61910f53f2e06d8fcaa19b189493a502d8abe40b26a5c0571a9511e602a90cc88ef11e433d84769e77075c9264005883a00e40334001800a1044731879b0022000479d4a1580e22852956c0471d754aae34282ef0d114aa63248686a54f0fac6dd52a582363c32951c3830d014a861df867d0cad4a7e0ac8305064d3c1e07b8f069c4f1a1c1748e2706de04440ca4fef8c7a3fba94ec3b725370e8c1d080d4a5331274342529781260b3a94ac60d10ba179a949cd7b19d6096c693529180ee01f423e5237a1da2acc91b8acaa51f40a47d48474a51b37342818dbaa517123429d8d36a51348a43ce5287829e0d32942c66b06954a0e07680a2a503167c2d9527f82da07420bfc0dd02fd44ce0629132a4fb1b5c34f527b807607640e05279892e12e293bc4cd09a23b42911c209244549d62d082390b69453e8a782a49f030e1c7c052738b42335a0c4c0330312473a938c4d507a549be1228ec784363b1a827c2ff209d49b631c8656a4d701341225269851248cc62ccc590bf908d611a8f08a4cf133c27a526580f201ec1b85263825e013a59ccd4d19a60abc59c4cdd9ab635ec1558b5899af18742dc4b3f83f60db2595cb2b1aae2d2c1568cdc96572cac15482af167d2cae59582ab19ad4986269866ca4bf223c22a525d911e114292dd2170a3149661448358a3cf02f48f34f65807a3d9292bc21d0545495633485b2a4a702fc06992518972195a8fec1f31da13f6e1448eb09b3300b47ed4d4793d647f44f74ac19a8e2b041328d98a49f167c2dc524d81fa051a6fec48d1bf9492e16383bb24930b9c152522fa45e239291fc3cf089d479691f879d23c9491e0ab8ec7248b0d2c921c2eb04a53c9607f8f851e4a3f52920c4a507f948fe17f866ca47b110c23a523b85120aca91cca8b1b16102c6c7523788122aea8f8ce910ab542368f8908d13bd061e0c38556a46b48a43364d098bd63422851c03700cd295e8518a56a46708cc7845231869a043c336522f92160a24499522d837a1a02915c303060a00ca914c30924514836478852b11f142f6269920ca147428c85e5229861600ca913c49b097135be6b786589bbb0bb41294d6f8972127432a4c7d9ade37741ab8c7ca44b349c675825f1539488e0b18b01069d428e138825b14d12a868518aa0a443135c185866ca2f3055c8bc851f09aa0ff290fc15302e148760b581c8a437055c1a752198cd60d2290bd0170a6d47668ec8950a42b261c2958998a17b342c85e8a80a0c70c44336426ba0c60a0413e826b14cd484e08381090cd9484630d8680840708241015209a412342c1368a80a41f15a47dd520d8ac61552902c4af2409482e26d8556a413099c13f8a68a40f246c2578912a40b0f542958deca40709346924399a3a224421cbc397073148061c391ff81260b2a614c4690d0130966148a310822309252bca57198e099466c51fd886a27328fdc01710a547e61d48ecea3ef0ea434351f5875647ce31f8686a3e3131c26489da9c4f0eac8df836a8eff1dfc71351ef8b2e17f2869c5fb0efe15022d2c66d0b4a434a2d3c5a7006547b62b684330a7947ae30f847ea39b1cac35351c18c3e3572273c71709cd19968e687068a2b19cc17b866488cb145423251ad8a6a19e28bdc49b0b0145ae8dd86889fd70bdc339878a9d7309342e34deb8d0e269e2548688932b12842c049918946341c22a498f8efe17ea4c4c03109b924ee7d58402921b0f546f68deb08b62d822e2c3d50ee111862be8684830b3ae40c2837b08c245fc0c589a688c3171475c818522f646ac7f5837b121a265c4c48995127645ac30e85f305ee264433c84610a66263a230c4c90ce611822e2ceb9030a3f942e250b98cde262e26290b88b8b171475c818523560dec4c589a7a10e46b24c5c9a7131647ac4cf45c59d7206148bd91ab06f6062c2b1916b22fe42244d3898b127a266c48782f70a4a1314339898507aa171485c84330b2e156c4d1866b0bde47028f5d199130914263398508a3d304c419551e781a212e28f2c4d51c6d478e2c0868a908f18a442351df8942114a8eec4d50cd9475e76f8738a39b3a6c29f517585ee08cc8ba51bd8ada46f28e0d1d71cf616da8bdc3a922f506161bd8185031645ac4d5917f873647028b5c56306f642d2748c4a108a1138e1ea8e8088c345fc2d9817b0b2a3a5c71343b98c3a45aa0dac61d0b7506168d58feb030a4754491891d122a24ac49984c709c506160c291ab06f63a441dc89a1111a27e41cd81b521690ee61bd91dd23be118429583b9130d118617b84c723c210d42308987138a0e6c76789bf0ce2)) (q (ReplayFast.packedGroup 6 0x41e456b8f3384de2b7a3add3af02c22b4456e8adf27622b640b68aeb092603cc57184071d3e1cf439d8e630eb63d04197833315c20bac7994f4180b605240a5905103a6078c0f2807915c22bb41758f4101aa2ba425090ab25c54ebe9d784ff27654ed6208840d14024ece0b68aea9e673ccc721535789424d5a9d8c26315bd4ebe0b08ad09ce7154473953ad86f63d829d5cadf04f628029d4c27115ad4e9e3418af0a74b2b5c9d1c25d15bd401e8038f0a86bf0d7c1c38e88a743189486f539d870e024c0e8487d8c3e21f29b6c0d51fde3e9424d8656a6cf4d9c55984111bd94d9e202840b15854bd6265936c97032c245c052098a1619b2504c379141145fe4cc88bd023624420c3c563030d42ae22f845915cd3e0e2bc86849d433e340b94e6f83ae13fc0a54db5803e0ff26acc0fd0d2d31fe03993a2976b0f2471d4ba181b235625a6c049027d2cd622c92f4965b1c1423c8a1180220fb2504ce6f03e60daa503ca11165a28241338a06965b09b413f8b2c94232d3459a8a10954309ac9048aa0948b31fc5228a50944b03c4238922684c32ed41308a2504ca2e8250cc111032509869d082671431097e12f8261273a36d412f8261273a2952130c25f04e609e41308a669b6b099c52946398c2a18e432a4b0782fa3a82417c411080a2ada416c41b1c0120ae2cb90aa8faf0dd48bf47c38f861f5a409c6231b691f0e3e1882f105a20ac409881f851201f403b807b00f2021459d8b07086a05f440f4b8983662e226dac56525212dfe03b807b1f05263e12283b8867f0cfc6da453d886a263c29e433f96fe17a419f9367114d2dfe063802b16fe0fec2f4917ca7470b6c34b53a184da09fc5ce4db596fe00ac00c8029004e36d29cfc6690bc143fe2f4841721fd4e76136827f04f233125bfc5e90cea2dfc44c85eb10a92c4e0d18b1296ff17a45bf8675114d2dfe2f4863b21c12c365868b7ea7370314061808107653e5605c8f94a73301ec03c8a798752213a532ca650bf229e29cbd385203b01ec03c8f3986ea0dba68dc07b00f20ddc80e47a58f4a3ce468d539589a615729c9c031005e0c429c8c6230b653fae31086808f2b132421a8feb0f2a17ea9c7c567271b0e0485a42bd8aca0af48d15311805e13647eb93110aa94e2e2ce802f05320c3c7f48f731cde128c0c8844ea25b189489653898b4208e48d142fb8aea1a1208cc2fb02320c629c3cf4702dd4e168598080a70703f40f28146a7031544727537f81fa05229bec0e100cd4dee23580f1092e12ea9bcc6a91ebd4dde04b82cea6eb1ddc29653738e6e1cb29b8c1e324994dbe0728004a59f15f47d25155a4ca0cea869cf4702f138ae02092ce8cbf434c21a8e2b0cbe4552869c43521a54db66b0852086bb0be4144835ca6d7186c2d1860c9e9b15947a64eb98ce23ae29b4c5f326cf187432a5365a5fa19528a8d15108a14d8e0f79142a6c30e6c1ba83b6a6bf0da471691b6a6bb07ec2c04fad870e3eb29adc5e70db60d04336422585d63b5c1288e5d044a0a1c1d953598a1a396236dc2eb0db54d5e1e7854d08a94d569098032a6a7012405353518c4a16d29a7c41d1b194d362b284eea5134a240194d198c821a123f0c4470fc1337e2bf868899a312a42508fc8967f07d459f45e38c82178a53bc4d3247d2986216874315290ce612682fd0671097e12f8a7714c1097e668826504be337a668ccd104e234629a5c05300aa0164519534983ba075451441cf8cf619f40e75347873a0e7c34383bd041e3fba9a2c4cb02ae14729a1c55f0d014d0633d867f059536fe6df83daa507010c9415025809640927fdc4cb1ff53a5673f84c51d294cee0ab81749887186c14c836f06d619a4088903d0c212c2699d8b090346310a99fc6230b754cf62b384f4a67706945845339834a067c582533784360d1c1758250934f269c325533585d20a92999c49908014cc694d8688a65f159427b4b0b9616068c0cf8b1a96172c2c0d28c4696ff2dfc5724b1996322b62996c39f07792e5671d8b8b803e390a5c4caeb171206845ca4b85970606845c74b7f972206845c24b1996fe06845c54b099632067c584532b805e0562994c01b1c854c9e02391a8966b099459a53259d92094a043c035010d4c8e0808146a64341f414e531f83e60d9c7d7422384461754129531d8a72065298dd07d1d112f6e0ec8bdaa6330f1c24583eea62f00d40335315821e0562989c2fd06b54c460fa8192a61f0d1c1de4da58912124c5b24bed97de0cc45f64d319a62348419b8da49a630cd41998d30a61b1cd4358530b808e0914984c6250b654c1e07a84bf1e8e12dc24b847ca60b088c1728250a607127c1e484028a03185c28053018c423d2297fc4471fad4bf61768256a5f7046c85852f982ae05da97bc13906594bd624184b0a5e748ac0198127064d4bc61bb832a9d8f0bfc76392469e1f0bfc1be8ebd073e3c3c1a552ef8d0a15d4976c4a1089d4bae1418f668c6f38cc31b860a89e319fc278439d840e0e741de52e986fa3e8274ece9d0a7d4b9e29d8c509ddb07a403c80f71dd94b960f48192a5c703ac25852e19d92095296fc2451d6e3a2293ec03701fe067c070818124fa019a27ec1e509fa493296ec4911d3d4b6e24284ff1d3d3d0607a805b03f63d0296cc48b078e0fb296bc0ff03aa060296ac2a1053a) (ReplayFast.packedGroup 6 0xff42ef8ad10bb603ec24084a5093e12645768ae715d2079403a824b0e0a00bc27c83fe800b00142528aed0bbe2b4424081e509322ba412580fb0bb6127c57380750d2d001600d800515d2002c71e8a0080172b7401783fd04ca2b642eb827f15dd00160058aed001e280456e802f07f6052473186a30009002e125802f07fa16f41fd84d709f2177c56885db01f607942438f0100e2002c5698ad902224f32002d3bd000a2b8a0a4c5df15a203ec27c81489e6700b49ec4f13865e09522efcadd2756177c05f932895af2b543ad8ad695d7115422885610aad2b5e56e82651401180e301866c8f4f0084013800901ae092c06a849d15d1177e2ef87a58c662b622efc14f0bbd1bc657480f527b5176e9f58af10bb619049d282d1005a094a2efc02d04a1176e9d282d1005a09449d285db15e20b7456d912505c60ea457045dba74a0b4407d802d0bb6127425384a909462ba45728aed15ce177c12c832f276a1bc456885031eae399496c46f1805a4e9416885df04b2042c087834715c24ac437845df8c8e176e168802d0bb60a9456d82d315b90a061408aee8bb7009c1688021274a00bc00d802d2386177c12985db0cd9177e01780270042006c8e18355274a0b4407d802d021e136c0898ad108aa2b4c57387a70b7a177c57289ad0f4a4f3a4d6cee11d0e0dca3d3c25907523c4c42746058c0a19b2379cadd05da09fc57785d520f24ea2378c2db15b518ce9d88adc895b17e431942e19e662b7213ec47907d9003e007801f00ca2bbc71e824f95ba1d6c56a8ae9049e09de2c68aea849f41042eb8f4080cb2b7c13e8adc801f12943ad8ad524820fec2868aeb001e2b642eb858d15d22bbc07a8276801f12941fd851715a2144c27c92410b7a00249e48ae900ca092c0078aef0ba61eb457882e1142a1bcc569905315c101969e48ae909122bc484c8aef001f099c56e400983a6019456c8ad715d2092c004800f15da07e40fd81f515a22b84569905105be0cdc03884ad0d2d003e56b8ae9278228043ad93b280132b5c574800909062b9c2438aed0f4e2b94007935915d5003e56b8ae90012121c57681ef0b1a2b52004cad715d226b456a800915c207ec056400995ae2ba41258009135a2b540078ad103f202b62c48aec801f019456c805715ae2ba412580ad03a60b7c35b86f1066e093c0078696815b2b5c574824b0f4e2b940328ad901a201d403880ad15ce2b4c1e481f103e62b4457086f309f20fea4d6cad715d2092c0328ad903a607ac0f481ed27ca2b42125c0e501d23d0a004c5bd001228043ad8ad50f4e2b9456b8ae900ca2b6406883fd080240a41e584f915ce11dc03a905f02aa2b446a58ae103e607ec569855d15da14ec4d6400984960024571424b80ca092c56c400995ae2ba40328ad900ae074c002869d049a1b24359807100122b4c77881f115a11e9e3d38ad127df07dc0fc8688971710147be47a795ae2ba4242806515b2074c3d38ad501d22e2c2818aed03f607d49f2cae115a6414416f833727c94e9656c82d515b92e2e56b8ae90f4e2b5424280e90002280405e8ef527491e9e56b8ae9090a019456c8b8b03d207bc0f68a0115a62bb457080e50a061e9a9d1c0bd01a212fa56bd3c114023d6456b806527454fb619a8adea78301949e08ad8a7c741f415253bd81ce038c7a1cad50eb62802032cf4315a207e40f58aed15aa01940b2858515d53d0e9de8f4300c94f7e369874107e14ef60678251003a02f47218064a15707d43444f439e8616f405e90ab0baa175c5788ae515c60cbc3ad8ad5277a2ba49eecf59274b2b5c9d28adea77b124c1e180e9080a4f8c1f78ae10e7a07cc0fd8e6320a23d5c5764f43817a033c7a14065819e28040329079277901969ed8aef140216f42ea85d715e22b94249806515a207ac56a80e127b901969ed8aef0baa2bc42eb8ae5092628049f6806515da07bc9ef53ed9402033c128821b27794f7e9ef8ad480cb2b942818af10b7a074c197814b0da61d049f383f300ca0034008869727d70b6456e53e99cca052a9f3c50307e14f7e50093df27794f8e0e982e309264f8c2818aed03ea2b4c82893e580e21a5a9f1c4791dd601cc9f0c00d15b60fcc2de9080a7bf4f6c5778a0101c2033c64a907915ca16f42ea8af109264f767e18ae2a7b72b7413f8a00a7b30cbc12853d7894e100a9eac1f702b10a061408adea157390c577804721554ef69de8ad6a797120c1e2843aa74b09bc56e475b8eb62bbc079827795be09dc9e54b8ba74a2b623adcb8b0eb62b925c5c0f3274a2b645c593c68eb71d6c56e53d39f560ff29d2c0f3274941ee2de82e515b62b741768af100aa0b4483d93d18f0a18c2379c1e300aa0cdc00586b71e021bc4007824e8017002400586f2a79f1a0c57653cd8bba19b29e5cef515ad4f2607a93a59dea4e929d1d3a315b14f1e2eb904507f94f160ec82d70d654f0e03982db0d6d4f061348adea74f124424993a715d94efe81e8ad2a77b09d456f53b9a7724eee2028ae2a77303a402c848300ea2b7411193b90d6e075c56893af8b1a4eba9dcc483078e1cec1f78f338b7a3ccc9dbcad71dea2b7c05f907904c62b62111c2d105a60b5416c8adb15b2088c57853b5a76a4ece2c48ad4a75f059457550ab95ae09cc56e475b8eb63d069d88ad88eb71d6c57882ed0baa)))) (q (q (q (ReplayFast.packedGroup 6 0x1d040c14feb870e3faa2e5c67307d6172a958d1a7060e0ea48a4526f8b36468a91ac49d0501350e2f5824d1a85180e3018e00a3cb0dfc1db51c384b238841b5515b8236069a852d2f3026a3af283dc57b0d0941c606a85778af23e5a0c3c577030d41ae16782c506f24cd2834cd991899417e9c98faaa0b30be418d505786960d3417593248eff18742da425985d609622fdc4350efe17ea829c17d26254146941816ea09f0bfc8f250199d9237726aec6191ab9053630b814ca01f055c7698751245249ba7eac5750ac219727dbc4d31ffd3ece76392e89b2f0f8c28e4d45807a0f64986808899ef421c4cc487b9b2e33dc12d8d44866f331c671833717dd0006242800085cb167423c8623029a21ec10e804b05720b927abd29b19be3fba7a1c5d525f93d0632386849e6f064c0cc81f50aa909de2478276984f1f8c6134f3380fe0aac59c4f2f9f560fea789c2eb1f0d3c0607780a49d2711fc2b0845508ed36d631a9114965b124428183f295e33cbc3444aef892e113a576c0ff0d811b362469058842f085c366828a821304248ad45fd8bfa42941ac45a785fe413c2d34ae986fe18849a14ae79fea08fc2ed4ae5820a0652571c10503d20652570c04901412b7e7d583fe95bb408c1954adb89b6136471b4ad98c323a4a56bc031053a0a8c1748fb295ab111c7c84ad388e2194243ec62110f92b461b386dc940307ec76749958486088a448c6350d0d1ea631086588f4f0df419647a585fe04d4194475b870e07323a8c04d008e05d2379c38320311bc61be83b68d77125c23584528c6701f425090688c2719f41db460983ea2652301d367083a2aea2f0c4cb2699177e298900e8bb718942dc44c18c521402256c71925d5120630d82990c2111e62238f98872708f409e832a85cb027c05f80f109820a7a170c47d059303c404f428185de41aa004c0e7001109f61c083ba84ef0f1482b424f8c323f22125c36720da40e476885632739088e18092f0815b02fc128406588ae3d8a002cadd000a4eaa006ce43208a36d2004c2d90d6d001603293dd15d21d6c56a800515ca093c0564005800a2bc49ee8ae90eb62b549dc8ae709460b245688009001a13e42818aed044601c41408ad284472b7411182c915a201543ad8ad503ae4f74574824b090a1adc76c800d0a062bb427c800515e24ee457384a300122b7c2c085510d0641447db8ae0801b1d6c56a82c915a24f74574824b15ba088c24281d7001a4eec596400d95ba088c1648ad127ba2ba4242875b15aa075c1258479001a0b841f9400f890a075c20684ff04fa00345964005a7ba2ba43ad8ad5001e09dc57293dd000a2ba213ec40d04f9003e9ee8ae90eb62b5400780ac85934f74574875b275e2b5213ec1d709fe09f2002cadf000a1cec56e8ae3030616f413793b68307121420282c8800b1d6c56a93b915ce2b74376875b15aa059456881d7090a0164125800505b21adc100858900e206749df8aec829b16742dc414981ee0456327849d097d002e0ed9070800b00bc0028ae500162b4c0888113022a1204249849109162bc45768ae70aa2180c22a4115822a177c56882e515b205240eb8ad68293177c56882e515b24fb42ef8ad10bb603ec0a4814d15e2060c34b414d8bbe2b442ed80fb0d2e001457282e515b2170c314814d15da002c569802f00e601d44488adb15ce12842a884550c12179a0a4c2e515b20534576800b15a60014572802f01a60524039807515b62b9c174855108aa2bc430487508293177c0a48ad085cb0e4c0a68aed05ca2b6c1768af100e6176c56e93bd0bbe2b4402a82eb15c2078c35e874f095a034c07d80091e6e1c12256c00b15a6001457285390aa21ea4573439380162b4c089802f00360084013802d04a2094c91a85d100cb0194577435789424e02140c5510b010536016863315b20a0417593d90c662b6414082eb0bbe2b440f2800515ca140c0058ad3022604442ed80fb029a3c04039807515b62b9c1b391250c1219b20a6c02d029a16f4129428195c2001457280fb0bbe2b441408f570da61d0476c863315b2079428180550bb6045478093c327c10a063198ad915ba4ef419785df15a20794016825520f609420c1c00b15a600bc016807300ea2b6c57384a30c0e0a940c884548017002c3d2414d800a2b942ef8ad101f60084013800901ae092c06a8ae90936125c576814d15cd002e08a800b050200b47898182850300145728021004e00242408493090a2bc457482ed01aa03d43798a0080170014572802d00160bac08a8251065e4e9c0c1400b801604569de8adc801716f4570800b15de17442ea8115000a2b9457884930307177c568807103ba052607d85db0d2d04560028ae515e2124c2ef8ad103ba01c402a85db01f600bc016832f15ba4ef412893050d6a1aec0698adb0dae1e141ab81830a72184c22a84ad15cd002e570817b000a2b942ef8021004e00242f4800b05da045424084850de2035208ac5df000a05ec2f4800b05da1e9c2de8ad103ba01c457280550bb603ec010802700121aec35e80b70e4e1d047318f331eae2bb425480d50de2103c1f783c715ce3f541c98adb06aa181c892400ba73e17843338114800b177c568800502923d04500800b0bae0a027a0c005065e177c568801b005a390c05f825102934fb456c400b805e) (ReplayFast.packedGroup 6 0xadc15385d1065e4f747a3834506820fbc5d98e2916810fbe0238e430172086c02d80bf20f202b487085d107dd2d061d48c26868b0b641718b45191a361c7e7816b175506ce0d982e305b20d145a0933702ca361a5a0c0471c8602fc83c805b0172086c05690e10ba2304460383ef86824d6c9448e230bde14da1a2c1b305b2011c72180f527ba148c61a82d905c6011c72180f527ba4cdc6c2858d191906ce0238e43017e41e410d80ad21c203d49ee81b3182a36740b2930f168236820d9c0471c8602fc83c821b015a438415380b5016203d49ee8f4705ae0d140d983ef266e4c3c6ed8b41881a17bc4c343ef8366011c72180bf20f202e410d80ad21c217442de80f527ba3d1c61e8b03184610341a0817326aa38a41e08c3707de3f1c616434582ca05ac5f58b0316f600ec43f41b3987e4cdc6ef40af854e02d405880af008e390c05f9079043602b419780bd27ba3d1c9b593411ace2d045fe8c03266e05740b28345029e4ff45ea939d198636846b8819303663b8a5a0cb4105ba0b646438b371aae3f3c0b58ba296832d3c1698d71168232240b58fcf174d2d3e6d08b4f192e05ac7e78bb698072ff46014d67808e390c05f90790ba2086c05685bd01ea030405c805b1ace2ff46a78c0398060b4c60a4d4fa66e1a1a5fec2e305ba0b645fe93371a9d359e05a80b1065e13fc0a586d30e820fcc1f883c1078e103491484db08aa383c16e8d689aa7359c6ca82dd1aa5359e16982d91acd4eae0f2850327d24eaa652c1d703c63292779c0711de538a603e866d079e4d52708c54d094248fa6f4cde908be2da264ecdf908b23842613c60b184d31c603c8e2909b62b92080c48900aa01c40ee810122721a5c0748c90838300f40e04b5b993a2d6c0d08c708c63122416c8630a7ff086c9e34c4d81fa31329fec37906d54fee28e8a8f0cd64a229fcce2309e94fde1e18ef8a51347749444bb39696324c7e78bb29df301642498ef8a7bf0bb412853c7a48637743435349a75e13ca985c2ff06950f76270804107b930d66078bdf0b1a3042613d1250595136e33684d989b613640194afb8b364c2a3f1c7e3184e2bec22f8c3487df1aac39d83ef186216345f24e6f9f9e2eba6b5c07300ea35aa63fc49327be052a626c1e318fd311673784ff27bd2f860d28d1697b73af433e85b297af31342dc48bb9fca22ea51cc9f10a4a279a513d3491472075c51345d78c3616ac14b860c83bf077c0ee81d703c631120efc5d703aa077c5f045d797b62f5a006d3c70bae00c400680bf04a54fd65c58fb19fa63ec23aac07b0ea90d960f9836514310a0633f8f45077e083c140524187360dd41b54083866a020a729d2411ca502b60568e42a6ab016c0229354a597195c9658684824b04940e453f389a6146a89cc48922713dc601d80dd055603fc0d18f70a7c307240e8856323f93a0603982d30d6d17ee264817d0bf51d0e6688580885b149c74087430859485679785e6a2fb4d3433391a28eeb14a4264856f0ee93b0e1bf83871179392637287691d863aac0fe852302e5215e724885706fe26848be85f3133d3926843837f1c92266433f907e9c934f841c3837f054e485472490871179392608d8eab0ec21dac74d86e723b6421c72451db82fa3b0c2c591daa42b148c33b84df06fe485238bc7171d554f8684393e0a7e306640cb9147022600bc06883fd0a414fb633f93eb8cfa11fa9f3c1f5032d456e38e87210eca1b943c08eab22b616148ed53e5a32626aa9f0c38306fe24427e4c6411f914f760798ef4a7b716743364c018b2e30029ecc4a3089d4f3e0f68af0a79b01dc16253cb805e007c09f5241a4822a3a747c17d254a3a3c8ad53c982fa131c74ece9d26254f0e720923f0a390bae94282eb221942fe85f8eaaa113036c3d7485786f20e1c42b50318cd2415a42bc4d30cfe15d417d908920624efc2aa84a31f7a215a9e0c96f116e046c48453bf89a615d48448fbd0a350b7e16f82db19fd4ef638b831aa063134c2ba90890d1219b40f98a1896632cc42878fbd20614eee31a82faa77319ac9f153b78afa41729dac10d27a94ece1a08686a7633cdc2ad469b89921a6a8d7c53107f612948d78684a75f04a409b8032a46b03dc91a527d83aa49f29d5c49127cd003e074800e905f103c417531188864c42621c379188546c61c091b0a67714cc99d52e389124b8a31bc6150c6d4e961c0929682ff077c0bf4ee784ca3b9a69bc48b1a6d4d1622c93ca971712145c5439387060e4a2f1c5a30bc54c5e06c9316a5bb14c49a252d789f64b72956c19f25ad438e30a90e295c718849d241af835e2b8a7c9c6171f25066e0f8819a9c4f0eac713524b80b64ab21bdc621249506261bd8188a4630c2c91853a98c420b3a792c1df1e494e9e1d091bea47b158491e526d8c2a49b29d2c37f059d4e7e1e584f4a70312643d94b1181de2c42304c5510c113aee0268ebaa647077499140878556021a9b3c5511cad378617486071fc5180e3019367082a10342038ab08c07180c6f0842108322ae26f0cde1084e2aba301c6031bc521064208db8a1d719a456f4ff385d6095a2efc1390bbd39d62ba855f21d644c47f949338c423eb22e5c5eb0b95153e33591430a9e39d2498c93312614ca610683be867319c419c49339fca24ca986c5791f494bc61cf83b6a5d7)) (q (ReplayFast.packedGroup 6 0x16c023821b015a390c05c80b10a46353c9fd80f5018202f49ee80b51966161470181018b0240b433b911e816b02c47a393dd016a163458e40b5820202d49ee8d4f17c9040603780b10a46011c10d80ad1c8602fc83c805b21c21744057832f01ae4f7402a8141016a32ec65384890832117c01e84b11e7e04043ac81e318921aa4651808906824d6c0ce8c7102e502d62c680b1815e011c72180bf20f243842e880d727ba3d1c05a8055028a060c0d9816b16ce364465a8e0900de075c2448699054e0aac0588d648367051405a80471e8e086c0568e43017e41e487080af065e03d406b93dd0bde464c0d98b1d16d200140eb8da501fa229434b41b38306051405a80af008e390c05f9079043602b487085d1065e035c9ee806f03662e4465d80fd09121a5c0ee81e303ca31246518361196d06ce0c18145016a01540238f47043602b472180bf20f243842e880af065e035c0eb81b3179a2f045d7848908be00f43d782a7055602c45d241b383ae01bc07e92cd0d2e12246f44183828a02d40238e43017e41e410d80ad21c2174419780f527ba3d1c6c78b651c0232cc0b58bc91f9e0a9c15580b11ac505160238e43017e41e405c821b015a43847a393dd01ae03d419785d1015e02d40c181b30b7a0d145af8b1f16e200141e181d7092603f40a28ef30d2e1b4c58780750e822dac1f98b2d09f218245b74345808e390c05f90790172086c05690e11e8e4f7406b80f5065e174405780b5030606cc2f7806f068a2e4c66080fd09261a5c0ee81e506db32946258361197d0d16037821b008e02b41978e4301ea035c0eb83451b3a2ec42498d58868b01bc0a093dd02e6086c02380ad065e390c07a80d7018202f405c8f4700b60d142498b45054e0aac0588d6c868b075c775869709f2140c07e8bcf0a6e16042af93f8836701540b58e17197a2db49aa92130926075c03786b31de63bac3748c7b0a060804709819d207a38b41e94183816a02bc0238e43017e41e410d80ad0b7a035c9ee8f4703660d141b681830e7a1cfc731878507de05ac2c88b2087df16f41978005028a18c4592436d868a086c7a38047015a4f7472180d7017e41e42de80af016a06cc870832f16c22c6c0b585ef232622941b6434584363d1c02380ad27ba390c06b80bf20f216f405780b50366121487085d1065e01bc15d834502d60db45c780fd0d2e07740f181e5188e32846568361a6b62b4436e836123490db6242805503ae1af434b872901fa18c45e34345890a01546fc8cab03ae42ba0d9c1b302d636846498b4b1b1a075c037840527ed06ce19781b3000a2c5c5a38b7b028906ce242806f0576323c5d681d71ab102d60238e43017e41e42de80f527ba3d1c0d98d4f016a2f7c57a8c0f182205ac5b981a518123d947e98182816b011c72180bf20f206cc6a785bd01ea3d1c05a8c3d160630b415dc45f007a10141e1818326e60f6a05ac05b008e390c05f90790172086c05690e1015e06cc05a816b0bde353c02c85d101ea035c9ee8f4709260d145f38afd16f201bc0d28d170576307a1a2c1b30926011c72180bf20f2438405780b502d6464c6a7805901ae4f747a383ef077a26142028af700de2f8c57b8c1b17c22dd215dc34126b64a247118536816b353c02c80471c8602fc83c85d1043602b407a80d727ba3d1c57f8c3f18722fa40378493057602d423b87e3185610144c092a1135d0aee9858c21048a07641538698836706cc60581651b2106ce0238e43017e41e402d80b9043602b487085d11e8e06cc1538f1f01620c4c17f8e8d09b60aec0ae8165228e2f2c5b38d651ee231e215dcaf905562ffa0d9c0af008e390c06b93dd1e8e06cc6188be515f205ac5bb8fcb05e61aba0d9d3dd1e8e4cdc0ae816517962d9c6eb8cb5034a49ea057c0471c8602fc83c821b015a43842e8832f27ba3d1c0578d5301620a9c0d9834505764cdc0b28dd705ae36421a2c34505b22da47048cbb1f9e05ac5e643459b2232445a4816b1cdd0aee61982d9181506ce29180af1aa6011c72180bf20f2086c05690e10ba202c415d82b71e8e47dc6138687016b086c02380ad27ba4cdc1a08e2902e502be0238e43017e41e487085d1015e06cc05885011ace02d2058c05b008e086c0568e4301723c7c17f84db1d1a02f442e80b10cda0ddc712836c816b2ff46018165016906ce02d80470436390c05f9079017202b487085d1015e3c7c17f84db1d1a17bc07a80d7017a4f747a3814126164d6c8278e231c4a02c42808d6703660b7416c8c5b166e35546438d5103423c747b241b38a6e02d66d082d31ae102c6023821b015a3c7c17f92df1d0e38a47dc40af816a02c40238e43017e41e410d80ad21c216f419780f527ba3d1c15380af056e0aec0d9834516820b5c1f88b45169e330c0b58b9701fa32c45bd8ef0969f3d1c9ee80471c8603d410d80ad065e0a9c5a280bf20f217442de8b4f02d6377c1a08e29184e11dc6fc8c9d072a10144c04b4f865e2d3c7e7814516c62dee97586d2969f00145e38fb103052d1670b8cc116e205ac7e78bd087e302d4058832f09fe052c369874107e23a7c2068df29683367464b8b4f081a31121a2c1b3008e390c05f9079043602b405885bd065e03d416c834509fe31fc20684071b150d1616c81b3008e390c05f9079043602b487080af0576) (ReplayFast.packedGroup 6 0x38c25a3c39b1122450c5a38e4f03ea459c3eb4b7985fa2dc61448b7096ef41f41514b75860e07e40fa89ad06a11eb67d587ac8fa318d430a87d111212dce1cd8375166644549af8c4e8c030a243004b71886a13240be915f0a851d0e5ec8a010e852dbe2ba86888fa31f44066466582fa19924d3c9a70d0d208e2ba882296db02fc722418b841a0814727875503163ce25b5c57d01a92d565b58b5508b611645a84b559b5a117c5aa4b6b96ae370422e8dae96d30e7c9cd8b0e96cf1a248e4868696cb2be41a64b6383ee14825afd3931e5d2d3e333866b24290aee96782ba96970e6c80e827d236208145a4caff0d0d2d1e1cd91bb2285005e00b93f88eab005c3aa40eb802e03aa5a2c0172539136e00b84da89b3005c26c4b41802e4d22140c01705010fde00b83f6966f005c75d4b31802e4eba596c017201d2c9e00b923495b7005c56d4ae7802e2b9a319c0170c65042600b81088b4b005c2d245a7802e169a15dc01705752c9600b8eee9647005c9b64b21802e3fd258fc017227d2c7600b93469637005c9984b17802e474a587c01725352c1e00b8f069607005c7764b01802e4bca57fc0171fdd062600b81888407005c1014afd802e488a1cbc017072d2bee00b922a95f3005c9144af7802e473a57ac01716012bce00b905495ab005c8304a55802e3f72523c0171fa1291600b8f7e846f005c11b4a15802e38da4d7c0171c71035600b80d48067005c0194989802e388a451c63505320334342489d8b52477244ac30707524012444c39f23c9220600b861f0c6a3e3c56a887320f60a4c752907090e7187c31a844715aa4b54430c2e71121214e8838656909b0e7c3cf484ba2621572411cb31277d17662ec8520901b3ebc2ac48098cd20c0c4488e8921c51ffe1c58f0a8ff3005c859861f0c6a195c25a84b3253622423f2c597216d1f86152933505ce1a1a3edc5a325290e761cf839d22d51f4617392d50ef24c6a066cf91019a438a3ddc07f03910d6e1c5835a8f4f00b44c44779a47e38447cb472986f248422f2cc7509e9029e053804909e91746053804b02991306260836725fd130630c84470d06183a23ccfff0fc2199c2b0844708f24c7c2ac4337802e37fa0a1c211221103362d492ec81970a0c26040c98c2a4b2205dc5750a35020e28193f480c30cdc0418bed17e1017e1e183d880bb08fc167405b9b76349c012c5c31b9d008e30f8f348043291c54f85891535005e0108729002e40dc40488a30286161c06680bb097e34ca010cfe5002e1ca481b880d00420d4c3fc40218c3a1ca402e805b06fa1eec3e880210ba204e497b802526863cd4298816f047e2224430888103fa1f940be856f099202143bc40218f761f4402f872901920084439852b0fb622240ca8023022e3aac3b0876b1d361b9c8ed88230736442a011c87300be1f6c44484c70f761f44394837d206e2034065806100ba016c01181750f4e0c9c75b8537047e19ac3348823053a179429090e3112a15b444e867118011eee394805d00b6082c3dd47db8e520df4030805b25823aa429b8602856b021415a405f802e1ca402f805b10a621340a190370cea15b42c387ff0be21a1442587db049a344a00bd1fb002e1ca402f81430ada161c4268685206e19d45ec87db0ffe480c42548a58602490241bc5470d1120c62af901a905f29140d28a06905b18947d647e38152019a3ddc13102dd1e163c28ce48e531ca441847af84c629523c2c5c319d91cfe31092a2866334c460e833117ed1ca67f288368de3168c3da46dd84e229ca35ec4cd1c490da6336836926411abe2b7869789922c1a1fbcead0cd604e427a83f71d5a19a433d85b28bbb177456392c31c090fde34b8ead0fba0c14334866b06fa04e475e87a70de23b5c27a867b077e0e841d1820f01aa4db42fa8e3707ee191c2f3469786fa04e475e8eaf0c63202c04045d182723ab433584f287e30b9c9dc40259d5a19ac09c84f50abe19ec27985311ede4cf4757837d1d7a1f243ee83050cd20fc43d3824320ee16cc05385d1004a06643e4893912d225b445c897312ee23a4257856f010a18c4587817f076e0e84107820726da25fa318c4b723ce17b40ac83bf221e39443dd45dda1ce20bc55f45d1904600ca258d04320a10fc61818eac87df420488e42f18c461594178436d8ace13da1b0c16d09ed0d162f991ac8683168410d85b486470ec466f42bb9eae4a6c34342a9875222420d9c45b0f31060e7b0856927d505fe0bf81a303422e4a0bfc005033e2c7a0a2c5f91aed03ae03c9122816b06840bf40af815e2d5c0758b42815f037406f8d78815b0aa4593400f808e086c72180ad017e41e4007800d0bba02e402d8afb17b60bfc1918fab2149003e0238e43017e41e400785d5015e02d20a0c409105902be0578101a7ba425205ac6750c7626aa058cdf71c0e101470a40af808e086c72180bf20f2003c2ea8afa801f086c02380ad1c8602fc83c85bd01ea030405e80b927ba3d1c02d90e10ba202bc05885231a9e4fec05a8141001e04042c68be282030aec2c68af2801f1034197800f2756148c0808b23057637d20a0c5bd065e035c0a08be719522c7c66084ff0786101c037849327563be450a836c828302e429193fb01ae030405e832f0b0a040461d8e1916de13fc249806f1dd504062918100816b))) (q (q (ReplayFast.packedGroup 6 0x1e3a2f3cdcf16ee01741be85f50476090c2d685b11e1e0894103820f013e30d4190936118e22d6434080810bcd30d694f817496ef373c33b405d847e0a1c335837d0c4a017215ac70105692d6676b83b690873f041328d3b081635022f3c4db0ad611dc72c89910bcd184e0808ca28107337460c8dcd16b236ec6e380831b6109ae25b8d951a9d089664783bc82ef05dc143866916ee16da0bbc37d1b42210c29b8c3516ee05dc13582251e1e443a112c59b044a184c2d94225840e3c3c112417782ee0ef4647930f1541328e1968167077d2dde4218ca31b860a1c335837d065a397409a8dcf223e2dda02ec32d026a3974405805d058e028405f93e296ef17d42cd9049196234cc5bb8b2b11e2375647c920511e9373e42185369b8734cc25b4ca3908608fc2fa837d077e0edc9b08f0f041e3b5c0408ca316d21a1425291569b4b3eac72d8f2e9b434f741df4cc584f609d41348cc494b3296c52e840514b136766ce8a70999b09a46664d9d94d610145364d3f996a05ba544ca89152217e453d4d11818e328c34284a526b533f613485c18b8234fa537c037006a0012142ccfd050a3442532ca85080a2a1a436ca6514dd177643685dc985f10742058c2e908343b487445059082141486c8a9a9b2b02e406384be9b23364454d840d152d364620a90f09b1f188c79a43d38cd20f4a6c6d03f20ce1a126adc28911f130d64218c3498e332444224c35a6c214dc88f837d138a23844bf83b718e231bc0be89f91ab630d46e38d85895e275a6adc37d096e2114311880b01a6125c24e92d51b86373c2fc8d5a908719dc7878842908b45141df45058a0a2112421d11926c20df46c6904110860edc1d08d85077d1f9681a84c50ce60bf43f24d8586fa36126c6d2ab0d0a192c0638d8c9b0b05a41078327065a18cc6c24d8d86fa0edc1d090670c9625041df8169064e0cb46c2c66b0cd20c141e98a149aef0edc341935a885b0f54216445587aa0fac21642bd857a204c2b2862324ce44f402580172712027c06080f108aa3a126b8c30719762be20c3cff9030d35b613485c89ad3204c15e91a3025204dc590480b8706202a096c813027204b205dc4d30175359e42b861f1ace0b3603d80770599359e42b861f259e31e48fa937701a9202e56e813510152b7611f862715b9358e2b285de9ab314c409c90149aaf18948604b7f96fe4a5c06a423d847e08f4111880b824e202a6aad33507e21a1a659c67f0cfa4aca53eca99154617e453e44d190264e2427b412d825a32cc2688f6e872708fc1c94d53839a410c9c34d4f996e285499f4d338c46437c99f4d31a16a26aa3b1c4cd23e21d8a68bc6232479344e2cd8b3c99db437c2dd413b9cae1522095c13b02562c82661c25725fa494a660c56721692dae76b9305200121ae2bf8b6a825b468c409812d05790e4e1c1886b1016176c3348392997f4edc82d418d804e06325f5c59b17d52dd630f8ea4874f0e9c5ba4b6987362da2043c0d9010d00060708000997715849884cb78b3e4e421f8c36307e132d61a193b49967133c7b7424b83e6092a658d193274132b616c91389953033c713437b86fe0dea652c0e727892b9e17f92469017202c5734b17a3962c5a566cdfb1c16102c5664aad9bb22ab42058dd4994319a46508afa97b72f4422880d1205e2f6a651c647168932861fc85e6993b12fc23b4c978d0646da56ac3ad07562b52649d3cf0d1115f6343857d161d323e0bb8c8f27a91a6e2b7869a9923126c94c4c8f82f2040c0bb4c8d85ee24da644c1f70d112bde2bf8684831b0de4017801b162e2bdc148818d01a9321e2a48558847b08f409a8222846f0c0411b8eb698f7165c8534c4187024ca415d4b1995ca39ea589cb1926722c4c6204187830e15d45784c79875a337a638c36503e640bc1934c5d83f607dc28f4c5b88664e52627c13515f5180617e8600960f479c5834c498e0248ea623c15117d52ffe5ff82c6988b046c3b845c58236171261fc0ef059530f65578d6e9877148c75944d189a2285255cc6271e6912c62b383811d6a04cc10581d109620732557c0f1059521b687f886d155e106c55c4c3781e2408259dc4350512021459d4c358c464032619c4d7142930c61c583b6872f0df41cb8c2d841e0efa615c0cf2371309e1c390d498473c946ad4c2187623cc260fc5011ee6190c2274c1da1020b1a087c10f0695306e59091dc982b0ebc8f94c11820a39ea02ec62500b904b62cf85a10259302e05f8f4e980f16749104c0382a60d3a600ce910a912ffe81082ca97e319a45f84bfd9bba19525fbc17527ba05ca593d2b50f522c9c8f24bf1869a0d2c1a0924297db14c42f04beb8b3e394a5f4c4b5096603525f3c0c101a208425f2c57b0d112f8e1c08c5c97c34a149924bdf899614825edc76309422f420c3c4d3030d2f560b98177008a38f25e8c4cd0abe2f3e9d881050ab52f3633f93b0978f42f47de9394978313343364bb782c60d321d2c3af01a904f61d283a701a904b609e812c89ef15942778565099e2cc427b4bb383f603525d8cb33095244525d7c307072a452482546658cca3c32096c12d00652eb61ca90c297570c2c94346498c92191c06a4ba7871617f25d2c4c502364ef42724237846e0c925d1c4d50b49139e26384e71e192e5e2648e9c972711343054b7b8c3e) (ReplayFast.packedGroup 6 0x276c4f183eb13692a2631a8a8911210bbe4f1859705dd207e4f6852513c51fa6308860b0c8a41923eac89f0faa209c3f48863103e22325bbc57509a602ec57886890a4207cc2fd4b0b96162e140024b59997e148258cc8ed117a24fc4c6899d12ca26845bc89a88d731ae476e8686962747f476881f50d15183e306860f0b52113a580c19715d707cc8554ad78892190c3054a899f0e1a1219bca8900f60cdc5c98032956f15143424ab18c6a12cc448935d0d0913c62788ebc90a316044284aad866e00cc683860b0c22191414e434b9c5e0d2c1d88196951b0f5c5464aa7859211d205dc5750176322457848238abe208a3e8c63527761f42552c6350fa31f44342422b950a08ac547d19714d62b92546c33717812a161b889af15c929ae067829f135d27264e189b1086a26ea027c09b009d26be1b581f306e1252e6558cbd083a293a45ccaad11722a9420b8dd29173108c2048aa690db07ac995484b8cfe19f423f847d274603d4592484597ce4512209cfab1cb624ea207c9e51ab625c21e9c66b07a50506941927e816302c420988451be210346f340b1816205046f6840f1bc5211620c84071c090cd6282833502ed18c64ef817d119d17ee286884a8b83155c2ae867b0b82252c575451f86022bec56b851e8b4b00bc2af844d2761118632184608a3f19a41438afa865b21dc292888485df233c4ef8971139217ec4ed4287888a3e62080c2c5059e186c9f1405d82020172142cfab0a390176367805c837f0a2445c405d80ba421c0df428180ee01f405c80c7193906fe78782ef037e0a1c02e828106fa0efc1429029057612d40778476850b0174177837d037e0edc142828786fa346c8548080850b18c45ec4145828a0a14410827b10d906fe14082ef06fa0cb414381bf064e19a421fc5f527210a1e24c8844837f0a1c814837d08ee08fc0df42878bea0a1c3349390865b0bbc28f828100ba0df41fc843f065a0c9c1828a148a3f01ec03b8d1b01024d04535443f850201741be83f90b4a313c143428185de01741be843f05020efc1db851f0c631a0c5ba857c8b4b0c844d7812714f90a0621f82810bea0bbc1be85a5064e0c146a745a5887e0a042fa82ef024e353a21fcd1b0c610a06140805d212a083c15d428180ba0bbc1be8d3305020c9c026823b0b490a061778d3300ba19ac33483050c462854938843f06fa35dc34282810d0109a61348b808b4b0c8408481270b4929ae68d80810c4e3c6a177cf0f00ba421c1774397872e09d46664a5d94d61482134ca0304d22c4a1cbca5d04ba29c2177c39706fa2a141968a8d06fa2a141968b5900ba0df454283270cd20cb41cb8243047e30d457d83f924e245c425b8ca109460bbc1078b4485df0ef407c816f05de3e7a545cb770a092a161cb8a8515162a362fa910f15412a2e2fa82870cd64b845504a8580ba0df40938135150a0c845458d1b047e0202545c9af0b492a1609a837d1cba0a1c1818a85160201ec03b82c501012a16143866b00ba0df41fc83bf02d2056c28e4a6b82be14624e0c40b19e5147e28f83270cd63c4228fc15b02d2147a1cbc05d072e464c7d9439786fa0efc107805d072e184e9c282ba8ae729ac4e0439786fa0efc10783b703da017468d8301072e3adc72e812702d2056c309857307ea28522b9c51f151e12a42b98637226e2c62309cf63244e147a213c613150a10842138d8a950b2a2c20c8a848c27184c546442b8de608fc3349350885319b48ee8c32884b2adc214842b083e10945584841a46e43b487a8840971f068c63b4b838b461e72417c82f04c12b1e5868a0308162c2c0028ac703422e0a3cec79d174600ca510ca211786102c5e44a23883a10446c44a1f943e288a563cb8f08162e4255bc429156e108420c8ac6956f2adc2138df0959713bc33d85b880bb0174367c37d0d9d2b0e9f083ba946f30e478a8a36885310a4561841b083a2b2a561cac308463852617c2a5059501761fb805c964f36445934a7394e61f12612ce5920ce3ee255ed3051e861402519cabd14d10cd619a8c25185e28ca61acd1b010128ce87e8a3296ef05dc1318cfd150e48e42028a849503159423e4a6b94d629c42108d3894d7109c20c8a6a80bb0174540814c964f36ec8798a9c957b34842088d2495034d845404ab5956a392c55e4a8195023e4c02e4a898c1a183c03e833695030df484a83b700ba42ec11d823f0b5a16c474492d10c1a1844251828094bf190428044299bee37b42148ab28dbb1b7486890dd14bd1b7668a86dd199d1e3e8c990668c274d3c6cd405d86fa184c3c7805d15020a1c334877e95030df41db805d0f1e464c76a8aa094e742cc593478f86fa184c3c749c1938229ca3c7c37d0f1e2a0497482870cd60edc88f85370db616da540c05d0f1e0df429b911f076e16dc10d85ed248529f6336859f166d270669d841d1a911e3e2f9805c8bcf0e845914145828a098c1328a7c828b179c6a681451b01179e1348a888b83119c89745b7a1ee09ae135826304d22a32135ca7304f63452112cd751ae6102c540410186fa184a02ec05d06fa328c080805c82ef17046ce405d9b9e01745bb817725d20a1c1128669041e16dc72e92e901020a1c334866b06fa17d41db8d11168905de6e7817706fa179c7878225040e30d4190804d024e08ec13589c11b4a)) (q (ReplayFast.packedGroup 6 0x3c3c4368c1505fe049c121907904760d245d5834d002e08dc0968a65065a0bbc0ae85b685df042478782ff048608ec532908300fa21b4610861d064e19fc948880d02f21a0c965423782120bfc1a6815f106214da00bc10905fe21b4093823b0486305483c8bab06d6104c1a6861d18423c3c11b86850c52264400b812d05de05744c383a59082193c30142ef83261874193867f074a3bec0b0847d1df6447c5c48b61118e0bbc1ea88ca874b05e410880f7178904b611d8243027213c44c480b921063bd40bc401782120bfc1218bab04760dac1a6815f0a6e0bfc193867f0476090c787812d0f86005a093c86d02123054093927304a5049e084900b024e04e43d2861d05fe0d340af815d0b722c8419686dc86e313642d34227844e2c84062825286d7185c85d8aac8657189c04b8b22860742ec214430187620e9214acc37268108de0988581018e2c8a098c0bd238904261818301206604c4181830106ee346c084829509a615d475b8a5d1f5608da14ac10902620c0c18083771a360a541b8836b14122a148a383ab032a006c19592cf0e7e188406a82cb012e202c298856a86570c0c14a88a513550a56084813106060c0468d829506560e142cf91dc86570c0c08483010de5088e33385d90d190426098830306020ddc68d810906e2088c2698191065629f472e432b86060c04098822309a619b41bb810906e2064468d89951641088e181936106ee0c0408489af06e204c468d8a85228e3894111832b0b5a16bc4d58655192e2d644b64a6b8a624052084c30302620c041bb8d1b1cba3adc026821d021219b453e859d182125b671291470a35218624e849b0d1504c618193610261202e7df8b1102e11b3e32780f915fd197e2b081ca82630c0c1808d1b0262197c56d824306ee08fc3678e7b03222c8433646cf86060c0468d81310cbe2b6c9ed465f9cba0c0a182c635066d04c6181837706020c148f4823f1356470430e81850c6a22442ce850107560d9c098818506ee0c048f48d1b0c6e195c101902503910e16093813500650c16181823d06060ddc1808305150a0e14547821d1cb90e1618189ab06ee0e1428fc61f0cbe1a02182c30306ee0e144d5861f0d02088c1808d1b047a08ec3678a6b0a3e202c1b583ab17d20c12405ce791fc6034c31f91e28d9f187c32fc6351f72119c32b45df9eb202c228fd19714d638921c2c30313560e1409c856b06ee42d21c2ceb706050c167b4902686070c143678303060a0e142b18d308853191432180d486070c143678302865710a4195437d8c422dfa181c9ab060a04c41c2861d06fa1bcc11f83030a3e3554163437d860a26ac1c290b50ace464c5bd8aa5134a26844b2893f131a266447689a90b2e131c21a86710c010c16182886d06fa177c2ba93bb0d122bc40f98b7686fb0df49c28c2d0575177e436865f17b215b41828ecf0afe0ecc05f85df0716266445e8965179224fa2efc63b259e358c2ef867b24a1197e54483050cbe358c4058999135223b445e8965127e218431486870d0a0e2c2b68bc890c30bf44d0817d18f6269232fc86d15122f0c4cc856b0e7e21844d488bd11da25b449f8b150cbe18a4343838b17934f244d04b1591da15b45788c93017a0294144898d010a162c58a465f92da0a244c689a102fa197a4b6c96d12ee46644b44bc39ab20c125bbc1f720e62dda5a2c61521152a264368a89112218d4173850095bb41f43f04ab787424aa250ac4331ee521ce31080bf05ce2ffc16584710cad1f9630d86410fca3f22436c05d1355202630d86411f92346434384a1074616023f2cab71cd51e3e342935d0d0d0c1602e93e506090e4e3338adb0b710c1602e83050f1e0e4c4d5880907062b7408b87e490130e0c11f9273275209547df911f0a6e1b723c7c305047e053228fc66915120a4c871439387260c12225c44b12aa19bc4ae444b8ce219cc4f6431fa61a30b45a2430580ba112c182878f10120c7c19082430a3e0af44d590b50ac206645e142bd90620af228fd0bb0a3d202631190228f1f112c182886d063e20244d590b50f1e15ac439815927aa2f92439c3210a6e2fda3c7c61d063e0c149a187d5230e28541e9878f207e1a12404c44b101226aa436c44b0cd2335c4d5444b80ba2f24619886d022e26ac22587e5927e26944ce896513321f944d4444b90e6112a619cbc910da045c88f89a113323aac3b0876b1d361b9c45e91db12c92f2609c886c94cb2c8426d486d864e19fc19490090476090c5e48c3314ca21b429b911f17ee0cec7de8bc309b2155c61a8c39171222f261ccec123d530d67a38f2102f12f0e88f853724ae22f44d088ed12ca26a40be909c963324fc12689a490db402419483270cfa2f246198a650cfe2c6445e91710a6e447c5fb8fbd17862e24436916c94cb18d42ce8a6515b2112a619cbc90652090c11d83270cfe04b461988310faa005a619cf8f002d2f2680489aa978b180c4c34bc39f7a156c2ac857b2629112e31a85011f722f0c22580bf097249b25e1d06524e60a72292c8cf0a4a234a177c2ef13c92e8e126817d18a92ac69d3906494cb16745528ab121c649b48324a23a472288c5324b8f9a0e11f20c7c57b031e482a5b0cbc516c22e3c45e4b93a06a27aa430c6b910c22a225c8d2ab0c952e165e784511d220344817855696f3) (ReplayFast.packedGroup 6 0x215c99d85331e8e2fdc1b8404f8baa315455a8625009e261c2fa8537178221042ef8cec809f175462a804f096e0fbc33b8d8d278e2dcc5d58193158a3d1c0b6816b130a22ec5858b0d080a05fc1a38c4a958b013c9e38d8d18aa12dc501434782fe42445c3428788b22012027c5d518aa2ad431286770cea013c1f792750b7232349e58cbb050e0d1c0b78f471dea2f0c7ac8477268211148a5434796da2f9c72782530d0a0d34562864a850f0fbc65d8b01279618942dc8d8d02a6058c0b2916b068e3dd41e78c9d21aa0a1c3f0934108e2280e5458984850f32ec8b583c108ae2b5c1438af30572035c45d8a03158e20145854ac5984a11141e9441188222b1264ec67f05823eea646caf91919013e2cf87b50b5a053c0b2815f009e00ca55ac62513121f742fa8ab5250200cc57c814f20ad325e3128b210b5a026c167479d8b3649d457c879c96ff18942dd824116fd324e1bf8c3e991f43340198241267d3236019814f248a2eaa55ac625048233b2208cab5082210746f24c898c4a168411c85b89313199c8968988987f30fc5ff4c7b84422fc2638c56121b5043e087866c8a7b15bc29e4c5591121752627c3b91a65310e81f930307fe0f2c2aa4c3b937e27b44f184e313a5296e1198ba4900f188c2ce814d088e1fa239fcefb1e0230ea2eac8070baa261c58e85d5100e27122ecc6351122104c3428fb907620ea498d84a10a9a1602178c2f10b424e422eac5d5100e1cfa2eac5d5100e296c2ec84d30aea26ac7d28bd91ff645e492d8fd50cba225419193bb197e482450c85fa94b717544038c43182a4c348c98401163a23b470d899d134a08cc1f58a5b0a6e33d483c8af712ca41942098d65051226a252dc8eb14b6336a621c903135627c411992f126c22134294867d12fe238417c8ba513ce23ac6764b659ada10ba596c55f20fd175640385d50e7f24d458e89108bab201c2ea8c150c3a464c58e88ed1342269411989ad06464b3c44a815701aa25943da92210e7e33dc5968b65135246644c684b5039602549f64b65982a22545944b2d917a45fc5eb90591c921c3a39fc73f0a622cb24d6ce1b133a15bc2648ebf0ede1dec78b8e1d02f610cc4d6896505f21dd42cb92b7135126b618383a915ee22444d645d5900e26ac9789115073e0e7433e921b1d9a40146ee85d524a92ca65bb87d085e332dc59882f091d713348c891a8900f2d944038fe51309201e5b288071fca243a403c677210e19d47f285ef1336268c4758d8d07d608cc40390870cee3634131827b14b63b4c9ff8a0514d9296e131827b1996296c8408f4719aa0aac594480799b63b4c9ff8d0f140a201a5e0d0eb0b651796266855f0c2e16745e085a50bca2be25b2d11918852816023816516c90d1e9218347003a00b450241cb8ad2072a621cb1d1885285e50b8252988f2fa48f54a178f4e4c9213ac275142d310e33b9115073e2ec4621864b05da0ef40b1834e98870e7c88a830307792dee10d8b7a98774d4c0bc4c39a3f20fba5f0c8df023627925ccc9e30236236a3ffc17b0ffd22ae47c811b1155175e17f85d72615294e2ea911494372f841a74a17973209ec50b427584de09d450d47af986e33143d78a52986f09bc12e827514cd28860be892a943f288450f4be597622f9261aca5505950b2602582c8986716a47294c2d82fa2a3c7854c2199de33c42088a58982314cc4d54c039b0a27125f8d07d058d2a9e2b28aa715012f962c08b328f4b055c88a839f0f492f8e72783bc9793055c75092f897873d1c77a80f508fd2e261d88be8869700cc4c4834a96ff2eac019434b8616053c094834a96f7377432b45d79daa0d3219bc621182a2dcc31a8bab1646175c342833702612dde31a8b4511221a140fd8be896e70ec46014af78752447256cc07b279922062bc8f4090e718d442b889115ee40ac43983b286c318d44408ad90cce0d844484b61805e06525acc2f919191de63338778962b215c1c4412d825a0b3a573c5391c812b6e2658adc8b4b13342d24229845235523b1c55f0ec52b5e2d48ad6850f16a414344a9899e4d320c5c4a903152ab62cd8bf0954b30ec88f4a9d873e0d223a1c59b188d13065b9904a88f318543a14361898211e20b3c16706c12a3e08d915a9513083c1de4a858746179a53ecc430d1129761cd901d06ea0aec504c20f077527869c98d06932b01e403e85588f87498426987c28cbb158c32e499182621d5204cc09924c5229659888308e7f14c439f486d899614c45a043ef86f20ea41f791a49017131495c47c38686148232ec5750cb9089e33483490f6a053c11347798ef2182a095c66702564cf23dac66720611e96766921b250a4abc28e473f8996055c5f58aca8de7159c5f14627a4262f5a0a0c16b028117662ba8b328b5f0e0486041358b3a04d43da45a7870e355a1bdc37b0736459a278c39b0fc1104e31a8500870b0e6c448437786fe43521b8c625059d0dae2ba91428607081c1078302864b19fc16742ef82f205d40f58158846f27844ec83eb136504d62e98e411f7104b61638ae1017e0a92093c59f0709042654e8ceb04e235ea00bc1091d1a042400b8d1b06ee0ea48d38e5d1d6e4ac48d2911d0322086c09a83712101005e43691930212005c4368ae71d8e49ca00bc86d2326042417f8017070608fc19240178212))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23162a892ec9157126c5d9453d899214f244ac8ab11c9083613e820d01a921460608b75089d072e1c081ca900f3ee449847cd938a1f344b3936113091f3640387cd1285201e403891306a6421c3d78851071626143ee879f1366231408d869490a319d42f78807122626f41a982f906721c54384871b24663c241ac88ef045a0a0c3128f4913091f363e68913100f01744c247cda10e1ebc3ee89b3009e1a5408d88c5109a26123d7c9b91fca26da3cec28918b23c323b1c04f128a0d4c48a469b848208e4019468b94de019a1ccc04f073109b61c4925506e5099e136868b157e099c536468b84fe4402136cd93150e09b468743cf91220f3a251c61d0b720f467ac8656879f3b3c03e861d094600c401783d1079e16cc2dc86890be612848ef801724ba15442a285750af6466c85a82c3056e1a2c60a90790d364f74027832f069e05940ae902d1702447c6d38bbf184631ba34dc6871d9e305483c804f0d9e0d3c0b1902d223e43da345c01720c5197664991668947114474884a30d1518e68c990288c2b116459a83c51fed17ee02c807509161ada2f2cd871a6a099455543059e860c12248c7af14ad0a860c282a088f701dc03e847a88ab2a6454f853b147d0d7e4fa824d12b10a7610e8455053a124430a85e50bf60d7c2d690b5002e18d430585631da62bbc5a245fb912212422f2c569092242d451788908bab35847d48652884b10947d488408923061492b44558be60a7614e8f9303090a7610e829d0c72495a170c2e10812108c52544499aba111c9078806882f400c334848087df0a0c7b943e3802e241a1c9ce59266611d21c1cb5f07f50df605f80bd07650d2e2e9906686872fac8d143378e564322195c6c90e6e140c2488a1122050ca601c806726de0384641432788ce30a20f6c1ed03de1a22182c6871e261a12170cca7082e2922134c131244d092e98282c4844f02fc7c4417f9fe64bf4343415396a6282c2058b50828b014c02c8a96813334842488d28809f054c04c8e8d009e0bfc06380c5018602e403e8077003201ec03c9083002e19dc33a8e4321763f942f7864b18260d340af8269028a1f320a9cf0f0133013c04c909f0132013c0a98fe51075054e04c804f1076446402780c7013220ec85d80c5018602e403e8079182619dc42881532126158c886855a82a7013c00c817f107602e47218077004e01e4841813f02a505fe02787dd10750266027809902fe006401490b3131d05fe04c9119114e013a04cc099009e006401490b3048a0e7c1138cd68133013c85d80c7018a192c88a404f8132013c8438016813302640279119002d02660278e8d0132013a07cd33320ce195a04cc017009e0bfc3ee86770132057c2eb834d20ae3e849e387a70cfa0e4a04cc6750cee03e47f28f0f0fba0bfc75b8329064e08ec12185ad0b6219fc9e384db0cda2eac1a68bb7160213741e7816501323f648b8815384d222ea07cc383047e3e8204cc2e1096d013e2ea804f0c4a02640ab8aad0b65013e02785ed01f20fba027c5e90132055c0278eb501f217541c385f50f6a3e044448323259e197460a92211332261c4c6837d134241e429584af07aa08e412084c7152a298488680330ec20f8c80b8e9b23da49c207cd087013302642cd85d50c4a16cc62a80f9013217b44d540f9a23202662ea8099219a18940bf85bb0b66490c1208226813317a462a85d5009e02644ce89a5130e17d41f58f81131a24cc257842d1331026633b85d5009e054c6449243175602641958625070e03e47a3816b1dea0b2c12581c881f31754644804f24862eac04c8241191a0cac71a80f9060a175464492431fca12dc62a8adf14050c161c38343060a435207ccfe5096e32249218bab0c4a0e1c07c82cb066e4f84924815f184a443482b83d308920ec45794337860e0d9c1a6815f0391026631285b90f6a2c840b28098865732249218625070e058c5db87b50b7239c41208c8d05962bf456b83f0860b071c0b741538baa013c2d38305069e054c8b5430599124f1a04dc4af08a9013e0279193009e3f9404d81570f6a175442b86250646305444a92cf216a48840c980d5066e2f5c64485b9248e09045fb866b065615ac2ba83050bf6496a195cc15065635c45f48b772682452c23b433782ae132c5f68ffb0a624c9490d86830cae1ecc5ea409b809e464c2ea8c89009e31547f2899d130e0d2c4d28c1507d626642ea825302fe17a404d898d095e10b204dcc1504a605fc5b98bab1872026c93a833706561f849a08c468137325c590867f0136311a1a5c04f232617546448c55009e175461c8c151fca269470d89870c4a26241298bab16e6064c1a5898d095e05fc34d85e9045a16b433682f518aa013c2ea8c391fca386c4c38911133a26b41f5866f1342179441889a9022e165c18d870d0e8a1e445b2469b931a16e40a6899d0b3e26a43b183eb0cde177e34d89a0869715941958c46809f1754644804e868f2e44342404f809e166c62a85d5068e2ad48d9879d096e177c59692dd225a260c1fc834a8bbf26342ef89868f3b46cc0ab8c4f09ee2fdc9e5879c956b0d1c62a8c108bbf48144cc4347809e0d1c8d983ef98aa26aa1a3c347009e446429b434798aa1f744d5417f8c4a16cc2cf8b7e809f31542ea8625156a013c0ab92470f6a0c2c5eb89ab02ae) (ReplayFast.packedGroup 6 0x34743418d2c88b706cc060850d1e5d06ce01a8d25018234a42c485831902349c0798a691a1606cc6908ee708b60d2c2008b4f1cbd116e28587ac836702f405f80c1006a349469485891902295459786fb0366348c05e80bf018200d469285891902295459780f314d2342c243845b054e0abc1558cc719fe37847f18d2d0bee0b643d5862f0eb9116e05e80bf018200d469285891902295459780f314d2121c20d80d70f32435c35841b3806a34942c48c811a1602f405f80c114aa2cbc0798a69090e106c1e3845b0eae06cc35586a70e761cac96c856f08711d5e01a8d2508b6106c06b80bf054e0abc1558cc719fe3f8c2fb843b0e561d5a3c4c0350df634923a6c4591a3d1bee22f8d1e8cbb396469144ad973e0414691441b806a349420d84899a4e106468f441b806a34942448d2b0836347a244c65d006a3494244834b0a1a12b469480f30b123202244cd2d0d0a00d469284890cba035c9ac8d1f1a46107403a845914d205b407681651902342c5978bf3010e0b6402a81d71df9197601a8d251a42101468f45cf83ae14060b28bf2810f3d7c0b58b9e806b035c07880f5165e29a401a850100ce21640438d2d1a1603d453480f1165e1404773864f006a035c033853f0b6e0d2c2e985330be914060438d2d01ea29a40788b2f018202fc34e872b0a02173c69488591a3e108c695864f0ba64264814864b0782348c2fb845d091a10ea2e7ca6910b214fc693850d1a3e0d2c2118d2a8a7f108468f4105833a0684628810514e914060438d2d01ea29a46858ee70c9e1f32274c6831a39042e0af8bf2810f03d453480f1165e00d406b810b10b2019c0858d21092613a46948d0b05b203d4534805301e22cbc03780f71902035c34e80870d660754628410b8216349c2748d291a3e342c16c80f1165e030405e850d20820fec8bd8e590b7a0f0429c8d23091e117421c93d10e9913a668582d901ea29a402980f1165e01bc07b8c8101ae12540ed86b30dd213a45cf81a5040113a607b8c8103b603c4597806f01ea29a424a8d0b05b2042c6938d1f00a61bec350827f1a5613a442c8491017201340af8bf30a7e13e42858a13044203ec01983c90a023eaa29fce3b266639641e58e5f0a03348c1908fc5054e3b4a274d31714d1042e68f8d0b05b203d4534805301e22cbc01a806f01ee320406b842126fa1a740858d29092a076c359410b81ae03d40788b2f01ee320468f8a69006a10849be86a30dde021c62881a10117075410040878d3e1aa434e8d1f1a160b6407a8a6900a603c4597803500de03dc64080d709d232943598d1d03ae2fcc085808b08ba348c2a892d303360674043836719fd022e0458089055606748368cfe89d303d40788b2f01ee3204248869f0d5202e4249848f1a42348c1e4862d1ce6154422b8f5f026240a45cf85130bc6173c9098b3689cf143c5f944ad94d2349420e8d1e88cb0d049ef435b9aba06120d6c5270fd9069e8958934800b26940d3897b0736479400241a788ca001446d862506fe0d6c4ae8017125e0d4c0d389e315724d0c4fa817d035a1c74390870b0f0242c4962811714d627b20d6c897035a3c2a0d3c35b12ba11940028017125e0d4c3128e6b11b60bf408d92fb0e1a1c1c38787530e321b9425689f50ac2274c34a81a713da05ec2ba9395137e10cc1ea9158895b119446d835b12ba00141a992fb0e1e1b9438387191d36046c17e82a7112605f474784c709ce069c7ef853f1e1606ac0ed848d071a250a232c4e9000a082c232838b22cd119600286251d16278c2d389f50396274c4fe89bf07aa466429589fb152a104c2568760835b0e2c141865c800b06b403f846513fa00144e991950c3e159423f8d8f0f123e4c0a6864f0a024e9c73b4789800a274c4fe81ad00fe187c232856508fe12d45408497131e226415e9161161e05a41de41ad802e24bc23289fd000a274c8ca897b131e23fc1ad895d17da35a44f6822d06a645d44c2870d189227ea002c4e911fe0d6c4ae9175131e236c47f8085137e221c232870d0e0e1c3c3a98e9b0dca1e242318433035a162c4d9881f14d6001240fc8ff131e236c3868701010a27f430e831308ca226409b8129164216e411682b3048a3c8c10f84132482207c4fd400591fe236c0428457000a20c42e880a5220e27d44fd81311c1926ce08b819f106229ac4fa8f1713d906b60d68117106229ac4fa89ed0ade14a42c94887895e26fa40fc28912f5119623284e9802e24ba232c9e3131e236c47f835b12ba0bdc23289ed103e296a232c98f1732278c4d9846513f623fc1ad895d113227f415d89bf16ea14ac3148a5d06a645d44bd870f110e1e72232c8ff131e2e644f188db13a602144df84af0a560f5423284e89367263c5cc831311b623fc30b859d1366274c2e88085136f189c00249b3913227f44d6c2bb0c6a2dd24c7c9fd131e278c4d689fb0396274c1c0861d218227d48cc89be935b263c47f8017125e072c1ad895d13fa0e148ba870f0ed21f4461d498f8ace4e344fe435b93fa226458e41a786b6069a4c2c8db029a0b9411689f51e1205f426487071d623a6c4c1c283142a150a4b3d125182a08a45d88b330fc21ae41a881f9043a459c52a8ae2834f069c0d581fd010a459c47f4943807a4222489c8b50236254247ac91d046623d2477c353124d)) (q (ReplayFast.packedGroup 6 0x6ee68581d50375073e0dd8d0a838f2bb468f41bb81ce08020dcd2d723ae3cf20dbc4fb0a06140469341af82da29a20d0c03926f9051e9ac8d28820f34b416c8d0a820b390428c40f3a62e03647cd40ed8e6e1b241f68011028d021e252860903ea348c1b48580800303b404380ed02d629a40008d1f020e06bc0d0842301e621640828d2b1a4a17c42999332835f347c004845715c22cbc22f805f1a49068607680010a6605ac53480e11a3e44644028d8d078634820add22708ae0f6a083c0ed02d629a468f819d020e34940ad8f9d165d056e07981fd001207140db81c7035e1f32083c1fd01da00240b58a6901c2056c62881a1038a071c083869d0e5606bc72384b7097e4dec69484991a46348422b928a835f21f434041079a3e03b40b58a6900723cb408380668343056c68f80ed02d629a401c819d0002002459781cf00be022435586a11e5a4c5c6958859020a17c47b190290ad211f20adcd1f01da05ac5348039033a06ec0dc81b7165e017c04486ab0d423cb498b81079a561944082405f8012115c22e91e7044e2c946914001820e03b402f815f17e605ac5348169190214dc68f8001084603cc42c8d2b1a4a14348b240018072038427c800900ce1a7434f87370d921cbc3cd801107b6115c0008d251ec6489c69080991ef90006000810b8b1234a2083c0ed02d62714082c0ed1a3e002407988591c7e3492076cd1f1a4e056c534842100be19dc88f8009130e1e949b086130f99021e0b48c8080bf056c53480871a4a017c69381051a42041c5f98d1f205a4dbc34e86c90b1a03b464084f90215056e0048f8c820f017c69380871a4a041469081070b0634a2083d02d1cd9041602f8d27010e349408281070996017c6cb410ba64606bc628410780be349c0438d25081a1ebc27f8bf3020b056c22d40ed8b1a160c6408d29094a393a02fc05f08ae14c4076405f810e349468f80f309be14c40b58a6900724dbc34f872f00be0f6469083c50cb903ce20e816b14d103b668f80871a4a137c0798d2102d639645348d23083a00e49b78459078a03b2079cd1f010e349426f8009080a0f0c099816b15c229a4597803926de117c076d0cb0d3d021e00480871a3e3d8c9138d211a5203b40b588590a621ebc281810a81db34a46908d27080e13ec2c287af22ba320204ac00924f1021e04384a91a4e347c9a6902d09960252043c4571a3e05ac53484df001205a42988c81010e108c42c8d2b0932439499940959c76348420387af09fe13ec5f98d2903f245ea043c0e10072019c34e869f0d921cbc02f83d91a420f04008849907f613e4288879b17e501260b18bf2806b117c6a24009801234a40798c81006a00f62c48d248013021c20d803d01e632041578d1f01da29a401c8f05007a04c40828b2f01e632040d08c51033e2e7c0248087020e347c0768009083600d453483290d3a1cac04a8d25017214e48648d2307922bec5a691af2059068668f841b006a03cc0768a6906521a743958095010e349405e8111032a40f424341059a3e106c01a80f301da29a4194869d0e56025464080871a4a02f40d0810518a2348c088819506d314e486440ed812a03cc6408087017a03b459784ad034206946288b9f02223ed40ca8045027e05ac81640959a3e03cc20d80351a4a067404a836901da342c59781cf08be3d9476286b10ebe4b8c6968683077a26021b4c19d1a3e021c01e80f319020abc20d8a6900723c1204ac19d1a3e021c01e80f319020abc334866b083600d469280d7017e142c534805306523e743508b2f0012024c04a8d0b06d218b467f8d2309063a02285c19d095b347c043803d01e6320415780351a4a035c0768b2f1dee3d92157c1d903ae347465a8bf2820b069408242aba4fa3142079cd1f0172030405f8d0b017a295459780f314d2021c335841b006a349406b845f055631447ce8ba103460abc5cf8cc7020e2cdc1e08804855702f405f80c114aa2cbc01a8d2508be342c0798a6908360aac5d044878a72142a155c0870cd219ac05f82a7055612b201ec0351a4a13e468f803d14d24dbc34e87370d921cac5c58d210a1a145c6938bf3090e4c8c68e8c5126e22e7c2c68c81035e14e42a8850ba192348a01ec0351a4a03cc01e8c811a4214340d9c58d1a4d00f668f80ed165e00f401a8d2508be13e45c587390e921aa40d944ad86d233fa243c4f9010e4c8c8888c50800314340008d20810f021c6938487165e03bc64080350b1a3492243cd1f0f1202fc685848714d2021c693841b006a349498b8ba10d3a1a9415382af05561cac3af8cc719fe39a47f18d2d0bee181c9a28d22820b04145cf4487810e349c01a8d2501e6116e2c68c80836703b459780f319023d7c5cf80d7017a0224256819d034214e45728c50810f06cc22d8d21090e2cbc2858d1f006a349422f80f31902342c20d80871a5a18bc971408780b200d4692848508be13a40798c811a1601bc65286a7010d18be3ac86a9010d142e2438b2f08b63484534850b006a3494242841b01ae4c5c86b86a48a17121c3c48b2e895b035c05e8f5f011234dc25644878366116c0048d1e800313e4287800117e500260768a691a42106c06b803900ce1a7435286a10ebe00d46928737171613e40778c811a16121402c841b01ae2cd4691860918a201c40ea8ca50012) (ReplayFast.packedGroup 6 0x4c0008b9f1a422164345869d0e6e1b247be80b301324934273405f94d203640008b9f1a3e010400880a310b2017c07940a38022021c0008b9f1a3e010400993810a1a115c69480891f9a1402043c01302da021c72c8858810f00040098b9f010e31440d1816d14d2347c02080f308ae12b2043c06f002600045cf816317e603f41ab8d2903ca021c58182d11cb2348404c850305561c12043c01302c62fcc1ab8d2900022e7c07e8d1f1a4a021c04ece591a41021e2028485006b440c28186d30e823df2009cd1f014a067405183c9093e021c0098c51013a34a40f08001173e03fc0668b2f1a4e3cf435f86c90daa13f40c08bf30a72113c2358d250b1a00d2052c0cd165e021c021809d1a52349c00480a108d6079a051c0cd165e021c021809d1a52349c0008b9f0012348427d80a30142115c2358d251a3e2e2c9b98e2a814702746948d271a4200045cf801318a203fc0ce81b91a3d021e04e8d290866021a04ec001173e03345978d270146115c2358d251a3e0274534936f0d3e1cbc7158d2109be05d204ec0a3019a2cbc68f846b1a4a115c6938001173e02746908e2b0e5a1cdc96d858d006a2fca04ec0a3019a2cbc052809d00022e7c6938d1f09c211ac6928419265e11bc0098c51079202a44608d1f1a4e349420c845700e200045cf819f190205845f9805503ba16ec84c8d0b195a34b2054c0a3019a2cbc052846d058502960668b2f0146347c2358d2508de115c00480a5013e06740dd8e71190102960008b9f1a4e13840208419008629a49b7869f0e5e0f82051c4a100022e7c0098c5101fe03345978d270012347c08980a501464a0c0ce801f14d23cf4576844f0d7e02a429c8f6c822700045cf8d1f008212840098c5101fe01c40668b2f1a4e00241538113003e010c025844f1d2229a466385390bee014c210927d190218cc168829319fe085414686f90d421a4c9b783c31a4a11a469041139a3e12840008b9f0026314407f80cd165e349c00480a1033a3cf435f86d5037632040e181c708a614e40c080a903ba1b0408941bb80022e7c693801318a203fc79e86c30375071e1c3921082272fcc0b08a6880270334597807d0012071c69484a10aa207d406a8013033a40f40cb801b005e044404f93671fce291443840138226349469380cd165e071c69484a10aa2347c20c8001173e138402081f5001201f406a81e917e603f479e86bf0d8e1bd439b873525b634847208e7308ae0f64009828f27ce06c422d428f8bee0b441aa829b051e33fa0f4c0cd165e071c69492d30362320408981b3836634920e3c1131a4a160c693408794d2021c071c0e31a15044e00480cd165e044c6948d27055e07a40e342af87ba152c00480cd165e11ac24b82af0142441c00d801f03261ca422842af8012033459781131a520abc69343dd8012033459781131a52349c2e682af8362071e2c28c80822711ac03e855103ea231435d802f003e16a476880a308523fa2066cd2700022e7c004807f022632040d2862d002234a424b81c718a215440fa8b251a3e13840668bf301fa1edc22b93c30c1103362a88497090e066c229829b019a302a0e3c113190200045cf81a503761b0c15741bb8dda06ea089cd2700022e7c0898a6901b20f740e38c5087bb044c5348d2707ba348420a93170d461ddc21985891a5200045cf85510b22394468f84f909c214b22c8c43302261624694855107ba07bc2508011033a38949698e6687bb10cc08985891a5229a4693800107ba31442a88e6d02e90f7606c8001173e071e0d181c682270f742c883dd00022e7c008819d034631440f481611cb2044c81e93f30329044e8148e5900fa00b400d81130222146c5c18e7287bb347c6908d2702c22fcc2038d21078600045cf84ff0ca23a7c059924d0d961cbc1ee465189c24dd439e462f89fa399496b462d8b0a349a2c8c009093e40a48c984be8b1329a406c808688d30024235849f0971119e07080db14d2117e7a38b2e855703640d740879a4e348c04381e78b06349206fc001173e07ac0f882ab1901021e6938a690012125c25c849700022e7c01b800908ae11ac2338469165e347c210806701e61a740ce81a503461c943648c8118a213f4075911317e60b449688fbd1a3a0d540f38390806b058464040119a4a347c7ce8a6900221064693816d0b223202008cd251a3e3d94353872b1f3a29a422f8001173e00ec03f80111a4e00d469085891cb21ebc691847702da432445f856f0392021c69440359eca1aac398845f07860f6a008cf650d561b0c06f84e11e7a004401a461382c22fca2c4c50d1a52140436586a91eca347a285d041094a28042c0450180022e7c27c851127062fca26fc5171cb112b60008b9f18a2068c5348d1f1f3a349424b87b2890f451c9d6819a883700045cf81a501b62fcc0eb841b08ae3bdc7af441b97e60da4206c0091ec6489c95e436980022e7c0048f3b0d961aa47af8457244e162c694408b80022e7c2358201165e1aac35686a900de036c76c86ef011631441b48165176a2fcc27c8f3a8117036c0008b9f034a022a1b4c001173e0da40fa855122f613e428783ed9e762fca1b4cd2100b200045cf80091a5202640ed81b70d6a49341688bf303e22c92157c001173e067c07f8d271e7a347a100c001173e115c2358f5f165d))) (q (q (ReplayFast.packedGroup 6 0x1240358095165e01fc0438a6900a61adc3508ed900ce3cb442c8d2b09321404200809d8be214da03fc0e100fd0256055808b1a3e004c6918007091a076c03a8001173e036c22e809d012901ae68f80131a4600045cf800910621af40ca8f6f003603ec050806a809301e4043819d0156022c0008b9f1a3e01040098d23000e12340ed8075001229a402980e100921adc42c86c31db214047b181231c76483c1898ed30921021e0558f47010d02ae6938585000d028e51d92ac8117002404584f9014629a40528b951a4102960db80068147018c04584f91a3e004c00480a30846216469584990802017c2e984bb1a5a093c79782e305ba34741f88cfe8147018c04584f905a2000468f800703fa00240518d21093238ec01580d5014a05ba051c001173e010405580670d3a0cac05140a58026348c0f892e701bd022e04580a397e6342c00482d705a60b6468e8cff1a5a01ec7aa408b80022e7c79d808b14d20da422f408b9cc61a8c0558001173e347c020800900c6019c79688591a56126425f805f8c9e041a024c0131a46001c2468001173e0024029803701c2019c34e87370e56002c16880d5093a12646968d21078e4b6498c856f0c5610f2003c1fd1a5201240098d23000e122c69084831a4a123c696805f1a4e00045cf8d1f09c2022c28b8e3b069619e474c89b4811700040fe817280d702a4597405f9a4e000468f841f1a560d2c28b8172800f0124003805f0912349202fcd1f011634b40248d27000e14fc5348d29080e107c6908d2b1e8e0d2c59784f90a2e0da45f9400780be34740ec80131a4601d40008b9f000e29a401b80e1014a028a003c08b1a5a017c68e80491a5207f4000800908ce001c03582df019a1d52003c0491a4e34a40098d2300022e7c02a800717e603646928d1f09c2116405940d980b2348402a8bf30a2e349c0008b9f1c76347c74c84e1107d03360fc817280d7017c68e81d90026348c03a80090d661ba4066806b165d03360ec8001173e06940e7408b8116347a051c0531db64df2045c05f1a3a0b8c0ec80491a4e004c691807500022e7c270808b14d2028c00380a908bd02ce0098d23078a00045cf804107b21cb4399872b0d8a10e408f8539033a067c8a38c50815311743db40a38026348c03a80491a4e017c68e81d905c6022c5348001173e3d1c59780db08ba02569bc86b48117014c21080e11db6068202fc04903fa00040bc8001173e01246938d1f09c234a40098d230012017c6968e55148a2cbc03c845d0f6e03fc628405f9a5207ec004805f09362bcc0098d2319fe17e468f80091a163d6466390470dfa1d3c7b5827680bf06cc024cd290092017c04a808b08be28ca04ac05f1a52004c69180491a42122c02c807500022e7c004849b097212fc22b8d1f10b210242e78d2b0c9e342c69680e705b21ad43548f5f08bd017e02f8d28811700045cf81a50021017e233805e80ff3d1c534405f80fe126c0098d230092348424583c71a3e017c375869f00022e7c020805900ea00240338a690b9e1ad4168808b00ee03540fa8f0318a1022e03f8001173e347c02080131a46012469083c700be1a7c0338a69010f059420d8b2e80ff004c69180491a420f1c68f805f0eb234940748b3480bf1cbc0008b9f0082004c691800900be056c692405f8e5e11641ed404983fa410488c805f0a1a12941fd83cb003e002400080490a6e20c499e8581014207d45978b810021017e00480010092004c23b8e830ac239b49c340498a1a129425c84bf07f641042858561273e45dc29b40138026012403f81468093017c5978049190200045cf81a50022347c0208013012a115c0458a6910b203ca03fc0491902017c5978001173e069400884970026002472c85010d961aa410084b880bf017c2358d25010e01fc69093590025027602a809980a62fcc0b28a6880ff0124640805f08d6349422b8d1f013a314403881d50146026403f807d00120b4406a81fb1a3a029616b8d0a81471014242805901d23cfa04ec05f08de11b4916807f001201f404c81f501aa154481e93e70036027c1d5818c8133017c2358d25010f01240858c8080ff017c2358d25009201fc640405f8092320404a8d2500be01fe250810a80bf025469280491902347c0098001173e01fc02f84f90a1a143c6908bf3090a10147be8e651e75017e04e805f14d24a0c1538fbf033a0254692848500b201fc0248c8101d200045cf860918a21d6c03880ff03aa158c2c0845303f634746428cff0c0e34b468582e30d31017e04a8d25090a347c1e1805900be01fc2b68049190203a40008b9f008210cc9b78fc30d3a1cdc36a8b8b0cde1824628807101fe07540cf87a103023d443478e1d09920be42cc8e9680ff012464080950216349202fcd1f080a0272024c05f165e012424b846b0f650126692807f013a004c0248485002601fc04c8d1f010e29a49b7869d0d921a8407280530012440c69486090c663144168807103ba1ada04cc001173e03f4024408782da004a03fcd1f002601fc34e936f035d01fe27c8d1f00261cdc3648b8b1a4214342808d2880bf004c0b6808709f201fc0378d1f002600045cf800914d2036402f81a318a2026424f83c90a1a14440758d2917e60b4428080fd03ca398c38286a3092a3cb469690991a55026653484f91a3e) (ReplayFast.packedGroup 6 0x144c5a7405994ee0412029d167041e081c5a440498c420dfc1cf8bb1166630546da916703de259c61a40439fca266201fd3d7272624ea01ed361073100d613a8b9b175209c450e401184be40640088035159e09c467d403584fe09cc53140119b462a4413c8ce08017215c1b8400987320cfc03e8dc5111a227c21a8862800f15f43424001802229a400580131a4601d40008b9f0012347c00384f9007a34a424680350846108420e8d2b1a4e3494288849917e612fc07e81e500be010a01ec0070022002c00085170a1a05d2003c035007e3494005803d07f60f2c2008d1f002229a40038c810002002421184211a56349c9c084bf1ede027201ac001173e004453480350026348c0248d1f078a00045cf801114d200dc3d14049807e3494005800900c900fe0098d231a3e0f140088a6901ca1074143403d9a3e0044534800b0026348c24c84a51a4a34a420e936f0f5e1a742b783368023001c640816d000e32043098d271a3e002477a8cc708be00045cf84e10026348c1e2804108ba0f7c0008b9f01fa015427080131a460f1402080750e5a1ccc34786c5045e0482005c0071902002c0b080071902002c6908a69002210540b18d26802300045cf80110026348c69092d90e821a9401ac0e3214500460038c81001607ac69080130002002427c8011006a349c27d8d29042200f4692849b1ca2407c33b832d0a4a2c3c01f814f15ee4bc490c8bcc807f001c64081eb002600045cf8009262a0564821801b18a23f5c0d180a1165d00f669080351a4e002c0038c8102c229a420a803c806b001c6408163001500460038c810016058c6908d2709f634a401a8a6909f234846938415000e320400581eb00924c540ce8007190248640088b2f00ee00fc692803d807a347a024cd270cee2a9201fc3af148d00460038c810026348c69083c70916002400893170936394434e8af50a721a0c3958821087900d60038c8102c2002e690800719022fcc01a800b09fe05b4693400b806a2fcc690800b1a52001c6408001173e05b4693862f1a3d002e69080131a462fcc00580490d961d2469b85390da21c9c35486d7000e320400481ef007e1d5467f8053010e1a0c68e805918a206549f3801b005e0dd458b405985b607747c54053833a01640298c5080b306740038c8100022e7c0d88b2f1a1600ec06e808880a7001c64081ef00121d5467f8001173e03f47c284e8807f34840098d23078e122c5f9800b00a60fcc02486cb0e9210ec2fb86d10e4e3b7c354803500022e7c07e8059000e320403a80091a5a20843158ef5198e00fc348821300fe31440ee808b010e067408e8f2b04620d5404682a300d62cba045c4f11a3a0e441aa91e50545021e0038c8103de0024108407f80b2004c691807500022e7c07e83c7007e1a441098007190207bc2458749087617dc69b8539001201fc68e81e3010e08440008b9f007e3b7c3548007190206740d8811d165e08c4046408787220d54105819680ff0d9c92440498026348c6908bf300160f1c245803500022e7c07e8059000e320403a8009249a4dfc881932326e2074c1978d2918a2347477a8cc7007e012421d874b0d26084c10a8cff15a240ec57a82e706ce40e41da8579032e0404035c2bf1ce101260048079148a004c2fb804880a700045cf80fd0026348c1e3848b00121ce439e87491cc610ec881932326e217dc6948c511a3a01e4522804990422b441b38adc8087038c382403580022e7c534803700162fcc07e80131a4634841e3848b000e320468f8859006a010c69484f9007a349472885391b7e34da01ec0131a464dbc07286a50ebe2cd2005c001173e2fcc07e80131a463484245800908ae002c6928d1f08ba2cbc01e8859006a489c694404380823df439e87411cc61a943f1924c807b00045cf80fd0026348c24580071902010c7df8b1102da06746288d2703ba101c27f8f3d01da1afa005c0130e9a348a003c00b007a001a005c0ab0116347c00380131a4600045cf804900a62cbc06d845d1ebe1aac353856f1db2002c79d809880a702ac045800703b6004c6918001173e01ac69084670bf6021c76c805280d701ac055808b0026348c003848d03b601d400480950a2214045f98e6300aa01fc05b4087811600045cf8d1f0082001c0ed80131a46119c2fd873b0d420292024c06b009202ac04580131a46347c1e28001173e0104003848d03b6028c59780a91a42119c2fd80870e761a843a4843907aa029603392d9014a29a2054c0131a46123400480950a021b2c3a480650871028e1e2845d1ebe473421c40959c760f2c00f802f093211cc7b184710d0206f479b8ff1013d021e04580131a46001c24681db00ea016423386b480d7012405580131a46347c1e2800700022e7c628853b255a1b6436f8ed90e9e1b3422b83d524fa29a40b28bf3081a4c8a024c001173e347c02080070026348c0248c5101fe067c29d80a3023d0126055808b0026348c68f83c500022e7c0208007091a076c03a8009009212dc25f84570932348402c84670d6e3b6439883d900a721640b281b707d9012668f80131a4600045cf804901a207c45f980fd01522cbc03f8001173e03f404580131a46001c24681db0ada01d438284f90a0634845ec8400809302ac0458001173e347c02080131a46001c24681db00ea)) (q (ReplayFast.packedGroup 6 0x461c1e98b3702dd00e60f580f701e203d406b91930c3a305427c804f210200e42fb88910b3a0aa460393bb0c6a1de48fe8f750002013c197804900ce318c6458d75180a36040ea85c318fd019e0a2826505aa28fc5138a97154601c405a4049828a054c433822500de0b641328a27016a2a5a01cc99319122bdc3f0400384fe07ac8c9861d259e067c1fe86390062007c2cf8fab102a16e4183824510ae000c3278aaf0c1608a2001c19f04fe464c96783fd0062007c30e859f0b72091442b90d51f560c1c0248323054e20542f98c1504a600bc147863903d6035c32b8b45266a4d047a38a550126064c842856b1ff60ff41e084f9065e1a0c8208517000635ac56090cf0bca120c4c38573146e352c4a5400383be0a8c00182870296398c351828b00ce00e46868c651b06085c6a8428b9506299c51e821714f50a1e6078a2d18120a1c606400383be000c14582651452163451a428b97ea2fec5158bf900721852001c14b0d961b4c73186f70ebe1a8c15f82c300ce0ca40018c531a5e0a2c68042c394e2163452142bf84ca0afc2c68a4d166a2922151c1df0ae6109c13282d50546052c17986d0857f29fc554821714810a8e518841914690a3e13f81eb232618741918c15259e067c5f4828f07fa40a4018801f0b3e11dc2dc809704890a3e13f8b1d182a09fc147832317d20a8c2f98f47055f261c02785048557248c47c897101b62792151c27f182a0c8c5f481eb0c3a3b1415182a905550a8e13f8c1506462fa496782a281bb037400242ab833e36d458a851e8547187460a819f1d2611fc23b867f1a0e223c18393b905950a3e13f8c1506460a365f49026850b013c00285eb016509fe142827f0cea20ea142d0b3073e09fc30e819f03e216d4334900484ff09fc30e8285073e44543ef8f4508f50a162f9883a84ff426c05c92cf097209fc2f9883b182a00a42f682530be642ec03e819f216607c4446889f10c6215421a84af10f509fe05c861d1add09e603e807716aa141441e4277a4422be4019821b113509d61008b1b000e19144354205840a09f2136c7e10595093e98282c6849702fc7944099813224b2121c52722dd08ee7f983b68117159425482bd0c4604dc816808a84630de48d383a9234a45a40fa89910d0d08be57f865684572a2c3e6419f802e19d42f7822f1d1a013c00b867704561f3402e85330cea363411888bb133620d44d183eb1aea32640cf816b02be2a5c2eb827119c9067e74682ff009e402c5dd823b048616b42eb819f09b6451c635423182c605a42eb900a845f08ac00b86770a66017488c8d8d045e24f488c805d0f9a14cc118824b07d6266a125d11900ba268a118c05d046209344d1423180ba0004687826f04f6332c5368ef502ca05ac05f80bd06623adc1d9422f802e19d41828b6b1cb908ae7f28016842b01dc27b8fbe8423013c4aa42018182031c321800683f70bdc73041f18052006412241eba59e0c8c60a80d483d30dfc6c7411f85c2047a0f3c1370252169457c8a8c812b42ec04a4107820e300201ec017007907967c789ac83c73d0c23241e186261d8a0eed10f0495076e2d18c328083013c8a04037806e01020e9c0f7244d073e40982f0838f013c8e841c38cd208aa0dec4d5050906ee1c08ac283734f9c9f84135826a178a0dbc11b098e05f433291bd200d06ce32781b184d21a120d7c3130f9a3f943b141a5845a3bfa0d0d10f1c424c020c6c66f2311017e320911700bd0606144857505f61a24314838b074649642fe871f0b2a1e5c93085ff1432316a0bad2f502e74e4c44e41618e3a1c2c8ba415b841e43120a7c04f06a6258a04ac0951eed051e65b8c8e827b0c4409c84f282770dfc61e87a882470d4c1268000824305fc000404180760104506411f997232bc2058a50823b0c7482c804f1271044e00b89348217030c5f29384820f004c09d4105894a4172080cc91097903fe31e8aff0af62c6a072c04f01ca24c207dc265044903ce46f88d7086a232a076c689196a19b2075c017122903a646f88d3115e235c46587951169039e2cb926912c903961a98960819b03347698fa881c70fac4218aba81c3223c72b40df9226241a06ec969138623c448a80db8b2e49a2066c0cd1f51036647a8784819b0f342dc40b7a49e44ba05ac4930b863322059c8c712d2245477f89ba814b366466b40a39b5231cc64f8d5f1afe02d45ae40138c3e158486390b506c2004c8c28c868027158405b80a30c3e0d6c85a8013019a3f62009c561016e028c30f90c706b642d45ee83611da64d9c9ab80a50b5a17b42f9918d0732443c002893f049a004a052c0a5016609b2052c21d01490336164847c816f0d842b0861f17ba431c05b83b9267e17cc0028399127e093400082550b42468a05bc0b71a2e187c2b0847b216a431c0518fd90b7249cc220854926ce033405f829f14f1033609e90ef0cad02de2b0861f096612d494881b5027a193c34340b38d061952055c675073102a659588ec814b449c14f40a38ac20de47bd409f809e0f8a04ec4af128d0266126890480bf190455b805f1a3102562ce8481047209049c5844d0065023622482e4811744f404f914d154d02262cb892c810f305430f865717121a1a03fc6570d0e2dd42598b0e80d74d94550406585da0d3a02fc61714be1f6c668885d2642) (ReplayFast.packedGroup 6 0x2c43e6413d8252013c0cf87dd07ae157c0b38399041e081c09e86870c924bf4550413d840e083c1eb81378d0e03fc32485f48253067c1de810787323f94079c19f0083013c0798041120903ce0cf8353121d03be0cb81950036076a073c91d115e021447240bb936226ec29e89c2804b00946dd407592462a544954073911e041a038c2331e9501be2b78e1f099219bc1f58529234101b68d3854722d1016602c883900b23f94419405980e201d4037806d0176222c02c88751fbe1e0c3738073104a067c3fd8fed238e1f4a039c07500e201b405d888b00b221d47ef87830e461e4c0cf87fa80b301b405d888b00e201d403783f70ff61c0c74587d300b206a43708e9b0e3215043c9856d2286209202cc06d0176222c3818e8b00e201d403981fd01ce150c70f85410986220c2b685850a6201648a1868916024c6c63040e780da02ec1fb87fb0efa1e0c38587230f2620941cd8bad101e45d48b387e68177017433b807100de421c29a80bb0fea21e4424886926c220743c9871d0e421d9437284e31fda216c0e587ca817719dc29a908701761e0c39180e70f264d8407740e781761df43a387f30fde039c3f840ef81761df43a388191036205c073c56f035a446a05dc07100ea3f7c70f886480db01c4037819f00da1fec07388250f261c8437280bb0fa63fb40d58875022e20c2073c19f06ea0e6c2a7836b1106039c3e98ffd0d0e062c86240e78ff601c40378703268621d408d91631fd901b6036819f0cea17cc3fb406d80da02ec07980ef00e201bc3ee936101ce1e4c17c871d0e421c2c3728fed1002013c18b40e78fba01c403780e681e703bc038806f26c21f740b0879301cf206408d8fed1d46039a077c0ef26c21f02077c79305f21c74385831722ea013c3de406d8e0601b42d780ef0f720dfc18f87ce81df1f74038806f01e606ac07786e281e701b408d87d906fe0c7c43740ef8eca01c403781ab0dc21c643c980e7a10e4d8440b88190486206a05dc3810e06430205ac2050419028602785ef0be616c411d84b7072d024e5c080f3118e232c2578dc08097417c1fe4021a15a34f2004c02101260022010cecb0012012c010805910e626aa02cc0090c36215c7a69343016a42ec05d804b00120084048861b10ae4d0c7a68059183d02460cf817280b3016400488570c3642ec7a69343016a0804010804b089e00cc7e48fb9033e132c3418605021a05d202cc00910ae42ec50482748043002442b8f4d0012186c7d68531099600842af84ee8043002414c861b08c229f430783ad0d0625b402c841680133b2c75a8009014220ec2988009012213dc73a8857099602ec01080ef0a3615fc073886a81df215c0aa81510066039c43580d507ea1462073c3ab0522076a010c5310012024427b80211cea030422980e7012202ec0a8803310ae1894590814505962cf428b913a81cf132c298851d0012024427b8e750182114c05f80210142067c02584ef168219ec9a081bd07f20d8c12a89a70d0e4a0432781348143215c8a1839b0aea472c654815b10d50086004853100ee024427b80e7014203bc86280770a62002404884f71cea039c05080c108a600840178743163d008631280770a62024427b80e7014203bc07880bd017e08540cf8857006606545908145250216e41fc8c95057217d41b783990cae1a0c0008d7d04ca0082073c0770177007c4364091899646d2004c8570996189463d8091009614c405d8adb025201dc3128857099613dc535800901cd04a6312885705950026265804b0252067c11083110cda04dc09e85ad001102462658add0c4a39ac9a0862510ae2ae47df80770a62012c2658c3f17fe0b1c0488221027a05440948170827b14c42658033027a306a0edcb1716c20dba0eac621187e1f120abca211215054e79382ce8297204409187fc826b0e640028b55123a048c4a440b58062186c2d582970169039e5f8812c811f308452c841d1381012e0258b3d02ae14c45f5404ba10e19a431285b3225a012c96e8531000617d41fc8af901722f22025c08f1112215c55c830700963eb45b693b9187d023e33d907e8097012c184830b01ce023c03e803307924b72047c04b0c3619a4308807b14d62fb41838eb503ce421c04785b281cf04dc53540b58c1a4f6430840938c363eb2047c0030bea04d432093b280972cf40ab853103b501262ba8bc7257d00e648889a901ce23b2001d193182a019c01c8b4500060a3c04783cf028a1a242ba868704fe30548c980670072012405a81eb0c3a0c8c0cf90270b5a488413b81950d36012c02389930d9e213c96e856b216a083c1c4408f809202d460a919300ce00e4001828f0c3a067c1cf83a9162a42d481386570b5a1a0c3e1856b09963dd45ef4049982a464c0338039009217cc8134049982a464c033804904fe000c0ab92bf259e0a3c60a919300ce00e405a8b4508a605140f590270b5a024c7a3808f04ee0e7c1574093833e02d413f81eb182a464c033803902ae2d14049814b221a4c9a0a5c61d182a09fc8c980670072195c8138323259e080c36740938c3a215c644809304d905162cf9270816b055c30e8c152326019c95d85b880cf094c83c927280930c1c1d4889a8073055c13f828f000600e41a6841303d603dc07a861d0cd619a418588150b72193c34382fb1eea)))) (q (q (q (ReplayFast.packedGroup 6 0x158c2d385af013a0504050406386a6013c459839b0a460d4c027806304ba09bc18a8c3702d62e72031c93705f22e944a74045809e0d4c0e38313008a018c4a8876300de239c1bf852b004e0e6c1c58939077e082c45a89130c4a197c0c689490e3a0f54809406f838e0c4c01081c7009e0d4c0318313004e0e6c49c82f90716258c119881123b201bc45a80df027a0474062870727761c6492c896080df0e0418f406386a6157c0278063116a3ad41c0820b0de604cc6a940638abe133427a819d07ee0d4c027855f099a0f5c4b1802707360ddc5e8888f1662088493940218402008433b804500c60314264806f0ade08041a988af004e0e6c1c58217026d01be02280210cee018c062867306a6082c03789230de604cc869406f8ec60314100806f03962472037c5290ade0f548cc8e951262044c1f584790009018e0108677008a0d4c3b18201009e01bc4578eb5124647540e58129040a0f5425791990bd201d44988767157a1d14218806304d501be010806f0bc2008433b804506a64754491806f033a0804027862301ce009c1cd838b026e055c9e4856d0d0a078c05840e7a28e0d0c3a8912117ed01be0ce80210cee01141a98763025201bc49183d5004e0e8c1cd91d5032e055c63b406f899601140108677025206741a9804f004e0e8c1cd800907161b6c0cb813702ae2394073873f160a4c4c131825d056a1c7a022c0210cee013c02280c500de03fc8ec85e10cee013c75a88b51292132c100802714ba4b3c00487d1263624e4473873f08a62cec4b040ff804219dc027881100de080402280c5004e297462091931fe606e449c88b502fa02c662b826318cd01be010867701fd011610080210cee15bc0ad8763013e02c40378045036a2b22022c0f51c863bd40228cf9062a2f4a037c56f0cee013c70984af12c625240da8ac91e8e409c2f6800500de10cc23b41b584f6367a058c0210cee013c408876302b613e41008c2b0262009c58788ab094a12843018677013e1d8c0278f47016211dc0f08949240a25420adc67702b500860da8021210e17a429182010be61f340e78353124a0d4c88c892d0ce615bc264824d07d601bc75f84330ee61e442e585c90c52165c40341cf804206d42f98523009e24143e690870402013c4a99119009e13242b7804107360e2c4ad893716b23afc03787750ede10cc2cb871b12be0fbc7b341b58042148c10081b506a6073c062853703c307840278027073624e4083856f099217b49c78005116a3afc8cf92c4839f013c1a988110a622544013839b071624e44b18c41185a22d20dac2010ec606d406285370ade13240e78623013e0804013839b1e6a0e2c10841cf813e08042b784c9040d06d608982010a62248c263809f0a4600842f485ed000a09340da83d5123a027c33887fd004e0e6c15d81e512162dd407282fd0c521e320dac7fd013e080403a87610e32009c1cd8c410716242c82988ae8043080402781cf0a6614c4010835312a2258c0278763036a25248cc8214836b013c40881b4842b3e4c4b041b5804e0e8c1d0828c8043073c2998763004217ac00291931269008610081cf0a6614c41028cb70c461ff404f804f0ec6044c5399193036a2054002910f0baa3664333824d1a86492c010420592461d8c09491991f2624c20e7c225040a19d40628201009e027c013839b071624e417c8537039e085434b88b4844b08141008675018a132429b81cf040f009c100835307160e6c4858215040d085e0ab8e9c842b013c41684b08423242c1c082079d3a055c4574205840219d42b780c48403067c0a7867504020d4c0cf814f0be624a2100c201009e255a100c04f1fca25620f6c1ed0746459a025d2cf033e337c63c804b18b907f69f187a7054906b60d6899f210e0e720d6c19f1252255c88c81ad13e506f60de87cc83d74d8c86241e78c7e19520efd0cd0c3a4cd432a41db9256001446b89eb12ee277c846866f02364ae43b08b92837b3f944dd41ad82fe048a0d5c9e1089d06a659c8f33055a33620c6c37f1e163d9c0be8283029e062e6388c3e82eb046c34a90351272317c3b541738c2e3ee42a2868082cf00141af856f02c32554091892682a337442df8dbc804f067c0208107033e01041cc8027009e4e5c7678a890576112c06291e5033e05440adc5290ec50546027819f000a1d8c2f583eb029e13242b7806f1d7e10cc3b78773256e1bfc3c880e50b2e06342e485f904c6093412e82b111cd053e027895906a624aa020cfe5033e01046f586890cee009c2998be2827b013c17c8353174a254209bc04f12720d4c4854129809e24741a98948820f053c49a40ff809e258a062c8ef0421009e09480ff16de009c061820f040e041c0a88d8d0189041e0b68677026d03160618129040e2dbc013820f02a203fc02780c50f9a1a1c0bf8149151503160618129040e2dbc013820f1691030e0cf8106804f013c0cf80270056030c063815907f6041c05c80191c860314027802904a2031c013813d0252067c1059397027e12fc3e68335143e1efc3f5811b100503fe09e804f033e19d41cc8b6f0a6e447c07f807900f60cfc80e8c7d0f9103fe33a819f073204a4103820f01fe054655b888101a903fe0cf867507322dbc7a28c430d1215e40cf8675073204a4107813d16de14dc34380ff228a) (ReplayFast.packedGroup 6 0xa7c01192830151008e88f8537033e0e64912401b8c3a000c269909b16de061c17d9085232618fc0f9836501aa0ecc93091b503220964532801b0b5a01a4248401b80d201aa008c01b0022024c41d861d0046493c011808324e62cc2049c52f2141020e00890150a620042011c0110996067c1108ed310d90046011861d010635bc05c801101c220c2008c61d010619640118d6f01ea195431d862901261dfc33380108127187404186550c76067c92a8d99068a006c1168659004609a4344838b1ade03d407880bd017200fc3d9928107f600942d986670b4204ac59080cd231e065433f8987232e2b1c5788285159a234c2b788d681070d14011801b004a18740cf85ed073203e48b980e7010623ac0d98b7b130e03fc10f81290c064a0c9ee81350c064a0c1a68af702ba066c1b68092825307c40949283140a04d2094c3990a0903fe0cf8399048a011c28240838c3a17b400d80f9033e0094011917301ce0d142dc9273000a03fc08581b30cae020c314808e82170f5c45240838cae3774041928302ca4aec09a40ff8cce404481684ef09e619fc0e187d5166103869408b310b4216ca01fc63d007d008e5f685650c3a008c23a8a81096a03847b790111bdd03862598667099a4e44327878e8047067c011801b004a01cc1c49011099a4d5c7d2925e8177386c2ef898c811f1ebc4e18597017502060b38150807f3244329401f96ce0eea00dc61d1d1600940cf801b07ae157c266883117ba2f3c4478bdb114a08846b4401b804a006c31e801f007e000c040808f0996187406685b924e6167c43640cd809a0362047ca6b007f03340cf861d003600fc32785bb0c7a0094077801f0216497c1d180e1160e16cc33385a124d6423c27a403f803618f40668b69007e083c8474083811e05dc12d8a22807f033400d863d004a1874077801f02160e8c81385f3033e497c0708e8b160242d4968803f0105039e2678f52810732cc8b88021012500fe066861d25a20e7c8c9801b0c7a00940778993003e042c1d190270be63a2c0cf925f01c200fc34186291ef24d4c367816b000a008406e80450a52020a070cbe91d0903365b383bc803f01645a3401ba22e006c88a808101de18743438685074604c4591401b803644540409193004a18740cf86850996038432b80cd028a036400f85b881b3067c8d4401f8b4221b200dd1150102007400f886d004a067c00d868501c21a1c00f911501024da4077919300ce187474583ff026222ac32c8e850b5a214c002802116aa0364000401ba22a067c00e801b06221874745802518ea2cf415e81b10cad01164698d4700890096012819f256e223c209859d2176335c31b829d1e46464422780e705362dda012c0ff023a104c2ce8025070a2ac466b411d8c6a4da429b4025833e176431a93690826464c710839900024adc9818005223e009207fc19f256e223c85d86350826224497782e716ed03be1d091f281cf067c209851f20ca4e9c1c440cb9da6366426e40c593320a9c43b89e7057602fc0628385165103164f3819f12460a9c4f2805912e2103c062871d0e3e1c2c3cb80cb073e45d44a840cb8d0e3b3c31491ef000903160cf892305f221dc15d80bd017e4b3c92c835d07162dbc106863080b30dd48a187d707360dac0c28ca90afe06544a680ee802b016400a40c380b23b92058c0591425029602c8698814344cc129409d82c20012037c7191d3605f44c1889680db23ec312819f124e464c00280c500de25cc726919b013a4d0c03689db12aa112c08d824d03f60e2c8f2899c813b00140cf823102c20236887824e80df23ec046806f13d502360cf892705f203144ce8ae918e2276c3d7911f0b8a2732037c8fb0a72464c002806f133902262de8ff302c101be4f5819f124e0084037838b073e0e6c4aa897302fa0ce484b8f0a80df2214029406384663f6a022c19d13d616f41cf83a307363fcc4aa8197174625ca020c11b0e2e0c6a010c041004e00840278ff300c64464089402180c6010401087dd0225008602080630042421c089402180de030c013839b0082067c022838b00c6013c49089251212008417e87cd0aee0e0c378892d01121d9c3b087910e32172c06583588113138c046891a80df030c013839b013a01040cf8045071601bc0318931126a248449288e31212131433982fd24b21c742f780890f15027605080c306fe0274052820b0c4a062a052c7c501850286061837f033e009c03d82e701420e8c1cd83bf1dd2083c57a84291f060082050c0c3004e0e6c04fcc89029a492204ec0c3033e008203ac063020d01be03180410cea044a031c04100c6067c7f2891080c7011403185f30bda0014126804100ba1ff43b1861d004216bc027802707363fcc03a806f0abe208c0628c4307d6460c13788eb199501d630e87c5041e2a12037c0630bda013c0138ff3008a17cc002824d0c3a017401085af00de167431a93bb014a2f5c251853705dd01be02e8041008a23948ea8027073604dc17e80e5245e3b740c085371a09018e33a8a7300ba0114020804f0ec6009c1d0839b2326095c0648005245e3b746844045809e0114020819f1fca2412022c045013d01060278353008a19d42f9893d0cea17cc1a9804f210e254c18980210fba013c88c817f0cea17cc0d7867700820d4c03183810396)) (q (ReplayFast.packedGroup 6 0x8fc1cc80431872023a021c095012217cc0228043012f03342d38987131a26a44cc91991341010e04a85f30bda00140488045001608fc1cc85e9054e01ac0018d8d122226a445e806d130e0fac3378597131a08b4257852912ca02ec2168f0900861c3481688310e8a1e440b5842f01f61722035c0050732443c03540958122025c04a88a2812f025c04880450c4a104c95b8635079e0a4c7198b4523ce12e41d98685000605cc098409780160adc2094091812230e404b85f3001608fc0228910812f01142f989650be6024471a8045001608fc1cc85ad047209041168625054e3c243838e9b117a000c03692c51342158465d929115f2136a048c5f3008a002c11f83990bda023e887808796320002025c24d120d002e005823d0c4a002c1bc8f77011e17cc2f680450732322466b8c1d0cd230e46b3809115be2ae4025911f20d6016c002400b810e012c2f9808f012245f4043800b223e01140cf83990bda0774949404b8be6023c048917d0016447c022819f073238d42f680971e8e050c06782572449002e048808f0bda189442b804b00160b3404b809e8123023c2f986250122215c166800b012e335c3338cbf0106027e569822e810f023c2f9828f010e02466b48536810f023c0438625012219fc04f80a59e8e11fa04fc08f0be60a3c8be911f008a067c1cc8108810f193c56c80868123023c147917d182a197c28f81fd1e31023e2f985ed008a023c048809f070e33042d385371b1a06cc0528987009e2c9a052cf4706e1027e2f98045130e17cc04880a5008a027c257898c814b01144ce409f813e023c343864f0bda02446c6804f0be600141f58db8813f023c1d480910bda1894052924f07fe013c644814d19ae027c0858667036602d40708cb3058d03860b58279166102d627784f30cfe04b2052c091011e013c2f685f3000a1894939911f0a6e490c6c6814d244a3d1c835805a8123000c047c5ed191209540478f470921023e3128c89029a41ac16282cf06f2195c11382a480a714ac4ef4045a3ca01142d38c71033e0dfc1d0839b01fe4eec07381d4808b42cc065862501de011415d8053169646c490080e7256e18d4048885080a742cc02282bb00123f841bf86250ad62dd4826809702a63d740294045a166014c1cd8625016a3a2c85991930fba014c1d181e901de00140708657168a18a43418aff2316023c06b820f008a42cc8c986250cae419c5a287a9019606847f082a719120dec15289890b5a4d040768f472696104451181771bfa15c416a80a481c342cc05a8fe10c4a3a2c02981e901de04a205ac0b501de3f841bf90b30c4a15ac3fc80e117d211c464481eb185d03867f0856b0ff203bc85986250cae18f40298b0f0736038205ac0ef216618945a580b50cae2d1431e879f161e039c90040b581de42cc07188610169038e859919301de0e8c9998b4b1f020674065819f0c4a0a9c0d080e301ce167406492b70c6a18dc542811d094617cc42887b301e2447c0178021162605640dd81170256210c4dd89b512d242fc48a412b9566283c51381c1149d038e8c980cb03424ccc31293010276104c7ac85f32316447c29b8005158227240718d4681ff0e8463880ff1fc2169c094c12901ce167431b87b30f8904a614a930081ff31c42d38ae9074242cc7f086250f52195c5a285f30d0614dc07393012682324c12082390b5a3d1c26c862701da05c2073d2491dd249ca070c1fd209903762b18fea819b24cc00840cb9112004a054c043132d02264238eb8810715fc5b18cde80d70004126893e80a3008475340238c3a008c8c9801300d500e657f865480531ecc3d78655105e18a445888c3115a0084126866f05ee460438687070f221c4c19e40238c3a067c2dd85b30cce4c9a009cfe50112305400180110c3a067c88f9193007201440668083005202a406585ad20f23664769866d153a137400980c1004a12d489780228027000c0cf91930c3a020c01280131b1a013c07086568197000c008911f0106013c0844029833e00a40f882530db9020e7ca8f4700a200e401280130d72067c00191930022447c027861d0152030407a86570c52020c2cf85ad1d262cac6ea80dc8107187402880a901ea03047a380cd033e000c00880250cda16e458e8ed301963a4c92e8082819b067c3358669019a4c9c66b40cd8006464c3358011223e305499285b68153305459140518006464c008911f182a02f41d886890af607bc0fc8a1706a2014433480930dba033490f40939dea335a01cc0930c3a19543148025033e004c8c9804f00720012049cb1d0126067c00c80b903e2390c12f4013800600940cf8185098201cc9cc916907520e9c3438aff0c7a04c40098082812718741a0919317f9022600180110a6d020e30e80230022006c8c98d8d0a6e35bc32c80f51082261a011d1930036004430e819f0be636341cc8537223e008c25c822f0af61a241d881f71832001494680888047004400d85f30a6e464c6c680250c3a02fc05e80230b5a41e4041809301524302070c629074a0372054c00520f2447c29b819f073236341018179038a1b3c02d4093833e004430e862702f21ecc5e24083833e3b4c94183d1008e3d6409a862915f20d241d4911f0a6e0e6400280dd055624344c64023817e00442f9911f0a6e464c012927304a6) (ReplayFast.packedGroup 6 0x2040218011261a4974011802b095e18748c9800507aa14ac0248399003636bc07c85370c9e016a024c19f0102010c01583d5009218742d78021011e41ba024c19f0102010c0158011008a18748c9822d24e609540718021009208cc474920d11f20be41ea91990ee2007c2d7808e8093067c8c980050102010c008822d24e6095401586b9008a1874025922f23aa248c2578d051a06466429b80b70092007a071c19f0102010c8c98005073200040258233019b048c47340cb87d600aa04bce351356020404b89aa810712bc0154045935201149b0897c808b27fc04180cb12c226a40cf8931019a01148c98011000a00ac4f28be10ce214ac07290bf049a007c0fd838b16dd020e4d4808301c627fa041c0cb033e24c406689e501ca020a065c9a9019627fa066c9a9019a082c8f0889f13fe18848b381ed01de179c04a811f9dd24e92066c9ff070203344f281251202275408f819f126247844be92330e1e1da485a8563005643ec3d8801e819b03344ff4125870215a47bd89fe823f067c072411d8c46493a08ac00f1409042e266801e81b3463c06c40ff9f6e007a06fc555003d023e986925d011e01268c9801300920bec82f8d60811f00448c9800501be03fc48e8923011e249a07fc01101fe1ae48c9801302360e0c5bc8537223e359206fc0112326001400980df119e237c46588af11a614942cb82f7217204261ea802a81ff2254207922f023606fc5f040fb93c241d2076c11b200d03ae6d98dad0a7631a2074c8e3023623da073c6030055038606a8af3237d03760a6864a817719ec19240b5933a022e7f2899a80a7134404540378ac2007e05a8021003e014c05d8036803f014c00f838101763f9488c823b000209344f940bb816a213400f40b580a63f944cf405380a627e402289a080a727e400f8053015b02040c2405380a6464c002405392ee02b44e7888d003e26840de938f033e004c040805313be24ac4ac89f707aa0be43388597131631044f540ad93f2007c2b48f7b0702268201bcfe512ad007e01b8fe5003e268201bc1ad13f1007e01b819f01ba007c0279361210e02d405680bb0d2a046c7f288d481773f944ba403793f2032c00fc0e1017627e4022801101ce02ec46b89df0236011447e888d033e02048c989f7003e00144bb859703b64b3c01b814f0c521e72073c0bb12b20bdc46b819f139e038c4ef81bd07aa014c0a78c4481c7011400840e1833e02ec49540dd9fca24a205dcfe5035902d63ee8fe513b902ce3b5871100420c62056cfe513d102ae07a8e46813f03d408a409b86661422015c02b1fca1f3202cc5bd0476048a015c9c5013e00ac4c383950f3e027c015898701362eba015c8550056261c012809f0136007e1ba839b00b2007a015c61d001600ac7c9804281470204021409f813e23c40228986813f0a9c0098017122a1d8c4b482a7013626ec4a28987232602040088005138626d42cb8671036e131c30088c70396272204dc0eb0136158c9c689868137026c9b089868137027c4a282f7118e06bc04d88f112d2261c0408011138626d40c081750f5d027e009809b81d60374189809b0102000a04dc8550ac21884005814703ce063c14640958c420e1c8ff8b2281233e8c70e89d8811f067c01185e901362452041c96113de2f849634081804a002c06440658cee05b488c867702c602041cf911500ca286a040d1190cee02040bf81d320823f9411540818d0a446401c8fe5068e129c33a867702da4aac5998257029208aa036ca530ce901ae59c81a9015a2d0a01cc303222a3ee4343868512820e6c1da8173033e06aa01bc68716ea2c3a015d0cd047e10ac09385b4803319bc4054003807e010c04780290016433431282a717b2000c3448fa50fc22ff4002801907160ec48a88039178200ac07a80f110520b2c9a0822d1d862034059806d07d6099a015c00b204d006601b80430052006405c8e430056031c20180b900164c2433388550bba109425c8813242d010e022802917b201ac022803f0086023c014800b219a0ee49a8800504aa199c2cf80010d122bc41ff81f30b820202021c045005200fc00590cd0c4a00dc002825502961a241be80390086020c33384d709aa1a6c2da4043807e00a401b92cf27a6002c866862527260c4408685d521f100de5ec8029801600fc31281df00520b2c85a800b0c4a289432c4029801618942dd80950016189432a86830cb2126c160867f03ce00a41e791530af6311a014c00b0c4a196424d80430b3643345fe8857012224ec022859f0b2a199c32a8683070e3b04160822d0cfe00fc1538fbb244e09a45c280f50ab63ef41a880291172047c0ec8261140e00dc43f40958016189432a8683008a0e1c32c8ec1058200fc0ef8079067e009c0514091801619a4984408f808a0e6201fc37900164334022862503ce30e48cd808f0086199c2ca86690b3e166c93291c3007e195431480910d120eb456a85d5204e0a3458380f1059e0b2c34d903b0156025404f8933235a03a45ad81670001027e092856a812b0024290856b02060722048c37924ca466c312800b03ce433459f86830b02409c1468009144a15ac16782410311023e021919b0cd2023c41b8ee0811f189400583790cd2499432a859f0cce1a0c2e081910d3620a2021d309001701142f685f30016))) (q (q (ReplayFast.packedGroup 6 0x4e00380030012279c0cf893501f2004c00dd12b020e1a52009c19f0006041c008803900260e2c13e4013800e000c0cf893500220e0407c92f112c613e4012801b000a010c38a87091e1208b40a640078022004c1bf800700720efa003c003033e041c00980f9033e000c1aa862500220ddc1bf92f112c6001c05f80c114120e2c01e811f011900f6001800913ce27c40cf893501f20d5447080c501da018c024817b01f6025a003c013002203e40cf8003126a00244f3837713e2229c00388e1018a4a9402487070d1204ac389838b00a20012003c00313e2004c00880f906aa067c003808c8027000c0098113007a0674004800313ae44ac481808500ce040c02240678006275c01e8903010a03e4144802780e2009a01ec0f905f2004400189d7026a04c44538025008a009c38687070f2e1c6492c838b0d0e337c34491b1024e0122012c0030121004e00189f08013000c00489f10026004407c83550ace04cc1c0820b039a009493b9010802703e4001801305f2019c01e89d7026a04c45b88091008900f6009806700220dfc264856f01f20be40018c03019204d445092c502fa1a5c978877d0f061e043bd89630e161d1c39187870ce614541c7838d0136225c2c98507043204640ff803d0056038c06140678022019c1bb8003014e275c09a80850261029e0858067014e000c0cf81070201040e0cf859d0c2e17444db40f9824a000c4bf40ef806e436a073cdbd18d614ec6db40cd81b6033454b400b81f22ee2004ca6b20fe04b4265867b0cfe13b4004800b1596493c33485a101ce0cec59840e7a4ca21b2005c009020619fc33d812d009a002c2d9866922aa2c82005c56700ce19fc0a0813d027200242b3810309da15940338ecb0016057425b815501ce4c745738517004203ba0a0c5ad02863b2c00185f4801313b433d8ecb17d616e42d98003001205042fa8143825a132c689921304420c8418841418cfe159c033867b09da2fac2dc813d0282017493541419d96004209ec02d061a39f410e89af263904e609c926a8277366493741379b5e2a6c06b8db8826b000c470412d8fba04b2098c003120504b600185310f4a26aa094c35d0089024604880108203300c25b8b56812302449b0897e8123240c11989d7004e1c3438087530072017c002809111c2021415982831ee610cc04184628123009c3838713070221344b1804307160eea003c8a7024a25fc0cf893505f20a0c0088275000e0114174886b00fe04ac094408d870e189471a897f126a0be44eb8045114e0ddc745920100e6279c2638435109a082c4b18101011a001455b812b0ada21ac04889f114721df43b281091cfd04ae3428647163502362de85970ce209340468fa70b16161c64141298b2e0012093c6290c9210a4002882b00890476769811c824b4d84008410f81822a4a077c4b7180603bc6e040f9943a035c5dd40ef9b9214ec63640e589362a4a040c64301021a1200fc0630092007a015c3e70055038e1f4802a81c30f9401540db880a00aa06bc40b0055033620e802a819314a401540c58a7215aa05ec53909b902de29c8196815b14e476840a38a72066200fc557003d02762ac801e812f157400f4095888e007a049c553003d023e2a6801e8113113400f40878886007a040c579003d01ee2a8801e80e7158c00f40678abe007a031c4d3003d018600189a680b701ec07040518ce2014202ac02100c5012e00183468087008419c404180420c5a01ec0210469009e0109232802b015400a402583e644d2011c30b021d006e3f288088027000c08940119356000e0018011004602b2008cfe50112000c04b80130049000e7f2802b0042010c01280030112008c8c9819f000a0204008807323ea4c3412b801b013a363429b911f254d000e7f28043004a000c1d580892326019c01e808680071a24448806100860094001819f0d0e19348778027017a4fbc0f780410c4e024c0b7404180460042013c0610046010c6f5801f23261604047866b05ea4b8400890870046067c04480432326001407180270056016c000804b0a56010445e408f808600948fa802306e63f8c939829e80c3007c0448043004a008c001919300f2451c71681f5032a2b94016802f061e224472b91f50d0e4b84336829f15fe3f9407185ad01ae01140138ce719c62e6c0308cd317de10dc626408980864d8401240438046004a01fc02b00421412014c5050055008e00580038cea032401f801f00460094027819f002600a4344838b0006010c3fe4003804600940648013033e00a434483b1182a18748a7828d012a000a021d0a915b2209c0d28ec2807f18740118025261a067c96486591fca004c01485a700061a2425a8561132a0c02011c19f019200fc01140259fca464c0bf819f014600940cf9193000a010c02580210001010e021804480ff1a143448629174d010e8c9800500860332024c575003d010e0109193000a165c021861f0092204449c80db127e18a403f4049a326001433891750e1a1c1c3c88713004601442f480888087464c002819f008624744a48123232605fa021d1930c3a330c0cf8081008600ac00886b92326001402d83d50092012c9178d008093464c0cf80810086004402d802b008a4664024801e80b7001447c8951018a09346c68b790a6e447c6a04049833e) (ReplayFast.packedGroup 6 0x40018021096e003400e81208003000c00a8569000200840cf8e350c46047400c928f005100668d58569000e4e8c648803b097e009c05f804700c2025400280e48003001c00a800502d605b40018f470392006405f80f504ae00340108001003a46ac7b080470cfa2e343048688803b020c4e8824d128d00667a381c915d63bd47a3801901a600c400e83870176074200ec01d005500c64258f60805712dc0068021010601ac479401d829a0a8200cc1c900f2035425f800d0306008400c81d1070e020c479805b00d500660398a93255500560038035002e000c018819f000e0014010801d0002026400c811b00564b1c00a401d833e0954022825704aa02fc020801d2251013604f80ab0d09012604188c880130024422404780120df2020c00916d900ee0048af0807300241c440058a660012015c00901690056004893c801f086c026921301410036004800301e6003c00681051b710036006800f01823bd454d80d71b5d003e00280070a66005c2008137000a001c299800f002e10046dc800100ae05940b58f4702da305c5de8b57015e326c6bc80fd0076075c16a8039002a038401580b08073001c0b28c1702da326c0b58bbd1e8e2d5c0068047001e00040cf8213048a0a9c1248fce802b030c0718014801f00340038017000a003c299907901a61004014400d9af20014004803922323f94674827304b609c46e580011536268c00680cb1b7100e60048005000e14cc04540358a6a0012018c00901510066459812311b1004e06d8bba8017004404e40098042001488c8005008200c400c800926c2000c3e3803900ba421c6c6800b022e046c0748237046636e46728d991eb20b240098b53034631aa005c00500621f1c02e80090cee002c0b4816b20d20ef4248839f1fe5002e00290871b1a000c0208677177a12dc311800b006a05b4847930680173d640054045803a00b409f4041800a12ac018801900124d84001803901060114010804911ee25bc17c9087002e363411b86230466010467287071d3600a40288037178501460028009258a421c4ec4049800a00e400c86750bd24d8400186770a46046c32d80490cc2198c17a82f916b2139488a8a9d0ece18a4123806d0f22171c4bc4049800a00e400c811b00621f1c33b852300ba0c6438787691d5600dc88c811d0c464a3c23f8efb005101160108005007200640018009138e046c9b0896b0d2a421c4e54031808a020c0184045800a011407780650f890116002837f076e0e2c024803900064d844448b59008a19dc29180b31d550126022801900124d84001803912de271c077817d0042401a022c00506fe00e400c800926c2000c3e3805d2782046c84389d9138e22241db80ef129e0e2c0be856f172d00c6002837f003200249b080030f8e00e402e80312782046c84382f913b20edc1c587c500ca1abc07740318f8a0014018867702d200845de4031800632448a287c480330084002867500124d8400187c7007219dc291803109f222dc46682f9098a44646c688d90cde032c02288a90466010467287070b6216b43b680191b56141c2cb81090ade237446480950fd1011600280030f8e00e488c88d906fe222402c88b28063000c3e3803111a1010e0408026807b3d1c90e4039800a017401c80311fca446490384b70042010c022803d021224640658d8d1b71011601c803100ba002448f8109122d010e00280391fca12dc02e9207004236ba01cc017007200f6002800900ba3f9449040398c4600e400280310cee01746c680030a4612ac492892d0cde032c010803d16664bc42b6867f1d2a0294066403d8006008401e4039806201746c68003124a24b406580211b7200e4599803d82fe02640004039800600846ba80ab1c8e3d6c54b80bf265a099412b80008063421c0024027a33a12da008c01101d50096723903f0051007e33a80048037095c12a80cf005a056200bd1190009004e7de92e502dd004622a80d701cd00263ee8004800f19dc002c011000a00240098007002e159486d81cb027649bc15e811d10262cdc2758052802f001c002856521b6017c009c0050006001c311843f0aca07a433380d919d900261fb8005800600449b0803111c225fc00389e70022005c49a800506fe03bc0be8a8f18623c2a002c97f002e24d417c8031034e238400389e7120600140228289001240d44f8801302fa2a3c1ae4013806e012400f806300fe1a241b285950cd90026002804513ce001c4bf803111c2005c481893505f21d843b587190eda009c3889259006e4a941c58009009e1a244f88a3912c615b4262809a800b001c4f3897f0062238400b8011034e188c48189350b3a017c313800500361d840138013006e27c451c83930049006e00b8031034e23844bf800713ce229c008903513e2004c00d827502fa3aac107858f16f900c600381cb0021009e38c84c702fa01bc09440258a6e032c5e5401b9f7a028c05b802f09ae04440f9857f0a4219b434682231ac100260248009003d004e02480fe80131ffc3444007800e13e4004801101f20d54001819f0026006c0128c27011a01cc3f08add005a00c405e40258022006c00480f9033e000c49a89e7000e00941058695022e004c022890305120154013817b0f7500960cf80748037001c001800913ce03e40cf801b1269)) (q (ReplayFast.packedGroup 4 0x6c005401980020ea40038005006a067c0b78f75017a00dc340847d0072024c0e44013803e16b400184b7000e001401a819f24ea1a6c71a9341027e2e3c0048d3e801b005c0038165000200ac1d483b1000a1ed47a3801d0d0a004c77a810f0019004e001814d0bb616e435c8026801b00743428f47000e007c00c800d02d6004c0b68165000a000c000804f27fe04541a683d3010e182401e8020803b001c0b280010f6a008c0018f47003e0064006816b002605b401583af07520ec4027819f005a44341a68309003a0304034864b006605341e99327088a44140449341015a4e74010401d9e8e00041d48ef5003900b600193ff208a0372015c007000a007c000804f0d0e0d2c00b802b005205941a792851d924f1a015c689000e0014001824b2746039400a80608027000402780131771008e01680012462490c011400b8002013c0148f5b096e2c942b480df015a002a013c6230055002e000804f001500865848048803b000c2dc814d0bb6188c924802a8037000417590792219003e00087b5166e003c88640018006001c00280210002005c00e803f0042007c000801b27464c540ac810d0cda16b4248401b802e006c000402180020594003401d87fe100401780d102b10066001804c802b000c25b80370c3202540214001802e) (q (ReplayFast.packedGroup 3 0x5c00580c10012003c072814d0095003e0048001009e0034014800b01e203dc0608017000612dc01583a9002a00dc025800f0022188c23e40118002001c0cf8327010e023c03d8039039204bc0af8af920ad003e01b8001075e0ea47dd82c5011e4f8a004c001009e0034014800b01e20022005c0170002013c00680290056001c00280030602009494c40098056003400b8009003e16b40018001009e00a425b8623075e41e45d583a90762002c71a8013032628bc77483271f7200543418010801700041d790791756001c0cf8ed30032057c007400980020ebc83c8bab009e00a41d483b10006001c0b180090412) (ReplayFast.packedGroup 1 0x18001009e001403b807d0172031c14084bf16aa217a002c007000a002400b8d8c8013000401583b1000e0014027800d0052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29493 : (runProg 6 (evenMask 217) (s29493,get4 s29493 0) p29493).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h20 h48 h64 h76 h84 h88 h92 h98 h100 h112 h114 h123 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u60 := (R u64 (R u62 (R u48 Z3276 48) 62) 64)
  have u56 := (R u64 (R u62 (R u48 Z3278 48) 62) 64)
  have u32 := (R u64 (R u62 (R u48 Z3280 48) 62) 64)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s29493 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4331,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z779 u12 12) u32 32),Z6713,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R Z1816 u100 100),Z7235,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7823,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z263,(R Z4614 u60 60),Z263,Z263⟩,⟨(R u20 Z990 20),(R (R Z6829 u88 88) u92 92),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1977,(R Z7413 u92 92),Z1977,Z1977⟩,(R (R u126 (R (R Z3210 u122 122) u125 125) 126) u128 128)⟩,⟨⟨(R u1 Z398 1),(R Z5308 u60 60),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1268 121),Z6914,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2204,(R Z7570 u98 98),Z2204,Z2204⟩,Z3531⟩,⟨⟨Z621,(R (R Z5587 u32 32) u100 100),Z621,Z621⟩,⟨(R u126 Z1542 126),(R Z7058 u92 92),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2449 u112 112),(R (R Z7696 u88 88) u92 92),(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4412 u56 56),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z847 65),Z6741,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1833,Z7261,Z1833,Z1833⟩,(R u126 Z2813 126)⟩,⟨⟨Z295,(R (R Z4721 u56 56) u60 60),Z295,Z295⟩,⟨Z1073,(R Z6846 u92 92),Z1073,Z1073⟩,⟨(R u71 Z2018 71),(R Z7453 u98 98),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3353⟩,⟨⟨(R Z464 u12 12),(R Z5379 u56 56),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1322,Z6942,Z1322,Z1322⟩,⟨(R Z2241 u123 123),(R Z7590 u92 92),(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3595⟩,⟨⟨Z654,(R (R Z5630 u32 32) u60 60),Z654,Z654⟩,⟨(R u127 Z1588 127),Z7105,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u121 (R u114 Z2542 114) 121),(R Z7729 u88 88),(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4474 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u114 Z909 114),Z6774,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1899,Z7294,Z1899,Z1899⟩,(R u127 Z2862 127)⟩,⟨⟨(R u71 Z322 71),(R Z4992 u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1119,Z6870,Z1119,Z1119⟩,⟨(R (R Z2082 u100 100) u112 112),Z7482,(R (R Z2082 u100 100) u112 112),(R (R Z2082 u100 100) u112 112)⟩,Z3413⟩,⟨⟨Z493,(R Z5444 u100 100),Z493,Z493⟩,⟨Z1378,Z6981,Z1378,Z1378⟩,⟨(R (R Z2319 u46 46) u61 61),Z7614,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3651⟩,⟨⟨Z692,(R (R Z5702 u56 56) u100 100),Z692,Z692⟩,⟨Z1659,(R Z7145 u98 98),Z1659,Z1659⟩,⟨Z2625,(R Z7754 u92 92),Z2625,Z2625⟩,Z4067⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4546 u60 60),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u20 Z974 20),Z6804,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R (R Z1945 u46 46) u54 54),Z7339,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z339 7),(R (R Z5054 u56 56) u60 60),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1148 7),Z6892,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2151,(R Z7521 u88 88),Z2151,Z2151⟩,Z3451⟩,⟨⟨(R u76 Z577 76),(R Z5504 u60 60),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1476,(R Z7012 u98 98),Z1476,Z1476⟩,⟨(R u126 Z2382 126),(R Z7662 u98 98),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3707⟩,⟨⟨(R u7 Z720 7),(R Z5780 u56 56),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1738 u50 50),Z7193,(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨(R Z2660 u123 123),(R Z7798 u98 98),(R Z2660 u123 123),(R Z2660 u123 123)⟩,(R Z4243 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4358 u56 56),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u76 Z795 76),(R Z6720 u88 88),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1821,(R (R Z7240 u88 88) u98 98),Z1821,Z1821⟩,⟨Z2764,Z7829,Z2764,Z2764⟩⟩,⟨⟨Z269,(R Z4642 u60 60),Z269,Z269⟩,⟨Z1032,(R Z6833 u88 88),Z1032,Z1032⟩,⟨(R u7 Z1987 7),Z7433,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩,⟨⟨(R u65 Z422 65),(R Z5337 u56 56),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1276 121),(R Z6922 u92 92),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2212,Z7576,Z2212,Z2212⟩,Z3564⟩,⟨⟨Z631,(R Z5598 u32 32),Z631,Z631⟩,⟨Z1547,Z7064,Z1547,Z1547⟩,⟨(R u48 Z2463 48),(R (R Z7705 u88 88) u98 98),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4422 u32 32) u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z854 65),Z6749,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1837,(R Z7267 u98 98),Z1837,Z1837⟩,Z2825⟩,⟨⟨(R u7 Z304 7),(R Z4934 u56 56),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1077,Z6851,Z1077,Z1077⟩,⟨(R u71 Z2023 71),(R Z7463 u98 98),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3373⟩,⟨⟨(R u76 Z470 76),(R Z5394 u56 56),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1338 u92 92) u122 122),Z6952,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨(R u48 Z2247 48),(R Z7594 u92 92),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3613⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5648 u32 32) u60 60),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u127 Z1592 127),(R (R Z7118 u88 88) u92 92),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u121 Z2550 121),(R Z7739 u92 92),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4483 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z919 20),(R Z6785 u98 98),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1909,Z7300,Z1909,Z1909⟩,(R u127 Z2869 127)⟩,⟨⟨(R u71 Z327 71),(R Z5009 u56 56),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1125 u88 88),Z6878,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u57 Z2095 57),Z7492,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3422⟩,⟨⟨(R Z517 u12 12),(R Z5462 u60 60),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R Z1389 u92 92) u123 123),(R Z6985 u88 88),(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,⟨Z2326,Z7623,Z2326,Z2326⟩,Z3663⟩,⟨⟨Z699,(R Z5715 u60 60),Z699,Z699⟩,⟨(R u65 Z1698 65),Z7153,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2637,(R Z7760 u92 92),Z2637,Z2637⟩,Z4088⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4559,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u20 Z978 20),(R Z6808 u92 92),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1953,(R (R Z7354 u92 92) u98 98),Z1953,Z1953⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z343 7),(R Z5233 u60 60),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1171 71),Z6896,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z7526 u92 92),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3469⟩,⟨⟨(R u76 Z585 76),(R (R Z5530 u60 60) u100 100),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1490,Z7021,Z1490,Z1490⟩,⟨(R u126 Z2394 126),Z7673,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3713⟩,⟨⟨(R u71 Z733 71),(R Z5793 u56 56),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1770,Z7198,Z1770,Z1770⟩,⟨Z2666,(R Z7802 u98 98),Z2666,Z2666⟩,(R Z4248 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4364 u60 60),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z808 u112 112),Z6729,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1825,(R Z7244 u88 88),Z1825,Z1825⟩,⟨(R Z2770 u125 125),Z7839,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z285,(R Z4699 u56 56),Z285,Z285⟩,⟨Z1051,(R Z6838 u88 88),Z1051,Z1051⟩,⟨(R u7 Z1995 7),(R Z7437 u88 88),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3319⟩,⟨⟨(R u65 Z430 65),(R (R Z5350 u32 32) u60 60),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1282,Z6928,Z1282,Z1282⟩,⟨Z2224,(R Z7582 u88 88),Z2224,Z2224⟩,Z3570⟩,⟨⟨Z644,(R Z5609 u32 32),Z644,Z644⟩,⟨(R (R Z1577 u32 32) u63 63),Z7075,(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨(R u64 (R u48 Z2474 48) 64),(R Z7714 u88 88),(R u64 (R u48 Z2474 48) 64),(R u64 (R u48 Z2474 48) 64)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4458 u32 32) u56 56),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z869,(R Z6756 u98 98),Z869,Z869⟩,⟨Z1844,Z7274,Z1844,Z1844⟩,(R (R Z2850 u56 56) u63 63)⟩,⟨⟨(R u7 Z314 7),(R Z4954 u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z6858 u98 98),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z2053 u56 56),(R Z7467 u98 98),(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3380⟩,⟨⟨(R u76 Z478 76),(R Z5412 u56 56),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1346,(R Z6963 u98 98),Z1346,Z1346⟩,⟨(R u76 Z2272 76),Z7598,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3635⟩,⟨⟨Z680,(R (R Z5661 u60 60) u100 100),Z680,Z680⟩,⟨(R u127 Z1598 127),(R Z7123 u88 88),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u114 Z2599 114),(R (R Z7744 u92 92) u98 98),(R u114 Z2599 114),(R u114 Z2599 114)⟩,Z3875⟩⟩,⟨⟨⟨Z88,(R (R Z4504 u56 56) u100 100),Z88,Z88⟩,⟨(R Z964 u84 84),Z6791,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1920,(R Z7322 u92 92),Z1920,Z1920⟩,Z2916⟩,⟨⟨(R u71 Z331 71),(R Z5026 u56 56),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1129,Z6884,Z1129,Z1129⟩,⟨(R u121 Z2119 121),Z7499,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3428⟩,⟨⟨(R u76 Z523 76),(R Z5471 u60 60),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R Z1393 u123 123),(R (R Z6993 u92 92) u98 98),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2336,(R (R Z7635 u88 88) u98 98),Z2336,Z2336⟩,Z3671⟩,⟨⟨Z704,(R Z5744 u56 56),Z704,Z704⟩,⟨(R u65 Z1704 65),Z7166,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2643,(R Z7766 u92 92),Z2643,Z2643⟩,(R Z4114 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4580 u56 56),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u20 Z982 20),Z6813,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1965,(R Z7359 u92 92),Z1965,Z1965⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z364 71),(R (R Z5256 u60 60) u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u20 Z1194 20),Z6900,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R Z2185 u122 122),(R Z7541 u98 98),(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3501⟩,⟨⟨(R u76 Z594 76),(R Z5549 u60 60),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1498 u125 125),Z7030,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u48 Z2408 48),Z7684,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3719⟩,⟨⟨(R u71 Z742 71),(R (R Z5814 u56 56) u60 60),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1790,Z7206,Z1790,Z1790⟩,⟨Z2697,(R Z7810 u98 98),Z2697,Z2697⟩,Z4275⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4383,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z830 1),Z6735,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1829,(R Z7253 u92 92),Z1829,Z1829⟩,⟨(R u126 Z2806 126),Z7847,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z290,(R Z4704 u60 60),Z290,Z290⟩,⟨Z1058,(R Z6842 u92 92),Z1058,Z1058⟩,⟨(R u71 Z2010 71),(R Z7446 u92 92),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3326⟩,⟨⟨Z446,Z5368,Z446,Z446⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z6936 u92 92),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R Z2236 u123 123),(R Z7586 u88 88),(R Z2236 u123 123),(R Z2236 u123 123)⟩,Z3589⟩,⟨⟨Z650,(R (R Z5615 u32 32) u60 60),Z650,Z650⟩,⟨Z1582,(R Z7084 u88 88),Z1582,Z1582⟩,⟨(R u57 Z2522 57),(R Z7719 u88 88),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4463 u32 32) u60 60),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u114 Z897 114),Z6764,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1893,Z7283,Z1893,Z1893⟩,Z2855⟩,⟨⟨(R u71 Z318 71),(R Z4977 u60 60),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1108,Z6864,Z1108,Z1108⟩,⟨(R (R Z2078 u100 100) u112 112),Z7472,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,Z3386⟩,⟨⟨(R u76 Z482 76),(R Z5429 u60 60),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1363,(R Z6972 u92 92),Z1363,Z1363⟩,⟨Z2295,(R Z7607 u98 98),Z2295,Z2295⟩,Z3644⟩,⟨⟨Z684,(R (R Z5678 u60 60) u100 100),Z684,Z684⟩,⟨(R (R Z1655 u92 92) u128 128),(R (R Z7129 u92 92) u98 98),(R (R Z1655 u92 92) u128 128),(R (R Z1655 u92 92) u128 128)⟩,⟨(R (R u114 (R Z2611 u98 98) 114) u122 122),(R Z7749 u92 92),(R (R u114 (R Z2611 u98 98) 114) u122 122),(R (R u114 (R Z2611 u98 98) 114) u122 122)⟩,Z4055⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4520,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z969,(R Z6798 u98 98),Z969,Z969⟩,⟨Z1925,Z7329,Z1925,Z1925⟩,(R (R Z2930 u88 88) u128 128)⟩,⟨⟨(R u7 Z335 7),(R Z5048 u56 56),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1139 7),Z6888,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2126 121),(R (R Z7512 u88 88) u92 92),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3445⟩,⟨⟨Z545,(R Z5486 u60 60),Z545,Z545⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6997 u92 92),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2345 u125 125),(R Z7646 u92 92),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3690⟩,⟨⟨(R u7 Z713 7),(R Z5758 u56 56),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1734,Z7176,Z1734,Z1734⟩,⟨Z2651,Z7780,Z2651,Z2651⟩,Z4215⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4591,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u20 Z986 20),Z6817,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R Z1973 u98 98),Z7379,(R Z1973 u98 98),(R Z1973 u98 98)⟩,(R (R (R Z3123 u92 92) u122 122) u128 128)⟩,⟨⟨(R Z386 u88 88),(R Z5275 u60 60),(R Z386 u88 88),(R Z386 u88 88)⟩,⟨(R u57 Z1242 57),Z6910,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2189,Z7561,Z2189,Z2189⟩,Z3521⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R Z5578 u56 56),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R u126 Z1535 126),Z7048,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u127 Z2441 127),(R (R Z7692 u88 88) u92 92),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3733⟩,⟨⟨(R u71 Z749 71),(R (R Z5835 u56 56) u60 60),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1805,Z7221,Z1805,Z1805⟩,⟨Z2735,(R Z7814 u98 98),Z2735,Z2735⟩,(R Z4306 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4332,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u76 Z785 76),Z6715,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1817,Z7237,Z1817,Z1817⟩,⟨Z2757,Z7824,Z2757,Z2757⟩⟩,⟨⟨Z266,(R Z4615 u60 60),Z266,Z266⟩,⟨Z1023,(R Z6830 u88 88),Z1023,Z1023⟩,⟨(R u7 Z1981 7),Z7418,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u65 Z415 65),(R (R Z5310 u56 56) u60 60),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1270 121),Z6916,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2207,Z7573,Z2207,Z2207⟩,Z3534⟩,⟨⟨Z625,(R (R Z5588 u32 32) u100 100),Z625,Z625⟩,⟨(R u126 Z1544 126),(R Z7060 u98 98),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u48 Z2459 48),(R (R Z7697 u88 88) u98 98),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4414 u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z849 65),Z6743,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1834,Z7264,Z1834,Z1834⟩,(R u126 (R u114 Z2815 114) 126)⟩,⟨⟨Z296,(R (R Z4722 u56 56) u60 60),Z296,Z296⟩,⟨Z1074,(R Z6847 u92 92),Z1074,Z1074⟩,⟨(R u71 Z2019 71),Z7454,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3355⟩,⟨⟨(R Z466 u12 12),(R Z5380 u60 60),(R Z466 u12 12),(R Z466 u12 12)⟩,⟨Z1331,Z6943,Z1331,Z1331⟩,⟨Z2242,(R Z7591 u92 92),Z2242,Z2242⟩,Z3596⟩,⟨⟨Z657,(R (R Z5644 u32 32) u56 56),Z657,Z657⟩,⟨(R u127 Z1589 127),(R Z7107 u88 88),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u121 Z2544 121),(R Z7732 u88 88),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4476 u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u114 Z910 114),Z6780,(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z1902,(R Z7297 u92 92),Z1902,Z1902⟩,(R u127 Z2865 127)⟩,⟨⟨(R u71 Z324 71),(R Z4997 u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1121,Z6874,Z1121,Z1121⟩,⟨Z2083,Z7485,Z2083,Z2083⟩,Z3415⟩,⟨⟨Z512,(R (R Z5451 u56 56) u100 100),Z512,Z512⟩,⟨Z1379,(R (R Z6982 u88 88) u92 92),Z1379,Z1379⟩,⟨(R (R Z2320 u46 46) u61 61),Z7616,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3653⟩,⟨⟨Z693,(R (R Z5703 u60 60) u100 100),Z693,Z693⟩,⟨(R u1 Z1663 1),(R Z7147 u98 98),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2632,(R Z7755 u92 92),Z2632,Z2632⟩,(R Z4072 u32 32)⟩⟩,⟨⟨⟨Z141,(R Z4548 u60 60),Z141,Z141⟩,⟨(R u20 Z975 20),Z6805,(R u20 Z975 20),(R u20 Z975 20)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z7343 u88 88) u92 92),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z340 7),(R Z5205 u56 56),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1149 7),(R Z6893 u98 98),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z7522 u92 92),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3454⟩,⟨⟨(R u76 Z579 76),(R (R Z5506 u56 56) u60 60),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1484,(R Z7015 u98 98),Z1484,Z1484⟩,⟨(R u126 Z2384 126),Z7668,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3708⟩,⟨⟨(R u7 Z722 7),(R Z5781 u60 60),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1765,(R Z7194 u98 98),Z1765,Z1765⟩,⟨(R Z2661 u123 123),(R Z7799 u98 98),(R Z2661 u123 123),(R Z2661 u123 123)⟩,(R Z4244 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4360 u56 56),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u76 Z796 76),(R Z6721 u92 92),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1822,(R Z7241 u88 88),Z1822,Z1822⟩,⟨(R Z2766 u125 125),Z7830,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z270,(R Z4643 u60 60),Z270,Z270⟩,⟨Z1044,(R Z6834 u88 88),Z1044,Z1044⟩,⟨(R u7 Z1990 7),(R (R Z7434 u88 88) u92 92),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨(R u65 Z424 65),(R Z5338 u60 60),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1277 121),(R Z6924 u98 98),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2217,(R (R Z7578 u88 88) u92 92),Z2217,Z2217⟩,Z3566⟩,⟨⟨Z635,(R (R Z5605 u32 32) u56 56),Z635,Z635⟩,⟨Z1553,Z7069,Z1553,Z1553⟩,⟨(R u64 (R u48 Z2464 48) 64),(R (R Z7707 u88 88) u98 98),(R u64 (R u48 Z2464 48) 64),(R u64 (R u48 Z2464 48) 64)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4428 u32 32),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z856 65),Z6751,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1838,(R Z7268 u98 98),Z1838,Z1838⟩,Z2838⟩,⟨⟨(R u7 Z305 7),(R Z4935 u60 60),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1079,Z6852,Z1079,Z1079⟩,⟨Z2030,(R Z7464 u98 98),Z2030,Z2030⟩,Z3375⟩,⟨⟨Z473,(R Z5395 u60 60),Z473,Z473⟩,⟨(R Z1339 u122 122),Z6955,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u48 Z2253 48),(R Z7595 u92 92),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3620⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z5650 u32 32) u56 56) u60 60),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u127 Z1594 127),(R Z7119 u88 88),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u121 Z2551 121),(R (R Z7741 u92 92) u98 98),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4494 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z924 20),Z6786,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1911,Z7302,Z1911,Z1911⟩,Z2874⟩,⟨⟨(R u71 Z328 71),(R Z5010 u60 60),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1126 u88 88),Z6879,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u121 Z2112 121),Z7494,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3424⟩,⟨⟨(R Z518 u12 12),Z5464,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1390 u92 92) u123 123),(R Z6988 u88 88),(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩,⟨Z2330,Z7624,Z2330,Z2330⟩,Z3665⟩,⟨⟨Z700,(R Z5722 u56 56),Z700,Z700⟩,⟨(R u65 Z1700 65),Z7154,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2638,(R Z7761 u92 92),Z2638,Z2638⟩,Z4091⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4576,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u20 Z979 20),(R Z6810 u98 98),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1954,(R Z7355 u92 92),Z1954,Z1954⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z344 7),(R (R Z5244 u32 32) u56 56),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1172 71),Z6897,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2166,(R Z7527 u92 92),Z2166,Z2166⟩,Z3470⟩,⟨⟨(R u76 Z587 76),(R Z5539 u56 56),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1495 u125 125),Z7022,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2396 u112 112),Z7674,(R Z2396 u112 112),(R Z2396 u112 112)⟩,Z3715⟩,⟨⟨(R u71 Z736 71),(R Z5794 u60 60),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1773,Z7201,Z1773,Z1773⟩,⟨(R u20 Z2676 20),(R Z7804 u98 98),(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z4256⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4372 u32 32),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z811,Z6732,Z811,Z811⟩,⟨Z1826,(R Z7245 u88 88),Z1826,Z1826⟩,⟨(R Z2771 u125 125),Z7843,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z287,(R Z4701 u60 60),Z287,Z287⟩,⟨Z1053,(R Z6839 u92 92),Z1053,Z1053⟩,⟨(R u7 Z1996 7),(R Z7440 u88 88),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3321⟩,⟨⟨(R u65 Z431 65),(R (R Z5360 u56 56) u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1288,Z6933,Z1288,Z1288⟩,⟨Z2226,(R Z7583 u88 88),Z2226,Z2226⟩,Z3572⟩,⟨⟨Z646,(R Z5612 u32 32),Z646,Z646⟩,⟨(R Z1579 u63 63),Z7077,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u48 (R Z2476 u46 46) 48),(R Z7716 u88 88),(R u48 (R Z2476 u46 46) 48),(R u48 (R Z2476 u46 46) 48)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4459 u32 32) u56 56),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z875 20),Z6757,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1871,Z7277,Z1871,Z1871⟩,(R Z2851 u63 63)⟩,⟨⟨(R u7 Z315 7),(R Z4963 u56 56),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z6859 u98 98),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2059,Z7469,Z2059,Z2059⟩,Z3382⟩,⟨⟨(R u76 Z479 76),(R Z5413 u60 60),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1347,Z6968,Z1347,Z1347⟩,⟨(R u76 Z2278 76),Z7600,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3637⟩,⟨⟨Z681,(R (R Z5669 u56 56) u100 100),Z681,Z681⟩,⟨Z1600,(R Z7124 u88 88),Z1600,Z1600⟩,⟨(R (R u114 (R Z2607 u98 98) 114) u122 122),(R (R Z7745 u92 92) u98 98),(R (R u114 (R Z2607 u98 98) 114) u122 122),(R (R u114 (R Z2607 u98 98) 114) u122 122)⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4506 u60 60) u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z966 u84 84),Z6793,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1921,(R Z7324 u98 98),Z1921,Z1921⟩,(R Z2925 u128 128)⟩,⟨⟨(R u71 Z332 71),(R Z5027 u60 60),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1132 7),Z6885,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2121 121),(R Z7502 u92 92),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3430⟩,⟨⟨(R u76 Z525 76),(R Z5478 u56 56),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u20 Z1396 20),(R Z6994 u92 92),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2339,(R Z7636 u88 88),Z2339,Z2339⟩,Z3675⟩,⟨⟨Z705,(R Z5745 u60 60),Z705,Z705⟩,⟨(R Z1706 u98 98),Z7167,(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2645,(R Z7769 u98 98),Z2645,Z2645⟩,(R Z4115 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4582 u60 60),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u20 Z983 20),Z6814,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1966,(R Z7360 u92 92),Z1966,Z1966⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z365 71),(R Z5265 u56 56),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1206 u32 32) u56 56),Z6902,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R (R Z2186 u98 98) u122 122),Z7547,(R (R Z2186 u98 98) u122 122),(R (R Z2186 u98 98) u122 122)⟩,Z3503⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R Z5557 u60 60),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R Z1499 u125 125),(R Z7042 u88 88),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2438,(R (R (R Z7689 u88 88) u92 92) u98 98),Z2438,Z2438⟩,Z3721⟩,⟨⟨(R u71 Z745 71),(R Z5829 u56 56),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1791,(R Z7217 u92 92),Z1791,Z1791⟩,⟨(R u114 Z2703 114),(R Z7811 u98 98),(R u114 Z2703 114),(R u114 Z2703 114)⟩,Z4279⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4387,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z840 65),(R Z6737 u88 88),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1830,(R Z7257 u98 98),Z1830,Z1830⟩,(R u126 Z2807 126)⟩,⟨⟨Z292,(R Z4711 u56 56),Z292,Z292⟩,⟨Z1064,(R Z6843 u92 92),Z1064,Z1064⟩,⟨(R u71 Z2012 71),(R Z7448 u92 92),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3333⟩,⟨⟨Z459,(R Z5370 u56 56),Z459,Z459⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z6938 u98 98),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2238 u123 123),(R Z7587 u88 88),(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3591⟩,⟨⟨Z651,(R (R Z5622 u32 32) u56 56),Z651,Z651⟩,⟨(R u127 Z1583 127),(R Z7085 u92 92),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u121 (R u114 Z2535 114) 121),(R Z7723 u88 88),(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4464 u32 32) u60 60),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u114 Z899 114),Z6766,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1894,Z7284,Z1894,Z1894⟩,(R u127 Z2856 127)⟩,⟨⟨(R u71 Z319 71),(R (R Z4988 u32 32) u56 56),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1109,Z6865,Z1109,Z1109⟩,⟨(R Z2079 u100 100),Z7473,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3388⟩,⟨⟨Z484,(R Z5433 u32 32),Z484,Z484⟩,⟨Z1364,Z6976,Z1364,Z1364⟩,⟨Z2310,(R Z7608 u98 98),Z2310,Z2310⟩,Z3645⟩,⟨⟨Z685,(R (R Z5685 u60 60) u100 100),Z685,Z685⟩,⟨(R (R Z1656 u88 88) u128 128),(R Z7130 u92 92),(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R (R u114 (R Z2612 u98 98) 114) u122 122),(R Z7750 u92 92),(R (R u114 (R Z2612 u98 98) 114) u122 122),(R (R u114 (R Z2612 u98 98) 114) u122 122)⟩,Z4056⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4523,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u20 Z971 20),Z6799,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1928,(R Z7332 u88 88),Z1928,Z1928⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 Z336 7),(R Z5049 u60 60),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1143 7),Z6889,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2128 121),(R Z7515 u88 88),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3446⟩,⟨⟨(R u76 Z573 76),(R Z5500 u56 56),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6998 u92 92),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2346 u125 125),(R Z7648 u92 92),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3691⟩,⟨⟨(R u7 Z714 7),(R Z5759 u60 60),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1735 u50 50),Z7179,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2652,Z7790,Z2652,Z2652⟩,Z4216⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4592,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u20 Z987 20),(R Z6818 u88 88),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z1974,Z7388,Z1974,Z1974⟩,(R u126 Z3207 126)⟩,⟨⟨Z387,(R Z5283 u60 60),Z387,Z387⟩,⟨(R u57 Z1245 57),Z6911,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2194,Z7566,Z2194,Z2194⟩,Z3524⟩,⟨⟨Z599,(R Z5579 u60 60),Z599,Z599⟩,⟨(R u126 Z1536 126),Z7052,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u127 Z2443 127),(R (R Z7693 u88 88) u92 92),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3735⟩,⟨⟨(R u71 Z751 71),(R Z5864 u60 60),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1813 u100 100),Z7222,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7815 u98 98),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4307 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4334,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z787,Z6716,Z787,Z787⟩,⟨Z1819,(R (R Z7238 u88 88) u92 92),Z1819,Z1819⟩,⟨Z2758,Z7825,Z2758,Z2758⟩⟩,⟨⟨Z267,(R Z4616 u60 60),Z267,Z267⟩,⟨Z1025,(R (R Z6831 u88 88) u98 98),Z1025,Z1025⟩,⟨(R u7 Z1984 7),Z7421,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩,⟨⟨(R u65 Z418 65),(R Z5324 u56 56),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1271 121),Z6919,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2209,Z7574,Z2209,Z2209⟩,Z3550⟩,⟨⟨Z628,(R (R (R Z5595 u32 32) u56 56) u100 100),Z628,Z628⟩,⟨(R u126 Z1545 126),Z7061,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u48 Z2461 48),(R Z7700 u88 88),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4415 u60 60),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z851 65),Z6746,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1835,(R Z7265 u98 98),Z1835,Z1835⟩,(R u126 (R u114 Z2816 114) 126)⟩,⟨⟨Z297,(R (R Z4723 u56 56) u60 60),Z297,Z297⟩,⟨Z1075,(R Z6848 u98 98),Z1075,Z1075⟩,⟨(R u71 Z2021 71),Z7456,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3359⟩,⟨⟨(R u76 Z467 76),(R Z5387 u56 56),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1336 u92 92) u122 122),Z6945,(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨(R u48 Z2243 48),(R Z7592 u92 92),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3606⟩,⟨⟨Z663,(R (R Z5645 u32 32) u60 60),Z663,Z663⟩,⟨Z1590,Z7111,Z1590,Z1590⟩,⟨(R u121 Z2547 121),(R Z7734 u92 92),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4478 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z911 u84 84),(R Z6782 u88 88),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1903,Z7298,Z1903,Z1903⟩,(R u127 Z2866 127)⟩,⟨⟨(R u71 Z325 71),(R (R Z4999 u56 56) u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1123 u88 88),Z6875,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u57 Z2086 57),(R Z7490 u88 88),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3417⟩,⟨⟨(R Z514 u12 12),(R (R Z5452 u60 60) u100 100),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1381,(R Z6983 u88 88),Z1381,Z1381⟩,⟨Z2323,Z7618,Z2323,Z2323⟩,Z3656⟩,⟨⟨Z695,(R (R (R Z5705 u56 56) u60 60) u100 100),Z695,Z695⟩,⟨(R u1 Z1666 1),(R Z7148 u98 98),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2634,(R Z7757 u92 92),Z2634,Z2634⟩,(R Z4074 u100 100)⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4555,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u20 Z976 20),Z6806,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z7345 u88 88) u98 98),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u7 Z341 7),(R Z5206 u60 60),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1167 71),Z6894,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7524 u92 92),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3456⟩,⟨⟨(R u76 Z581 76),(R (R Z5519 u32 32) u60 60),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1485,Z7017,Z1485,Z1485⟩,⟨(R u126 Z2391 126),Z7669,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3710⟩,⟨⟨(R u7 Z723 7),(R Z5784 u60 60),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1766,Z7195,Z1766,Z1766⟩,⟨(R Z2663 u123 123),(R Z7800 u98 98),(R Z2663 u123 123),(R Z2663 u123 123)⟩,(R Z4246 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4362 u60 60),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z798,(R Z6723 u98 98),Z798,Z798⟩,⟨Z1823,(R Z7242 u88 88),Z1823,Z1823⟩,⟨(R Z2767 u125 125),Z7834,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z272,(R Z4644 u60 60),Z272,Z272⟩,⟨Z1046,(R Z6835 u88 88),Z1046,Z1046⟩,⟨(R u7 Z1992 7),(R Z7435 u88 88),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩,⟨⟨(R u65 Z427 65),(R Z5342 u32 32),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1279 121),Z6925,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2220,(R (R Z7580 u88 88) u98 98),Z2220,Z2220⟩,Z3568⟩,⟨⟨Z637,(R (R Z5606 u32 32) u60 60),Z637,Z637⟩,⟨Z1564,(R Z7072 u92 92),Z1564,Z1564⟩,⟨(R u48 Z2472 48),(R (R Z7708 u88 88) u98 98),(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4440 u32 32),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z864,(R Z6753 u88 88),Z864,Z864⟩,⟨Z1839,(R Z7271 u98 98),Z1839,Z1839⟩,(R Z2848 u56 56)⟩,⟨⟨(R u7 Z309 7),(R Z4940 u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1082,Z6854,Z1082,Z1082⟩,⟨(R u48 Z2035 48),(R Z7465 u98 98),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3376⟩,⟨⟨Z476,(R Z5409 u56 56),Z476,Z476⟩,⟨(R (R Z1340 u92 92) u122 122),(R Z6960 u88 88),(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,⟨(R (R Z2266 u12 12) u60 60),(R Z7596 u92 92),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,Z3632⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5655 u100 100),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u127 Z1595 127),(R (R Z7120 u88 88) u98 98),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u114 Z2590 114),(R (R Z7742 u92 92) u98 98),(R u114 Z2590 114),(R u114 Z2590 114)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4502 u56 56) u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z926 20),Z6787,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1914,Z7303,Z1914,Z1914⟩,Z2905⟩,⟨⟨(R u71 Z329 71),(R Z5018 u56 56),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1127,Z6881,Z1127,Z1127⟩,⟨(R u121 Z2115 121),Z7496,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3425⟩,⟨⟨Z519,Z5468,Z519,Z519⟩,⟨(R (R Z1391 u92 92) u123 123),(R Z6990 u88 88),(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,⟨Z2332,(R (R Z7633 u88 88) u92 92),Z2332,Z2332⟩,Z3668⟩,⟨⟨Z701,(R Z5723 u60 60),Z701,Z701⟩,⟨(R u65 Z1701 65),Z7157,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2639,(R Z7763 u92 92),Z2639,Z2639⟩,Z4108⟩⟩,⟨⟨⟨Z194,(R Z4578 u56 56),Z194,Z194⟩,⟨(R u20 Z980 20),Z6811,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1959,(R Z7357 u92 92),Z1959,Z1959⟩,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u71 Z361 71),(R (R Z5245 u32 32) u60 60),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1174 71),Z6898,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2175,(R Z7530 u92 92),Z2175,Z2175⟩,Z3471⟩,⟨⟨(R u76 Z590 76),(R Z5540 u60 60),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1496 u125 125),Z7027,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2401,Z7681,Z2401,Z2401⟩,Z3716⟩,⟨⟨(R u71 Z739 71),(R Z5809 u60 60),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1787,Z7202,Z1787,Z1787⟩,⟨(R u114 Z2693 114),(R Z7808 u98 98),(R u114 Z2693 114),(R u114 Z2693 114)⟩,(R Z4266 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4374 u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z817 1),Z6733,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1827,(R Z7247 u88 88),Z1827,Z1827⟩,⟨(R u126 Z2800 126),Z7844,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z288,(R Z4702 u60 60),Z288,Z288⟩,⟨Z1054,(R (R Z6840 u92 92) u98 98),Z1054,Z1054⟩,⟨(R u7 Z1997 7),(R Z7442 u88 88),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3323⟩,⟨⟨Z436,(R (R Z5361 u60 60) u100 100),Z436,Z436⟩,⟨Z1302,Z6934,Z1302,Z1302⟩,⟨Z2228,(R Z7584 u88 88),Z2228,Z2228⟩,Z3574⟩,⟨⟨Z647,(R Z5613 u32 32),Z647,Z647⟩,⟨Z1580,Z7078,Z1580,Z1580⟩,⟨Z2507,(R Z7717 u88 88),Z2507,Z2507⟩,Z3805⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4460 u32 32) u56 56),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z878 20),Z6759,(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1879,Z7278,Z1879,Z1879⟩,(R u127 Z2853 127)⟩,⟨⟨(R u7 Z316 7),(R Z4964 u60 60),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z6860 u98 98),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2072,Z7470,Z2072,Z2072⟩,Z3384⟩,⟨⟨(R u76 Z480 76),(R (R Z5415 u56 56) u60 60),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1349,Z6969,Z1349,Z1349⟩,⟨(R u76 Z2284 76),Z7601,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3641⟩,⟨⟨Z682,(R (R Z5670 u60 60) u100 100),Z682,Z682⟩,⟨Z1635,(R Z7126 u88 88),Z1635,Z1635⟩,⟨(R (R u114 Z2608 114) u122 122),(R (R Z7747 u92 92) u98 98),(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,(R Z3927 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4508 u60 60) u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z967 u84 84),(R Z6795 u88 88),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1923,Z7326,Z1923,Z1923⟩,(R (R Z2926 u88 88) u128 128)⟩,⟨⟨(R u71 Z333 71),(R Z5033 u56 56),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1135 7),Z6886,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2123 121),Z7505,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3441⟩,⟨⟨(R u76 Z526 76),(R Z5479 u60 60),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1447,(R Z6995 u92 92),Z1447,Z1447⟩,⟨(R Z2342 u125 125),(R Z7638 u88 88),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3679⟩,⟨⟨(R u7 Z707 7),(R Z5748 u60 60),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1723,Z7169,Z1723,Z1723⟩,⟨Z2646,(R Z7774 u98 98),Z2646,Z2646⟩,(R Z4116 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4583 u60 60),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u20 Z984 20),Z6815,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R Z1971 u98 98),(R Z7372 u98 98),(R Z1971 u98 98),(R Z1971 u98 98)⟩,(R (R (R (R Z3119 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨(R u71 Z367 71),(R Z5266 u60 60),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1235,(R Z6906 u88 88),Z1235,Z1235⟩,⟨(R (R Z2187 u98 98) u122 122),Z7548,(R (R Z2187 u98 98) u122 122),(R (R Z2187 u98 98) u122 122)⟩,Z3517⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z5563 u56 56),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u126 Z1530 126),(R Z7045 u98 98),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u127 Z2439 127),(R (R Z7690 u88 88) u92 92),(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3722⟩,⟨⟨(R u71 Z746 71),(R Z5830 u60 60),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1802,(R Z7219 u98 98),Z1802,Z1802⟩,⟨(R (R Z2717 u84 84) u100 100),(R Z7812 u98 98),(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,Z4283⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4391,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z843 65),(R Z6738 u92 92),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1831,Z7258,Z1831,Z1831⟩,(R u126 (R u114 Z2809 114) 126)⟩,⟨⟨Z293,(R Z4714 u60 60),Z293,Z293⟩,⟨Z1070,(R Z6844 u92 92),Z1070,Z1070⟩,⟨(R u71 Z2013 71),(R Z7450 u92 92),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3351⟩,⟨⟨(R Z461 u12 12),(R Z5371 u60 60),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1314 u30 30) u58 58),Z6939,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R Z2239 u123 123),(R Z7588 u92 92),(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3593⟩,⟨⟨Z652,(R (R Z5623 u32 32) u60 60),Z652,Z652⟩,⟨Z1585,(R Z7096 u88 88),Z1585,Z1585⟩,⟨(R u121 (R u114 Z2538 114) 121),(R Z7726 u88 88),(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4472 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z907,(R Z6768 u88 88),Z907,Z907⟩,⟨Z1897,Z7286,Z1897,Z1897⟩,(R u127 Z2859 127)⟩,⟨⟨(R u71 Z320 71),(R (R Z4989 u32 32) u60 60),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1110,Z6866,Z1110,Z1110⟩,⟨(R Z2080 u112 112),Z7479,(R Z2080 u112 112),(R Z2080 u112 112)⟩,Z3390⟩,⟨⟨Z486,(R (R Z5440 u32 32) u56 56),Z486,Z486⟩,⟨Z1365,Z6977,Z1365,Z1365⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7610 u98 98),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3647⟩,⟨⟨Z686,(R (R Z5699 u56 56) u100 100),Z686,Z686⟩,⟨(R (R (R Z1657 u88 88) u92 92) u128 128),(R Z7132 u92 92),(R (R (R Z1657 u88 88) u92 92) u128 128),(R (R (R Z1657 u88 88) u92 92) u128 128)⟩,⟨Z2613,(R Z7751 u92 92),Z2613,Z2613⟩,Z4063⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4543 u56 56),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z972 20),Z6801,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1931,(R Z7333 u92 92),Z1931,Z1931⟩,(R u57 Z2941 57)⟩,⟨⟨(R u7 Z337 7),(R Z5051 u56 56),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1145 7),(R Z6890 u88 88),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2131,(R Z7518 u88 88),Z2131,Z2131⟩,Z3447⟩,⟨⟨(R u76 Z574 76),(R Z5501 u60 60),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6999 u92 92),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2347 u125 125),(R Z7649 u92 92),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3694⟩,⟨⟨(R u7 Z716 7),(R Z5765 u56 56),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1736 u50 50),Z7185,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨Z2655,Z7792,Z2655,Z2655⟩,Z4220⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4608,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u20 Z988 20),(R Z6819 u92 92),(R u20 Z988 20),(R u20 Z988 20)⟩,⟨(R Z1975 u98 98),Z7393,(R Z1975 u98 98),(R Z1975 u98 98)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u1 Z389 1),(R Z5290 u60 60),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1248 57),Z6912,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2196,(R Z7567 u88 88),Z2196,Z2196⟩,Z3525⟩,⟨⟨Z609,(R Z5582 u60 60),Z609,Z609⟩,⟨(R u126 Z1539 126),Z7053,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u127 Z2444 127),(R (R Z7694 u88 88) u92 92),(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3737⟩,⟨⟨Z758,(R (R Z5866 u56 56) u60 60),Z758,Z758⟩,⟨(R Z1814 u100 100),(R Z7227 u88 88),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7818,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4308 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4350,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u76 Z790 76),Z6718,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1820,(R Z7239 u88 88),Z1820,Z1820⟩,⟨Z2761,Z7828,Z2761,Z2761⟩⟩,⟨⟨Z268,(R Z4640 u56 56),Z268,Z268⟩,⟨Z1028,(R Z6832 u88 88),Z1028,Z1028⟩,⟨(R u7 Z1986 7),(R Z7423 u88 88),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩,⟨⟨(R u65 Z421 65),(R Z5325 u60 60),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1274 121),Z6920,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2210,Z7575,Z2210,Z2210⟩,Z3563⟩,⟨⟨Z629,(R (R (R Z5596 u32 32) u60 60) u100 100),Z629,Z629⟩,⟨(R u126 Z1546 126),Z7063,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u64 (R u48 Z2462 48) 64),(R Z7701 u88 88),(R u64 (R u48 Z2462 48) 64),(R u64 (R u48 Z2462 48) 64)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4416 u60 60),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z853 65),Z6748,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1836,(R Z7266 u98 98),Z1836,Z1836⟩,(R u126 Z2818 126)⟩,⟨⟨Z298,(R (R Z4724 u56 56) u60 60),Z298,Z298⟩,⟨Z1076,Z6849,Z1076,Z1076⟩,⟨(R u71 Z2022 71),(R Z7461 u98 98),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3372⟩,⟨⟨(R u76 Z469 76),(R Z5388 u60 60),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R (R Z1337 u92 92) u122 122),(R Z6949 u92 92),(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,⟨Z2244,(R Z7593 u92 92),Z2244,Z2244⟩,Z3611⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5647 u32 32) u56 56),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1591,Z7117,Z1591,Z1591⟩,⟨(R u121 Z2548 121),(R Z7737 u92 92),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4480 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z917,(R Z6783 u92 92),Z917,Z917⟩,⟨Z1905,(R Z7299 u98 98),Z1905,Z1905⟩,(R u127 Z2868 127)⟩,⟨⟨(R u71 Z326 71),(R (R Z5000 u60 60) u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1124 u88 88),Z6876,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R u57 Z2089 57),(R Z7491 u92 92),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3420⟩,⟨⟨(R Z515 u12 12),(R Z5461 u56 56),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1384,(R (R Z6984 u88 88) u98 98),Z1384,Z1384⟩,⟨Z2325,Z7619,Z2325,Z2325⟩,Z3661⟩,⟨⟨Z696,(R Z5714 u56 56),Z696,Z696⟩,⟨(R u1 Z1672 1),(R Z7151 u98 98),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2635,(R Z7759 u92 92),Z2635,Z2635⟩,Z4084⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4556,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u20 Z977 20),(R Z6807 u88 88),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1952,(R Z7349 u88 88),Z1952,Z1952⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z342 7),(R Z5220 u60 60),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1169 71),Z6895,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7525 u92 92),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3458⟩,⟨⟨(R u76 Z583 76),(R (R Z5529 u56 56) u100 100),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1487,Z7018,Z1487,Z1487⟩,⟨(R u126 Z2393 126),Z7672,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3712⟩,⟨⟨(R u7 Z725 7),(R (R Z5786 u56 56) u60 60),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1767,Z7197,Z1767,Z1767⟩,⟨(R Z2665 u123 123),(R Z7801 u98 98),(R Z2665 u123 123),(R Z2665 u123 123)⟩,(R Z4247 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4363 u60 60),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u76 Z801 76),Z6727,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1824,(R Z7243 u88 88),Z1824,Z1824⟩,⟨(R Z2769 u125 125),Z7836,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z284,(R Z4698 u56 56),Z284,Z284⟩,⟨Z1049,(R Z6837 u88 88),Z1049,Z1049⟩,⟨(R u7 Z1993 7),(R (R Z7436 u88 88) u98 98),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3317⟩,⟨⟨(R u65 Z428 65),(R (R Z5349 u32 32) u56 56),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1280 121),Z6927,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2222,(R Z7581 u88 88),Z2222,Z2222⟩,Z3569⟩,⟨⟨Z638,(R Z5608 u32 32),Z638,Z638⟩,⟨Z1565,(R Z7074 u98 98),Z1565,Z1565⟩,⟨(R u64 (R u48 Z2473 48) 64),(R Z7713 u88 88),(R u64 (R u48 Z2473 48) 64),(R u64 (R u48 Z2473 48) 64)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4456 u32 32),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z866 20),(R Z6754 u92 92),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1843,Z7273,Z1843,Z1843⟩,(R (R Z2849 u56 56) u63 63)⟩,⟨⟨(R u7 Z312 7),(R Z4950 u60 60),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1088,(R Z6856 u98 98),Z1088,Z1088⟩,⟨(R u48 Z2041 48),(R Z7466 u98 98),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3378⟩,⟨⟨(R u76 Z477 76),(R Z5410 u60 60),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1341,(R Z6961 u92 92),Z1341,Z1341⟩,⟨Z2271,(R Z7597 u98 98),Z2271,Z2271⟩,Z3633⟩,⟨⟨Z679,(R (R Z5660 u56 56) u100 100),Z679,Z679⟩,⟨(R u127 Z1597 127),(R Z7121 u88 88),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u114 Z2593 114),(R (R Z7743 u92 92) u98 98),(R u114 Z2593 114),(R u114 Z2593 114)⟩,Z3868⟩⟩,⟨⟨⟨(R Z87 u98 98),(R (R Z4503 u56 56) u100 100),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z943,Z6789,Z943,Z943⟩,⟨Z1919,Z7320,Z1919,Z1919⟩,Z2910⟩,⟨⟨(R u71 Z330 71),(R Z5019 u60 60),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1128 u88 88),Z6883,(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R u121 Z2117 121),Z7497,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3427⟩,⟨⟨(R u76 Z522 76),(R Z5470 u56 56),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1392 u92 92) u123 123),(R Z6991 u88 88),(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,⟨Z2334,(R Z7634 u88 88),Z2334,Z2334⟩,Z3670⟩,⟨⟨Z702,(R Z5730 u60 60),Z702,Z702⟩,⟨(R u65 Z1703 65),Z7164,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2642,(R Z7765 u92 92),Z2642,Z2642⟩,(R Z4111 u56 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4579 u56 56),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u20 Z981 20),Z6812,(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z1960,(R Z7358 u92 92),Z1960,Z1960⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z362 71),(R (R Z5255 u56 56) u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1175 71),Z6899,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2183 u98 98) u122 122),(R Z7539 u98 98),(R (R Z2183 u98 98) u122 122),(R (R Z2183 u98 98) u122 122)⟩,Z3472⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R Z5548 u56 56),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R Z1497 u125 125),Z7028,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u48 Z2402 48),Z7683,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3718⟩,⟨⟨(R u71 Z740 71),(R Z5812 u60 60),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1788,(R Z7205 u92 92),Z1788,Z1788⟩,⟨(R u114 Z2694 114),(R Z7809 u98 98),(R u114 Z2694 114),(R u114 Z2694 114)⟩,(R Z4267 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4375 u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z823 1),Z6734,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1828,(R Z7252 u92 92),Z1828,Z1828⟩,⟨(R u126 (R u114 Z2803 114) 126),Z7845,(R u126 (R u114 Z2803 114) 126),(R u126 (R u114 Z2803 114) 126)⟩⟩,⟨⟨Z289,(R Z4703 u60 60),Z289,Z289⟩,⟨Z1056,(R Z6841 u92 92),Z1056,Z1056⟩,⟨(R u71 Z2007 71),(R Z7443 u88 88),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3324⟩,⟨⟨Z440,Z5364,Z440,Z440⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z6935 u88 88),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2233,(R Z7585 u88 88),Z2233,Z2233⟩,Z3575⟩,⟨⟨Z649,(R (R Z5614 u32 32) u56 56),Z649,Z649⟩,⟨Z1581,Z7081,Z1581,Z1581⟩,⟨(R u57 Z2518 57),(R Z7718 u88 88),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4462 u32 32) u60 60),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z895,Z6760,Z895,Z895⟩,⟨Z1885,Z7282,Z1885,Z1885⟩,Z2854⟩,⟨⟨(R u7 Z317 7),(R Z4976 u56 56),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1107,(R Z6861 u98 98),Z1107,Z1107⟩,⟨(R (R Z2077 u100 100) u112 112),Z7471,(R (R Z2077 u100 100) u112 112),(R (R Z2077 u100 100) u112 112)⟩,Z3385⟩,⟨⟨(R u76 Z481 76),(R Z5428 u56 56),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1358,(R Z6971 u88 88),Z1358,Z1358⟩,⟨(R (R Z2289 u100 100) u112 112),(R Z7605 u98 98),(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,Z3642⟩,⟨⟨Z683,(R (R Z5677 u56 56) u100 100),Z683,Z683⟩,⟨(R (R (R Z1654 u88 88) u92 92) u128 128),(R Z7127 u88 88),(R (R (R Z1654 u88 88) u92 92) u128 128),(R (R (R Z1654 u88 88) u92 92) u128 128)⟩,⟨(R (R u114 (R Z2610 u98 98) 114) u122 122),(R Z7748 u92 92),(R (R u114 (R Z2610 u98 98) 114) u122 122),(R (R u114 (R Z2610 u98 98) 114) u122 122)⟩,(R Z3967 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4516,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z968 u84 84),(R Z6796 u92 92),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1924,Z7328,Z1924,Z1924⟩,(R (R Z2928 u88 88) u128 128)⟩,⟨⟨Z334,(R Z5034 u60 60),Z334,Z334⟩,⟨(R u7 Z1137 7),Z6887,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2125 121),Z7508,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3443⟩,⟨⟨(R u76 Z529 76),(R Z5485 u56 56),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1461,(R Z6996 u92 92),Z1461,Z1461⟩,⟨(R Z2344 u125 125),(R Z7639 u88 88),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3689⟩,⟨⟨(R u7 Z710 7),(R (R Z5750 u56 56) u60 60),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1730,Z7173,Z1730,Z1730⟩,⟨Z2649,Z7778,Z2649,Z2649⟩,(R Z4204 u32 32)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4584 u60 60),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u20 Z985 20),Z6816,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R Z1972 u98 98),(R Z7373 u98 98),(R Z1972 u98 98),(R Z1972 u98 98)⟩,(R (R (R (R Z3120 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨(R u71 Z369 71),(R Z5274 u56 56),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1239 57),(R Z6909 u98 98),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2188 u98 98) u122 122),Z7552,(R (R Z2188 u98 98) u122 122),(R (R Z2188 u98 98) u122 122)⟩,Z3519⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R Z5564 u60 60),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R u126 Z1533 126),Z7046,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2440,(R (R Z7691 u88 88) u92 92),Z2440,Z2440⟩,Z3729⟩,⟨⟨(R u71 Z748 71),(R Z5833 u60 60),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1803,Z7220,Z1803,Z1803⟩,⟨Z2719,(R Z7813 u98 98),Z2719,Z2719⟩,(R Z4303 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4408,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z845 65),(R Z6740 u98 98),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1832,Z7260,Z1832,Z1832⟩,(R u126 Z2812 126)⟩,⟨⟨Z294,(R Z4716 u60 60),Z294,Z294⟩,⟨Z1072,(R Z6845 u92 92),Z1072,Z1072⟩,⟨(R u71 Z2016 71),(R Z7451 u92 92),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3352⟩,⟨⟨(R Z462 u12 12),Z5373,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1319,Z6941,Z1319,Z1319⟩,⟨(R Z2240 u123 123),(R (R Z7589 u92 92) u98 98),(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3594⟩,⟨⟨Z653,(R (R Z5629 u32 32) u56 56),Z653,Z653⟩,⟨(R u127 Z1586 127),(R Z7097 u92 92),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u121 (R u114 Z2541 114) 121),(R Z7727 u88 88),(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4473 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u114 Z908 114),(R Z6769 u92 92),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1898,Z7289,Z1898,Z1898⟩,(R u127 Z2860 127)⟩,⟨⟨(R u71 Z321 71),(R Z4991 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1112,Z6867,Z1112,Z1112⟩,⟨(R (R Z2081 u100 100) u112 112),Z7480,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,Z3412⟩,⟨⟨Z491,(R (R Z5441 u32 32) u60 60),Z491,Z491⟩,⟨Z1367,Z6978,Z1367,Z1367⟩,⟨(R (R Z2318 u46 46) u61 61),Z7613,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3649⟩,⟨⟨Z689,(R (R Z5700 u60 60) u100 100),Z689,Z689⟩,⟨(R (R (R Z1658 u88 88) u92 92) u128 128),(R Z7133 u92 92),(R (R (R Z1658 u88 88) u92 92) u128 128),(R (R (R Z1658 u88 88) u92 92) u128 128)⟩,⟨Z2623,(R Z7753 u92 92),Z2623,Z2623⟩,Z4064⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4544 u56 56),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 Z973 20),Z6802,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1937,Z7338,Z1937,Z1937⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z338 7),(R Z5052 u60 60),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1146 7),(R Z6891 u92 92),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2136,(R Z7520 u88 88),Z2136,Z2136⟩,Z3449⟩,⟨⟨(R u76 Z576 76),(R Z5503 u56 56),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1475,(R Z7011 u98 98),Z1475,Z1475⟩,⟨(R u126 Z2380 126),(R Z7650 u92 92),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3696⟩,⟨⟨(R u7 Z719 7),(R Z5766 u60 60),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1737 u50 50),(R Z7191 u88 88),(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨Z2658,Z7793,Z2658,Z2658⟩,Z4224⟩⟩,⟨⟨⟨Z247,(R Z4610 u56 56),Z247,Z247⟩,⟨(R u20 Z989 20),Z6824,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R Z1976 u98 98),(R Z7412 u88 88),(R Z1976 u98 98),(R Z1976 u98 98)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u1 Z392 1),(R Z5305 u60 60),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1265 121),Z6913,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2198,(R Z7568 u92 92),Z2198,Z2198⟩,Z3528⟩,⟨⟨Z620,(R (R Z5584 u56 56) u60 60),Z620,Z620⟩,⟨(R u126 Z1541 126),Z7055,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u127 Z2446 127),(R (R Z7695 u88 88) u92 92),(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3738⟩,⟨⟨(R u48 Z773 48),(R (R Z5869 u56 56) u60 60),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨(R Z1815 u100 100),Z7231,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7820,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4322 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29493 ok29493)
