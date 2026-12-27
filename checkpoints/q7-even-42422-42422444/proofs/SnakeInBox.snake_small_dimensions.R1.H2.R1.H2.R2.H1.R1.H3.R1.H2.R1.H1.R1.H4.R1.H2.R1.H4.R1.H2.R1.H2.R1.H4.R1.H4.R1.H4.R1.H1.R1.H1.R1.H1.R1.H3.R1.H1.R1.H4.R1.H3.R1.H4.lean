import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s13153 : Store4 := (node (node (node (node (node (lf 548869) (lf 15235326147) (lf 3195139) (lf 139652204838996)) (node (lf 7600842271574581133446) (lf 14698586323) (lf 3391845) (lf 999880490264281108)) (node (lf 6375596055) (lf 15101321423) (lf 868363) (lf 999907978054975558)) (node (lf 105564995960976) (lf 61030076604459) (lf 14228357204) (lf 105564995960976))) (node (node (lf 1409392645) (lf 48933166964805) (lf 3211543) (lf 17046683748)) (node (lf 1543675923) (lf 972894631594852500) (lf 3391859) (lf 891800696276959264)) (node (lf 123708011454621) (lf 123710025179297) (lf 1008922873824018516) (lf 8560027921910960783380)) (node (lf 105015777091735) (lf 974947) (lf 14227767336) (lf 105015777091735))) (node (node (lf 1122439) (lf 14027415693) (lf 3473717) (lf 1144030862041055304)) (node (lf 116558702747794) (lf 53332287332377) (lf 3441023) (lf 882796795557085222)) (node (lf 11074289796) (lf 1603338648727339076) (lf 327704) (lf 11074289796)) (node (lf 1564735) (lf 8523800631) (lf 12214403126) (lf 1564735))) (node (node (lf 10537279629) (lf 14966972619) (lf 3424597) (lf 882782501905924108)) (node (lf 10671595675) (lf 1558297154224275482) (lf 9060614168) (lf 118759604944984)) (node (lf 11745452195) (lf 66527500755017) (lf 116553870278680) (lf 11745452195)) (node (lf 106115691389105) (lf 136905708339416) (lf 16644571256) (lf 106115691389105)))) (node (node (node (lf 1138821) (lf 55531042021381) (lf 3482023) (lf 14630649946)) (node (lf 3288604689) (lf 1728707) (lf 3539301) (lf 738672811387944982)) (node (lf 14966595743) (lf 14967070927) (lf 17046757502) (lf 972891877848842320)) (node (lf 450611) (lf 1630363545428901930) (lf 1278064) (lf 450611))) (node (node (lf 4630814725) (lf 57730333745223) (lf 3244315) (lf 16643981418)) (node (lf 12013707411) (lf 16577716441) (lf 3375481) (lf 747687707224096804)) (node (lf 1008911880453079184) (lf 123709958062240) (lf 1035951068658057312) (lf 7231916391796985692180)) (node (lf 9076626847213796245654) (lf 1666396739890462770) (lf 917544) (lf 9076626847213796245654))) (node (node (lf 79174032212100) (lf 1712325) (lf 3350935) (lf 7517012040)) (node (lf 30238650343447) (lf 66526963769417) (lf 9060286475) (lf 1044926382142717990)) (node (lf 1351812) (lf 57731273252903) (lf 589848) (lf 1351812)) (node (lf 12953575607) (lf 16712130743) (lf 12214632502) (lf 12953575607))) (node (node (lf 81605370723245044590002182) (lf 53331750412361) (lf 3359067) (lf 1044912088491556876)) (node (lf 88521223397525) (lf 122060489244826) (lf 9060286504) (lf 936853185225162814)) (node (lf 3154468903) (lf 66527500738633) (lf 139646433034264) (lf 3154468903)) (node (lf 106115624272048) (lf 1720444884563640414) (lf 15033172040) (lf 106115624272048)))) (node (node (node (lf 1204359) (lf 116561454579844) (lf 3244301) (lf 126458870415456)) (node (lf 10805715085) (lf 1531272257522516036) (lf 3506539) (lf 936831194992607254)) (node (lf 12819095703) (lf 17114587343) (lf 1008906381149601846) (lf 999917873659625560)) (node (lf 1466515) (lf 69826438324327) (lf 12886179940) (lf 1466515))) (node (node (lf 13221568645) (lf 12101532535098593321028) (lf 3227943) (lf 139654620758136)) (node (lf 1220629) (lf 999917878626533526) (lf 3473785) (lf 891802895300214820)) (node (lf 3422904355) (lf 6913040483) (lf 126452897726564) (lf 8560027925209495666714)) (node (lf 12886417590) (lf 1859795) (lf 119852807815208) (lf 12886417590))) (node (node (lf 221195) (lf 114362766885004) (lf 3227975) (lf 136347495825480)) (node (lf 12282159251) (lf 15101272277) (lf 1105944) (lf 936845488643768368)) (node (lf 88859811084653856798556166) (lf 128108608643271) (lf 819224) (lf 88859811084653856798556166)) (node (lf 106115691372719) (lf 16577781943) (lf 139650191573046) (lf 106115691372719))) (node (node (lf 1433745) (lf 15101206673) (lf 3318163) (lf 747678911131074580)) (node (lf 87971467575436) (lf 69825498701915) (lf 1105992) (lf 936856483760046148)) (node (lf 11879702699) (lf 66528037642281) (lf 7114358808) (lf 11879702699)) (node (lf 4765294659) (lf 140204310257855) (lf 16643981384) (lf 4765294659)))) (node (node (node (lf 1335435) (lf 15503777987) (lf 3293455) (lf 139653010145376)) (node (lf 11879456905) (lf 119311307530389) (lf 3457393) (lf 738678308946083872)) (node (lf 10625756950164884619280) (lf 1585320401457315872) (lf 116557292929096) (lf 828752501322055700)) (node (lf 30239992635415) (lf 1657386792662138960) (lf 139648446742628) (lf 30239992635415))) (node (node (lf 1105927) (lf 14698504387) (lf 3309867) (lf 123158187999304)) (node (lf 10182981044251920580612) (lf 1108007568218308758) (lf 3416479) (lf 1044925282631090212)) (node (lf 15235113123) (lf 7181459491) (lf 1277976) (lf 15235113123)) (node (lf 12752142506) (lf 2023543) (lf 7517012008) (lf 12752142506))) (node (node (lf 1269899) (lf 6375989323) (lf 3244363) (lf 9372063002007264231514)) (node (lf 48930482233367) (lf 136354476007636) (lf 119855827861528) (lf 107764488667204)) (node (lf 57727649128487) (lf 135805189808295) (lf 16643981336) (lf 57727649128487)) (node (lf 17114325175) (lf 206716307161192) (lf 15033958496) (lf 17114325175))) (node (node (lf 1433735) (lf 6107586627) (lf 3440993) (lf 882786899952435220)) (node (lf 6375612447) (lf 12913153249393756454942) (lf 15033171975) (lf 1071964472581406788)) (node (lf 12819226795) (lf 1908966) (lf 1277992) (lf 12819226795)) (node (lf 5570650179) (lf 140204243140798) (lf 14227898452) (lf 5570650179))))) (node (node (node (node (lf 548883) (lf 15235375299) (lf 3227907) (lf 123159932829786)) (node (lf 2214731789) (lf 14295916739) (lf 3424613) (lf 1044916486538067988)) (node (lf 6375858207) (lf 17114603743) (lf 1106032) (lf 1044943974328762438)) (node (lf 11879694480) (lf 58830516477995) (lf 14631010394) (lf 11879694480))) (node (node (lf 4630618117) (lf 57729259987013) (lf 3227927) (lf 136354877866086)) (node (lf 1812127763) (lf 117112082825364) (lf 3424627) (lf 936836692550746144)) (node (lf 864779649745649808) (lf 123710025113761) (lf 1035944471588290644) (lf 7231871355800711905300)) (node (lf 105015642841239) (lf 974931) (lf 14630469672) (lf 105015642841239))) (node (node (lf 1237127) (lf 1663173) (lf 3506485) (lf 1117012562409111624)) (node (lf 116558232961156) (lf 66526426865737) (lf 3473791) (lf 891803994811842598)) (node (lf 1351842) (lf 1603338648727339044) (lf 6711214104) (lf 1351842)) (node (lf 69823216672815) (lf 17114800375) (lf 116560447045686) (lf 69823216672815))) (node (node (lf 10537246853) (lf 14966972615) (lf 3473749) (lf 891789701160681484)) (node (lf 10537361555) (lf 1558297154224209946) (lf 136348502523928) (lf 122058139828318)) (node (lf 95668988559498) (lf 66528037642341) (lf 123151745351704) (lf 95668988559498)) (node (lf 106115691389089) (lf 136905708339384) (lf 17047224446) (lf 106115691389089)))) (node (node (node (lf 1204357) (lf 11953868501719538221060) (lf 3514795) (lf 136354072559706)) (node (lf 5436088337) (lf 1728659) (lf 3359083) (lf 101165137199126)) (node (lf 10671579287) (lf 17114587355) (lf 17046790270) (lf 999913475613114448)) (node (lf 1499315) (lf 1630361895557480490) (lf 16644276344) (lf 1499315))) (node (node (lf 9463472261) (lf 48933703852101) (lf 3277083) (lf 17046683754)) (node (lf 14161191059) (lf 14967054487) (lf 3408249) (lf 792723703497883684)) (node (lf 1008911880453062800) (lf 123709957996704) (lf 123154362925152) (lf 7674638249566820237332)) (node (lf 9076653869361651826838) (lf 2023651) (lf 16643981352) (lf 9076653869361651826838))) (node (node (lf 9195012228) (lf 14027366541) (lf 3547567) (lf 136347495727176)) (node (lf 84022336846697872777953286) (lf 53332287234073) (lf 123154362793995) (lf 891806193835098154)) (node (lf 30239321546787) (lf 61029808136231) (lf 14227767320) (lf 30239321546787)) (node (lf 12953575599) (lf 2089207) (lf 12214681654) (lf 12953575599))) (node (node (lf 1187979) (lf 62127843434569) (lf 3391835) (lf 675621317093015572)) (node (lf 88521223397517) (lf 122060489179290) (lf 116557292929064) (lf 972881982244192318)) (node (lf 4228243499) (lf 66527500738601) (lf 1008922871206674456) (lf 4228243499)) (node (lf 106115624272032) (lf 1720444884563640382) (lf 819272) (lf 106115624272032)))) (node (node (node (lf 1335431) (lf 56630151028807) (lf 3162383) (lf 15033253984)) (node (lf 11879456909) (lf 1531272257522515988) (lf 3285391) (lf 972859992011636758)) (node (lf 14966579351) (lf 9371954918371161129118) (lf 100064618643510) (lf 1044953869933412440)) (node (lf 417829) (lf 69826438324303) (lf 12886179952) (lf 417829))) (node (node (lf 10000375941) (lf 1663051) (lf 3309863) (lf 9150566945342316298294)) (node (lf 1677893651) (lf 1108007568621060246) (lf 3506553) (lf 936838891574001700)) (node (lf 11476967587) (lf 7181475939) (lf 1117019160485757030) (lf 1044936279626416164)) (node (lf 16644513974) (lf 1859763) (lf 6711476264) (lf 16644513974))) (node (node (lf 352267) (lf 5436465223) (lf 3260743) (lf 116555749556308)) (node (lf 819742003734659206) (lf 16711885013) (lf 12886007832) (lf 972874285662797872)) (node (lf 819750800901554310) (lf 135805324288199) (lf 15435874328) (lf 819750800901554310)) (node (lf 106115691372703) (lf 2023607) (lf 1572936) (lf 106115691372703))) (node (node (lf 1695889) (lf 123159329751184) (lf 3342687) (lf 792714907404861460)) (node (lf 86321998758028) (lf 69825498701903) (lf 14227767303) (lf 972885280779075652)) (node (lf 12819243183) (lf 62129453998121) (lf 7517011992) (lf 12819243183)) (node (lf 5033746499) (lf 140203773386943) (lf 17046683720) (lf 5033746499)))) (node (node (node (lf 1335443) (lf 15503843527) (lf 3326223) (lf 868452)) (node (lf 14026940553) (lf 119311307415701) (lf 3482023) (lf 747685508200841248)) (node (lf 123705863954589) (lf 1585320401457250336) (lf 123154362794056) (lf 7231862348601457147924)) (node (lf 34638307581975) (lf 1657386792662138928) (lf 12214255656) (lf 34638307581975))) (node (node (lf 188423) (lf 981897982089117834) (lf 3178801) (lf 1008922877649223764)) (node (lf 117108525670547) (lf 1777753) (lf 3359103) (lf 765703205245239334)) (node (lf 8338730055520019054755) (lf 15504007363) (lf 123155772080152) (lf 8338730055520019054755)) (node (lf 12752142490) (lf 8523817079) (lf 136347495727144) (lf 12752142490))) (node (node (lf 1400971) (lf 6375989319) (lf 3227987) (lf 7517061220)) (node (lf 48930482233365) (lf 1794139) (lf 123154362794008) (lf 108864000294982)) (node (lf 57727649128485) (lf 9076870067985174806694) (lf 17046683672) (lf 57727649128485)) (node (lf 17114325167) (lf 206716307161176) (lf 1572964) (lf 17114325167))) (node (node (lf 1695879) (lf 6107586579) (lf 3490145) (lf 891794099207192596)) (node (lf 2080595991) (lf 12913288357932668928030) (lf 15033491552) (lf 909835985507401798)) (node (lf 16040452267) (lf 16644907238) (lf 139648446742568) (lf 16040452267)) (node (lf 13356277955) (lf 140203706269886) (lf 14227947604) (lf 13356277955))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1613893) (lf 3260675) (lf 14630551642)) (node (lf 3288473613) (lf 14295916691) (lf 3457381) (lf 1071938084302340116)) (node (lf 10805829783) (lf 15101321375) (lf 16644104312) (lf 936859782294929482)) (node (lf 105564995960976) (lf 1630363545429098570) (lf 1278052) (lf 105564995960976))) (node (node (lf 2483200005) (lf 48933703852103) (lf 3277079) (lf 139653412798566)) (node (lf 10134659219) (lf 118761551593620) (lf 3506547) (lf 972865489569775648)) (node (lf 1008894837821505680) (lf 123709622460577) (lf 1117009264881107028) (lf 7674593213570546450452)) (node (lf 7010591510958326464662) (lf 811091) (lf 15033172008) (lf 7010591510958326464662))) (node (node (lf 1368199) (lf 13624713357) (lf 3522869) (lf 123152013983816)) (node (lf 116558702747780) (lf 48933972287513) (lf 9059893259) (lf 936839991085629478)) (node (lf 11074289796) (lf 1603336999258325028) (lf 12214255640) (lf 11074289796)) (node (lf 69823216672799) (lf 16712130791) (lf 119858981978166) (lf 69823216672799))) (node (node (lf 702640716170477700) (lf 16040845519) (lf 3490133) (lf 936825697434468364)) (node (lf 14698127515) (lf 122610245001371) (lf 116558702633044) (lf 130854232850542)) (node (lf 3288719403) (lf 62129454227529) (lf 6711476248) (lf 3288719403)) (node (lf 106115691323553) (lf 136905708208312) (lf 14227767368) (lf 106115691323553)))) (node (node (node (lf 1335429) (lf 14295802051) (lf 3178765) (lf 139652607492186)) (node (lf 5436219409) (lf 1744981) (lf 3391851) (lf 882787999464062998)) (node (lf 12819095707) (lf 14967070879) (lf 100064618414134) (lf 1044949471886901328)) (node (lf 12282388627) (lf 1957999) (lf 17046929534) (lf 12282388627))) (node (node (lf 10000343173) (lf 57729796874309) (lf 3178785) (lf 16643981424)) (node (lf 10403111059) (lf 14967005335) (lf 3424633) (lf 101166076723236)) (node (lf 2617548835) (lf 123709555343520) (lf 1117015861950873696) (lf 7969786154746709934100)) (node (lf 9076653868811560468630) (lf 2023635) (lf 17046683688) (lf 9076653868811560468630))) (node (node (lf 9664798854) (lf 1712269) (lf 3178821) (lf 7517061192)) (node (lf 10256524826167014998022) (lf 66526963769369) (lf 10470088728) (lf 882802293115224112)) (node (lf 56628540153895) (lf 65427854647335) (lf 14630469656) (lf 56628540153895)) (node (lf 12953575583) (lf 17114783927) (lf 12214730806) (lf 12953575583))) (node (node (lf 1187975) (lf 62128917192777) (lf 3440987) (lf 720657313366802452)) (node (lf 88521223348365) (lf 120410617757850) (lf 9060515880) (lf 891820487486259268)) (node (lf 4228243495) (lf 57731139051561) (lf 1144030862041055256) (lf 4228243495)) (node (lf 106115624206496) (lf 1720444884563509310) (lf 868424) (lf 106115624206496)))) (node (node (node (lf 1597575) (lf 12027736546106405347334) (lf 3244303) (lf 15033303136)) (node (lf 14026940557) (lf 1531270608053633044) (lf 3375473) (lf 1044917586049695766)) (node (lf 14966841503) (lf 1843297) (lf 100064618741814) (lf 6051207677487115059220)) (node (lf 169328146415636) (lf 140203773452463) (lf 116558702346324) (lf 169328146415636))) (node (node (lf 13221666949) (lf 12175256455500754599946) (lf 3195179) (lf 1144014369366818870)) (node (lf 5704425491) (lf 1108004269683425430) (lf 3187075) (lf 972867688593031204)) (node (lf 11476983971) (lf 6778806339) (lf 136348502524016) (lf 8560172045895129923620)) (node (lf 136352328261814) (lf 1728691) (lf 7516782632) (lf 136352328261814))) (node (node (lf 614411) (lf 6376005711) (lf 3342663) (lf 119853881786458)) (node (lf 18143619768341) (lf 16711950553) (lf 9060286488) (lf 1044931879700856880)) (node (lf 26940786663461) (lf 131407143526599) (lf 868376) (lf 26940786663461)) (node (lf 140200686117047) (lf 2039929) (lf 14228652116) (lf 140200686117047))) (node (node (lf 1302667) (lf 1728595) (lf 3375457) (lf 101165002981396)) (node (lf 87971467526284) (lf 69825498701855) (lf 14227767307) (lf 999906878543347780)) (node (lf 16040468655) (lf 66527500509225) (lf 139646433263640) (lf 16040468655)) (node (lf 5570617411) (lf 140204243271902) (lf 119860995244116) (lf 5570617411)))) (node (node (node (lf 1597587) (lf 1035941177349128326) (lf 3195157) (lf 917604)) (node (lf 11879587985) (lf 118761551708356) (lf 3506545) (lf 101165808287776)) (node (lf 106113677893777) (lf 1585320401054597152) (lf 9060515912) (lf 7674584206371291693076)) (node (lf 65424633159703) (lf 1657386792661942320) (lf 1572904) (lf 65424633159703))) (node (node (lf 319495) (lf 14027415749) (lf 3211569) (lf 1144030866470584404)) (node (lf 117108525670533) (lf 53332287332425) (lf 3383707) (lf 792724803009511462)) (node (lf 6778298403) (lf 15504007331) (lf 10469802008) (lf 6778298403)) (node (lf 12752076954) (lf 8121147495) (lf 136347495825448) (lf 12752076954))) (node (node (lf 1663115) (lf 14027448519) (lf 3375445) (lf 136347495825508)) (node (lf 1269787) (lf 52232909905995) (lf 9060515864) (lf 111063023550538)) (node (lf 1400875) (lf 1908841) (lf 100062269456408) (lf 1400875)) (node (lf 17114325151) (lf 206716307046488) (lf 1572970) (lf 17114325151))) (node (node (lf 1433759) (lf 12470404363979179180050) (lf 3514795) (lf 936830095480979476)) (node (lf 4228112411) (lf 15101321435) (lf 1138788) (lf 936857583271673926)) (node (lf 1450033) (lf 2031849) (lf 1573020) (lf 1450033)) (node (lf 13624713411) (lf 1148553160883421374) (lf 14227996756) (lf 13624713411))))) (node (node (node (node (lf 1106053) (lf 55531042054213) (lf 3318163) (lf 14630600794)) (node (lf 5435957261) (lf 1794259) (lf 3506533) (lf 720658412878430230)) (node (lf 12819112095) (lf 140202833862863) (lf 16644137080) (lf 972888579313958986)) (node (lf 1466419) (lf 1630363545429098538) (lf 1278058) (lf 1466419))) (node (node (lf 4630683653) (lf 57729796874311) (lf 3326231) (lf 917610)) (node (lf 10403094675) (lf 14967054547) (lf 3252619) (lf 1044923083607834656)) (node (lf 1008911880453079196) (lf 123709958062288) (lf 123154362826848) (lf 7969741118750436147220)) (node (lf 9076653869361651925158) (lf 811059) (lf 868392) (lf 9076653869361651925158))) (node (node (lf 1630343) (lf 1663117) (lf 3277119) (lf 7114358856)) (node (lf 30238247673875) (lf 66526426865689) (lf 100064618266635) (lf 972868788104658982)) (node (lf 11074289796) (lf 1892455) (lf 1572888) (lf 11074289796)) (node (lf 1432179319744348190) (lf 2040055) (lf 123157516910646) (lf 1432179319744348190))) (node (node (lf 647185) (lf 1712209) (lf 3539285) (lf 972854494453497868)) (node (lf 14698143899) (lf 122060489244874) (lf 1105960) (lf 891817188951375934)) (node (lf 3288719399) (lf 62129454227497) (lf 7114129432) (lf 3288719399)) (node (lf 106115288670369) (lf 2089087) (lf 14630469704) (lf 106115288670369)))) (node (node (node (lf 1597573) (lf 14295801989) (lf 3195149) (lf 15033204832)) (node (lf 9731940489) (lf 48933972254741) (lf 3441003) (lf 891795198718820374)) (node (lf 14966579355) (lf 140202699612367) (lf 954863185621057590) (lf 1071971069651173456)) (node (lf 1466531) (lf 69826572574827) (lf 1144014371380248630) (lf 1466531))) (node (node (lf 11074084997) (lf 57730333810761) (lf 3244321) (lf 17046683760)) (node (lf 12013756563) (lf 1108007568621060294) (lf 3449251) (lf 882795696045457444)) (node (lf 2885984291) (lf 1859683) (lf 1144037459715145824) (lf 8560027923010472411158)) (node (lf 136902151184567) (lf 2023603) (lf 12885721128) (lf 136902151184567))) (node (node (lf 106507) (lf 1613965) (lf 3211591) (lf 136347495776328)) (node (lf 10256632915856606773254) (lf 66526426767385) (lf 9060024344) (lf 891809492369981488)) (node (lf 88858040197222780681601030) (lf 131407277777123) (lf 15033171992) (lf 88858040197222780681601030)) (node (lf 17114341567) (lf 2023655) (lf 136351656640566) (lf 17114341567))) (node (node (lf 1302673) (lf 15101206735) (lf 3473755) (lf 738671711876317204)) (node (lf 87971467575444) (lf 1826911) (lf 1572999) (lf 909834885995774020)) (node (lf 7449468967) (lf 66528037642313) (lf 123152013983768) (lf 7449468967)) (node (lf 106115221553312) (lf 1720444884026638398) (lf 917576) (lf 106115221553312)))) (node (node (node (lf 1204363) (lf 12027736546106338197510) (lf 3260687) (lf 136354475212896)) (node (lf 10805715081) (lf 1531272257522401300) (lf 3408241) (lf 891797397742075930)) (node (lf 1318945) (lf 1585320401457315920) (lf 12886007880) (lf 6051252713483388846100)) (node (lf 1499191) (lf 1144045712428351662) (lf 116558702444628) (lf 1499191))) (node (node (lf 7231862348606289805445) (lf 14698537163) (lf 3260715) (lf 116561118134344)) (node (lf 5704458261) (lf 1108007568620961942) (lf 3219847) (lf 999889286357303332)) (node (lf 12013887651) (lf 6778806307) (lf 10469310488) (lf 12013887651)) (node (lf 16644571321) (lf 135255098540210) (lf 136347495497768) (lf 16644571321))) (node (node (lf 1155211) (lf 5302214727) (lf 3457353) (lf 1117012562409291866)) (node (lf 48929945346069) (lf 136904298930389) (lf 116557292929048) (lf 104465953783870)) (node (lf 57727112241189) (lf 127008828350631) (lf 917528) (lf 57727112241189)) (node (lf 12819292335) (lf 1693419988264484952) (lf 14631305306) (lf 12819292335))) (node (node (lf 1302663) (lf 6107603027) (lf 3408225) (lf 855765302188163092)) (node (lf 2214846487) (lf 69825364451407) (lf 14630469639) (lf 1044942874817134660)) (node (lf 11745452199) (lf 16644907238) (lf 136347495776280) (lf 11745452199)) (node (lf 6644359235) (lf 140204243271870) (lf 123159530176596) (lf 6644359235)))) (node (node (node (lf 7158066364012550996100) (lf 44535120453701) (lf 3162391) (lf 16643981412)) (node (lf 14027202705) (lf 118761551708308) (lf 3359091) (lf 882793497022201888)) (node (lf 123705863938193) (lf 123710025179345) (lf 126452897726536) (lf 7969732111551181389844)) (node (lf 105015777091751) (lf 1657386792259289136) (lf 589864) (lf 105015777091751))) (node (node (lf 581639) (lf 1712331) (lf 3424565) (lf 1008922871206674504)) (node (lf 85771907383428) (lf 66526963769429) (lf 3408255) (lf 101166210940966)) (node (lf 6778331173) (lf 126459072495778) (lf 10469900312) (lf 6778331173)) (node (lf 11946770586) (lf 8121147447) (lf 12886392886) (lf 11946770586))) (node (node (lf 1206973497100812292) (lf 14966989007) (lf 3391829) (lf 101164466110476)) (node (lf 1270031589404983306) (lf 1558297154224275530) (lf 126452897726488) (lf 114361558433872)) (node (lf 1342097980609806346) (lf 66527500755045) (lf 139650862661656) (lf 1342097980609806346)) (node (lf 9371810785588483047582) (lf 136904835801273) (lf 1572976) (lf 9371810785588483047582))) (node (node (lf 1695919) (lf 1745107) (lf 3375461) (lf 972858892500008980)) (node (lf 4228112407) (lf 140202833862875) (lf 868359) (lf 972886380290703430)) (node (lf 1369121227842846736) (lf 61030076801099) (lf 1278024) (lf 1369121227842846736)) (node (lf 14161584323) (lf 3162371) (lf 136353669906516) (lf 14161584323))))))
set_option maxRecDepth 524288 in
private def p13153 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x842359c0b70d05139625783df0346001c00981470d65061603c806d0309133627284cc8f27011402181d90e87062c0d646b380821d0c35980450082055c362474380821c32257c07b00da010413986de86ab001c009814684071ea425741a380f601b4139403d82ce00f2057c0af015203ba082c18b037500c6018874881db0a2410183b680af0c0c076827905a21e7c3c98057064e04140d1827f055e0a743a18355076d1ebe29e80b70b29139605b84e488cf12ac240834088c709fc1e983b6874f0f241a2c37907c10a5e103829708c6119c2398445068a0e9c0ca47ad840e110e1998340888304fc0ca8441088611cc2328343074a0a4a3d5c3bb07ad1ea615e8365040e1cda16fc2f105bd1e9e1bc83e28f4b0f141f1429185aa0f9202bc27f06060f2c159401788ca0a42004c057002e002402c87a3818603ca1d4c46507511e8623984408f37015c02c879a8f3f0b4425e479d86660d0a3cdc12101e11e661b383428eb70b043ad479580ba01643ca479780ae0164078479585020bb21a7c34f076d1e4e18183288f230bc4170477380ba01643b9478f80ae0164078810501e50f961e383e48f1b11f42604137826e04e41db4419876e04e40df405380a6059420c4109813a0424040478b82e2058a0d0c1a109511e2613b82e08f0f1cfc1ec477d80861df23c0c287094501a6034808100b206fa0dac78103691e161cd840909611e061e381070f0204a23c1c3c70f030b543bfc1b107c91df602382b0885301c4094406980b605e4040403b807601a207dc0fb00a210a4066443586760f441db417f82ca05fc21a815e8ef70e1c0e0815d03711de61d083e8872707240c581b885ef0bdc1c983e8818b03140f747658e720fa2062c20106590306062800b01810fae1c783ea8ebf05e40ef473788be12041a083a505210a8613f82a0897b09fc14f4389871e0e2225bc12103d512be23b831685c70bc417144a78ebe11b2252c4ab07b5128e07282e889430e8c1ed449f817a0a8a24dc11f02360202245c4ad0e6d121602a80530715120e0be8447822e07b221bc46d095a0f6a1c5c333071505060058140881b05cc0f0840c885b0f2c1fb410b8216034a065c0ff0336032a20fc28705fa0b9a0a7c431029d103604f818484f30f2c18183f88227044c069425f883e10b2117c1cd010108060b9811504bd07fe21180cc835708040ff83b681db0f2c18183f480cb00cc0768064834b06941d781aa838f10dc22381c68293013c206403d807a0522105c2790415085e0b684a081bf0d74117405180a2037a0a7c03d029d00fe01f8216842b00fc10a4151807a0542067c03b019d033601d80cc819700ec065423580aa08d202fc04f00bd11f625784a2889712bc241427d894e09f2222c44b088911ee23e847a88cb11f423244578936115a239c49b0909101625e840488b712f42454449889211ca200c4b708010ea625283a8880b127c1d4427d88b609f2002c405000910062008004891b0f1c3b243ff80b60ffa0bbc05b02ed054e022815282c7016c0b1421d808e0872069c04301a50416082843d80861232032c09100ae019221ac43d08691dde084832102491dd61898773850e0bb2024c13f0e8100ae01580410091097e04f825f0101100e00284030821026604c804d808201323b4c1e7025112e602d8171010101a60348769019908ee02e823a894303f402880a3033612d220dc41b00d1100e253840289270a6c16c414982920542238c4b909420ea2223c493088d10a62118428887311c421c4771814a044222ac44908a91dbe0f081848edb09dc148415f80a6057a205c277058e102a3b5c3bb07b111ae25c846a895b12bc2564419883201a222fc4b908bd12ee09081ec834312f425d87628223010c08881a0805f00bc3a4409b8082026c0264431894e10c2025c041005a012a25ac03b00d21da4067440f896e103a209c73908fd1036034805f082612d42064415882a01a2228c4a708a110f625b843c882f105c0344423894e108a3b4c423094e105220bc417084a032a20fc4b5083d10ae249842a885b10b408c448d814a034a20ec4b70839098602e8260886712fc203c4b9091906860d080d2829310cc03484070831050e0a1800d029110ee0bf8069087612d420944998536030a204c40909311cee1dd83eb011f1cec1eb4049811e01223b3c2cf0ab51cf61dd873c8e9b0b24136836f0e991d9616983e488170a4c23283db081612ca3b1c3bb07d91d861e481af07c91d7e23082928ebb0f041f6475b84ee0a4a251c4a30751118625784608eb30f0c1fb475788ba11a625e84688eab0484196475385c20ea423684af09451d460dd81bd031e058a21fc4af087d1136030811f01e10ffe09c817b02c509ee08e806101e105de0bb8162841709dc13d820b000a113425a83fe8e9f0fa41cc84bb097a12523a6c3d70e970c5c25684af08f104ce0dd81bf00b604cc0bc81628e9301040254747814a02fa3a2c351076d08be1178709044e1bfa117c22f0e1a08a437e422f845e08943814425892610921a9c35106a60eda130c261047504ae1ef82d8824f04ac0378126856f02740f3818485630adc1d682b08e8709740fdc04703f608723a0c3d906861cfe25584818972120239ec3d907d61cee2548739897a12ea39bc3bf07b50a161418285003d) (ReplayFast.packedGroup 6 0x105608b82ef06f709341954259849a198a0b4c079008e010401c8013047e058c37d86cb04b205a40a44377807a0b4401e801100821ec433c82230d060b541be436180860104346821f0d210d361138514829b01040a6867c8683010c020868d044607dc34a42f9802200f4023804500821b0c35f86c1044607dc36442b9864a068a114c4b107b907d606682f90892109a0b2c2b907a606ca008c03d0022001c24c81650082092433e416583ea059411380410d0600f40fbc3df06f907d602380410cf607dc01e4165807a01041f1829b0ce9037e11086d8807b000c177877c800707d40018047008200f406f822902ca1c0a114c0470082037c11481650e2508a6023804101be08940b2870c833306843b54165869a1ec20a8c04700821b6c37082250dbd00f60cc81f50682092401e405582ce04b40a4805f042610442188150807b0d54191807900da011c02180410072004c01e86ff0d261a9435a86f301ee00a411f824d0e0e060c0b1866704ae1b4c0b28083029100f61aa8323007a010402386b1008a1b0c03c806d03061b3c0aa84e6807b01e403680450086010411082290d821a3434f86af0dee04b407b823f049a1bbc1bc81830cc2015412b83470d9a020c0aa803c869f0f0c1f04165808a01040b381650d750d3627587b706ed0d0602080470e021c4411086f5044a092438542a9879a1e4a0fac00303ea06620fbc29b0f6107d616887b08333066400a800309da07dc1be80150a5a010424981f50dee087c0d1870c83330aa427680150a5a01041a084eb0a520d840cc871286830aa40fb84ed008a01041ae81990d8e0d04275852886830054296834d06960f5c25784a90eca14ba154c4ed002a14b4020852105860f8c37982070a4d0a9e1e9874283ef13b400a852d03ea011c020837d0e0507d61b48526833313b400a81988007000c02380410cf5000e0208003002a0b5433f822102de19e2001c0410d0213b40208003044219e40b7819989b60b3c296416f8f3e0f8a001c0410cfe0a9c15480030f3e0c7c1a04003808219d429681a30cfa113c129822702de0664001834706f5000e26580030a51066603b806d0082022c046866d0ed219ca0b7c043008219ac03b806d01fe03dc33b84cf0cd9000e02086750332011433880430cd600e40b780030d0a061c1a7419980820114338807900da05b40b386770ede19ca001c41508a200fc00181f703ea12d40ce851882df0d2c0b7841508a200fc00181f703ea12d40ce81990a330f5c20284a8868319f41f1814c865f081419783410a4d13b60208315099213b40d1867c89db0c542648047008213b428bc1a30df9143e28785328a2b088c378451389c6134c1ee450f86d214c21d5c3b107560ad2272c4e50d9113b603d806d04e613b2281c27f053913b6264801500f601e402280410d8a140c38482c9057a13b42928533095e0d2c286c3970e1d140e02084c9002a124c378822306fa1c32276c2c9057a1494275c3cf0f7113a603b806d025113561dd83e889a70da426e44c984da140a0a3c4c9028d133e0f18128899300541be4147802a09b429a8227044a0f74259847b043e010438984010dee124c0a3868285b3005416c44af87961ee20a3c4e101aa0c62063c041009e015432f82450db9005625784cf028e0f7c06382d3008e010436d8041002a001c10f82110db1031e0638516828f031c26784af028e0b4c264444f808e010422744c980ee01b409480470082004400380c30a2e069420080d5089f1a0c113867a8803011c02180410d2a089c34741a5808e010435382270d41051e26980c7818e135406384e1095d031e26780450086051c1ef80c70392069210ac0410db1053602380410cf6087c33c414b80821eca063c4cf05a6133c0a383df0082005400385130422031c28d85210a46149a063c4cf002a001c257821107be031c274804109d6148c27640c7829a0d1c063850d04da1452063c015000e08440238043008200e40a5868b0db21b6c063825303e2087c10a84c90a32147422782090801053600a80070422011c020850f0f7a1acc0a686d90db6087c28f46b380821434291c2070db1143e28784ea8a27133c0a383df008a010435f43e3802a001c1084147899e12bc0208011000e144c1f18523044e051c16980c30d6613aa0a3c0430a4601041138695043e1bdc02286c9002a001c009814704221ae414d81550d061b5406a81e70d4d148e02380450082001c00986c30e06148c0ab81470d61148e02080470022001c16980c309d602dc33d4513899e004400382d30a32030c05b84e90082001c009851d028e04fc33744cf8f76148c1f283c70a2e010400880070a26133c3dc80c309d602dc33f45138ec2011402086c700861a4c0038013028e1ad40aa86d303c21bac0cd813f0a251eee0208523095e011c1e386ff043e1bcc00a80070f75138626d826d09c1148e1e385228f7b144c0a685308f771ee410847b7878e1ee2257c4af078e1edc291c5230f73011c021827f0569148e29184db09ae0af426a45238a460b14160851a8a47148416585188a1f148c0a6850e8f6f12bc02081a30e111ece3d98675008601043dac0d50d151ece020869c8f63004400380c287c70f1c1f144e582aa1b52257c4af07be13940d184e9008e010400a80070dfa1c3411186f105a6)) (q (ReplayFast.packedGroup 6 0xe021800100821a4401281f70801000601080010006009401180410076035401e8011008a099c192803e808b000c01180250002008401d80d500ca00f41be403f8d3e088c1be8046807b01041ef803d04ce0ae402382230d3d00ee0108001000600ec008c2d90162004201dc00100760b54271403b8042134c00082bb0006028401180b10f3e135c1ee84ab08be00ec10f82530eda0c5402084d905fa1bd408081f48077000415d84d307ba12c422b8231000602c43cf84d7040e1372010c025004207dc000402180420004012802300060114020803b008e0f8c169803f00a6013c34d4053808a010415c86c5009f0d24287403f87c602840588041068e092412186a30e0a095c0f9879f008a010436284e903c600fc374845301fe066c21280ce808f010438682b90d4d00ee010820500020aec00180d50076138c28984b108ae13741b48230807700ec18a80148077000c06a80cb09b500e6058879e8043000c01080d50992022c07b80a104be0332010c0210046089c0008025008207dc12786688043008c0008003004a02c401083e30f3e001c009804709d2079c270814503ee021c1138045008200e436486d500761ae2023c1a507be0df40d2403b825a059c0aa805f00aa1044064814e804f057c21c80528003000c0588027008e008c0138221044a010400080cb0de10006001802701ae008c01d8000808f12f400a8085057a0b0c296403b808e010c1588323009d000606b822101420104124869f01ee033421084270846103c22a842f00760002027c4db002a0b2427140018086011c1588221016201ec03c804500820a8436084d7057a136c181800109be0d2c1cb86f8800301041a3803f000207cc02786ef0482198201dc0670426137c27584d7057a0462013c0030142008c020807701061a9407b803b04a6095c38480cd0e0e108411e840f0de6009c02782410ccd00ee03b80410006020c26286a5008a1b1c012806d03361bac01d80410e12132419684da807703dc02280410d8e028420686d302ce022401d406d898a03dc02080a100f201b401c80b9082e02240c186d28173011402086c702ce05b436986eb03c20612041c0410046020c384821f01721bca041c0f9034501de0208023000601dc03680d50d4a02e4379821f0e12020c07c8128810702c40d182a5010502e600180b1097a0f8a012c0030082009405c80c701ae1b82063c04300821a2a05cc04100861a2c05c8041000602c4012814b0046085410f82b90dbd02e602280410d7e092436f83550d5a04b405c80c68197000c058816e818f000c06380a10046010401c824f0486197c36e808700be07cc20140b98082000c01080270cbe093c36c4025800601040038013017200940a286ac8173010400180df0dbe008c10f86d90196108420e83e30082010c34580a1051a02e2065c1250082008c06f86df043e1b6411381510576000c021868b0142011435f804701961b5c09186e30642051c00a852d033214bc1f983f10dca0d2c294835b07660cbc0d484730a2212c40ce83d6824b010406f86df0006010c34580a10d3a03dc04584c903fe0104021868b01ee10bc08c40df8082010c34580450d7e008c09280df0db21b840f88149084e053434e80f703460c5418f81690dc50536011804101be0ae437041498046010409280df0dc20ae4020800300861a2c050869d01ee0332092c07b00da09cc00180410496197c01080430d160284092869d01ee013c0ff8410824b0c9407c41238202033207cc3230ef9020e09084cc8047011c020800300861b6c34780a100461a8406a80f7019a108c21780f902461bf4092808304b1049618a8041008e010c34780f701aa0462091c3150082011c021868f01ee028406a80cd084610bc045811881f3010402380430d1e000c36d80230d4203dc05080d5019a108c21781a30dfa022c2648118809f020c02f4023808e010407c86ff00861a3c05080230a2e13a4020804700861a3c0f186e701fe011436181e70d9e059c0cd8123011a049425a8217009e1a5c0758662824b09a4135852a8047011c02080f90dfe0c94021868f004602840918121036d048e022804700821b0c021868f00ee01b43bb8123024a1c040f381e3064a040436786e70dfa059c046819b04aa12d415384c681f303e4146804700820a3c1f186ec82571bf411586ec81f3010402380430d1e035c15d80b1097a135a042c52105921492011c3df05ae0f8c03240038046068c001401184fe0a8a001c011008e010400186db0db2087c36f40038022000c032c047008200f437686fd045a1c0a01ec34d0dee087c386400380060bbc0218011029a00f4011804707be04ac14c81648047004401e800300f2011c021804100720be407c8377010a1bb4350868f0cf60c9408086fd00ca09543318023010e0adc36781670291021602080850d3e0c941a682d506fa1bda042c041010a0c9411181f70d4d02160f8821f04b60c5403d8079008200e40a683610d4604040328665056e1b440428455089200fc17d834706960f9c2864085809e059c042841a86ef03e4008803d008e010436d86d90d3a087c19286de82d3010402386db04b601ec03c8455089200fc17d834706960f9c1cb86e481f30be4008800306ee011c02086ed082a198c011808301f2045c17781690655) (q (ReplayFast.packedGroup 6 0x41c0a081230166005403a80ff0bf6169c2e585550c4e0d9c0c480b704b103fe0c9823480eb0f1c13f82d3034603fc1f084bd041a0de405d819b00ea1e3c15341938326155c2a482bd0405064e19980b70582064c0ff82970bdd07fe101859f03fe17020c9c0b7027e064c2d1859b04ee1d6c1e083a8846b16842fe85c303f304fc0ff40b385e20bcc30386090b8a15342d18333071e0f040c4813f00be11fc244845b080a11141c281f9032a08d405b80b304fa1162121c123020e18ac19981410ba2156c0c482430c5e04d42d681950f42017a121c0b1016e180411cc2d3097904b608383c70282048c07287730f020a1c1778309061a0bb415080150466061c13d8243048e02040d180f101e6072c08b80b1037a057409682390c36172430e83890866095a11cc239071617ec2d385550c4e0d9c12cc2c1088108e62478491087e11ec0ca8319027e150416085a0825b09ec04081cb037a057412380f1022e090c0d182330c561884300855b05820c64096847683ff0f041c7836707d2104c3ce41f38ef20e1a083c5db020e177a0a2c2f106660e3c1f7814507d1041e083823900d6151c2eb85dd05e20ccc0f985d5016e0ba43ad85bf08ba062c234828f03fd07ce1c784ef05a6068c25e80bd0ba6083406381f304b10ba613b828d05e20f0412b84bf08d611c4120818701ba07fa063c365018d0ade1e3827f034601b405e82b70541041e09185e2812303bc048807d020e1d4216fc333070d08e60728123078e1dcc3c08287061a0bb400a82390542062c0f9806303be10a407842a1883205b2135c24701e1048e1e1812302f6073c0e2805901ba0394071875905de0e3400a82d90542187416f86090aae09ac2fe42a185d217ac13682a10c0a1e242fc42e985be09b41b28399092e12743d4847b0a960b2c18b42df8a92179c2f280b70f121d5c3ad426b859609aa16cc3c304fe0b4c0d180ff069e08340cd8378856f08340f941238bbe08f42ed85dd0ba6151c09185dd056e1752091c26d06ca0b2c0918443040a068a091c487090211ec24b8122840709b4101426b840e09aa15bc5d70ba60adc2ed42b9812e03d215bc2bd052b081c1b28277002d08de187823705d507fe0ff816c81db0a54076844284d709ac3c441238732048c18b42a785660ad41318312806703bc078803301850a86237846b081211dc1ce84830635048e1c682ef0245097e12f831685330e3c0d2428f81ba0902139c46905c109ae23684610ed909a630082170b85097e23d849c84b706fc3af81ba83ff003400d81fe84b3125c24a84070e720fa41f783a10ef5095e1c783c107d105ee0e7817a83bf077c3a842558ba61d342ef4253816e1d6a028c2ef07960712002c05108560012125c74b07b5090613b8790847b0c2c3c0423b857e08c616182c70ac5089e113863a83ff030c0ff4227859218da08ac0750229088e0f981b88277004c09d81610101084e10981f68033016400c816c842f0e3c10ac3c10e9d084e03c816283ff02440dd810701dd07f60dc81ed012705c4049818280b7016402d81bc80d701ac03a81290f2d07de0f9801f03eb038c0b641f3831e064400f417b837a06ec02d83af02f501ce03f8073030507c60e78082812303bc0798091025105ee0e78751037a05ec1fb416f831607641e6816f035903de0c580f703b20f340f3c1b907fe0eda0e2c1cf07f106d611c801e835f0e3c26a41a7859a0b242b34145874607041c382e102ba05120d2c7850ed5068e13f82d30539045603e81150ea1059e0ae8166804f0e3c1e0876b0e7a12ac25884a90386071420384090e720e241c2839b07320bdc19c808d004d06860c581d9037506760c581d90371066e00f818f008506660cc836306de191a0ccc65b06d219320c2c3bb077e18d20c0c13f0b4905e6074808282ef0f4419e83b682df00f40dc416d837e06ec0bc816282d3062c2314167838206f20b2c5d1077e01242d6415183ae06e2066c0cd0ec5053e0408163039a06e20a6c7870885005e2218017090d052e09f859c829306240a3c4710949051606e81bc8283062c1c981c9079206bc01e81a6826b04fc2d640e781ce077417483ad07f104b6203838a824b01843d1412387860fd208cc3f5071a0e12088c1d9079a0fe2085c3cb076d017602e8285053a0a7c0fe80bb003d04160808645059e15ba080c2c9059a159207fc20f093d03ee247844b088503e605b840a81ef07641e683fc81db119424340ad87760afc21b80ac8117022c26040df83920412067c0ed047503360e080dd0375032e3ab82948193125c1cc40c784da0e6205cc33300bd02b613b82de81470a2c1db404986d60122050c4b903d902760d083da807f0e3c1b1803e811f0e3c39d408b895a1daa044c0b70a75021e1dd8740810b0d943d64083836607aa001c35f000501ee05180fa80af0f2c02b4077815a042a036c2d30f6d019e0be81ec80cb0484195404581ca011202fc13f0f31015600d814080a7078c0da404786ca011a027c0470c960dc42d9404786e60dbc2dd404585020ba2021c3b70356010619e801e807f0eec04783e8807b04d40bb403b812e0132012c0ad0221008e2bc8021827e1612008c09d0301000e1de833108ce0f62000c0230002000c02180410d260894110869104921a32001c0030002009401182490681) (ReplayFast.packedGroup 6 0x11ac25684a105c104962e285c301f21512079c3bb07b612ac203848509521ce4258840908d60d8c1c7803f028a023c0d2839905e60bd427b81c30249031e03580430322063c1d783b501ca0bb40798051017a031c02ec2bb0f720172063c0e505da08cc3c082ef047a031c3b98509036903ce021878106120c341778773047a022c03580f305920b3415f856081e703941da82ed046606440198117023a0c6423b8475080e1ce41c5815d037a07040e587630a120202063c3bb01230f6c25584a9080e1ce41c581670ec5022e0358043031616fc19983bf00921672043c1a10c0101e613b814680d701ac0a48043031600542e7860b00f218c417883c10c5a17c41c7826d06ca1d3a03cc0150ab2010c1d781cf038a10b4177838d0c5a17c4165826d04be031a035c0ed008606440c783b5002a03941768051017a1e5428281b4808b01ac0c58191031e0ed402280e505da08f4186809103be02f403c81b480a30a8c12280f28087010c30981330666022c028804304fe079c0c08619010e0da42f4413380860502066c3cf076e010619d80408117010c309833301da010c04583bb00921692045c02900861862034c069039901d611885f680a31764021c05100ea0afc16682bb008501fe1b1808b035d010e096801909a2152c13f84bd053a02f410280030aa60f3c021407580fe014403a813305e20eec1ed80cd074a01242d3413380ea04cc13f85dd03ce18aa03ac07f00a20ccc03a83bb05e200fc02485a883270f6c08cc2f1020d01d6028813304fe04640f380748233178c099807f00a203dc2df8333077e048c1ed84ab080e09541e5833305de0b7408c40cd895612a42358739019a0b820c4c2f102df0eec1ed8107895212cc39c847b0ec60c640e081170105027604e81c103760374083409d8776027203fc05100fe00f40b782cd0a9905be03f803d0c0e01fc01e8051066603fc0b7836906d616c20b7c19306850496046843a80ff01fc1e9812504fe0a8407285d681ef0aa4231827f07a600640ce816f031203dc09c82ab017a0a740d581f6824b01fc2eb8069825a03943c081bb02da0c3418481d7001a004c092806882ef10d40bb81f680ff01fc1f385d7039b03940e6878080ff04cc0ff85d680a30054076820305b609fc0a481e700a20e4c06f83d30286038409b816300e201fc189820b05e216ac09f804d0d6d082e00a863080a309fc0f3863105e2082c06e82f10c52173c19983c100a205740dc81c107da12fc261846b08120b8c1c0862d018e17c2028c2f100a1082e0dd81bf054207040ae83b9079e0fb425f84070c52188c1c882de840700540a4803d0c15079e0e783cb03ce10b201ec019007907fe02280e506160736186825a831305bc13f84bd055603da099c0ed0052062431582bf00eb04cc09a80748343183413b81230ba10626014860082670dac2d640ed80be005430b801501da00a40a486310c520ccc09983b50316173c0d0860b04ee0624236848f0982051431641a1802a18a4199863101ca128c1778115061206840de815d00a3014431641a18a0e14140e5827b010104ce00a86310266182c13b82f103420374120846d08c2094c2ac418983120f0423e41a181be06ec2e781c103120f043c6875c82670054283803d81ca06fc099816d007a03940df8139037607343c0830904f604ea0a4c0150bc104f6144843480a30e3c12b8433070d00a6014860f027a00a40a4817b01ba03940d082030b920efc02881fe8407042c0a441ff857e041c30241a1805217e20a4c0290bb504f6014805f802a187a014c3cb047a00a402f813d029205ec0e280dd05de042c30986030b8e0ccc13b83bf03121d4a0a4c0290bb104f601485f680bf0504014c23d079600a402f82bf03fe05240bd81c5021610b406e82ef01661e2423684ad07b60f741df83630b9902ce1c686070b8a0ccc1df860900920f6c1b184ab096202cc2038409027a0b7c1cc839b011a05fa0a4c2bf079617742eb81f504ee06840ce80dd02ba052425583dd06c6177a0ffc2bf039e07640fac5dd0bae16fc199819584ee048a02fc029002a17843148333047a182c1e5817b038a0374177878908da18b4225805f0b55064e2398228820f10dc3c44029847a0f2c07685d502f6073c0e280dd05de042c2e185fb09ea13cc2fa83bf066617f41b1874d07b205343a084ab005204f4105810682170f2c0e281cf07ee0e4c0c5816f07fe0ab408540fb81f60b7a03ac07507b90526235840705c20b7c177838d07f9050600a861682470efc0a4410788d6101c23882e1030e0bbc0dc83fb02ba0e341c340ed802a17fa059c3d700eb1cfc3ce40158166183c059861302460ccc05981070282005403a86190c0618542e385f70782062413b840508fe064a00ac107024602cc0bd805901c6005416c86030c2a153c2f485f7016e0d94103827701d9064e02f85a4825b006c0fa412980c603d2091c0b301ca0f1c11e87730f020a1c1508309061a1dd40c380150466048c13d8247010203cc0e580b1037a05741c5848f087e06040ca41238f020a1c07283c7054206440c5823d061a1dcc0ef807101220adc0948032820f02cc2ec4075828201b403a40ff827e168a059c1070282048c09680b30c42181430d861d0aa21724178801504ae12fc22f825300ea17e2059c243025a)))) (q (q (ReplayFast.packedGroup 6 0x2600282bb001200f40c5801900061e7c13f83d308c602f414e82a10f7201941068016807b00142ea8547058a174a004c00500be002401e807900d617b4167855480d70eec00382bb00d6053203cc7670be500f602f80050baa0b1c2a340098006015c15d8003060609e43be81dd03b6002401e405f80be178200ac2c50aa900160018005002a01d6168806d8006048419682490a05019e15a8113055d005e19f80e101d204dc0a88016802b00540038005002a019c2ee83dd09561204221806b840a140a033c00505a2000a000c00109e100fe07282ec802b00542f0401780260cb200ac015002e0ebc0c5877e802f0054002801700061e7c13f806d017a01941d340178006005401f8005002e1e7c0d180e904920cb2032c01902ed005e001825b022a046c00b403f8006015c002403d80260c9c19683070935009e1998384802b000c00282d70bc1001e1b4836b06c616d2002c0050052009c00380150c4e17ec0c2836307ae12ac39b82070bd90056003800507aa00540014029831601aa013c003000a00f40c58187076a0ccc0908007007e0194013808700520eec03c403d800a00f419980030242001c033806b004e068401483bb04ee048c0924027866617d42fe84f30b86009c043406b825a000c0908393039207b40b8816303fa01a600680c301e9019e0018065000900a6304860d06c6023c01481c100cd00162ea80050316001c001805303e901260ec8278800b00142ea80750bb9001600380e5000a06ec0e085df0bba0d8c04785e280530e3c3c287aa802f0dec0784007800e005c0c585e10bfe18a4001805300ca00a401b403f81ca09ac17640178006064402982d5002e1774090803f065a0ca406e824d05de03d405885fb0092181a00bc003031601441d782d507c20d74029819100d2048401f832d06520374133824d05de03d4058801700b101a603a85d480a30c0c028827880cb073c13c405385fa1e02003c053000e18a42f0803d00a6000c2ff8065005309dc2f880290c59019632c80370c86195c1c98207071e0d940ae80fa806f196432b8633071e00dc1338643010a0d9424080c8806f019417782570c8612fc2408084800f04b400c800305aa00dc090803f06520cb4070830104e2093407a80c3001a001c0a781cb014206e201bc0690baa017c2ee80030522050c1e382d507c20d74035824d006e0ca407880f505de03740588017810609dc00b40838bce03fc14b40758bae177c14a85d2806f000c191803680d7000c1968327023e046c18080cf00d603ac12882050886121c232876d0bad01ae00c81bb02da06fc0cf81390275017e3c18002802f005c149820708ba09cc2f3405d8bde0e3c2f940378006046c08f814305aa0064193877d074e0134009824d0492075c0dd81b901d2058401b813d0425016613485fc80a7000c1818279039e04442f0805185aa0a44194811f00a5012613b8045894e0b82021c26f065900fe0018121006500a61038365002d005609081f0802709c41378080800b000c00c80e505fe06ec0b680e703b6004c22682370101000e001860f0006186c0028003020200a401f80450316001400180150c0a012431082f1008501260018005008a062c01f83af002a073c0e282ef0106045c18c85c9091611e2014c029007e01140c5818f075e0ed40028003002a03943c0823d05da0bbc02880bd00ba010e0b78620805301140c38005000600a43108059008618142fc82f104ee012202cc0050006010c001800500520114310878105de0eec1ed80e5032201aa024c3bb07b602b425584a9080e11c439c838306fe07ca022c045007e00f40028003009207241c980f708c604e40b181710202181431083bb05e20f6c259847b088e0c62024c005000604040018005007e011401e860504fe079c31080150311011601f803d0052001400186210086181417883bb013a17e2021c2bf0bf100fe00185da800b017c001c0050c26001403a80030a9e0b3c2f44003800601d400280430316011427c85c70c06186430a80278666048c1b1803f05ba009a022c003008a01d2001c07500920014021818b075e0ed400a808b039e05ec0e2842d00b20384188808301660474151820509f6000c04083950c21022e00285d880eb0054002861680930124076800500e9012607680050086062c02483330bee171c0ca8602809303b40148045800a010c0c583b501ca128c17682ef0466171c30c83bf0121001600a8049000a069c2bb82cb0c9d00160218049000a022c022818b002a02d40c285dd0c0e064c31540b580860124045818b075e00542ee81cf038a0bbc0418117063211e4256819907b901160c583b501ca128c1778015016a06141ed8045020e18aa05ac17b0bb9022e02480150c51001602480ed000a0afc2fd40058086062c07680490052061404586070c56140427f85fb0b9609dc178812307b60cd419b84ab0952117c23587390eda0a4c1208763041202d4002408b808601240768029076a128c17780e5031606140c883db00d712cc23d8319022e00ca002c0fd00090126021818b075e0054035808b018e012416482cd0a9102ce0c581cf02f205ea024c0b302660eec02481930b89012619983bb00920f6c07981190c1104ce19981648167073c0bd81c507ee037417780b30106045c18c847708f2) (ReplayFast.packedGroup 6 0x2dc001812101961d5402880b9028600b417782670b3e0b1435a808f01b601141e0801901fe1952004c0f700121d8400d85eb003e005404c8031009a012c3a4802f013601c400680dd02a6004c0aa872d0e5208ac3954015878a0f840128117005209fc00a84bc8053007c2f580c10a7a19fc1628594804b007c06380c10286008c337401f816212f43d7401b8ec203dc1e283e10012007c07080090ec203dc1e283e1003e030409f8025006201343a4802f013600ec037800b0e3e037438b80d300361522012c00901ee0f141f0813f0ec2007c06081430cdd007e13f84bd014a025c1a8809c802b005405980be8037036438a40138e4a1c9c1158722801303dc00d83e5078e0f8409781e3004a007c3cb8761024600a4086800900ce09fc04681090006072c00980ba80130f940f187970436000c00482710ea9007e14580af06a6021200dc11d078e0f843b0805b024601640f680730036007c00680330346030c07a80610126041a019c3c70246023413f8100805300cc078824f0345007e1e3812300fa0f8400d80d3025e0d74014878b003e00cc04680630372017c028800280bf050c04382ef01ce00141288267017a028405480db042e186a00dc01b00160a2c05780cd00be0d4c07780770755016600180cb060a04bc3aa812102221d8412481a30286044c02c80fd087a03ac09f80a0822700142b940fd8c3a04bc0a180790d6903de1e3834480b31d84090875501de026c03b805881bb1c6c38f822b0e39029613f80a481af04541ec40a38a6e00142a1409f814607ba01ec12103920e4c25d878b02c2027c01e40cf879202ac16b827f08c6044c06382b501ee035a022c2770b3e033c16280dd008903de16a830101ee03f2075c573058a194a023c099008d036e09a8620819f0934078402d805600b2056c0ad019e050c1be81b70e65033e08a85e0817b15742b98571042e15d205cc41f05fa08fc193402d81ea03c4053802c815b052c2ed405d81b21a9a02cc05d015a016406d8686815b03ac336406d87a601b2045c49701160c7203cc13f0b5101b60c6806c805301e4014820f017a0a9204fc09f0305023e054859a811b084409881288003001400040258ee200940774001825a045404683d5000102362c3808d0b1e0ccc1df80cf0e8102363b584b1081212ac20384810b0e0ccc3ce8589071e0a640568399011a02e40474079850601e2008c173002100061e58000807b0b44196400f84fe12f404b800f007904661368118808f011c026412b82561904163856882671e2c0f081b8822f0d441d5408b822e022a066c3cf0e8a029202fc05f019a007a098c0350421046e08d8168825b151c09682cf0ba504b62ee812d0b7d04be026802b00960ae2096c115077e0f5c25584810bb6052c3ce408382d6020a095c2c3059e15b2091c01d0432048a092c2c9059e153a091c28900cd00060d98000823f06cc25b411d8242000a051c1eb0652028c196407d80fa01bc0c1403d817e0f4c01e411b8762010414f411987760bc4125411587aa001a040c1d30101033614480cc820f0024083411385a2140a062c1210f36031406541118afe042600285ea8143028434c404f800615f2000c001009d01060008040818b000406240cd80020332048c0010121041e0008222801300040044029800200a2009c00100250406000819a8147000410040818002020200fc001003d025e107829c80f3083414e401183ca0042027c1cf00b601e2023c09703dd001e0238007009e19241ba85b8808f011c32880a30b79011e023804f06ce16da07ec2d5064d03b6076853e81d7036433540d786a207ea05ac27f0169016606b805881cf0b9413040bb8176039c11282210de102ee09580ea808302f405d8040818b031425b408b811607ba06ac03501a9029615a80a500cd01e60e781c503d607a403c83f681f70e3c16f40f784ba0ac2079c1d504f1003e00e800f017d03b605b859681d7039c37f40e986ae0d641db40e78de6087c3844037806e08ec16782c90ad5038629c80b70b01032606480e701c21aac073c0c902b6055c35e40e182b21aa206ac29b0421033e2cc813f0af5032e090832880f3099403c40c989ca1ae2063c27f097a0a7401a8746816b1e7c16880b3806a0a72056c38f070d02ae16b83e0815304fc2e440a386da1972050c6b501b21a2204ec015017d024625c83930365023e097817e805b00b4061408b82fa0e7a043c3b5075e0aca042c28b0569020e09881c702bd01e60ba8108807b034415a803d056501b606881a880d7048407a40658d3a1ed433a405f879e028a02ec67f0d26016606a86a4807b098c10e4037806e1584166863e806f0b1c15f856280530a1400f80bb053d005e11382c3057e18e200ac0a901560eda004c1cb045d001600282bb001201b40148005057600240368015002e17b416185fa802f000c15d812106520c0c177832d04ce01b400b83690586016200bc00305760484194830305de0cb41338007002d00661c7874e802b00140048019057601b42f680150bf5006600180050576002409083290606014c19682ef00da00642ff8037049a09dc07880f50be20374058820701960b8200cc00305760484194830305de0cb4133806d078e0f841ae8059002e0b142a2855b0aae07e42a040178b8217cc02e82150bdd)) (q (ReplayFast.packedGroup 5 0x241ef871b00161cd2009c00d0002001c00180c1001e00241ef866f00161ae2008c0030045000600680170006001c0608001008e0042000c001001f000c2bc4001800204fc001858480030004001800701821c6401786748003000c00380010032003400387a506ba000c009800f0b01004e00387ae8023000c00380ed0ce9003e006801100120aec00d873708ee022a001c00d00120b54001400b803e03b2003c00d05a6002400381b10919001e00784fd001600340d180070006002c00681a3000e05a402083d306f202aa007c00f001a0b4c004804e801f00340058005001d00360098014801708e400a823900250006000803901c10006058800102420dec035400181620484005806b001a0aac015800100ca00740d9400d85aa002e090800b03da01ac3aa812101de043c0218095018a0024048400b80d61d5404a812100861e6c005800d018900961168110800f00d40034017878e1e9a000c0010ab10056000858a80270004002861e802309b40884001802200042c24011802e007400940018052000400884a90e7212ac2038481022a065c00a802d00660ccc3ce813507760e3c03f80fb07d6009c1778103010608cc202827505ba0b9c01240338052000400e8586805b000400884ab0902045403c879d0c4d00a6002857c802700042ed8013000200542c28621077615442fc80f9004a014c001401380020f54009858502421e6c16881b3013d004e00080130222041400a8001004a188430781190c39004e000801300061612009c281002600fc09080e504d500962c180050c09007e1b98110803b072400184b7097604740c5839301be04cc04980e3007a01a200dc2070221003e00781a2803302242fb401787aa02b200ac017039e0f5400a811f0092005e00180158216004e00085848023045406b83bd0ed6004400980570c4a00440098057022a0f7415d876b0a16046c2c64013822a1dac0098619002604541ee876b059a156a009c10b022a0f7409285d2802304541ee8011002e012408a876b00220f7400982c70abd004e08a876b0c7a00460088115006e0f72008c1150ed603cc09583dc801f02d4003400b83a20202003c0bf00aa007409880d501a20f4c042800f00260a2c053818d01d206b400c80d107a60634042828b001e03a40d6835300161d2400980110192028c00a80070012006a00cc1e3036e033c09340118022078400d801500321cbc03d87308037006c2d4859f06ca16ba00dc59106ce164a00cc0a3027e164200ac71300ba1a52009c28b031a03a4036400d836600260048579001200342d08075000500362d483c707c20d740518761051a) (q (ReplayFast.packedGroup 1 0x400580250cde026c38e4001801a00040a180070006030400483df002d00460a18011002a00c4009401781c21c8200ac00d0002001c00180c1001e) (ReplayFast.packedGroup 0 0xc00280010bb5000e2be80018006003c01080110286001c00180c1001e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13153 : (runProg 5 (evenMask 217) (s13153,get4 s13153 0) p13153).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  intro h4 h26 h28 h30 h64 h76 h84 h90 h93 h100 h102 h107 h118 h128
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u38 := (R u102 Z1924 102)
  have u43 := (R u107 Z2189 107)
  have u54 := (R u118 Z2772 118)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have u117 := (R u126 (R u118 (R u102 Z2806 102) 118) 126)
  have u120 := (R u126 (R u118 (R u102 Z2812 102) 118) 126)
  have u114 := (R u126 (R u118 (R u102 Z2815 102) 118) 126)
  have u86 := (R u126 (R u118 (R u102 Z2818 102) 118) 126)
  have good : Claims4 f s13153 := ⟨⟨⟨⟨⟨(R u1 Z7 1),(R u65 Z1695 65),Z3319,(R (R Z5276 u22 22) u86 86)⟩,⟨(R u71 Z333 71),(R u121 Z2115 121),Z3776,(R Z6745 u4 4)⟩,⟨(R u7 Z723 7),(R u107 Z2432 107),(R (R (R Z4239 u22 22) u86 86) u117 117),(R Z6866 u4 4)⟩,⟨(R (R Z1229 u84 84) u86 86),Z2735,(R (R (R Z4927 u14 14) u22 22) u86 86),(R (R Z1229 u84 84) u86 86)⟩⟩,⟨⟨(R u1 Z40 1),Z1820,Z3424,(R (R (R Z5302 u22 22) u86 86) u114 114)⟩,⟨(R u1 Z389 1),(R Z2186 u122 122),Z3835,(R Z6786 u4 4)⟩,⟨Z800,Z2487,Z4562,Z7093⟩,⟨Z1373,(R u57 Z2939 57),(R (R (R Z5063 u22 22) u84 84) u86 86),Z1373⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u102 Z1954 102),Z3568,(R Z5671 u100 100)⟩,⟨(R (R Z489 u76 76) u90 90),Z2255,Z3883,(R Z6810 u4 4)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R (R Z2581 u54 54) u58 58),(R (R (R (R Z4751 u22 22) u76 76) u84 84) u86 86),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨Z1553,(R u57 Z3031 57),(R (R (R Z5210 u22 22) u86 86) u100 100),Z1553⟩⟩,⟨⟨(R u102 Z288 102),(R u71 Z2018 71),Z3710,(R Z6723 u4 4)⟩,⟨(R u93 Z628 93),(R (R Z2318 u46 46) u61 61),(R (R Z4038 u76 76) u120 120),(R (R Z6844 u4 4) u28 28)⟩,⟨(R u93 Z1060 93),Z2674,(R (R Z4839 u76 76) u100 100),(R u93 Z1060 93)⟩,⟨Z1637,(R (R Z3118 u122 122) u128 128),(R (R (R Z5245 u22 22) u32 32) u86 86),Z1637⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),Z1732,Z3335,(R (R (R Z5289 u22 22) u86 86) u120 120)⟩,⟨(R u7 Z342 7),(R u121 (R u107 Z2123 107) 121),Z3783,(R Z6750 u4 4)⟩,⟨(R u71 Z740 71),(R u107 Z2438 107),(R (R Z4250 u22 22) u86 86),(R Z6874 u4 4)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z2743 u54 54) u61 61),(R (R (R (R Z4934 u14 14) u22 22) u86 86) u120 120),(R u57 (R u26 Z1239 26) 57)⟩⟩,⟨⟨(R u1 Z45 1),Z1826,Z3445,(R (R (R Z5308 u22 22) u86 86) u117 117)⟩,⟨(R u65 Z421 65),(R u107 Z2221 107),Z3858,(R Z6793 u4 4)⟩,⟨(R Z809 u76 76),(R (R Z2503 u110 110) u128 128),Z4654,Z7120⟩,⟨Z1391,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R (R Z5070 u22 22) u84 84) u86 86) u120 120),Z1391⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R u118 (R u102 Z1962 102) 118),Z3613,(R (R (R Z5695 u100 100) u114 114) u120 120)⟩,⟨Z499,Z2259,(R Z3927 u100 100),(R Z6816 u4 4)⟩,⟨(R (R (R (R Z916 u84 84) u86 86) u90 90) u114 114),Z2623,(R (R (R (R Z4772 u22 22) u76 76) u86 86) u100 100),(R (R (R (R Z916 u84 84) u86 86) u90 90) u114 114)⟩,⟨(R u93 Z1580 93),(R u121 Z3048 121),(R (R (R Z5216 u22 22) u86 86) u114 114),(R u93 Z1580 93)⟩⟩,⟨⟨(R u7 Z317 7),Z2035,Z3733,(R Z6729 u4 4)⟩,⟨Z679,(R (R Z2344 u110 110) u125 125),(R (R Z4142 u84 84) u100 100),(R Z6851 u4 4)⟩,⟨(R u7 Z1141 7),Z2680,(R (R Z4848 u76 76) u100 100),(R u7 Z1141 7)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z3232 u61 61) u64 64),(R (R (R Z5251 u22 22) u86 86) u100 100),(R (R Z1654 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1762 u100 100) u114 114),Z3375,(R (R Z5293 u22 22) u86 86)⟩,⟨(R u71 Z362 71),(R (R Z2157 u46 46) u58 58),Z3808,(R Z6759 u4 4)⟩,⟨(R u71 Z748 71),(R u107 Z2444 107),Z4342,(R Z6878 u4 4)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z2836,(R (R (R Z4985 u14 14) u32 32) u114 114),(R u121 (R u93 Z1280 93) 121)⟩⟩,⟨⟨(R u65 Z65 65),(R Z1844 u4 4),Z3501,(R (R Z5312 u22 22) u86 86)⟩,⟨Z440,(R u107 Z2237 107),Z3862,(R Z6799 u4 4)⟩,⟨(R u1 Z828 1),(R u57 Z2509 57),(R Z4674 u114 114),Z7318⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R u121 Z2961 121),(R (R Z5130 u84 84) u100 100),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R u102 Z1972 102) u110 110),Z3645,(R (R Z5705 u100 100) u120 120)⟩,⟨(R u107 Z535 107),(R u107 Z2269 107),(R (R (R Z3982 u22 22) u76 76) u86 86),(R Z6834 u4 4)⟩,⟨Z940,Z2642,(R (R (R (R Z4778 u22 22) u76 76) u86 86) u114 114),Z940⟩,⟨Z1584,(R u121 Z3059 121),(R (R Z5221 u22 22) u86 86),Z1584⟩⟩,⟨⟨(R u71 Z321 71),(R u102 Z2071 102),Z3756,(R Z6735 u4 4)⟩,⟨(R (R Z702 u94 94) u110 110),Z2404,(R (R (R Z4206 u22 22) u86 86) u100 100),(R Z6858 u4 4)⟩,⟨(R u71 Z1158 71),Z2684,(R (R (R Z4890 u76 76) u114 114) u117 117),(R u71 Z1158 71)⟩,⟨(R u1 Z1663 1),Z3256,(R (R (R Z5256 u22 22) u86 86) u100 100),(R u1 Z1663 1)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u107 Z1805 107),Z3388,(R (R Z5297 u22 22) u86 86)⟩,⟨(R u71 Z366 71),Z2166,Z3829,(R Z6779 u4 4)⟩,⟨(R Z780 u14 14),(R (R Z2477 u46 46) u64 64),(R Z4474 u100 100),(R Z7085 u28 28)⟩,⟨Z1355,(R (R Z2899 u54 54) u64 64),(R (R Z5046 u14 14) u114 114),Z1355⟩⟩,⟨⟨Z88,(R u102 Z1902 102),Z3524,(R (R Z5591 u32 32) u100 100)⟩,⟨(R Z462 u14 14),(R u107 Z2241 107),Z3875,(R Z6804 u4 4)⟩,⟨(R u65 Z856 65),(R u57 Z2525 57),(R (R (R (R Z4734 u14 14) u22 22) u76 76) u86 86),(R u65 Z856 65)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z3018,(R (R (R Z5180 u84 84) u114 114) u120 120),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R u7 Z1992 7),Z3665,Z5837⟩,⟨Z553,(R (R Z2294 u76 76) u100 100),(R Z4018 u76 76),(R (R Z6840 u4 4) u28 28)⟩,⟨Z977,Z2659,(R (R (R Z4782 u22 22) u76 76) u86 86),Z977⟩,⟨(R u93 Z1592 93),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z5240 u22 22) u32 32) u86 86),(R u93 Z1592 93)⟩⟩,⟨⟨(R u71 Z328 71),(R u57 Z2100 57),Z3760,(R Z6740 u4 4)⟩,⟨(R u7 Z714 7),(R Z2423 u43 43),(R (R Z4225 u22 22) u86 86),(R Z6862 u4 4)⟩,⟨(R u71 Z1169 71),(R (R (R (R Z2715 u84 84) u100 100) u114 114) u120 120),(R (R (R (R Z4904 u14 14) u22 22) u84 84) u86 86),(R u71 Z1169 71)⟩,⟨(R u1 Z1677 1),(R (R Z3260 u125 125) u128 128),(R (R (R Z5271 u22 22) u86 86) u114 114),(R u1 Z1677 1)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u65 Z1704 65),Z3321,(R (R Z5285 u22 22) u86 86)⟩,⟨(R u7 Z336 7),(R u121 Z2117 121),Z3778,(R Z6746 u4 4)⟩,⟨(R u7 Z725 7),(R u107 Z2433 107),(R (R (R Z4242 u22 22) u86 86) u120 120),(R Z6867 u4 4)⟩,⟨(R (R (R Z1231 u84 84) u86 86) u120 120),Z2738,(R (R (R Z4929 u14 14) u22 22) u86 86),(R (R (R Z1231 u84 84) u86 86) u120 120)⟩⟩,⟨⟨(R u1 Z42 1),Z1821,Z3425,(R (R Z5305 u22 22) u86 86)⟩,⟨(R u1 Z398 1),(R (R Z2187 u110 110) u122 122),Z3837,(R Z6788 u4 4)⟩,⟨(R Z805 u76 76),Z2489,Z4570,Z7099⟩,⟨Z1379,(R u57 Z2940 57),(R (R (R Z5065 u22 22) u84 84) u86 86),Z1379⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u118 (R u102 Z1956 102) 118),Z3569,(R Z5685 u100 100)⟩,⟨(R (R Z490 u76 76) u90 90),Z2256,Z3884,(R Z6811 u4 4)⟩,⟨(R (R (R (R Z912 u84 84) u86 86) u90 90) u114 114),(R (R Z2582 u54 54) u58 58),(R (R (R Z4762 u76 76) u84 84) u114 114),(R (R (R (R Z912 u84 84) u86 86) u90 90) u114 114)⟩,⟨Z1571,(R u121 Z3045 121),(R (R Z5212 u22 22) u86 86),Z1571⟩⟩,⟨⟨(R u102 Z291 102),(R u71 Z2021 71),Z3712,(R Z6724 u4 4)⟩,⟨(R u93 Z631 93),(R (R Z2319 u46 46) u61 61),(R Z4042 u76 76),(R (R Z6845 u4 4) u28 28)⟩,⟨(R (R Z1072 u86 86) u117 117),Z2677,(R (R Z4842 u76 76) u100 100),(R (R Z1072 u86 86) u117 117)⟩,⟨Z1638,(R (R Z3119 u122 122) u128 128),(R (R (R Z5246 u22 22) u32 32) u86 86),Z1638⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z1734 u38 38),Z3337,(R (R Z5290 u22 22) u86 86)⟩,⟨(R u7 Z343 7),(R u121 (R u107 Z2125 107) 121),Z3801,(R (R Z6754 u4 4) u28 28)⟩,⟨(R u71 Z742 71),(R u107 Z2439 107),(R (R Z4252 u22 22) u86 86),(R Z6875 u4 4)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R Z2744 u54 54) u61 61),(R (R (R Z4935 u14 14) u22 22) u86 86),(R u121 (R u93 Z1274 93) 121)⟩⟩,⟨⟨(R u65 Z62 65),Z1829,Z3446,(R (R (R Z5309 u22 22) u86 86) u117 117)⟩,⟨(R u65 Z422 65),(R u107 Z2222 107),Z3859,(R Z6795 u4 4)⟩,⟨(R Z810 u76 76),(R (R Z2504 u110 110) u128 128),(R Z4662 u120 120),Z7123⟩,⟨Z1392,(R u121 Z2955 121),(R (R (R Z5071 u22 22) u84 84) u86 86),Z1392⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R u102 Z1963 102),Z3620,(R (R Z5696 u100 100) u114 114)⟩,⟨Z514,Z2260,Z3947,(R Z6822 u4 4)⟩,⟨Z919,Z2632,(R (R (R Z4774 u22 22) u76 76) u86 86),Z919⟩,⟨(R u93 Z1581 93),(R u121 (R u107 Z3056 107) 121),(R (R (R Z5218 u22 22) u86 86) u117 117),(R u93 Z1581 93)⟩⟩,⟨⟨(R u71 Z318 71),Z2036,Z3735,(R Z6731 u4 4)⟩,⟨Z680,(R (R Z2345 u110 110) u125 125),(R Z4150 u84 84),(R Z6852 u4 4)⟩,⟨(R u7 Z1143 7),Z2681,(R Z4861 u76 76),(R u7 Z1143 7)⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z3233 u61 61) u64 64),(R (R (R (R Z5252 u22 22) u86 86) u100 100) u114 114),(R (R Z1655 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1771,Z3382,(R (R (R Z5294 u22 22) u86 86) u117 117)⟩,⟨(R u71 Z363 71),(R (R Z2159 u46 46) u58 58),Z3823,(R Z6760 u4 4)⟩,⟨(R u71 Z749 71),Z2451,(R Z4346 u114 114),(R Z6879 u4 4)⟩,⟨(R u30 (R u26 Z1293 26) 30),Z2839,(R (R (R Z4988 u14 14) u32 32) u120 120),(R u30 (R u26 Z1293 26) 30)⟩⟩,⟨⟨(R u65 Z66 65),Z1871,Z3505,Z5486⟩,⟨(R u26 Z443 26),(R u107 Z2238 107),Z3863,(R Z6801 u4 4)⟩,⟨(R u65 Z843 65),(R u57 Z2512 57),Z4702,(R Z7529 u28 28)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R u121 Z2962 121),(R (R (R Z5132 u84 84) u100 100) u114 114),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u7 Z1984 7),Z3647,(R (R Z5776 u114 114) u120 120)⟩,⟨(R Z540 u76 76),(R u107 Z2271 107),(R (R Z3998 u32 32) u76 76),(R Z6835 u4 4)⟩,⟨(R Z964 u84 84),Z2647,(R (R (R Z4779 u22 22) u76 76) u86 86),(R Z964 u84 84)⟩,⟨Z1585,(R u121 (R u107 Z3060 107) 121),(R (R (R (R Z5235 u22 22) u32 32) u86 86) u100 100),Z1585⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z2081 u100 100) u120 120),Z3757,(R Z6737 u4 4)⟩,⟨(R (R Z703 u94 94) u110 110),Z2409,(R (R Z4213 u22 22) u86 86),(R Z6859 u4 4)⟩,⟨(R u71 Z1163 71),Z2685,(R (R (R Z4891 u76 76) u114 114) u120 120),(R u71 Z1163 71)⟩,⟨(R u1 Z1672 1),Z3257,(R (R (R Z5257 u22 22) u86 86) u100 100),(R u1 Z1672 1)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u107 Z1808 107),Z3390,(R (R (R (R Z5299 u22 22) u86 86) u114 114) u117 117)⟩,⟨(R u71 Z367 71),Z2177,Z3830,(R Z6780 u4 4)⟩,⟨Z788,(R (R Z2478 u46 46) u64 64),(R Z4486 u100 100),Z7087⟩,⟨Z1358,(R (R Z2900 u54 54) u64 64),(R (R (R Z5058 u22 22) u84 84) u86 86),Z1358⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1923 u117 117),Z3545,(R Z5610 u32 32)⟩,⟨Z473,Z2242,Z3880,(R Z6806 u4 4)⟩,⟨Z859,(R u121 Z2547 121),(R (R Z4744 u14 14) u76 76),Z859⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R u57 Z3019 57),(R (R Z5181 u84 84) u114 114),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R u7 Z1995 7),Z3701,(R (R (R Z5857 u114 114) u117 117) u120 120)⟩,⟨Z559,Z2295,(R Z4022 u76 76),(R (R Z6841 u4 4) u28 28)⟩,⟨Z983,Z2665,(R (R (R Z4783 u22 22) u76 76) u86 86),Z983⟩,⟨(R u93 Z1594 93),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R (R Z5241 u22 22) u32 32) u86 86) u114 114),(R u93 Z1594 93)⟩⟩,⟨⟨(R u71 Z329 71),(R u57 Z2102 57),Z3762,(R Z6741 u4 4)⟩,⟨(R u7 Z716 7),(R Z2426 u43 43),(R (R Z4226 u22 22) u86 86),(R Z6863 u4 4)⟩,⟨(R u71 Z1171 71),(R (R (R Z2716 u84 84) u100 100) u114 114),(R (R Z4920 u14 14) u84 84),(R u71 Z1171 71)⟩,⟨(R u65 Z1689 65),(R (R Z3261 u125 125) u128 128),(R (R (R Z5273 u22 22) u86 86) u117 117),(R u65 Z1689 65)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z1712,Z3323,(R (R (R Z5286 u22 22) u86 86) u114 114)⟩,⟨(R u7 Z337 7),(R u121 Z2119 121),Z3780,(R Z6747 u4 4)⟩,⟨(R u71 Z736 71),(R u107 Z2434 107),(R (R Z4246 u22 22) u86 86),(R Z6869 u4 4)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z2740 u54 54) u61 61),(R (R (R (R Z4931 u14 14) u22 22) u86 86) u114 114),(R (R Z1233 u84 84) u120 120)⟩⟩,⟨⟨(R u1 Z43 1),Z1823,Z3427,(R (R Z5306 u22 22) u86 86)⟩,⟨(R u65 Z415 65),(R (R Z2188 u110 110) u122 122),Z3840,(R Z6789 u4 4)⟩,⟨(R Z806 u76 76),Z2498,Z4582,Z7102⟩,⟨Z1388,(R u57 Z2945 57),(R (R (R Z5066 u22 22) u84 84) u86 86),Z1388⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u102 Z1957 102),Z3570,(R (R Z5687 u100 100) u114 114)⟩,⟨(R (R Z492 u76 76) u90 90),Z2257,(R Z3895 u76 76),(R Z6813 u4 4)⟩,⟨(R (R (R Z913 u84 84) u86 86) u114 114),(R (R Z2585 u54 54) u58 58),(R (R (R Z4769 u22 22) u76 76) u86 86),(R (R (R Z913 u84 84) u86 86) u114 114)⟩,⟨Z1572,(R u121 Z3046 121),(R (R Z5214 u22 22) u86 86),Z1572⟩⟩,⟨⟨(R Z294 u86 86),(R u71 Z2023 71),Z3713,(R Z6726 u4 4)⟩,⟨(R u93 Z635 93),Z2336,(R Z4082 u14 14),(R (R Z6847 u4 4) u28 28)⟩,⟨(R u7 Z1132 7),Z2678,(R (R (R Z4843 u76 76) u100 100) u114 114),(R u7 Z1132 7)⟩,⟨Z1640,(R (R Z3120 u122 122) u128 128),(R (R (R Z5248 u22 22) u86 86) u100 100),Z1640⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u102 Z1743 102),Z3372,(R (R Z5291 u22 22) u86 86)⟩,⟨(R u7 Z344 7),Z2136,Z3803,(R Z6756 u4 4)⟩,⟨(R u71 Z745 71),(R u107 Z2440 107),(R Z4322 u100 100),(R Z6876 u4 4)⟩,⟨(R u121 Z1277 121),Z2825,(R (R (R Z4936 u14 14) u22 22) u86 86),(R u121 Z1277 121)⟩⟩,⟨⟨(R u65 Z63 65),Z1830,Z3469,(R (R (R Z5310 u22 22) u86 86) u120 120)⟩,⟨(R u65 Z424 65),(R u107 Z2228 107),Z3860,(R (R Z6796 u4 4) u28 28)⟩,⟨(R u1 Z814 1),(R (R Z2506 u110 110) u128 128),Z4666,Z7124⟩,⟨Z1393,(R u121 Z2956 121),(R (R (R Z5072 u22 22) u84 84) u86 86),Z1393⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R u118 (R u102 Z1966 102) 118),Z3632,(R (R (R Z5702 u100 100) u117 117) u120 120)⟩,⟨(R Z515 u43 43),Z2261,(R (R Z3974 u14 14) u76 76),(R Z6831 u4 4)⟩,⟨Z926,Z2633,(R (R (R Z4776 u22 22) u76 76) u86 86),Z926⟩,⟨(R u93 Z1582 93),(R u121 Z3057 121),(R (R (R Z5219 u22 22) u86 86) u120 120),(R u93 Z1582 93)⟩⟩,⟨⟨(R u71 Z319 71),Z2047,Z3737,(R Z6733 u4 4)⟩,⟨Z689,(R (R Z2346 u110 110) u125 125),(R (R Z4166 u84 84) u114 114),(R Z6856 u4 4)⟩,⟨(R u7 Z1146 7),Z2682,(R Z4867 u76 76),(R u7 Z1146 7)⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z3234 u61 61) u64 64),(R (R (R (R Z5254 u22 22) u86 86) u100 100) u117 117),(R (R Z1656 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1790 u43 43),Z3385,(R (R (R Z5295 u22 22) u86 86) u120 120)⟩,⟨(R u71 Z364 71),(R (R Z2161 u46 46) u58 58),Z3826,(R Z6762 u4 4)⟩,⟨(R u71 Z751 71),Z2454,(R Z4358 u120 120),Z7039⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z2869,(R (R Z5015 u14 14) u114 114),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z70 65),(R Z1893 u38 38),Z3519,(R Z5505 u117 117)⟩,⟨(R u26 Z450 26),(R u107 Z2239 107),Z3866,(R Z6802 u4 4)⟩,⟨(R u65 Z849 65),(R u57 Z2515 57),(R Z4722 u120 120),Z7544⟩,⟨(R (R Z1445 u76 76) u84 84),(R u121 Z2963 121),(R (R (R Z5135 u84 84) u100 100) u120 120),(R (R Z1445 u76 76) u84 84)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u7 Z1986 7),Z3651,(R (R Z5824 u114 114) u117 117)⟩,⟨Z547,(R u107 Z2274 107),(R (R Z4002 u76 76) u100 100),(R Z6837 u4 4)⟩,⟨Z971,Z2651,(R (R (R (R Z4780 u22 22) u76 76) u86 86) u117 117),Z971⟩,⟨Z1586,Z3071,(R (R (R Z5237 u22 22) u32 32) u86 86),Z1586⟩⟩,⟨⟨(R u71 Z324 71),Z2083,Z3758,(R (R Z6738 u4 4) u28 28)⟩,⟨(R (R Z704 u94 94) u110 110),Z2411,(R (R Z4215 u22 22) u86 86),(R Z6860 u4 4)⟩,⟨(R u71 Z1165 71),Z2686,(R (R Z4893 u76 76) u114 114),(R u71 Z1165 71)⟩,⟨(R u1 Z1674 1),(R (R Z3258 u125 125) u128 128),(R (R Z5269 u22 22) u86 86),(R u1 Z1674 1)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1814 u100 100),Z3413,(R (R (R (R Z5300 u22 22) u86 86) u114 114) u120 120)⟩,⟨(R u71 Z368 71),(R (R Z2183 u110 110) u122 122),Z3831,(R (R Z6783 u4 4) u28 28)⟩,⟨Z798,(R (R Z2480 u46 46) u64 64),(R (R Z4490 u100 100) u114 114),Z7090⟩,⟨Z1361,(R (R Z2902 u54 54) u64 64),(R (R (R (R Z5060 u22 22) u32 32) u84 84) u86 86),Z1361⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u102 Z1951 102),Z3546,(R Z5616 u32 32)⟩,⟨Z484,Z2253,Z3881,(R Z6807 u4 4)⟩,⟨(R u26 Z873 26),(R u121 Z2548 121),(R (R (R Z4745 u14 14) u76 76) u114 114),(R u26 Z873 26)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R u57 Z3020 57),(R (R Z5190 u84 84) u120 120),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R u71 Z2010 71),Z3707,(R (R Z5860 u114 114) u120 120)⟩,⟨Z599,Z2306,(R (R Z4026 u76 76) u114 114),(R (R Z6842 u4 4) u28 28)⟩,⟨Z1023,Z2666,(R (R Z4807 u76 76) u114 114),Z1023⟩,⟨(R u93 Z1595 93),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R (R Z5243 u22 22) u32 32) u86 86) u117 117),(R u93 Z1595 93)⟩⟩,⟨⟨(R u71 Z330 71),(R Z2105 u43 43),Z3763,(R Z6743 u4 4)⟩,⟨(R u7 Z719 7),(R u107 Z2428 107),(R (R (R Z4232 u22 22) u86 86) u114 114),(R Z6864 u4 4)⟩,⟨Z1182,(R (R (R (R Z2718 u84 84) u100 100) u114 114) u120 120),(R (R (R (R Z4924 u14 14) u22 22) u32 32) u86 86),Z1182⟩,⟨(R u65 Z1692 65),(R Z3263 u125 125),(R (R (R Z5274 u22 22) u86 86) u120 120),(R u65 Z1692 65)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1726,Z3326,(R (R (R Z5288 u22 22) u86 86) u117 117)⟩,⟨(R u7 Z338 7),(R u121 (R u107 Z2121 107) 121),Z3782,(R Z6749 u4 4)⟩,⟨(R u71 Z739 71),Z2435,(R (R Z4248 u22 22) u86 86),(R Z6870 u4 4)⟩,⟨Z1235,(R (R Z2741 u54 54) u61 61),(R (R (R (R Z4933 u14 14) u22 22) u86 86) u117 117),Z1235⟩⟩,⟨⟨(R u1 Z44 1),Z1824,Z3430,(R (R (R (R Z5307 u22 22) u86 86) u117 117) u120 120)⟩,⟨(R u65 Z418 65),(R u107 Z2216 107),Z3854,(R Z6791 u4 4)⟩,⟨(R Z807 u76 76),(R (R Z2501 u110 110) u128 128),(R Z4650 u114 114),Z7103⟩,⟨Z1389,(R u57 Z2946 57),(R (R (R (R Z5069 u22 22) u84 84) u86 86) u117 117),Z1389⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u118 (R u102 Z1960 102) 118),Z3610,(R (R (R Z5694 u100 100) u114 114) u117 117)⟩,⟨Z496,Z2258,Z3915,(R Z6814 u4 4)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z2613,(R (R (R (R Z4771 u22 22) u32 32) u76 76) u86 86),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R (R Z1574 u29 29) u32 32),(R u121 (R u107 Z3047 107) 121),(R (R Z5215 u22 22) u86 86),(R (R Z1574 u29 29) u32 32)⟩⟩,⟨⟨(R u7 Z306 7),Z2030,Z3715,(R Z6727 u4 4)⟩,⟨(R u93 Z641 93),(R (R Z2342 u110 110) u125 125),(R (R (R Z4122 u22 22) u84 84) u86 86),(R Z6849 u4 4)⟩,⟨(R u7 Z1135 7),Z2679,(R (R (R Z4845 u76 76) u100 100) u117 117),(R u7 Z1135 7)⟩,⟨Z1649,Z3211,(R (R (R Z5250 u22 22) u86 86) u100 100),Z1649⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u102 Z1756 102),Z3373,(R (R (R Z5292 u22 22) u86 86) u114 114)⟩,⟨(R u71 Z361 71),Z2151,Z3805,(R Z6757 u4 4)⟩,⟨(R u71 Z746 71),Z2441,Z4330,(R Z6877 u4 4)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z2827,(R Z4965 u14 14),(R u121 (R u93 Z1279 93) 121)⟩⟩,⟨⟨(R u65 Z64 65),Z1835,Z3471,(R (R (R Z5311 u22 22) u86 86) u120 120)⟩,⟨(R u65 Z430 65),(R u107 Z2236 107),Z3861,(R Z6798 u4 4)⟩,⟨(R u1 Z817 1),Z2507,Z4670,Z7213⟩,⟨Z1427,(R u121 Z2957 121),(R (R (R Z5121 u32 32) u84 84) u114 114),Z1427⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R u118 (R u102 Z1969 102) 118),Z3644,(R (R Z5703 u100 100) u117 117)⟩,⟨(R Z519 u43 43),Z2262,(R (R Z3978 u76 76) u84 84),(R Z6832 u4 4)⟩,⟨Z938,Z2640,(R (R (R Z4777 u22 22) u76 76) u86 86),Z938⟩,⟨(R u93 Z1583 93),(R u121 (R u107 Z3058 107) 121),(R (R Z5220 u22 22) u86 86),(R u93 Z1583 93)⟩⟩,⟨⟨(R u71 Z320 71),(R u102 Z2058 102),Z3738,(R Z6734 u4 4)⟩,⟨(R (R Z701 u94 94) u110 110),Z2401,(R (R (R Z4202 u22 22) u32 32) u86 86),(R Z6857 u4 4)⟩,⟨(R u7 Z1148 7),Z2683,(R (R Z4883 u76 76) u114 114),(R u7 Z1148 7)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z3235 u61 61) u64 64),(R (R (R (R Z5255 u22 22) u86 86) u100 100) u120 120),(R (R Z1658 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1791 u43 43),Z3386,(R (R Z5296 u22 22) u86 86)⟩,⟨(R u71 Z365 71),(R (R Z2162 u46 46) u58 58),Z3827,(R Z6772 u4 4)⟩,⟨Z758,(R (R Z2475 u46 46) u64 64),(R (R Z4422 u32 32) u100 100),Z7068⟩,⟨Z1341,(R Z2876 u120 120),(R (R Z5018 u14 14) u120 120),Z1341⟩⟩,⟨⟨Z87,(R u102 Z1899 102),Z3522,(R (R Z5588 u32 32) u100 100)⟩,⟨(R u26 Z456 26),(R u107 Z2240 107),Z3868,(R Z6803 u4 4)⟩,⟨(R u65 Z854 65),(R u57 Z2516 57),(R (R (R Z4733 u14 14) u76 76) u84 84),(R u65 Z854 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z5136 u84 84) u100 100),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R u7 Z1990 7),Z3656,(R Z5835 u120 120)⟩,⟨Z550,Z2280,(R Z4010 u76 76),(R (R Z6839 u4 4) u28 28)⟩,⟨Z974,Z2655,(R (R (R (R Z4781 u22 22) u76 76) u86 86) u120 120),Z974⟩,⟨(R u93 Z1590 93),(R (R Z3092 u58 58) u64 64),(R (R (R Z5239 u22 22) u32 32) u86 86),(R u93 Z1590 93)⟩⟩,⟨⟨(R u71 Z327 71),(R u57 Z2089 57),Z3759,(R Z6739 u4 4)⟩,⟨(R u7 Z710 7),Z2415,(R (R Z4221 u22 22) u86 86),(R Z6861 u4 4)⟩,⟨(R u71 Z1167 71),(R (R (R Z2713 u100 100) u114 114) u120 120),(R (R Z4899 u76 76) u117 117),(R u71 Z1167 71)⟩,⟨(R u1 Z1675 1),(R (R Z3259 u125 125) u128 128),(R (R Z5270 u22 22) u86 86),(R u1 Z1675 1)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z1819,Z3422,(R (R (R Z5301 u22 22) u86 86) u114 114)⟩,⟨(R u71 Z370 71),(R (R Z2185 u110 110) u122 122),Z3833,(R Z6785 u4 4)⟩,⟨Z799,Z2485,(R Z4494 u100 100),Z7091⟩,⟨Z1372,(R (R Z2904 u54 54) u64 64),(R (R (R (R Z5061 u22 22) u84 84) u86 86) u100 100),Z1372⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u118 (R u102 Z1953 102) 118),Z3566,(R Z5665 u100 100)⟩,⟨(R (R Z487 u76 76) u90 90),Z2254,Z3882,(R (R Z6808 u4 4) u28 28)⟩,⟨(R u26 Z879 26),(R (R Z2556 u114 114) u117 117),(R (R (R Z4748 u14 14) u76 76) u120 120),(R u26 Z879 26)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R u57 Z3022 57),(R (R (R Z5209 u22 22) u32 32) u86 86),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R u71 Z2012 71),Z3708,(R (R Z6721 u4 4) u28 28)⟩,⟨(R (R Z620 u14 14) u29 29),(R (R Z2316 u46 46) u61 61),(R Z4030 u76 76),(R (R Z6843 u4 4) u28 28)⟩,⟨(R (R Z1044 u22 22) u29 29),Z2668,(R (R Z4837 u32 32) u76 76),(R (R Z1044 u22 22) u29 29)⟩,⟨Z1604,Z3117,(R (R (R (R Z5244 u22 22) u32 32) u86 86) u120 120),Z1604⟩⟩,⟨⟨(R u71 Z332 71),(R u121 (R u107 Z2112 107) 121),Z3775,(R Z6744 u4 4)⟩,⟨(R u7 Z722 7),Z2430,(R (R (R Z4237 u22 22) u86 86) u117 117),(R Z6865 u4 4)⟩,⟨(R (R Z1203 u22 22) u32 32),Z2731,(R (R (R (R Z4925 u14 14) u22 22) u86 86) u100 100),(R (R Z1203 u22 22) u32 32)⟩,⟨(R u65 Z1694 65),Z3317,(R (R Z5275 u22 22) u86 86),(R u65 Z1694 65)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p13153 ok13153)
